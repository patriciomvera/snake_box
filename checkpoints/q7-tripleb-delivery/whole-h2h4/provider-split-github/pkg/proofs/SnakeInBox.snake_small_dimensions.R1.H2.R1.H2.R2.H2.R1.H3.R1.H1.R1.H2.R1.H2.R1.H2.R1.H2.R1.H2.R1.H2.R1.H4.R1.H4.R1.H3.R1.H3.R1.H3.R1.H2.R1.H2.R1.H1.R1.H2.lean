import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2bf)) (leaf 0x1101bf)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1d439835) (leaf 0x128820))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x112a23)) (.fork (leaf 0x1d62b45588b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a23346588d)) (.fork (leaf 0x1d21e434865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15623c45883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1b432863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1422744d895) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x102a03) (leaf 0x12c828))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x20238460881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14224446889) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xba16c2a853)) (.fork (leaf 0x17e2ec5983b) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 7 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca334648c5)) (.fork (leaf 0xe619c32863) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1b43284d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x14227c48821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2744680d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb215429815) (leaf 0x620bc1682b)) (.fork (leaf 0x1f22e45b899) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x14622c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2d459835) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b635469893)) (.fork (leaf 0x1e61d439863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1111a7) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16a2744a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644a889) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1d432855) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fa3ec758db)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba3446684d)) (.fork (leaf 0xda1ac3284d) (leaf 0xced96242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4e891) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15a2744688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc5a899) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b232462889)) (.fork (leaf 0x1ca1b432845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b235c64859)) (.fork (leaf 0x2022043f879) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x6a054)) (.fork (leaf 0x1762dc598a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1131d1)) (.fork (leaf 0x1021c436851) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1da39462865)) (.fork (leaf 0x16625449883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19e324638c3)) (.fork (leaf 0xe61ac33863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de3b4758ab)) (.fork (leaf 0x17627c4d893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x10a177) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c456891) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde1ac3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63cc59873)) (.fork (leaf 0x15629451883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023846f8d9)) (.fork (leaf 0x13e23c4580f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xba15426845)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1dc33847) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2dc59837) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13e2644b893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x202304588a1)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1722644b889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235462895)) (.fork (leaf 0x1ea1d439835) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622b45588d) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ba2744d88d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x87)) (.fork (leaf 0x1762d459893) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a233448851)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239462865)) (.fork (leaf 0x1a228448889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xee1cc33863)) (.fork (leaf 0x1762cc5583b) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xd619431843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1762744d88b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c63897)) (.fork (leaf 0x1ee1dc33837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1da1b42682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844e891) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e2444788b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1722d41c835)) (.fork (leaf 0x1822e45a899) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4b88f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1b634c6585b)) (.fork (leaf 0x18628c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x1722dc598a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61dc39853) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d22a453889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2744c895) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842f821) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17a2b45282d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x19a3144684d)) (.fork (leaf 0xda1ac2682d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844f899) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19a2744888d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xea1941a825)) (.fork (leaf 0x1822e45b899) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca19422825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x2022043c861) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62dc59893) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ae35469893)) (.fork (leaf 0xee1d439863) (leaf 0x12681c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ca31452865)) (.fork (leaf 0x1a626c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe619c31823) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021e43b839) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c456831) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x12223c46889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xba16c2684b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d636c6584b)) (.fork (leaf 0xe21a433865) (leaf 0x120810))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3945686d)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13623445883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe214427811) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2dc53837) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba354698c5)) (.fork (leaf 0xf21d439855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c63867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023045f8b1)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1cc32835) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d62ec5588b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d61b435863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1c23746a89d)) (.fork (leaf 0x15626c45883) (leaf 0x130830))) (.fork (.fork (leaf 0xe214426811) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ca1b432863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17a2744d895) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c6a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x85)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12589a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3a472865)) (.fork (leaf 0x1a224446889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x20238440861)) (.fork (leaf 0x17e2ec5583b) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354668c5)) (.fork (leaf 0xce19431823) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1762744d893) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x10ea1b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be33c6584f)) (.fork (leaf 0x1da1b43284d) (leaf 0x123816))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844e899) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x10e18d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1f22e45b839) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be36c6585b)) (.fork (leaf 0x14624c41803) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x14620c11803)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e635469893)) (.fork (leaf 0xee1cc31853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622a453889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822f45689d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842f859) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22844c889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1d42a835) (leaf 0x129822))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1b43584d) (leaf 0x122814))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f89d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xda19416825)) (.fork (leaf 0x1722dc5a839) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1d432845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2744a88d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646b859)) (.fork (leaf 0x2022043f841) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c428831) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea39462865)) (.fork (leaf 0x16625c49883) (leaf 0x134838))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822f45d89d) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ce324638c3)) (.fork (leaf 0xd619c31823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f63b4758cb)) (.fork (leaf 0x17627c4d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e43b869) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1e22c456891) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023846c8a1)) (.fork (leaf 0x10d18f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde19c27847)) (.fork (leaf 0x17a2ec598ab) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1be27c4d88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1922a444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xda1341680d)) (.fork (leaf 0x16e2cc53837) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22e454889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ae2644b893) (leaf 0x114621440))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1822fc5b89f) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 93 [94, 89, 85] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19631461883)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21d432835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19a32c4684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4778e9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2444688b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb615429813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d232463889)) (.fork (leaf 0x1ca1a432845) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17a2844e895) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646b859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x5702e)) (.fork (leaf 0x1e62d4598a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0x1021c437851) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x340580a012223846010) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x2023e440879)) (.fork (leaf 0x1762ac4d83b) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x10f1c5)) (.fork (leaf 0xe619431843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be35c698c7)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63cc698b3)) (.fork (leaf 0x14227448821) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19e27c4888f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1f22e45a839) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f636c6585b)) (.fork (leaf 0x15224444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x15222414809)) (.fork (leaf 0x1722dc59837) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b635c69853)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12781e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1722a452889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1fa2f45689d) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca31461845)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c72869)) (.fork (leaf 0x13e2744d88b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc33837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f63cc758db)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21b43284d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1822844f891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105603262))) (.fork (.fork (leaf 0x10c153) (leaf 0xde19c17827)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be3746d85b)) (.fork (leaf 0x20220438841) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62ec59893) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x104147) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x10d1a7) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13a2644a893) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2ec5689d) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e42c839) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023e470881)) (.fork (leaf 0x10e1b1) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16224447889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x10f1cb)) (.fork (leaf 0xd219c32829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19623445883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc214426849) (leaf 0x13a2540e815)) (.fork (leaf 0x16e29c4b837) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762b45588b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16e27c4b893) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1da394668c5)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x63e)) (leaf 0x2023045f8b9)) (.fork (leaf 0xfa1742681d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de39c63867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xea1cc32855) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1a23346584d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19623c45883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xda19431825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1de3ac658ab)) (.fork (leaf 0x13a26c4a88d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x104a07) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x5)) (.fork (leaf 0x16e2d459893) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233464851)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12581a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x16224446889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(finish h)⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca354648c5)) (.fork (leaf 0xce19431843) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2744d81b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19e32c6384f)) (.fork (leaf 0xda1942682d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822844e899) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1be36c6789f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722dc4c839) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d6334658c3)) (.fork (leaf 0xee19c31847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1f63746d85b)) (.fork (leaf 0x18622c41803) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12620c09803)) (.fork (leaf 0x1ea2d452835) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61d439853) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15229c52889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822f45a89d) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x10aa13) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722844c889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1d432835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3446684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x2023c4748b1)) (.fork (leaf 0x1822844f89d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2744688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0d416825)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d232462889)) (.fork (leaf 0x1ca1b432825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422744681d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646b899)) (.fork (leaf 0x2022043f861) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x79072)) (.fork (leaf 0x1762dc59893) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c436831) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea394628a5)) (.fork (leaf 0x1a625449883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae324638c3)) (.fork (leaf 0xd619c31843) (leaf 0x11b806))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x10c177) (leaf 0x12b826))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1822c456831) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac3382f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e634c59873)) (.fork (leaf 0x16629451883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023846f8d1)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xda19426845)) (.fork (leaf 0x17e2f45d83b) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19226444809) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e2cc53897) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22c454889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16e2644b893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822fc5d89f) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xbe16c2781f) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22644b889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235462855)) (.fork (leaf 0xf21d432855) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61ac3182b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x114a27)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba3546689d)) (.fork (leaf 0x13a2444688b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b232463889)) (.fork (leaf 0x1ca1b434865) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422744a88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646b899)) (.fork (leaf 0x1021fc3783f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x5602c)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0x10c16f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x102145) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d239452865)) (.fork (leaf 0x1a22c448889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x2023c440871)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x10e1c5)) (.fork (leaf 0xd619431823) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239454869)) (.fork (leaf 0x1b62744d88b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3646b897)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822c4568a9) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e2444788b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d633c658c3)) (.fork (leaf 0xee1bc33827) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17e2844f897) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f636c6985b)) (.fork (leaf 0x13224444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1322240c809)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622a452889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842c851) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e2744d893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1da2b44682d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1da1b43584d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1c22844f899) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x131832))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45b839) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19e334658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1141d9)) (.fork (leaf 0x2022043c841) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ae35469853)) (.fork (leaf 0xee1d439853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe61ac31843) (leaf 0xb956b236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e43a859) (leaf 0xf15db256))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023f470881)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x14224447889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xd219c32849) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15623445883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xf21d439835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d62b4558a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239c53867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023045c8b1)) (.fork (leaf 0xc217c2d81f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ce31c53867)) (.fork (leaf 0x1422644b889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba3646a855)) (.fork (leaf 0xea1cc2a835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e4748b9)) (.fork (leaf 0x17a2c4568ab) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d61bc35863) (leaf 0x121812))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c23746689d)) (.fork (leaf 0x19626c45883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19231c62889)) (.fork (leaf 0x1ca19431845) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ba2744d895) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3b85f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7)) (.fork (leaf 0x1762d4598a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d2394628a5)) (.fork (leaf 0x16228448889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xea1cc32863)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca35462845)) (.fork (leaf 0xe61ac32863) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b62744d893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c69897)) (.fork (leaf 0xfe1dc33837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x110a1f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b42682d) (leaf 0x123896))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1422744c821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x10f18d) (leaf 0x107607262))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d63346588b)) (.fork (leaf 0x1ce19c31847) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4d897) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x18624c41803) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x18620c21803)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1722a453889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16a2744c895) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1da394568a5)) (.fork (leaf 0x17a2d45689d) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842f851) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1942a835) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17a2c45682d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ba3346284d)) (.fork (leaf 0xfa1b43582d) (leaf 0x122894))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x14227c4e821) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2744888d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1d432825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ba2f44e895) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235c4c859)) (.fork (leaf 0x2022043e879) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea39452865)) (.fork (leaf 0x1a625c49883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe619c31843) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021e43b859) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023fc778bf)) (.fork (leaf 0x1622b448831) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124898))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16629c51883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x11018f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xa213c2684b)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1da394668ad)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x11e23445883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ee2dc59837) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e636c69893)) (.fork (leaf 0xf21d439865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19631c61883)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644a889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b23544a855)) (.fork (leaf 0xf21d42a835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17a2b45582d) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a23346284d)) (.fork (leaf 0xe21b43584d) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4e899) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2444688b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1d436865) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ba2844e895) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x2022043f87d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x5b036)) (.fork (leaf 0x1e62d459893) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1121d1)) (.fork (leaf 0x1021c437831) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2b452825) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3b472865)) (.fork (leaf 0x12e25449883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec5583b) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1111c5)) (.fork (leaf 0xe619431823) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1b62744d81b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ae34c63897)) (.fork (leaf 0x104177) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1622b454831) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21bc2782f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63cc69873)) (.fork (leaf 0x14e29451883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e27c4788b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x20230440841)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be2844f88f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19224444809) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x19222424809)) (.fork (leaf 0x17e2dc598a7) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d22a452889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2744a815) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17a2b44e83d) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa334648c5)) (.fork (leaf 0xd619c32863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17627c4e89b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21b42682d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844f891) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15a2744680d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc54839) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce1a433847) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x12622c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722d459835) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1cc31853) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10c147) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1101a7) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2ec5683d) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1a432863) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023c470881)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c48851)) (.fork (leaf 0xde19c2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1da3a472865)) (.fork (leaf 0x1a224447889) (leaf 0x133836))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2ec598ab) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21a433829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13623c45883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe214426849) (leaf 0xea1541a815)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea35469895)) (.fork (leaf 0xfa1d439855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d62ec568ab) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13683c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x37c3f8600bf1742d85703e) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 95 [96, 93, 91, 87, 127, 31] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24da1e4c1ab16990ea645a88b3047d0e9e1c7838b12620e965768b528747148c27643a1932e267c5af439f8a4a2bfc5a7439d872a0e5c115439b969e08545cf8210870b0e341c4822a87070bfc16f437f87260e44115437d86d60dc411743779fe6400a164c2c91c750d6e1648e3886ab0b2471b4353859238d21a6c2c91c650a361468d4c86930a346a5433b851a3522195c28d1a8d0ca61468d44853b0a7469f4323853a34f2190c29d1a750c7e14e8d38863b0a7469b42a5854a348218cc2a51a3d0c5e1528d1c86230a9468d42fb854a3462179c00b1a210bc61548cbe85df0aa465e42ed855232ea175c2a919710ba614c8c9c853f0a7c64642e7853e322a150c2a118fd0aae1508c7c852731bc155829318c10b961558c5c85c72d242d942d9968e0b62042cb4301090b864218a0885bf0fc41f042dd8d3a1a7c5af42cd904228644f042cb9c9e211472842c99c5e000471842c3834e2d3215ac05116990ac658e8a5080630cbc0188336855f325464b808381062d42152cd1504be345a14ecd331a6a04b65a6812d0db22d3a14dcd23172e349214acd4f1aa20a460ac8b4c851b35041378d4284ff340c6808b8f19b1039e0738cec8017002c67e8ced050a002c15382a919fa09fc6578cbf19a2002c154829919fa09fc67f8ce519ce33646668cbd055e32b2142ccc3171a331213fcced194a2e0c653400b85620a341548cc1054e32cc1528ca3053e324c14e828505220a5414d827f001640047ff8c228017002c618427f84fe30fa14dc29b18910a5614a8c5685230a446334285850a31da14ec29d19090a3615482a705320a7c1508cd519ae331465f8caf1962329c64f8c8d18fe0ad4149828d18be318462d8c4f01ee313215acc6f0ce631aa158c2a9054e0a646748ceb19b20ab46688cbf19620abe64e8c9516fa325a156ccd919862e1c66242ab8556312c1228c4c85570a3462742a9996a09ac65b42a785320a946504299854e0aa414c8293051a31c46398c6b18be318462d8c4f01ea3132154c2a119010a9e14f8c8e854b0a94150829d19050a9614f8c90854331e40018c7a853f321c12b8c88853b0a1414c8c74850b0a441428c6485230a541488c54852b0a6c14a8c4685370a6c14e8fff1ffa308214ec00b185d0a6e13f8c3c85330a141498c62850b0a441428c5285230a541488c44852b0a5414c8ffd1ff6307a14cc00b18590a5613f8c3a85270a141468c50850b0a441428c4285230a441498ffb1ff23072149c00b18550a4613f8c38851b0a14620828d05223fdc7fa8c188523002c613428d84fe30d2142c285051a3fe47fb8c1a851b002c6144285986e09fe5a38c3280172d0c612400980122f44005427d80122f3c005427980122f34005427780122f2c005427180122f14005400780122ebc0054005800a2dbc003426f800a2db4003426b800a2dac0034003800a2da4003400180022d9c001425f80022d94001425780022d8c001424580022d84001423f96922d145ad422f968e2d0c5ac422d968a2d245ab422b96862d1c5aa422980162d04004422780162cec0044225965e002a111cb2d0015085e584800a841f2c1c005420b960a002a104cb030015081e548800a84072a3400541ff90ae001a0f7c855000d07b6429800683d3214400341e7909e001a0f1c84b000d0776424800683a7211c00341d19022000a0e5c80f000507264068002838b1bd400341c38dde001a0dfc6ed000d0696374800683471b9c00341a18dca001a0cec6e3000d065e35b8002830f1acc00141858d5e000a0bfc617000d05f630a800682ef184c003416d8c22001a0b5c60f000d0596306800682c7182c00341618c0e001a0a1c5d9000504f62eb80028277175400141398ba6000a09bc5d1000504d62e780028267172400341318b82001a097c5bf000d048e2de8006823716ec00341178b72001a08ac585000503fe2c1800281f7160400140f98afa000a07bc579000503d62bb800281df001c2ba800481db001c2b9800481d7001c2b8800481d3001c2b7800481c7001c2b6800481c3001c2b5800481bf000c2b4800081bb000c2b3800081b7000c2b2800081b3000c2b1800081af000c2b080008197000c2af8000818f151c00440c38a7a0022060c53b001102fe29c8008817b14dc00440b789a60022059c4cd001102c620d8008815f105c00440ad882a0022055c2f1000902a61778004814f0bb400240a585d60012051c2e9000902861728004813b0b8c002409b85c2001204cc2b10001025e157800081270ab4000409185520002046c2a50001022e14f800881130a74004407d8276001203cc139000901de09b800480e704d4002407182660012036c131000901ae097800480d303ec000406581f20002031c0f700010186059800480bf02c4002405d815e001202dc0ad00090166055800480af02a40024055814e0012026c0a50009012e0508004808f01b4000404580d60002020c069000100f603280048067018c002403180be0012017c05d000900ae02d800480530164002402780aa0012012c02b0001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x29ec52a454d850e1ffa25ac4b5001210242a64545849e2e94129449587ee09f424a8544831f06345c9818e816b09ac05a44f389e62d4a276c4ed16a5192e3c38b4e8c931e0c5a746478f0a2d3a322c781169d001e003880a875b0eb45a846438002204a320c277152918fe13c8b0a8c6f001442c462f84fa151204ac605168e0252312c0010565186612f80fc87570eac5a843af875e2d421d8c3b116a10ed61da8b50883b09c420e43b387662d42037c25700dd00b6122802c835b06b45a644d784ee135a0d4c1a91699019e00180668c2f097c35c421184222d3a151c0070545084e1098b4e8c2b09f4598461395722d4a308cabd16a5181e0048b388bb72ad45a944ef957e2d4a18bcab716a50bb62778b528543095c2ed42858012153205dc3170176342c68086971a0502ee30382ed19da0a141768ced0c0e02ec1508cdf198e0bac2de82af05ce0aac2e882e518b22dcc62d428599b2337414282a08177330c05d8cc485070a0c12c40cd9de6151c77a40c9819a0324115460f969a047c0da81b0810b020c042460d885608aa305ca57180e29422e8c5d118d90bb61768cf48b8b17147e346098b8a3f12303c2ed19ed0abe1578c988b7b16f465445fb837a2d322f8ca7b14ad06ae06881aa8bdf3e845428fa28bdb043c03e81f68bd73a841b98ea28357095c1c681aa8bd337543ca8dd68bcb37543cd8dd68bc738541438e128bbf378c6f28dd51bae37245d58dc08bb33a8445b8ea28baf1dfc5a745d5866e2dc419945d3819e09620d7c1af169916265658ac516bd10361f28bb907bd0e8e1d18b5286f70fac20283e685e7053c130825485df2d3c301840285d312e40a2848c855b1bec380822c850f0a1c3fe8b4e8553102c20682a78c061a02152c14f049d0a761e08b5085371c0c382822c853309142c4428d969e1b543c7878281cf3a841bd8ea280170a6c2e9828d053a0a7c69882a505de0ba40058299054e0aa46888d011a26330c15680e7198a340c3208c9681cf327465880e7198a340c3338ca681cf32fc6568cbd19a633940738cf885d30ba466682f304fe3382177c2f304fe0bbc6728cfb0016344a2e9c2951ab50a6e6b78d6d0ba60a6c6af45d3853e34b4191834906330a546ac429f8632174c1768cfb053e0bbc67345d39a1e0bb467a8ced1a1a340c5c88d0085db0a7c6718ce1055a0a861498cc8853f0a4c1748cce85270bb42e985d5053e0a842e882928bab0abc64d45d38b7a32aa2e8cb4d18d6014c63445cf9c42001c71145cd9cba001472f45cb9cd60c0c73645c99e5a26b479745c79f2e12a47cc45c59f8614247e045c39fc609f47f242f19fd600247f642ef85d2334c17885bd054e32ba174c2ef0b860abc17445c38b7a32b22e0c21d03ea01fc5a8420d841a2d3a2dfc121036a06ba2decca50c0a329a0d5c07b00dd069e5a681a700da06aa2ddc23f04d608ba2dccb53159e1d1455e45b3857e0eb22d5ca571812294a2d3c5e70ec916965338a548b4718742c885888b37186c30e822c8b2b21742c3ca6514a91616436887307c1160e2548030842b08545a7458180c2016c0f944f189e22d4a2bfcb5315da2ad22bec14f09320632284cad10a122d4a0b0c68502c215ee348823e8af3033c20583e28aef02741174575891e12545ae457396fe07da2b8c10b036a06422b7c21b021607e22b6c50f043e07d22b5c86b10e208b22b4c43d087608aa2b3c9ad06cd159646188c9047d058634281610d01158e1be83308ac3093c12c8bad0fa5157e10d82128abb083410880710ab7087411745598d521aac5af45579436285c50a8a19047e1a8c3528b5e8aab3de450e8f7a8aa729944318a528aa31ccc39c8b5e8a9f01b4117441191ee10422a5c62112e515263ce879716bd151e4ab8951047d150e28b83ac8a7f2e6c0d6453d88962ad229dcd8b1b3d14e66ea82211bad14b636b852c8a6f2bb447788410a6b24ec5ef8934827317fc09c83d48a6304dc0c3822c88271774209452f969a06c45ce83c88a5b2bbc294ca0b1806283a292c6f90a271b0c35c450d8dae112a274c8c109d113f633486730cc510567d582771f59058e0b1841489ef0a0412644e98d2a26da23ec84315da11f2213c7dd084d139655c8bf9157d138e1f18bc107bd137e7628eda89bb3cec1388f3c899f3f3426744db978613ca26ac789169d134e25c836089a3177411f445788ae3f5a267c4571fa9133650b8a1516bd132e310865c89932ba45718b5e897b20ec20b44bb95de1b5450444b7962e2ba43fc8b38895b1bfc58f8a568957191c327868688c72bb423144a58c36176a24dc6c9047d120625c836288ff26544bf83e088fb112c498447b8a0e13c223ccaed07aa078c0b6823e88ef2d3425c83c888c7210c498445f92a62d7a22bcfd104f23f4a22ac75d0eb608b2225c8f10895114e58a8b3888a31a045f18682889f1d643ab822c889b1f7430f865a889723bc11641b183622d3221fcb4f0f122fdc3c044278fde093a210c65b17c6196216cc84505b1107e0be823e881f103c5a7441b95ca2bac5af441983d208fa20bc939182a24ca20ac1ff047d104e47b87590c4e176a208c8f50459103e3aa8402880f2d3409584b30585078e49881e3126d100e5a78af10efd0ffe12f874d0d821ae21fdc25f0d821bec35c43ef908224c21eac939180a) (ReplayFast.packedGroup 6 0xabe25082938a2218ba13fc29304fe0aba3edce811d291cbe6c2872f1b0d1f5e7bc8a2b1ef51f466c281bd1b0d1f362ff822c8f873d747b647bf9b5636ca3dbc11103e11ed628284f48f6337543d18dd68347191c0d185d68f5f29b452944c389862d323d4c2d712610c2e185830504551aee35d86168f4f2bc430182ef0346191a3ccc78d0f311e865a7878f0c951e6e30b822c8f331e4c5af47979dd63c023cace3d058e38fa3c4c28902ae093216bc2d70c491e1e1fa83e08f0b0ab452947839ec21e067b88f808eff0a74117477b8db6172422b85e30632133c1a447778f2208fa3bac28b16b91dc61f28bbd07c1107e301893703c6107c343476d800208b23b5c5e105411da64ee81c313c9094e1268ba304a5163e2c782988ecf1a2c5ef86848ec7166434886608ec3299438b475f8d1e17e4343473d96a61cee28382ec8927124c17447398bfe0a8239ac68f0bce197a38bc7090e2d0b1e1638b508ccb2074332464b8daa192a399ca7d14be2962398c59305311cae5af84cd14e22782393c8151062190a0bec28104b1001e0be817f000d1c96212842304551c8e38e822a8e43041438fc1270c311c76082813f0c311c661988bb306691be637c85128e2f27944f188210d9608fa0f6c9e303da277238ac8190c851c4e37f87d289ab13545f58646861f031418740fd81fa08aa384ca19143608fa383c1b90072063a29fcb4d0a7e0f2237ec5070a120c5a37bc6ff14ce296a306c4290c191bd65778b4e8de70aec312410d821a0642378cb510a0e01ec1d646ef96a6141417646e5806a1b92376c2bf0c491bae09286188dd310e421b822a831306245d0818a8dcf06d40dc822e8dcb0b14251832e861f0a04133814104b10c36186830f04551b8e08281f086a73d3479183528dc33be478646df9d9e3ba236ececf1dc519fe7538ebc8cf30b2c74846779cfa3a422e7ce7d1d2d172e2e785ca8ceb376c6f746739bb637d2338c3871b8917ce6d78dc48ba336bc6e543298652367a14ac2951af90d366b18d7c863f0a546bb42e79ac635da165c2cb05ce0c7c1a68e4485970b2c73f42e78b8e0b9c33c8e068b8f16ec33b8df08b7713a433a8ddc89d30e1c3398dc6870f0e1c3388db0870f0ca42e88da086530c741948d8c863b0a5418e8d78852b0bec14a8d6484e3261c13884e887030e1c45e88bf070216ea252c8f10bc2095c3a785ff0949104e12b85f30825149612f875b0a49171654588d08b872c0441745b7964e20022a0cb270b6d0a5e592882a813f0a5c04f40f38a8203ca043c541010d0a4e149867e855f0a4c67882af0b8e342217dc29305f6170c6794415882a17122e6c5cd0b8919ee20a867a8db7173433d46d99eee3e1a367cf751f0d1b1e7bb8f848d833dd47c246b99eaa3d9a35bcf551ec91ad678c835a8d673bc478346b19dde3c1a357cef11e091ab67778f048d573b1476e46a99d8e3b6a353ce9d1d651a9674f8eb28d473a7c75a46a186763a22164cdfb05911a7e6fe82c88d3b374c6f3469b9ba637a234ccda71b75002e0058d988d1b002c6cb467f99e20bea149c67f0526332a33fccc719bd0bc67ed82f086933f6417843239fb63f7a18ccfd91fbd02ee05d8d8085cb02ec6bf400b8176002c6c1429f85ca359a05dc67f06320d2419180bb053e34ba33fc2e51ad519f61728d6885e33f7417844579f9e115a2e2cfbf0b8919ee7de85c48c133eec30445e39f72182220acf95082917367c984148b7b3e442de45c99f1e16f22bbcf8b0aed0d6e795835a86ab3ca41aa44dd9e4e13742e48f3489bb13747a1433b9c960cea195ce4906550c8672383208b97390c18f42cb869a172c2e68e410596394a2e6c5cd1cc1172e2e58e6e8593383c16443119c160c42175ce0905d5173e70282e6869b19e41a685cf1c06178c70b45cf8b9e389233ccded0cef376433acdc30ce736b4338cd9d0ba33624194cd75063b0a546b042fb9a0e0aba14ac5c7052a0ca418e8d271a0a0bea14ac2951aa5171e67785c3998e336a155cc5b05550dde62c82aa85e30ddc17885c31fd10bc61788ff086ef0ddc2e385c31fcd171e1788fee882b10547d485c71f3d105620a8fb28b7b16f47d385c71f3916f620a8fb08aef15dc7d285c71f3515de20a8fae86b70d6c2e48f3886b713747a3435586aa172479b435589ba3d121a9c3530b923cca1a9c4dd1e810cee19d83530596396a1a9c5cd1cd10cee2e58e7686570cac19d82cb1cb10cee2e68e668657172c73a432186420cac1658e568657173473243218b9639ca18fc31f06420b2c72a43218b9a398a18fc5cb1ce10b26164831f0bc6387a18fc5cf1c590c461ad83110bc63872188c5cf1c550bae1aa82eb0bc6386a175c5cf1c510b9e1a982e70bc63862173c5cf1c4d0b96172833b017634ac19042e5852a355a157c2af06560c7c1888d28855f0a546aa42ab85d616f415782e705560b942e842b380020cdc01885770565168e156856b045a16bc2d1455d8aba2d3a07ec25f02a6049407e466784c204440fb4665800221a441f88128cb309f45868b308983130452b457384be109408380fc8adf086c08585730add157e12285a28a27097c2894559969e047c2af4557942a285c2ac85568caf000415e84230565114e12f8151024e03f2004c00908a5194e12b84a4896f002425b464f94c2))) (q (ReplayFast.packedGroup 6 0x95234eca670f091a6e34e869b1baa375c6e68dc1175636fa3cac87714a5059632e81650cb51ae65a9831717ee13ba35bc10908a504ce099812f0d110d6e1ad86b886430d6c35b42eb85d60c82172c2e51b2502ee05d8d948d7322cc35c44dd91663d8a19dc4dd1df23c4a195c32b0f2a0cec745497d86563a1a45ac32b1d09137626e88b486ab3c5c1aa496781a225f2263c4c7169920d60718966902b20d440a49b384c603140ab817c8fff0c141c487fe90af215c5a947a78f4e2d3a4d8c4230ffd263e30f87f30d261a12390c13f0e410c1e183898e81b7037c06d4391886e0e42319c8eb0c65218647a88608e3f10d438f42af87fa0aba4d3c509153e13c2414c2c7168a20a21a6c377069921264248b4e934721dc43a822c933f2bb42774999935a0c241f34997886610d4115499596a615a4176499181a60f824c7c4330fe1263678a83549317034c3744989894e18ba4c2c26504b62d724c1c1170cc125f6069822a92f72d4c3b882ed01a625124bcc59d0b3e0cba4bbc40907cd039606280e492cf1c2436589de92bf1b1430b495d969e0a04092821492a7286441d8a0a92a3215419b494781b608b24a2c42d085e08aa4a1c40b07d10fee068806e81b7036c06b874107f5172e2e586b692830c74194853b0fa235c242dc85b16a124fe0298b4c8097012c02681f4927321dc43a891a92572a0c37b49299dfa248e45a8f1109b9017602d806103e9015e02b805d03e9248632f8bd30cc1247e37f87dd12361f4a48ec7f70fa5246e3a987510459216e77983c71de9209e7ab8f5d1ee61b6436d8457104e133c2f1885b0b91205640a86428dc33a845df8ea286a71b841a9491996ba12bc0dd83c8922f21d414d4915814e160411748e1969a055c47049138e0629420c9c19316ea0642488c3f116a123f63a186010ed50b8654182e08c4f189c2f0874311f905360a4814d0455243e053822e921b07c402c81f692172d3c6df85e9121337246ef430d81a20c323c1c8b30f0516fe2df8b4c920f06e40ca490590ea190a2adc21b0ab5240e1c5850709e924065a7811b0346107a47fc8e711d608b247ec8eb0c020a8247dcdd51bae17943d28b5e87230e4447cc2bb05ea1fc2476cacf10f1177e6f285df1b7e3722472c709141d128625087b1047d073e1998bb1066107360e681cf16b9238e4598f6091c312e416148df858208ba46ecbb107611c7e0a9871e91b7267449848d98fee175a46bcb4d009212e41b0803d08ed2346468822e91ab277c5f389e491a70df419b456385f2158a468c003047d232e420864291932b3c560486190c21c52463caed158123161d883b500f60aec11548c380fe0ec2460c3f5071e1dc2319c6330e7122fe57785da8af71a3c2bd48bd8d0a2f74344407783e201dc0fa411d85820cda080c101023a1862415c6230cbd00d60888035029a062a3bdc50707591ad65a68121036a06b233ec98713262d7a2f7c5ef0ef517362f785cc8b9720ac35a43539e9220ac1a945778bde15da26ec82b09b90dde1bb867c85971e542e542ab86ee1e5415582cb1d2d0c863ca83208b770ddc15585bb1be90cae3ca832a8d431e5435042e586ee0b9214fc377053d0a561558377052902ee1bb80ba8cf30aac1bb87950cf119c61bb82ab0ce113a61bb82ab09d10c7e1558377063d171e1bb82ab0b8d22de15583770b7637ba194c37705560ca218ec37705560c7217dc37705560bea13fc377055609fa1c3c37705560e1c6e5469980161a6236dc5ef0db510562f784148cf717bc33d45bd8bde16f22e4c5ef0b911ae67a486b88d6f3d2435b435590560d521adc82b1e360d6a45acf491ea122ce7a48f52915f264c30a412982521862456c18b005e0642455c15102aa08aa0afc12b042505760ae815f045522a63a58745169e0a0412a403b8946062c01d803f0841229e29c8de2914b29745318b5e883b215420e8b5c87033a841c08ea2913f375411e8dd6913b0bf4180822a912b2d4c3aa8af10bb5224e13185449107340c34b8d009103330c3118cc490f31c244f1487382ae217e140825490b715547c0485985560ddc6b9832890af2c74277485586da0dbc5ae485386fa0b4c1b3458d8b52163414c4851969a0a0409581ae8a23145c288484f8bd63aba426c5eb1d55212e22b85e3099e209a424c64517e2175a423c29b14a120ce5368784906303141318544905f299452c468d908a159a005c3770d1a002c6b887d080170b9400543779a46044c69242ab86ee00fc155482b9e3e100478e48279fc20bc22fec6330bfa0a823c3c14f096312c42464143818a1e1a09ec143027a1a02412c1e903a624e2086c1b50219208e5168a1083bb07bc0ee893287f708b436b83fa903f2c74560481d83d2074c49d40f781ee03d4340411b8d0e046c340481b96a62bc4309481781060eca3b1c6910b321d8c409cbd90cb92046349869516bd203e34785f70d15203611f85ad02c1202e34785f70d0d2026259848c8ca717f432948078fce167421048059086284a401c15710030a24126465994d219623ffc2bf0fe11ff65a6804f169a12fc095815505851fc616a8624880310045a847ef8b5a1faa016c03500591fae30184508f432d3c57787a08fd3180c3c5437586ea08ba3f1c52309e91f7e57887b78c0624c2288c0810f6d12866ea879f1bad) (q (ReplayFast.packedGroup 6 0x1f961be84808433087c10c8b5c8f3b005c008839c8e9f09bc1be474d8e9a1d3c11645659d42159475147858dae185a241c4c70906295a3b9cb5311e6176a38ac5090a061842389cb4d0502055c20346359c0209d46ff40bb817635cc6bd46298c521cc2141c261019e053c14146318a120ec2045c1f1011607ca21ac435025116c614382588b47026c05083b285a30b44312455f96a60dfc39d455193be2ff44f145378c6218d411644eb837606dc5ae448b845e156c03f805700ba012c05a445f94b22fb4528442987e20b1401843e3928a18621e6c0c504ce093a18dc2f713d50b6e57a860685b3098412741cb8fee187c34340f3850e0a0432340f1963e1fdc30f871281132c7c14d87f7010b187c3e9400991de0fba003cf8909161d14003800910ea021447984eb14961ae428487590eae15ac0e58a4501322fdc2448487158e2d445e085790fbe26ac4d683e312ce279c311806500d228445a685b1127e0b0c26981ad0482014a043c94b08bd0026482800710823e2400480870c460214479848907c626b43ef40878c4200260038841010a23cc0038643001213ac3aa8bf701123e242458755001212244f3824d120a0a1c0438803169902260448f89169a270c32186030f3a28245058a4113821ae2044c1e90a6d021e3f589a1135a0f8a029c1f7121a01e41be40099f12122c3aa874504c21e1449f8085049e0f4c179800711e602645fb8489090a121c4f7896713ce0f3403280690ee60d741b08845013a190c38a8b51058e00c41b6836f05b21f7c29a82db0cde03cc5a681ad04f603c4044826105161b9c48683c70a2a143c20e4007810a23cc04c84eb0eaa1d145fb8f8909121214243848b089e091418d800704c2093c023822b086a01940c880090b52281c2198b4d108a0274373826b121a1c242848a1114821ae2004c755000e09847c4848b090a021404c844f048a093c023822b00ca064421a87850c3a0bcc143831b0912121c4ea8845169a067c421835c800f113c122808511e602642758bf71f1210a4023822b086a033c3118603000e292c52280ff010e1ae441d8ac70f3a283c2d887fb13560022003c7591f12122c2438085055a10a404c844f048a011c115806914ce10d4311831b11e62fdc244858d08562d34029843311c206b442282870fbe14d44d5899b000e10a47c4848b090e02143ac82ad0132113c1228047045601a4479848906361d143ab85a30c4601942758a410d7214242af400794b628445868709142e13342a887e5000d16c630185b10aae13344cd88bc8f3b1b543b789f08b631fd4349868a8afb0ad4161455f969a164414c805306c20d7447081ad013a090448686e688531d547c4848b049e098218dc0850eaa3e2424583d3049e0982042c08506362104227431b8c3a091404288451f121d545fb8489090e27dc301855f13ee180c12280851f121d544d6831b01a2279c306883b169a10a4179455f943e10cc06889e70ad220ec17982870fd6203c34589ab133624b434986910af61b544728a4114f61ae45638ac316bd10ae06c89be88532fdc7c482870502202c08d86870e1208fc36a88e5087e28cc53d8a81037e1e744f18419958e204218dcf8909161d541278260810b3e2404284290856259c50f4085943e3e243aa8085050e0bca042cf89090e1224512844f010a10643aa80cf0866188c4f38b4d010e27644f987eb06ce0d7452389a11332280c2af8241033e0c6c2be44338b6216bc1ae4419944a3e243aa8bf7091226b420c8091086627ec06786230796180c20b89b512ae218414382f290c3046c2a387090daa282a043cbf71f1229144ff876f1411021651280931f1212242278419010a18ac31183de810b113c12280930832218404e8f8909161d543a289ef090e27dc50f80d113ce259c2b482d900ca01a416d8087144e0a1c12089d50b6216a40d6803d010a2fdc3a28f89091209ac48687090a12284452086b911d228845a84085845e01e40fb81f916fe0212513c341058528964778f890fbe26844cc891094430fc41f349d59f12122c3aa89ff090a27cc523855f053200fc4ea4a1f9f12122c3aa824f04c127de7c48755019e200c5a648619f12122c3aa88610832287c430844f1f12122c3aa8489090a121c06789e70c46259c0328a21089e09145fb87590eae3e242448487055a168c1b085b10abe29144fb8a0894430bcc13082870322281c4ec8361033e2d3250fc24f04c1281e2d885af06c127fe7c48a4501fe27ca20cc9ad089e3e24245875517ee122424389fb019e279c311896700d2180c3ef8417154227fc501828702361c245088a0b14661b5420c89e494073e2417949ff90161a3c14388bd0b620b0a4fdc9fb11d22d441f883e093f726b43ef48618eae23bc43089ad0fbd21867c48489090a218448249f78ede27ca482c3f116a1218606c83e70822241443082c7066d1dce5fb883f150612ec5048a110ee61dbc50c89f30af62f5c34349f587ee2d724f9cbf7097628245088773143227c62bd868a93df098c062824e93d70fc41f349e7886610d44b349db9efe16f24ecc9a90fd5275e0fb8b7f03f12756130824f13a7062c4e5c06512cd271e137857a9387033c40149bf855a157a4dec5910cc526de6ea82391bad26d65a883b316fe0ed2459c87510ee113a3c2c24f1712) (ReplayFast.packedGroup 6 0x29525cacb8d1bbd03060608b5c972722740164b9186fa2cfa55ac13f15692e3e0dc8066851b2f741464b8d8bd237023b6c76d12cd2e2e0a6824e90b333646af8ced1106216241cca19107228425c4c33f167d212e09f8ab489bb248c26e8f710db215544254b87964621b45284b8589ba3dc25c1c03f0cb52cf64a28ab08e831d0459e4b819cf23a342f58b3a96fb16b445e41318262196a5bdce9516d52db65aa85391bbd10de21c843716d90fde6fb831086eb0fdc1ba4b778536295a487c03d121d2dd66c78b0e96e712a452b4b7186d6047233ac67505952dbe0828128904f263477e88e31246209a5b6c967049d2c162518b0496d73aac59242dd85ba1c2252aca5517de29625b4ca65105e2fbc52a459590ba16525b3c1f3172607d25b2c967020a2d225b1c53b1b692d8629d85f281db17dc07646098aee133e30484ce96b73a0c74a4b599d562c94769484d909a2c925a4c2610282064a593cb27000a128233acdbf169e33646768b49110622dc33a85e91b552d5e01a894496ab36d456a403584c200d256acdbf1216372456a4b4b9be60baa5a4ccd919da220c3384b47931a1b044718f7110973e042e4884a92a30bdc4a84b45908a0d921bac27306e92d0e1e8832e9683259c12c4b3f866e2dd419a45c78b8e0b2a3c0c6c111c61e042f745d384c2174a400c0cf100116562ca8a8317de20ba2caca830b2928767bc8a1d1ef51bde58f86f6967b1b5c4af45378a6e08b42d782988d7b1af43698a4e8cf3219c22a46358cf217ac31a4b3b8cee18d259cc44f0ca52cde57788ba966b0a045a740f18eaa03c2599c98504b11e260678788826304c432f4b318eaa098412745d38512174a597c5bd10952cb613a88729657299442e8a5a909b3a347418e951099181e4d58606901b202c40649db9f023db44ed884a886b041421a4b2984ea1f7456d40ed81da03ac2bd868b17ae202a593cdd50472375a54acbdf0d1514a63848a110a5220e436a823e87db0fb454a4b01820a186257acaf905c11cee5a9838b0e752aee11e8af50cbd2ae63a28aef0c25250600089668b43248433085a1031522ee580822c8c5718ac2c9865a9103097413d82548e871d0c32945e38f221e3c3cc88bb047d02ce2f184ce815f02cc1f68b5d015e0f9a354cab915761aa242ccd9b11022502413cabb104d19fe6cd888110b117be55d85ee8c6b2ae433f42ab9b36220431a82aa8b7722046cd85ba8d572ae435544df9572137a14ac881052919e64408d9b0cf119c64408d9b0ce113a64408d9b09d10c7e440831e8b8f22046cd85c6916f22046cd88b6865322046cd832884ff220413f453b9b3614ea1c3cd9b11020e1a34ccd9b0d31002e6cd800b1b4e36f222bcabb08ad133e55d84ce964b2ae47604b179b363692587cd9b1b452c2e55c8ec281530cdc01880a90ab51c6e01f871b03152c2658f875b0eba15ac583c29b14b52c16088850508b52c0e27582a296031b5c5044aff9086284257bc3e117160f9a1efc40b019e0f7a4a8c3ed12a11dde3c7877695eb10041974aeb820e1862571cb230c5a1f4a570c61f13521d7c406484b957619ec4254adf8a7236fa56dc10b032601e40fb4ad9830e277256acde11b5617ca261ca670dfe294a158c4c309660ac2569cd9b11020c7c29d87d095a306e45a6458f8b52163a339c67305d52b363ad8772959712a45294ac9927e0b0a4dfc109137d2b165338a5e957f299452940ab815601f4117403380be00cc4874abd822226fa370c6e11d192aee7e48afb1f952ae675b8b51071e3ae22efcdcf0bbd2ade5a98b1f0c2108f632f8bd50cc508e611e8239045d051e0a38b4c956b041c37548a7969e37046e688a695632d4c281838b05d92abe06283f907c12aa63428651053128a67b68efd14512a9e217842d12cd2a7e01c8371039d21be4718f7090d321a4437822c952b00fc1974a9394322792548c67505952a3e162833686a71b741a94a8d8ab608bc03f81f89517286446a49099b5614e46d98908926b24d460989328c8708b447f8642950b12e4184835c94f325fc20083e6863b22046768883063929d62ad821485f7220417d45019b6a37242804a73916a3a62538c86310ce08b2537c08303e129b63a38749045908ce1be823310a90bee44182fa94d726b4301841694d3055c0be4a5f94ae302c52a4887910a221c32d4a4f8e06185a526ca0d180a283a525c113022227724fac26105490fb61f689f4949314245a78a398ab607da51bc2eb1bbe37ca51ac079045d0ace02d82b2945701a41064a2992463d7202dc3ad00b60ed2175c63505d50b2e31a82ca862318d4188469f8c6a1a7a164c635059119e631a8678944f2b0c4084a258c4225fc4b94a218d9615ea50fca8314b1280e3068491091901b6036806b032125c64b880d507c116161c583f10b0927fe27c84ff09d527ee27f862e8aa315440f681c5047d27de038822e93e724fc161478384c205f2354ce811d3627c43518ec30d523b5c3568eeb0b963c04360898d0f0617ba4f8ce9b109d27ae088826100f607c24eacb53164223a42ed49c18c3e1f643e947bf9bc6177c2f487be937f145c0f849998a122b3c0f847379b0a1cdc6c345018a72377a1bac5010c5d039e7508ea301ce0dd24a5c005047d2416041865a90c3248432e808304ea01da401c28704a9)))) (q (q (ReplayFast.packedGroup 6 0x25fc3b14b5596aa174263ccc5b169523263a588c894ff29fc1a44c7793420fba2a7c03d0a9d318e03f8c6316cd31d6383822e98e708bc02cc05918c507360e6806698e306d408f81ae98df01841174b83875a0cbc0418b8298db2b3c47488c698d72d3c3fb884898d32d340a284b915bd319e0968648976f131c15a835d176e0d7a133c27504ce196a1dbc07f00ba0eda632c1411699137658b8eeb1e021ab44c6835b1da63b9c77e84dc8e6f2d340a0873691bb2d4446e83ae98c72d4403088dd18b931861bb8b4d1ae635ec6164c5f9b66229c6e787be98bb018402c83ae958b0a4456243e5935a26841f245378ad614da0c7c1b9004e063a62dc2fb06ee35ec5ba8db5070e2d541754a778b3a29dc3944aff9eae2bfa62cca6714a5315e5a787f70f4d315640881ca971b204432e49df833a277a2fac4e917190b2e6e082ca86ff17d4150406f801a0dfc03d806e9807268460148bf96a61d5445f4c538eaa176a628c37d039d313e3a58b66989b2d4c58e88e90afd152e4bf88e90a95312e5a98aed13a92b7e0dc80490a7d19663f08ac70cb114ee1c5877285d70bec1bb8d7b16ea0b9c29d85d11b5613a41758adf0ce5312624c8786988f0e7c2918b4f0c06107a622c9ad08161d7a5e6c6391799310e53d8a811021310609682ee84770a1c11d4c3f84322d3a5e6c7f7179930f64d0841e98772d4c57684ee9873145424a4c378af6248261ac4df0d5908c61b583710461107e08d841e9867047c117473789d606ba0d9c1c703651cbe3978737047d1dd613d8774846308dc11840f78c0a03da48dcb4f12362362618c12d149930be3018b4e805f00bc2b14be5840207da341c68917ca1a0a042c7dd01092d1e0ab848c8a4f054c115804f080d12d6024836087c73a044f88e9b162e1a8c77586ab0d662d1a147c527051e12d208cc9ad08162402081c10302320f8a1b4c22f06fa01241b4415b825a23620a9c15b02a508ee09682c2846f08ec11b822e985b1f445ba492b964624aa615c6c914362782614cb23134625ca613c59108993096364857a9847026c0518362984316341164a17834a0714322492b90da24aa16eca15142e0b7260fc93f00a21a0260ec84510860d8a369cb4f0a4604ac106415f969e148c0af45678136028c2b342e989320ba2153c7f7054d1aee36986ba82a7054c1154c1b850e068a583ca65160d2fae6ef831084731e7c4a582388f2312a452a45a78f22169a506ca1117d628325eecb4f15f22f7260cc2d714211b4636886bf0f35304e3de87bb14a130462cc86910cb9303e486822e970f0a6c5c344d589aa2d3a606c4eb031d302e36b8a0e98132d4c3aa8aef156d301e75786aa980b217441740ed8c4603b2119ca910bd208ca2ecc5d91cf122e613081110321178e45c85e2904f3d5c58b8eeb0d62172c4134c038c0624da5bdce8d0bd62dea2c3ca710b0d2f9e1c28be686470a1c12642f186460bc2571c7d915c530064d48bbe97ff10f421d8bfe971b19cc5c682ea97ff259c4fa43559dfa0d525e0c2811781250e3ea865e817302e44a143cd829e0f325d6c97d1d312e9677f8354886b2bb41cf847a819303244a142838a7219cc2f9828310b1052e0a5843495ff2cf43558bac93bb172c5d240c1845a1b144ee40b1816203021a4caed15fd0c6618c834897f7259c3c14bf993422efa485c90b1695293e0898a4e97931cec5e4847a97ef2f241764bf585ee250a5f8ceaf162d2fb676f86dc97cf0fc457b4be3873a0e8a23dc38b08f51af617b8b9f07e21af242fc14110bd17be7db8b3d0d5e172c36085ef1f023dc4471898d1e023b7c7754be18ea21afc3688a4e972b1cfc4e04b6d82822eba2e9c1410ba517466d58db30ba22db2119cdab09d22a4456f82ca846308cc1188854945328a47bf4b3982922dba40fcaf1103d209e76988268d533b7c3544b0b927e1a0235ec343167d0f8e00983e28d6f03740658b3881e31f74078469f8e8e1af2212c4250d6d0cae34f832a85930b2419546a18d3e1a8222bc2c90d410c8e22b83228633115c18c46ab96161aaa59ecb0b1db12c5e5858ed685cb0b9458b40bb81762c5a188cdf906212c3e6c88b0e959b2cf45a94ab995722d4a43dcacd16a51c6e254871a8857032c215483581d620d2425c30310f51ffe217884a86eb129c1ba47438bc21d0a241c4a90905108e21187fe85c724fc1714b55972a2d52055c061015514062808b5497bb1b5c46c4bdb87160fd43b848d9969e180c46c418597b208fc38482cd030a29325ecca1b0da629325ebc50505d92f561678624916f1b5c57a478382821e0a165c8b70595209e7808ee7104d2f4e74c8eae97a31f843ea84cc968f172c7808b46979f2c8c4368a50979b1cfc3e94bcb841a01341094b95972a14025e2cedf1dcd16ee1c582de85d716ec1754bc3969e2be436a8a4d038a19225e0c26104a92d0e1ee8b42977f180c57c880b0d0e046c3848a4d14221b5441d857a97773b5476f8ee697733b7c7754bb5850e2eba5d9c56f0a0e122a5d8cb4f10921a0436b80fb04592ebe1308254952b15ec54a8160975b1ab45d5ceeb0b962ea67808ba5931a1e067b48f570aaa1e025d1c53b0ba12c164a28b04973f0e2c18d454b963a21944d0854a973b06942bd4b9b95ce22925ccc30313460f9a592cead16492e5e532870314e2) (q (ReplayFast.packedGroup 6 0x2d1a0bfc8e91f120bfc5a883f111e62bda04ec26d189e143c42a403d96a20b0408e80a71369001e5a688e91f120bfc5a883f1007a24bc49688f1182a23cc477838301a6034406a8af702fe279c0038569013a072c3fb8089156e2efc3f08ac3188502766f5809d007a3e244798b5111d20e0c0bf89e7108617ac74680d101a618342aa8f570ad23ed47b482ff0286336417d83770176002c1f88af719da220c14a81571cf2249477a8edf1e123b2c6168db90d36115c35384df0d5a172c3608d7315a636d46e787bf07ee22d474c8eaf162e3bac780898d11c63dc47c0867b063202cc2de8f7f1eda3d744918efd1dce3b4c5bd8e8116962b545e0417f9f120bfc174409d969a3e24184809d000e0ba204ec8ef007a0944496892f019e027411d8287061a05fa11dc251182a08ec474825111e62d4401e892d125e3e241ef8509159e0bcc1308f89061203540a788450fee03c460f83f1092a2b6c2408977192108ee7c480d301a20c2411d8b1f05e508ee7c486110ad20ba20e2cf690aaa276a0dfc2bb075902764748f89061223cc5a8803d125e053c2018bc1037e291c04e8bc2837f094447788f311e22d4401e8c15125a24bc0678f89029e100c5e087a7050e211406a830705a209bc07580e307be12e41848a6504f6219c398893f086608ec1e48481079619240df81c50aa2278428482c7121d100e47788f311e22d4401e8251182a24b4497826104de3e241ef84b90612033c06a814f108a2c7c14d82490fee0a9c62b8c8704f6270460f843315be0f2424083cb0916308c487430781de3e2412f822d14e20c1c179829b18ae049410743df908600f2128c2611f1209440a78b3084a300f4497892d11d2305447988ef04a22d347c4814f02f909467c4814f07be0a1c3fb825087bf3e2420181a3046e0c3641d86d70af60c321e1c04907910c1e14383070d0d0c362cd8686860f0a1c2bd8b4d05021e9a168c30d01a2034c4b3860d0dd909ee47888ef0da2112a11bc30907bd089615b82d0842f2d4428783c3118507be49f87ea822b219c14d8628807b3e2417f8b5111e623a401e8f89013903ce15d8306813b0e0c4f38c48807b23a45a888f1182a23cc4778f8907e20bfc1c183e715ee03544d68603007a291c59b8a11097603ec33e403d96a223cc4748f89007a0bfc0a183f107ce26b41c180d501a6034457b8b4d02ae305447780f30c0626b47c482ff169a12e45358a03022a1b5404e86d5025a180c4f681ff177e15ec14389f30d1102765088a33148a29ec54081ef025a12e4143823b13e60d1414c803f013907be343857b03d2253c20c89e4822b180c5048a0b12a629ec5408a1b0af61a1c34487f50b5203d4384808702da1984112866281e7112c36b8a0b14d607fc22786d70c061e140bf81c30af6072c5d7409d8932073a01ec61711de23c46538b4d11d22d4460a88f31f12055c0798007155a1d543a28aa10c3a00f47c4861d01f6085c179403d8b1e1cc418484b9091a12a452d8a7b150200f407586d51416070c2498878807b2d3425c8309127e055c4f785930f1218743018b51022a0a1c13d828b050200f44f6843f013a05dc384409d8d0e26b418d403d941604b40d6803d14f2264c4d68a6b188a1a1c04e823e822b0c245a6878902ae09544708275025a22bc505847f02ca19743c5823e81e723a47c4861716a2305447980f3148e03ec08a8a1109760c241ef8603063626b433e40f391d23e245a888f301e607bc124838283df07bc09680f30c2e23bc4788ca7041e3e2204ec94f102100f605b8b5106120dec2c9803d0cde0fc41928575136a0f1420b403d8d0e198432e89ad010609d41f38433140e0fcc04e803d16ba08dc28781f4913722bc5c6478b9446204233eca6b0d1207fc2bd4217850e0aa418d420f8c5224fc47041ef81e623a47c488ef11e22d4460a88f31412282c53d8a8106120f7c30180890fee1f843c5820f18aa26b418d40f391d2185c47788f1194e2d4460a88f301e505fe1438281080503ce7c48b4d02ae0fc417f8383155e0f9c57b80d5135a163c39885930c0624fc25c8a6b14ca05fc5058a11025a1b5411d8a7b150227cc34380f30d2615ec10b867d03de07a444d417f8c06286c0ff87090af61d7c11d817e8c2f2d344748b5111e2305447988ef1f12113c2258b370dae291c30b8a0b0612070c1f88157070615e41f380d5135a29ac30181ff0af6072c3438287175d05fe5a6817f02da1924596823c88ff29e423f89ad14d603540ff820b0af619f43fa8686994f3e244338a45166d32965a6815709720a046194ca396a2141c1c583ac865b0dac19a832d060612a45294c338a7e06bc0248c3287670b1c1d94029835e00a41614ca18476327e5d081a8993b04b4161490f80b6243c1da4c9b8d9a2b3c0f64a7594ea2d3a64ccb531642225647488948c272b3c3094c978d9a2b3c4f148a3908a228c1ae4a8f89222a3a64acb4d169e12fc09582c30092307c2ad8c938c0a0e6a32bc2d50cad32461be823100fe2d9a647cb4f0f321cfc26a47af8dfe1eba646ceed0d66172c36086db05e202cc2e48f811ee2238c4c68c8b978a3c0a644ca8310da117a643c5090a0e1842642c2610add320e331865d010610041d6410982a204243754c818a0e01da63fc94d12aa2d7a63ec819119517f63ac85fc98f7) (ReplayFast.packedGroup 6 0x15ec09d8824852f09bc06642418d261a545408a7b030e09b42648856830f2b1c513416190da219443a808b12ca0f6c4b0896907ae0f44181863d16a6124406280d301a2248437489450ad2299c2578161050e061c5408b5316a2141c335868f0d221c245a984f1073e09045a984f1073e19ac163805b104a2d34349857b105209bc416837d0b6e0d942a688450ede282a120cc2b03c615ea0c3c9210d221a3c3848b5314be2b1424a825513c6278413a8509058e196c278805b0b3e0e7c19a8a1106fa074c4e3416196a60344069894514ce1ba406280cf12c2022c31e89210d221a3c384856910da219443a887712da25941ed896907ae0f44181816116a60344069894514ce1ba406280cf0c7a2484348868f0e1215a41ed83d702761a0449f818701a2131c1ae8361169a024c4b388ab00ca01a423f81ad04820a045a7874300a6141c5a8418794be0b8c2da8297092a278c4f08509105213c40e9839f1421058615689a314ae097c0c38197169a131c4b389e313c20244049850900b60d941ae84f106fa24fc1cf826f1416074c0b044af94ce248443a84af09761b0c31989a28977290c53386910d1e1c244f084bb0d76144c2bd89fd103912ee31989a2895f297c31982ac892b1c2c386865a892325b437f8b53011625944b089690c7a031406980d1124215a45338a5709221f0433582a113461be44fe8a011261124618183d710da092c12480d301a215a44b686ff14ce295c263847f018a022c4b0844d0b3e18f4490868f0d221c241238b4d10ea21dc432896507b60f44042891f183e29b45a7813b1346034c068856914ae131c4a28b4d04be061c4b389e30122142419a832d00b60dc41be855b186601cc0fb447f86ba0b0c049806912cd11e638489e0880703fc22a43b395da176a0f9c4c706c104e61be8364826f046c11f41358776235c4fb408b8766259c09a80d1169a22ac045825f0bc2268a045c06900ca097c5a6808312da25941ed896907a22d444d181370dfa0ec41d681f1011607cc2c080a504ca090406183bb095e13145ae83bd02710eee0d78029146904d65a883b312ce097c5a680c5010625b44b283db12c225a41eb83d1060618f443689a3026a04dc37e823b0e7a0ec41d682c714ce30ac1dd884515da24c21ddc365026e04d43b5813908f20f1c348859710c20df21b4c931126e21141e3836886cb0d945bc836687670f6c1e883bb0002020c4b6896901220eb428483b308762d4c57684ee876721dc11d83b287772d4415d8083075a14245a8896d12d2328c4cf873c8767299c0418ca309de0c5c09b8531055a278c4f48a5e860f259c12f89a2859f0aec3f842a385ae09c6576893a84db1fb430a423b96a20b142a14027908a0b5c18983668033006400d83710ac6009c1b041c5973628420cacb5f030325244cd827082ff3dfc7da8b2e829709d4439409d87e60fac275405f858e0eb2003c007169e2d341408b4d1f12051424c88ef11e20c1c116817f19da001c13688e905fe2d441f88b4f182a23cc02f8f8911d20bfc5a888f30285017e02f8509159e2f0414d849104c214dc24a8c69097212ec6388b511922122c08e82c1022a26d449f83b280bf2d3466c8f89028a2d3c5e0827f06ee02ec6308db9114e002c34d8dc1110635cc5a68ad30a020c44195859b0fa23e240a28499045a0bfc5a883f1169e3c24765829b00be2c7c1228f8905fe1d2c308838301a215a411d405f9b5614e424885f30ce614dc4be8e8d0bd631a425c86a71d3231c426f8eaf162e12ec0a585c71abe0e0c123805f030205e45468477013a00f20a5cb4f169a3e240a284b918e231a458f84991eae0bfc5a883f11d9621347698eed0d66172c0a582bb01e63da42aa86c11dbe3b9c781898d11c63dc40ca8b5110b601fc77e8ca312463ed42014195845e00f4167819482972d3c5a68f89028a12e46388c6905362c7c24c8f571d962d4402f814b048a2d4403f807b045e08ac01e812513e604520a5c14b1f1200842d181950079052e2ad822f16ce216c28385151e023ed44c688e30296085c5a68b51064e04544da893f07760a8a0a5cb810dbe3bf44918f5d1ee61b640e2814b0736023c293443f9dea216c3bf43b381420d8a151c4eb079106563f2809d927e045202fcb4d1f12051425c8c7118d22c7c24c8b51087e0dac1be855b04d611fc03f821706de0db45a88b670a2a321c2758b5d013a06541518a4b00be0eca21fc1cf0672299416382c113ca08bc135843e897710241f344919f12051424c82ff07e200fc2c88593065e0aec7c482ff0706091c4e9823a88ff3e2451d8a33053224fc2d489f3080e04b4472443f90ce163c38444198d9221e21efc21713090c1e47788f311d230544788007169e0c1c12f8b4d1f120bfc5a883f107060f9c0a1896702ae0a044d682bb08322c7c14d82470eb60f7c3ad8b1f01a2034c7c48acf0c2215a47c482ff05d10f7e4da8c87015a125424c8c85061a1c1c24580a1077e1bcc243897709d61cdc1ef819088333e245a68157000e2d3c5e044039eba07121efc12d149d0c363ad87dd010a25e435d8c830cd61a442bd854709790c1e5a88f890c460e0a168c57b047e17e4344427b84c22a7c245426d969a23a44798b511f12124417f838301a603440ab860d09721232128c7dd165231d211dcf890972))) (q (q (ReplayFast.packedGroup 6 0x2d3c57e852a84a31f64128410985ea04221d9c3b316a512ee6198b4c895f17d417540898eaa0222256c29b0a6d0ca61948c5a892b0ca463c448f91d2207a08ac0cb022911ee56f8b4c88d731c45a6444795062eda21fc9930cb1040e007810285d30be4174441d89321e421f6c47b16a50e7e5e48b5286ff1fdc5ca436989322dca19fcb5309b613b218bcb530c22305418b431589ca2d4a189c2f50cad0c1e47b85fc84731e8c11c42ed887e3bca167c3f10dc90af64cf8b5281bf036406f8b5315da14f2148c9a5150212da13ec6931285096e2548a528417197c13a85a0840723fc51241bf95062caa0cbc7350ec1052e1b3802b06b9009e0138b5312da25a443b8875169a09840cb885f029622cc5a7419796a61154625414b8296176a0a4ca7b18fd042615d8b890de502362ee837e804f25941ed896907a202340138b4f0212020c2f0826505da2d42084c9a304be259c5a8830305760b5c136408d90ca25941ed896112d20f44181863d0292268c12f8967037e1fc43128bd505ae2cfc1b7833f06e20db41a0826d169e02340cb810914162824498893b0406082c5408b4d0c0a3194140853f036e1574290851b16ba09f4253881107da1982046c96912ca05244d1825f12ce0f6c43281bf06060b5c1368b4f0c4a0f4459f834106da0cfc4b6896904b6148428d8b4d02822d3429f837509d5009e0418291060e0a44436802707b60f5c181825f12ce02341ba82cf0a42146c15e8b4c859f13d427d8b4d05020b3c15e4307934617845a882ed84c20aec28386e312cd0b3e2628284857b05041b2836d06260c54606429187a209960418ca284b713b427a8509118d05262ff896507b625a4181863d0542042412d826512d20a8443a88770292041c57582910d6e1bba148cb4f05461d345588b5084cb259c15e87a884b70f6c4b4863d0542042443680cf01a225941eb830304ca259c0a6825b05220a8408486b70ea613b44988b01175e2114235828716160d72148cb6f169d096e067863d12c225944b482a101a2009c18183db021209940a682910d1e1a444b3825b07ae1c2416784c7145e278c5a681130c3204b450588a303362d92167c0cf0c7a25844b289690542034418183db021209940a682910d221a3c3848967141e04b458042a38a0a1ed41308be48523197c34382750f72200a147ca1b13be283a132c1bf0f51096e2848aa505d909065678716837f0aec5a8416384ca30e20b0c98504a9052e5768b52827706fc5a84109873e2aac276408b98a62d4a013c0c512d2258404581610c7a2484348868f004e09041ed8109011605840138b5107b625a4181873d059e17f418341098e122d4439e85fd15de302c4d1402782c20f6c013814b004e2d3c4b4896112da022c0b0824112ca0f6c181863d02762bb42778505018a1f8c4908691169a04244b382bd05ae0a8c5048931142206940b1414b96a61414176413b92d225b409d8a99152e15fa09dc027169e058412083db060627145a882c5169a04244b38657183103f608781f6804f0c0c4b4896112ca022c43b887510da05841208b4f088e299c31e8865095a0f441eb83db018a24843478691095e0a4452f845501a2034c34b8b4d02960a0425c887302ae196c46b848d04b609942cf848f092a142454b8b51004e0a3c26482cf0a3a259c1838b5d083a040409d83b906d1009e25c86910d1e12ec38481131422009c07e429188aa0a4425e44af92da25a42bf44ad969e25a44b0896501160584120844714ce0f6c31e80c512421a3c34884ad0a122a6455287e30e121ce450889a310762f642bd44ad8d221a3c24ac8790e122bb436488d5103a08fa223ca6707b618f45a982ed0a12031449084ed0d1e1a441cf870911aa278c40e8c2484830584120873b16a109b657c87b68483290c0458969048217f445989a30dae144a120ca2f011625b44b089690c7a0314490824112c2022c31e8447018a24845a78a2f02c225b44b283db12d20f441818aa504da12545408a7b169a20440848967057a0a8c4aa89b4892b111c55280c512c2022c31e89210d221a3c517896512d221e424a86c30276268a24ac6910d1e1c2443c88d50d9220942bd4447945e290c04589610c7a031449084470116058406289610c7a24843488a4312ca0f6c4b483d10606125412f8633134512564b382bd05461ce44d186bb0a8e26d2223c44715021242223c4470c66268a223c5130d86111a248ca7b030d111e4f181ed173905860b08875011625a4248844713ce299c5628a5f095a0ab42fe84bc888f124406280cf12c2022c31e89210d221a3c06880d302c221d443b896d12ca0f6c4b483d707a20c0c5768447090e15a42ed870911ca115450881971146268c49f813b0d020a1c179444790ca21d41818a6712421a3c34884af0a12297c25682ad052212542fe8b4d169e0a0412a82750cb6167c22384ba89932d3c14084bf050a04ac12a821304ca156c11882d306c912f65a78b4d050209541304447888e11144bc44bb8d221a3c38489e114220b1c0e9805b066a1d3c2bd44af89de25142b48a6710f2125452f4491818a2584045863d12420344069816112da25a45178491128a0902248ca2f018a2584045863d12421a4c34886950d1e05844b6896512d21c245408a7b030e09b443c88d509921b0c3648ac11346) (ReplayFast.packedGroup 6 0x29ec08783cf08020f2c23f893f022a112c22a831702222c7c3ec869f0e6a27043b1823f0fe606042c44111957a020c0888bdf030e08f43d9868a8223061c15c410f806a111401a80d30c1a2c7c123863b04920314067810d013223bc478829b04962514054860b098e2d444798293021e097c4b3830b01220dec1f38977135a2d345a88b1f0a2e016c1da830d02220f0c11783bf09d622e2087c03501a6183458f82470c76092406280cf021a026447788f10536092c4a280a90c16131c5a68b5111e6112c53881150f5e24fc4f98111079201a44b3830b0122024c1bd897706c6043c27542ef84a2010215fc7d105d50ae611e87b30d090abe2e8850106fe3702087c50b121d02a65a888ef11e20a6c47983f1058a0c6c4d682b916a223cc18d89ad05ee0fc44bb837b058a0abc47788f105362bb458f80a916a20fc417b88f30e961d545a78517088a1124214803d147102a618b871500b62b3c162810f058a08c4054833701fe12741538c3e821f07dc221810f11a50ae6225851700b60ed42518b4d058a0fc417b8b1f061a0cdc088837c852333b46468ed316f63a0433986f90be50266306894501322c7c2bf87c90eb61d745388abe81330bdc04c83f116a1026658f89450a6e0af445f8099057a22fc5a7850916a2111401e827a813314245a780990456019448681f704360df45a882c5088a0cda138c00908061a02086c03501a6183458f80c5128a092c31d824707ba0f441ed88e91342152c625866f052222fc15e87c90f721d6c3ae8b4f0a12268c614823b0b822d445288a531302020c16280a9169a29ec254804109b60df408686930fba02040418c7f04e20f5442084550856164427e42a38ad6154212dca83179d06be053836482b736ac17585390b8e213c42684dc82730bdc09c41118046007c58f810d0dce1104241846b035e2d3c038837f0ccd042659f8367020f131c30540fd89462f1c4f58b56812f1bfc0424025812e0094115403585ee00d2055c6190dd6056a054c2c5066e2a3c12d40739082282a01acb51006a2ac2029c8f10e7100d65a8863b048e00d403980a90f761bfc5a68511157a020c11e882b0802014a054c073006a092c31d824701a6031458f8b5107e202ac0548083137e0e1411d40ab96a20fc41628517163e1ee43ee866709460444456845b01560ed4576853a8153145c33e823d0a0a2d3c38c836b06e2156c07e848a80e72d441f880c5058a2d343ec874b006a2c7c125863b09460104041807315d60bbc55a878880e7034c5a8838515da259c38a85b280d701cc03581b080770cdc200803a8083141455d403b866600fc2ea865c806b0ae42548b510496091c5768035057229945a68aed163e2d443a58715057212a41258249058a00ec1f8833706d61bd4379805b02120d043c5403b8c76092c348868f05722bb43ec8b4d020e259c58f8aeb156a04b45a788e5146219f201acabd0a2e044404180410cce299401a82c50f721d5422d8a6700762d3c20080a8806b2c7c01a8abd00fe044428b84a9057e1bd45ea845b14ca17b454f822e806b145c3338abd00fe020c08884a9153e0b1422d8a67139e17b401a8ab715820df4117822b11e62cfc0028aeb080215ec151803b0f66192a3c5c6e707911bd63ce8772820f2d345768b1f16a21d2c37a8967020e114a37ac9b107221dca249c42312cd0f0e5a681b907850bbe55a86f485730bbc0698b1f16a2092c12482470f16259c1c282bf17aa2bb45a6849314ae131c15c8b510a2e044403f8c5d03f50ae65a686e7057212ec3c4c12d0f111e2e5758aed025a1e2455a8b4c8f132d3c3aa88d885df092c3e287050f921c0c5a682ef094a08b40008967156a310457542ef969a1c0c3e487050f8a2d441258249048e2af4041878b036204b431d878905dd1e2e1238abd00fe020c37380050af618ec62b878988961ce455a876c80a7044428b82c51692014c59f46338bc218ca15cc1b10dce0ae45ea464b969e1e7c325477f969e180c39f87f709aa323c3c9899b18a91dbe5a98b1f0afe0af43dc84550a12164c48281f08e9f00e4483474d8b2200fc0c547438daa107a398c9ad0c06072a38bcb4d05d11c3616382c513c91c2e43b82988dfb17fc5a787f715f21d4c0d146f99ae62d3466c888315a51bbe4d482a68ddb11d47b4418984c20622372c8c116a106c65a681af16f206c2371c60315f231da368c6d10db321d452c46d1855a297a35dc60313421fdc31c86868cfb1d5448e4411963a23d447b8411055a1e52337c8e90a6d1966116883d0c85195e54188388c7b033400182ec8c530eec090822e8c4b2bec578833e8c2f020464045fd959e0c5a2faca7d150e1e622eec26104b116de5778610828f051c263847a8b6b1b3453381ec8b471f3c3e483168b432d3c2278af11201167e28487e307162d422c0c853045d15d654183488ac73d5c77686b31916277220cc419047d15761438281185e1a022a8ca8314a1153654188468a6f2bb415e8bf30bb514c64918bed1dfd14ae5a6812d0daa2cd41614527833a278228ecb5317ee13c2289cc7f11b9143e1308258896f2a2425b43b38a460eca25bc9af096d141601f866289f72d4c225857e89db2f5c5a944e58a721ec45a744db87e20ed213dcc8504f50b961728d8501760a7c6af8ba71b0d13261b988cc897b)) (q (ReplayFast.packedGroup 6 0xdfc01a81db14ca39e40628cd905f60ddc05d8ced110631846dc86f91b6a177c6b98b4d14ce1f446af838716aa0c4445a810f048e18ec124824b05ee034406986e902222d441c583f107ce26b4005869b0d42079c52e8a630efe12a47658f891e121f647ab84c7150611ac746837b153e17ac4bb8edf0d4e3a6417684df1d5e1ab458b85cb1dd63c044c687811f6e2b3c2708aed158223bc1478683127e0604161822d00d203d44b380911905074652880cf07160fc41f389ad0d0624fc125824906f625dc0e8825f0302259c04886bc83a30e2c5a680cf0496092434180ff045a084442081d1036224c44ff8afb15da13c20c5c92f125a1a1a036c0c5049618ec12385050082062c04889ca80632d441f8838b018a1f6412582490c76091c1048337006201b20edc2470c760924125803505ee031401d80d101a6043c37481110fb2076c2ca823d0bc2179c1038a530c1629c434f895f0d8a27b416689e1047e221460841db806a00ec08782470c76092412582f7019e034406986e902222d441c583f107ce26b40ed82e30f8a0a4c14d42e385ee00ec0678035021e091c31d82490496031406880d30dd204440ed8b5107160fc41f389ad0fb20dfc52985ab14ae131c1bd8977051e1a0c49f80ff0302212c116887d0bc21504331811705c5081e067824b049218ec3e2829b172e00042638967040e01a45ef82c3127e1a12149c5ff0d0d0a3e5a78b5107e20e2c5a680c505ee1f6412582490c76091c3028293169e01a451584d90a360a3a149c9670122024c149811f05462cfc1a2853e85270b0c106834509b20a4c19a42a396a2066c1b189ff121d0a4e01f8c82851f262439b41db96a20e2c1f883e7135a031466c82fb06ee02ec00580cf19da31846dc869b0df236d42ef8e790d423b2c06880d30dd22d347c48f09006a3d5c12582490c76091c000896700d202bc1bf85ab055e295c7468311098e3b7c0d885eb0d4e22d401482c309be3a6449f8eaf0d122c5c3028eeb12ba28ac359807909ce172c1768fb7175102be034806516a20e2c1f883e7135a2d343e286ff0d0e1a140c986050c0624fc0db895d14562d3c16180bf09b214844c48059015e1b9c0d0c2c1167d04465a886950d261a4434787d90e12079c08884a9114a09e456b8ae707e20c5c29d89fb044615ec41d8953142204b4263837b12ee1cda088c1e70d221a3c3848b4d03422b744f1811114410686348868f0e122d445a681a10d221a3c3848b51107604442848acf15ae2d4c408838b14f6076c27841a18af61a7c36588ed13c627845a9850915ae0b1c1c5881109e229ec2f88afb14aa29343e28705142207240d0822d0c8217fc3b5887f125a1af460f852a84472b5c36587ab106a1d9416380831945079e57987f91502181a0edcafb142104463848b51062e1d8454989e30b6a0e2c163811307e2064c59f81b50a0e243a01dc0d101a600d41258247163e2c4c58d8b530dd200ec0888a3d03b6155c5a8838b044620ec5088afb15ce269c4088a9313c616d40f38113051e1902111c557149a1a54348857b0d9606844f189e1134e2b5c0e48afb10222844320884310fe132441485c3119d076e01d8111147a03440698b1f16a61ba43e387cf019e0bdc12582490c762d441c583f107ce076c4d680910ebe1a1c5df868512ce18142ff8b4f127e03fc12f8069145608b410a8afb09b2210402c82c114221c24001822283b72d441c580d101a61ba406782f7049218ec1f389ad0d0e2efc34286050bfe03fc108820d042a13640ed83ac851f17ec0c942238c1e08ba108c12d00d2257c3b6403b81a2034c58f8b530dd22c6c58987c7019e031417b87d9006a092c124863b048e28b42548a6714ca00ec52e8a2d0aae204456b8ae7104620ec2bd828f0f561b2c163876501062444651403b96a20e2c1f883e7135a1a1c5df86050412160c01d806d8082205c0538083075a1364106821100da31ba104cb510716092c124824705760b044b3806500d228ac4568191042a136403c8c72822303440698b1f16a61ba458d8b130f8e0bdc01a824b049229542638a7b150608245a68b1f16a62c6c58987c7019e03143ec80350496092431d8111047a020c5a8820707162f7c1bd8685127e11fc16183c9079610240348967012227fc1d64209844603440698b1f16a61ba458d8b130f8e033c17b8035049218ec3028bdf0c0617fc1048b4d163e2d4c3e780c50fb2092c124863b127e19a423f82c3079206041e98409080a01a44b38001012208b407a8c8313fe2d42104c6850aae204456b8ae713c61b2c54a8953129e04b41044223840e1a3c348855710222b5c57389e313ca1b2c163823f12a62d4409683f1173e0b0c1a28b3e841318fc3d68214840f033c12582490c761a1c34589ad127e11fa0c0cc9d12bd0446347869110222b5c3b0410f8bfa2d4a04cc4c70af9011637480450da500d601a809916a610b42178966821b31fc77a40a986d60dc4245409981a200d4125863b048e034c062860d0e4a251458f809911e623c4477829b16a202a42ba85ab150612dc2a888710546081c254860b0606115428b825f169a0c5c4b383f1058a0824111813b066e016c1da88110106029c17740a9848e18ec124803501a60314067810d01322d4430688ef11e20a6c58f8945049602a430584c71502) (ReplayFast.packedGroup 6 0x694570857b0f8a1f043d981bf062e321c4dc8c8307e216ac01f8060820f2d4c58f806503b2259c0498091000203440128b5101a60e140898b4d006200d412582490c76091c1bd81db0796102408387c10f921d6c3ae875508aa31145a7810b00662994538858f022a2afc43c893f08ee14244878480820f076431d8249049600d40188b4d018a033c0328b5101a60e14068802512ce0004048809303b60f2c5a98aed163e091c64383b716a62bb45a88b1f190e0eb4041857f11e20a6c18b89ad03ce044c0858211167e2994166810701c603ac10a8b07030a29c2083c9ad0af60ae449f87e5020e0d8a10bc3f1076e02c60858b9080572d441f889b5167e029c5a883b7121e08bc015852e80c312141974033936a2d4459f837d006602a41b78061042e145458180b0842b131c53d8363030e24fc15c4211921e0d141a183c883b70c6c5a841d9819e2c8c31d89a103b22d4c4748065169a0f741eb89670002024c57689d50f821f243ad875d08aa268c6148aa9127e10cc2d78a8503b502d614d825a80b32d4402e807f00b202d2104cb231342152c4328b5301a603444b38a250ad20004475829b015d076e2638a5083b301945a88b4d0062092c12482470a0e034c06883d107b60f5c4b386e90ad2024404983b7086a076432b8a8304b6210c17087c51422069457041d980d604e20e8c06b045d066e4a9812d036106462548a670e0d063645285f0831701ac0fc807100f206c2073ce8d01ce1a9a088ce8d01ce2f4a046c69513361a1a022c83b047e15ec0c5808c80632d34018818d14da00043a58b53008a10e44b3404580621f2c08880cf19da09fc1bb80bb0016011449f80350f92063453685531cf200043e88f890e7e37045a7874b049609241238191008a24fc08880310e921d1c3e487cb134607445284191818a259c66c806500d2220c14a8b751b721a6c45386a1033621ac74685eb0d4e072452b84a914ce06444568d5f10b206d41768501062222d474c81d91d0235cc03641d98bd63abc7848fb716f6076a0e4c93f098e0b0a0cdca51098e0b0a022c11100621f2c3e487470e9201144d18a5309522944261818d14da154c000873f169e1d2c5a987c10496092431d82471342033c1e889670ece1a0403286930d2a18140c98a8116a222945158209037606dc4fd82790a422542022c035022200c43e487cb031a29b42a98e7900021f447c4873f1b822d3c3a58fb716a61f047ab824b049218ec06980c5019e259c0228cd919da1d9c0348f6911061a3c34886930d2a0bec0f388410e120ddc05d829500162dd46dc869b114e1a840cd84c708d600a437c82ed0a020c4445a81c91ae615547848a671abe01b47658edf07c5072652981c9038b27945f489e08337071452b418d8fa204447c480310e7e37045a7874b16a61d243a387c90f821f2c124863b048a0114147803102221f043e580350c762a0453d818d0d9a299c26180ff019e1d9c34786910e12088c4f1418d82220924018873f0e962d4c1228045169e092c263846b15060f0c1768d7305ca1f447c48dc10f921f043e5863b048e357c14f8d7b16ea36e4453818d049200c439f874b16a609145418b4f0496131c235893f05860f2403480d10616259c1ce847f0122024c1e58409080a0a8a0c6c2110f2a1c2c254803f0e3606340e8805103362684340860503b20852147ca5114ae21c44d180ff14ce298c6af80c5019e0a7c66c8ced0ece02ec441868f0d221a4c34a831d03ce0a5416e88a5161e2b5c5738db91422229c41d823f0f5635cc31f821112aa3bca111cadd15ae2042108c2e50016357c14f8d7b16ea36e434d8e8d01b23edc01a8f09018a033c66c885919da0abc08a8883062239e4036832b116a17ac74086a716f627c40edcedf15fd074654184c7049609241ee83d708fd0446018874b16a610f421d896682130b0419640af90ca2994529406d8ce214e4339403b8e061d02018c03b05ee092c124863b048e033c1e883db134218cc01886950d2600ec1e880d101a61f6401a8c4b0ad22c8c0f380af15c619ac036896914a6229457382230af620ec4a7893480db00d43ec803b07a2312c06880d30ad22c8c0f380af00da1a5434988e710ea294c40a88a5044615ea036c25b15c619b45a6863313420f5c1ed82f70496092431d806d01ae097c108896703620244049836516a2141c0e8406d845a0444614403198961aec5a78b2300621f1438187050dfe245c14d86850d0e23fc5128001119624fc3028967058e183c5158065167e1364036403181a2034c2b48b230fb218ec0628b5107ae0f6c1e8824904b600c4432896110ee2e64415865d04be00fc04189670122024c09d81091686136427c84ff06da120c10882850e6d00c606880d30ad2033c12582490986294c52884a914ca131c018847f0c0a24fc34141d1836a243a088c6510e1502be01d8c4b0c660f6c1e882f70496091c38187050dfe245c14d88ff102a00044658b5118fa15ec4b382c704de019459f850700db243c0c9403b81a6034401d856916a62b3c5768ab68077033c06880d305ee1f6401a824b049218ec123803b021e1ba408881db0952299c532806d0bc2074405789410535074601a803b021e091c31d824904960bdc06880d30dd204445a881db14ca12a4533837f006218140e8803b019e))))) (q (q (q (ReplayFast.packedGroup 6 0x4f406880d30dd200c421a838b0a0e0924123802b008207dc42280a1043e282c4da812d07960fcc1f581850e6d024e2bd819b035e033c541824b049218ec3d98a95039201a44b38093008101160968044835f15ec06280310c76091c11e808303e200aa0cdc0cf0c76091c0488c230ace259c49f806514de0ae2088cb4f0dfa1fdc30181a30f961f243a88a7114a5039e29c8dab0d320bec1bb80bb1b6e1a6c6308c5f0ba20c4419580e70be619cc4be81110d5617bc2e3884c830b1484142414b827a034406986e9006210d41c585070ad200d4123814b14362934508819d0daa21144218b4f05ee061453289e1058e01020a5c0d1018a092c31d82470af6066c06280310c76091c0a5823d010607c4015419b858205cc181802514aa304c0328c830e3506161f882c101522cfa0b9c3f106fa0b0459f414b8f761ef4305413d81a2034c37484350ad22d341258249045e000c09e8967004a024c0c2812d05c201240b981070296283a0c2c24904962d340584173898e0f242a783628297033c31d80f70e11041e3e287c7020d04f603480b0820f064452b40f78ebe26b44d08b9e816306c40dc40a7898e00a2022c83b1432284426380288083091c015803116a2141c48680f7048e00c40158b510a0e07c404180c5016201044d08b23041225fc432825f0c56080a020c0d101a61ba4062863b048e00c40158b510a0e07c404180b1047a1a3c01a86910e1209241258b4d121a10d4022857b03ee15a41bd80410f961f1c58f8b5107da02fc53284350c96080429080a7098e0dd439b40a796d2029c52640f787e22e42058c0d101a615a43dd87bd015e0102022c0050dce066a020c03514ca2d4401880d101a61ba421a82470056141c0f88083121a15a406780c50496092431d8045098e0f0c020822f01ba21042a98819000a081c2bd8a1b0a4e282a020cecb048e00ac0188b510a0e24346d58699018a336417d8377017636dc34d80cf19da318462f80d301a215a437486f90ba20c4419580e709be35cc0f38f09006a29945a687d1086a07c40418f8903ee092c124863b0786076c176822f127e001408a8041016229ec2f88a15172e29343e287bb014e06ba058cf691d1a33b44418ecb16a23364058893f0f661ee43f08767152a155c07b86bf033a08b450585ff0e7224b460f40f791122782058c23d0162221c2bd819d03861b244f2891b1abe061c1758fb707da25f41028edf1d3237040ad40458c162da45cb87c50f921eec11e80b10d221a3c3848a11149a067402240a7833a02c2020cb5114a61f143e4829b0e7204f44d68b9e80572d4401880c5006a092c124863b048e044c03280d301a2033c4b38385004a0244049802b0a0e1ba42b484350082029c3dd87b30fc21ef40f3810b042e29943058a53098e076c49f87670aae22244f040a780620194068802512ce024401580d316a2141c1c28247042e00c45a680c503b201945a880d3070a034401289670122024c01585690dd218ec01a80cf086a010407b837b0a0e00040898249048e2994166810b014e0a6c0d78a1b0dfa27840b9808304ca041c1e581d4814f00c4089810b006a29945a680c503b201945a880d3070a034401289670122024c01585690dd218ec0678435008203dc1bd8507048e029c0188113021600d45328b4d018a07640328b5101a60e14068802512ce0244049802b0ad21ba431d80cf086a010407b837b0002092c124824702962c7c5898b1b07da14840838083047a155c0b989e0829729945a885070fa6294c43380b108aa020c1f68ca303ea15b42908201013a06c2053cb4f0c0606140418ca303ea0ebc1e583f318ba030c1b280a7045e052c1bc84c7098a2d7430582350f9613520c2c2cd047a02c42bd818514a5076e1ae836307920f2c48741d58a42131414241af8af62a54641823d022e13420c2c7cb034505ce44c88970841041e5a88507194607d41d783cb07e608641b28379014e122a07bcb510a0e044c01a824b049218ec12387c50f8e1fdc0358b4f042e29943058a53098e0f0c24580b10106328c1d783cb035d02c611e888700c31a44347847880832d4432b8a8310860b8450881a507e22b842bd8ca30f8a1ecc3e380830b5612a4020402b818a0764067806512ce024c048800101a200945a880d3070a2d3401880350496092431d824716a62c7c03089e701621eec3d987b9062e142408580f70b56299401540f782162d4c58f83170a12044c5a8863b097e085c55f860b10ce03dc1e5835d127e1d9c3268053140a1e6a07bc4bf07ce0eb44d681d504220d8c49f8c1f0552324a058cced1e122d440588b53163e26a4085810713522d4c58f850903ae168c61d83170cfa23c43e0875b08aa0e6c07b84ac820f00ac532885d180a1ccc2d58a870f8a168c14d8187052502c61bd80b116a62c7c44181070a12168c18b8679157d041e08587d1097e3e245a98b1f1f6a36ac66c82fb06ee02ec6db8c6118be3b2c5a886990d36041c5a98b1f0f921c0c38284fa820f19f45a78dc10a72214423d89091ae61be40b982ed09160c442f98d5f00420cac33985c701ce25f442684df02223b7c41340b187e225dc0588b53163e14242d1867d169e042c01940b1876e02c2030cb53163e01944b3809101a200945a880d3070a033c062863b15da041c32b82e10aea) (q (ReplayFast.packedGroup 6 0x31400e802500322d4c58f802b007e024c5a88aed060601c45a680310496092464384fb0ee607dc38280ff06f60c6c4d682a7169e086c01980910582259c2ad80690322029c52b403f96a62c7c0f38a65087e261c431886708aa0c5c27d8ac313321c0c04185f1030e2d7c3ea823c803300d400e807113ce00ac51d8a45090e12141818025080203140188f570c76091c445809300322d4c58f887110d62c2427d401996a62c7c5a88b711e1200fc4d683e700320e3c45f8a49057900fe5a88b71007e00ba049c01d16a62c7c5a88aed0eb6321c073403f8fee2efa017cb53163e3b2c2f58dab0d32336417d8377017636dc34d8c6118be39e43508e8d0d4e137c5a885551ed23ed45a78dc10a72242418888b51d323abc58b802f000e0a42017c2bd0a1209ea012c0711e1200c46d580c519b20bec1bb80bb1b6e318462f801d16a62c7c7da86990d3600d47ab80250a120c5c3aa875b0eba2d3c6e0853912120c44195803f1cf222d4017856b1d1a17ac3538e991d5e1aac05089e71ed2155415e8ecb000e024a050c03f003a2d4c58f80250a120c5c3ad875d005e15ac2f580311b561a640628cd905f60ddc05d8db70d36318462f8755169e3704484831106563a343538e79116a3a6475786ab0a7201c47848fb5006a3d5c7c480a1003a2d4c58f80250a120c5c3ad875d005e15ac181803f0eaa2d3c5a6803104960924123812b097e2d440158b7f0a2a0fc40fc821d0436028c1e98409080a086407c803d016e214207cc55b009206ca050cf690aaa3b2c049cb17052100be0188dab018a336417d8377017636dc676888318c2317c00e8b53163e009428483170eaa2d3c6e08909062200fc73c88b50d321a6c19585390eb61f042d18071169a092c124863b048e026c049801d16a62c7c01285090b46026c01f83170eaa2d3c018824b0492091c2448487057a2d4401588f316fe0fc40fc803d031608742ad802f0975024e2618a5314a221642b8870714c629743e885f305da19cc7408e9b13e21a8c3558079025607243b386930d2a106c277844b00561d3414c40798986357c7c48f091f6a3da42a88ecb1ae63b7c0ad403f803a2d4c58f80250a120c5c3aa8b4f0eba1d6c3dc85a3018a00c4124863b048e29940158c1114e2294c52d8b5113ce2dfc0fc8aed03ce29ec15e82210896083c2c9812d02ca226c384863f124a282a012c01d16a62c7c01287c90e061c1427d4025848e00c4012802b03e2020c5328093003a2d4c58f80c5049618ec04d8a5b04162bb40f38a7b030e0c5c27787b90eb6112c2c98420804b024c068801d16a62c7c0628b4d0062092c31d824715da2d4401583f1121a07dc0f88083004a2c7c3e487b90eaa10845a7803f04360bdc054809b039d00962bf80df00a61dcc14d809b01422f7412f821b004a01e401e8251170502865a883f116a62c7c27d82f7007a1d34128865a81371214565409380e200745a98b1f018a2d34018863b048e024c57681e716a200ac0fb81f10106026c062863b048e00c400e8b53163e00ac0f8808303ee01c45a6886310ce1dbc22a84fb11e6097c4b380910141026e073809b0f72108432f813101f21a3c22a844b0e12210415e84911421026e1f88b5315da0c0c58f877309f60f9c07f80f9135a0dec4bb82a7089a2d3c5a4821f0135039e00e8b53163e2d4403883f1048e00c401581f715da0c0c5a6824904be1d6c43d896717ba0f9c048821b076a02b4019cb5107e225dc0194093803a2d4c58f80c50062092c124863b048e279c01581f108d211840f3808304fa024c532843f10c6219c161845509f624fc18b8703158617c45af881113360ae2049c24900622d3400e807108ca091c015890d16a20c0c5a98b1f07e2024c4d689a907ce028c1c788bf0ab1024e31d8249003a11945a98aed08d20c0c58f8093117e15fc10687c10c0a09c2051c37d097e12d42c040a196a20c0c1bd83f1111a25dc1da844d01862d2404dc98909d5024e00e8b53182a00c4123802b03ee2d3431d8093169e1fdc30180f10eaa191c08d80450471024e5a883f1048e00c401581f1010607dc486821b00f202a459f4079803a2d4c0628b4d01220b044b3822f04be0114613844a80e300745a98b1f0c7623a44d08079003a2d4c58f88e900e2142415e407180562d4400e8b53163e22545a78031048e07dc10d80a9003a2d4c58f8895169e00c4123802b03ee086c2e08b5107a20f742a58b4d00e200c4123802b03ee00745a98b1f112a2d3c2e08b5112c20f5c1e883dd0a96092c12486f70986131c242811d125604d2038c04500e101e64b9887510ee1154626407191be2cfa032c37d05a60d8a00fc023003e042c3738b48803b00c45a88507048e092c00e8249005607dc03c80710361007600e8b50808b2d240dc40419eae0f5c7848edf1755007601882470a0e0e2c00e890d00ca259c04883f1076d007606880d30dd210d41258249003a00144a98045045d007617b813d02e6052c54184c7027a0e2c0188507018a024c01a8a65018a033c67680d101a61ba40a586f91ae62a0454184c7027a00741768031086a141c2aa88830ad23e247b48cd9169a3d5c31d824714361f440888041058e028c04d8c230ace30ac3b489e106ce24fc6af811307ae0a9c0f88f091b82020c10a80e68083286c0a58a83098e) (ReplayFast.packedGroup 6 0x6e424540f99812043c50985090ade04b42458ad10361039e41d8a19016e006431280a70496092431d8953142204b43be8779169a131c1618c1f135a268458f853b0635037e4d0826c8187072450840b780321cea058c6bb134205dc09b40a9935a26845cf40a796a21d5400c873a80e71b5450d8a0a806700cc5a780a700e600640198b4f0c061fdc5a8862503461d541cf40738daa01cc0198b4f0c061fdc57c86d50c8a1e7c1228c6b081e00641238b5116a6157c283810503ed029e5f08b4e80e72d3c50d86fd15f201cc1164069897e0b0a019c033003201a450d884315060d245088afb067e2d42050c3850275024e37a8b51044a321c24540918fee1fa2034c01916a20244576809301362d341258249025606c401984bf05860d3c1a587fd00322d440348129070a259c15d87f081372c7c3e487030e0a14f2049c523120501a60b781711012073c42e8069163e2afa048cb530a460cfa019c0d30066006459c896716a201c61c288f880d32dbc5f18b5280670064038803300d2034401a8a65169a09bc07580e30032092c1248247163e090401e89670616024458f8b4d143609bc38280310162051c6184091957e295c43384c7078600c2038c73b16a101a65a6826f0032091c0348b1f15da0bdc03887c90e061c142258b511192231c1f88509007a02a4048896680e303140198069163e2d3400c809305ee01a45768b1f0952026c6e0875506fe2d446438070813700cc5a68a670fa2357c2548e8d0bd635cc172800b018a336417d8c611b721a6c73c80cf19da1be46da85df0d421a9c0348b1f055e0c4445a8e991d5e1aac44182f715da3e24137824b0492091c0368e8116f62cf404d803500662d3406282f701a2034c0348aed14363e2413780191eae092c1248027145e3c245dc8a4d14221acc09688450b9602c41768f01131a1e047da803d0e460e743798b508137294426383c305da1abc04d83d111d223245a88b7104f62ecc284831481371f440678ced018a336417b80d31ed214e401a87d704de00647ab8f091772172c78086c1131a238c3c08f711f6a3e042e484150632133c2bb8f7f1eda3d744918efd17762e042e38dab007a2b3c4b3839d106a2d4416383f10a0e0aca049ca53004e006404981250e39024e069801912ce01e45a8409185762cfa03cc2f707e20e1415d86f306360cf459f407187e22dc413d406980321cec5a8403d824a1c72019c0190e2d00c60008aed08aa1bd45a88c8709160adc5ea402f9de60ef477a402b927e04b447040258c0a24bc505812d033a00a44a58a74803b3bcc77a894d18fe133453f4019819e00745a98b1f006236ac34c80c519b20bec1bb80bb1b6e1a6c01a863b048e33b46308c5f00e2009400c803d0fba299c37f80f10dee130c5a78dc113ce2d44765802b0a72242418881e7150629ec19586f91d1a17cc76f867312fa3a64351884f09be2c5c77586b3005e00cc15e831716a623cc0038fb5112e30ac18d8041019a2b642c6844a805f01c400c8035007a00745a986f7163e130c4f38a83018a03c40188025080212245a886ff01363c247ab8b71005d00f600c8025003a2d4c58f8b4d0496092431d803d0f821f243aa875b169e01a44f3812b14a629445318a5d03921d9c34986950ca2106c14c8455089613bc4e688ca80d300c46d58699018a336417d8377017636dc34d8ced1106318462f88590ba20c4419580691cf222d400e8b53007a1d545a785391b8217cc3398e811d361a8c4f886ab169a007c1258b1f00321f2404d870705da1f4403880250802091c03c848916a200ac5b88a8c807b00c46d580c519b20bec1bb80bb1b6e33b44418c6118be21642e8831100d239e445a8b4d003e1a6434d832b0fa2357c00c8071004a1004784801d16a62c7c01a863b048e0c5c2848b51005601144cc890d05da020c11780531dbe02442448485007a0e3c2bf409196a62c7c7658e791f6a3e246b982eb1d023a6c4f886a30d56209c06f854d16f501a60188b4d003e01c40128401003a2d4c58f8247005601145a48b51036e06ec0488031169a007c015804505da00944488ea31d9629946d58699018a336417d8377017636dc34d8ced1106318462f88590ba20c4419587d11abe00640388f09003a2d4c58f8fb50c76091c3e487b90eaa2afc52d8b4f1b82279c1418f6912fa079c0df8a7b0d4a3a346b984df1dbe3a640344091862e142448681f7131208bc1608b53163e0c5c2848b5115da1dcc1da80c307720bdc4bb8b5c80d3056c00382bd006726640c380830479006631d8249049600c45a6801d003200cc0158b51060601c4012840101a62d4c58f82471116024c12f87030eb6259c1c28317012214241db83b503ee01a453380f10a4a13045a7812d0776086c0b94069803e0114034409391162d441818b53163e119c234846115da119404987c10eaa1d745a7820d0ab2084c2b58605043a04e44d682708127321c27d8773121a07dc07f831b135a0a9c2ac8173077501a648a8b3e807f33b437c403380323e2403880251e1200c46d580c519b20bec1bb80bb1b6e33b46308c5f003a2d4c7da86990d3600d431d82471d9600ac01f8e7901261a8401987550eba2d3c6e0856b0a72242474683110bd61a9c45a84df1d323abc58b85631da62dec74086730df217ca019c2470c76))) (q (ReplayFast.packedGroup 6 0x1343e0803f15da01045a888f3044a00f44b3404d927e307c54a8605000a29d201fc4bf169e04ac0148031021e0c5c2848a750ab6012c0e881f680632d3c095802902be1b4c0268628804f033c003802b0066092c124863b1352009c3e08ae1000a3252013cb1f00562d3c003801900a600c400280cf163e00ac5a680070032092c124863b11e223bc60a829b007e009c3f987f90c0a00144d48b4f025601ac2638a7d0392214434486e7030e01340af831680d70da403582ff101101ae30288370b5624cc4a789491149009e06789a90492092c0158b4d000e00c4002803f0c0a23bc478829b182a2c7c5a7812b0032091c4e08451013a24fc0e4802712ce183c2038b7706060644049405395da01062ed859f158100fe47788f105362c7c5a7812b073608742ad803f010a1b9c1dd852f0906063a018c0cf163e00ac5a78b4d000e04ac0198019049609241238ae10af61f143f987f9006226a458f812b0c0a1a0c49f81c90b5a009c2038a57047e22845318a5d010e105a018c39b0da60834018810f15f623cc5a8821b043a00f44b382fd044a024c01fc3bb098e12cc0834031969e04ac369820d15f6176a013c12b127e07242038a50804b033c58f802b169e2d34003812b0066006412582490c7623a44d080c5004e25cc018803f0f821f243ae875b15c21c9c012822c807f0ecc10682130c0a013401f89a111d2001439383bb098e12cc1588b870f8a12ac029403f95c215ec3e2868305622b22018c019019e26840158b4f169a001c09580330496092431d80310f821f2405381c9152a001464a403180562d3c003824b00322d440388129169a12fc1eb83dd11d22c7c095824907660834109802900d601342c040258b5e2aa2003cb51006a2d340158b4f00660064125824901a6001c39d8031007e23a401e896705fa01e4532873b11d22bb41f886f305760c6c4da8845135a0d442a384170bf208fc3848025059900fe00c8b4d00562d3c125803f0dd6041201fc033000e2d4400c803112ce1cec17e8aed05760b5c29a854707e226d201ec6eb020900c65a8801901a62d340158b4f04960e143758104803b14dc5a9400796a2006439d800301d2033c5a6802b169e00cc00c824b049218ec1238b1f000e1f043a58a95127e16a417b860f007a00c44b34007819e2c7c0f38aed006a00ac5a78b51018a3b2c0708cd905f60ddc63080bb1b72229c005869b1b8200cc7ab824b0492091c29d803f0a020c441958007163e2d44576802b169e000c12380b70162020c00e80b70162020c5768b1f000603a406780c516a22d340158b4f00660064125863b048e010460887630f6602746408a9512ce0bdc2d48030808302dc058808315da2c7c0158b4f16a2000c12383f100822d444748691018a034c00c863b0fb219742c5844b04be01e44b340419902321c0608ca2803b231c46485091902122c1f880c2800f3ed404d8c4d156e15fc0878f090a122b1c0038dab0a7217cc339897d003a15940df86a51d1a137c18d8e991dbe213c58b8eeb0d66010431e821b01e9007600380e90aaa3da473c8e8113e23a6c58b86a309be32347698b7b15c21fcc00e86a881eb01ac0fb40c38582328a060c2c1091502de5a68b510c7600640158b4f163e030c47888ef016e0a6c474840115da14ec069824b04920bdc1bd8977018227fc0d8812d024a257c4b3844b021201e2060c8e9006a23c447782f712ee2d441bd8aa30fb21a4406280d3169a00ac5a780190496092431d824709ea146c06080c50c76045c2d48c830896097c07a40c182221f645328599022a03dc0604111931213ac0d8812500f2259a084c8670b1d03de1638c8281eb0aec4b340b795da14ec00180e9019e03140158b4f00660064125863b048e321c05b40c395da14ec00180e9019e03140158b4f00660064125863b048e231c4648509016f02dc3d9809d152a259c2d4856f060a00c205bc4010d22000c05b81170ece1f1420080030b3219542828bb305d2042205bc6631906020c64083b1014a122a058c0e9006618ec06280cf02621ecc3488983152901c6069807112cd02ae254849914bd029e591824b018a009c1ee8a5114b612a4258402b80562d4204ec105015501a60348b4c8057029c05b80190c4a2364096824b160200ac00c80d300e2259a015c0190c4a029c05b802b13421fdc46c812d0496092431d80cf054e07245fc402b816202dc00c8625014e092c124863b019e2364096802b107628340e482a7135a1cec58f853b063500ae05380b7019e2d3400c862511b204b43fb86030c8e2f7406280b10066092c124863b048e15ec54a81cb127e00ac0e487310362030c49682c305ee2104262809d01fe03d42d48c13047e05ac331409d8c4a08b447e865301061cec58f853b190e13ec1f384f503ea02fc04e40b1816e006431280a7006618ec50c80cf0fee180c46c864713da02c4062857b152a02345df873113560bdc5e881110fee189439d80f7163e026c33e4111847e045c32e840107ce0e2c29d80e7963e2d4a058c6030fee02c205bc0cf01ce00cc2bd8731022202dc00c8625014e2c7c29d831a823b1fdc3018c3c822315ec35d40f98c0626840f140e7800a286441d80e7016e006431280a70496092412380f90a46240a07ccb1f01f2131c58f8c09021e2d3442885090ade) (q (ReplayFast.packedGroup 6 0x5fa173c8ab100102e605c80c5112500765a988e9163a0072172c0b305e10af64378f8905790b8e1438c1e84271fec4d2821285c33e242e442df91ce1b8a0acc15702b2294a16ecb4f15f21d0c42442db8fea1fec5af42d3943a030c51442cd8b5e06ba165c9a30d39027e25e809f0a6509f613e86dc8433210c10c40718fa201c20edc7d103b50af614f8f81057a0c6215fc9a90f9a11f215ec5c905310ae6059831885633d7415842b79dfa0cea159c8e30d8d0ac64718f72855f3bb478142a79dd61ac2005c00b0d350a8e7da86da85433ed433d40b39f6a02ca14fcfb70db50a667db80b2852f020c150427b897e00c2020cc69008106063a3818084f3188413c40e181c208b20d6c53f035901665f7827a80af00345c9404b8096015c02c42678e8a099a127c7e7049d024e0498b4c844308845a84269812e0e1a0e4c38904d104de24b8136812f025c0e440b996a20c3c05c41db83b62dd205cc0c5021e03ec5a7838b07ea2f6c1f282930172043a125c28704950a5626f86ae8447128c11141ad835a0f2409682871091017e02f89e2852718e4153429185ee16ea0d0c3f10341010623d84c7090629443058040851f229453d8a58850b14241da427d8bd62cea094cdd7025237520eccbf10bb20762087cb530e96043a0adca7b14ba056a05cc38b017102de57c8601016d04d60a2813483cf127c26b413182623b4a087cb1f021d06a649f81bd0a7d03ee07d8b50834b210c5418a11034a0b820cdc19b0402079c3e840fb8c3e09cc3ec81a916a61d2c58f87d301f609ea12ec7c90f9629420d4c1a905ee096600385ba83530964313827304b209f439f8ae301f60a6c42081a884b32d4413f8b4f07e22d4c1c582f7127e05040588281000e09641f4825d0812101448c84f90a3601aa141c281000e096213fc74b164231b20f3cb6303cd09f63a3870315c509ee38184fa802f005c00a889d17cd075e5b581d680bf0714284805e84f325fc432819c84e7001c14381410a1d09c641d893284d30bf43794267959e123a04cca0b025a0262064c3f105ee0322132cbad0465096e77983c51de9076674081d103b109465418912849f1b3453b424b8fee2f2a0f5cb51058a140c1da41e583ca07ac0c9424996a20b1428183ac82e3038c07580ef02e1091e2378475022109060038dea846b0e2c1f88bf4846717ac5f841cd9b560732112c51f0a322d72111c2c506710886040877a843f1c0c529406783720124033421d82ae202210dc83f11de08664d4826c842f3a0c2e74215850e1fdc126421396322a0416d41858c8e06143244211828a12643834135893204d20eccbf103b21b8474a41c386c62ef41af409783862c3c6b98096822304445a641f18ffa08aa0e6cba3146e073429c81f080a32d340288289034d083e6428dbe841b33b4441831e84172d843e8420982822f02103c08304cd08164d08c1e8407001c12c42018396229a0fcc5e30eed02de47580b683e336fc5b041e7969e370429c8dc917d505be5b1816e82131a6408440f581ea2d4a0edc19b052907667588b1683af3ac459e41d59d621aaa04dc97d013507464be8e9a839f22d404d41cd9bc22d2a05dc0bb1b6d072e05d8db8801702ec00541c98cfe36d20e1c2fb069906fe17d8376827b050409e403180622d32036c32900d9052e4d6814a837721a432c41b7865212ba05cc2f7017106d64cf8b52836723a437241af851215720c7c7570f0904fe0c78b52824f04fc09340b187fa02c20a8cb1b03cd040e0a88102835323fc06f419d934223fc4b941098d360424164419190e206420cdc27f06ed06462d7842a831f2c7c45f418d84c2093a0c5ca83105d049e09385728313292c0c4417789d205da037c01300dd026615a84c7169a06a45d08098830b2d34143812d194105de11982ca82e729842f8408f82822f04003878280eb01d4047838d07f505c65678241047e2ff441a416f8fa22d32092c12d024e049457a8b4e82d723cc5a94165802600341c282de82632dac59286e10ced02e61fc80b8822f04c408b868882bf00540098b4082b72854320414b8c0624ca0a3cb5100f6150a09ec2890bb904de28a827307e618ba09ac2ff091904c640986608257102c067838b07d103de3ea818d01ed04a63cf8221169d047e1848578822b00e40e64111993e0b0a086ce8d0bd61a9a084cc5f07ed041e4318c7c81b309845c540b581b2032c05a402380462d3207bc7d50fc22d7a07ac04d0b6d0386420864281870a5c17640c1821a3bca05bc84311b502c613484a713f5029e5a883930de1027621c872081371a8c35286e11d31025e17d82e6812704ac0344085904228640e24079908a2832038cd7b16e901ae5a9838b09e1014e2bd84ca809b1d5412a404186062a7a01fc4c31272025a01ec811117900ce6b98b4d1abe0afa015c7091419009e4c788a4804b044c4f04023823e06d40d84021830e22f200cca1914362032003c02b169e00641258249169a001c0108b530746148c0af84f303ae04a41ca89668043009c0128b1f05ee001c5a684bf00562d3c095824b0492091c0148033135a00f44d684bf004600842c0403d806200fc3a5855b15da00f4479831b16a100f6277850916a203d424540338492092c0158b4f169a001c0958069097e00a458f82f7019e00cc00c863b048e) (ReplayFast.packedGroup 6 0xfc41c587710c460c6c4d6812514ca02141c9860302e22d342bd8687050e2db2092c88319da33640df81b90396357c04b800b1bd60fdc195831d16a202c42aa8f5707160fc410b8f091cf2073c2f582f712ee0b8c1bd8125040e04945a8838b063626b41c98af91506065c0e28b4c840f3a345a6814102de05340f3cf69097e1ba428e833f09f227fc440845d044a21540f3412596a20fc41c58e790ee20c6c17b82e31dbe17ac4418ced19b206fc0dc81cb1abe025c0058deb07ee0cac0e7831d0aaa3d5c10b83931e1204447468a73169a0d9c5c0816f0fb6075c18583771ed20e44374872112cd044631189ad05ee180c1f88359068e0d5c5a68b3f0576259c12f812508fa0b3408841c5873e0cb20cbc291057d017e0a0862118f625fc14083f10716095427b827505f608f40cb8a650e122fa40e2805f1132081a127c5e70d1e201c19e889711de232a0d4c4a5050205041a582ad049e06f40d8812d07fe08b42c381a906990e4e5a78b4d04110ae62e582b8832f25fc63d8196853f3d5c2aa82b310de0a6614f839505320c6219ec7e7094a166c4de822c860324a40fd421786022642098c21702610bc63108c3685cb05041408bae85731e5c4c68168831b2d4c2768aa7031907ee7ab855503f506de5c286cf0aaa06da129c55503a22fc41c28797131a0d6c36082a305e202cc1ca8b8512523b9c5ac821716b639e47468a65067907f67ab855510de0acc151839505c907ee15982b1036f0a8c1ca82b883572d4c58a8ae909dd05a67ab8555036d059e10b81311dcd053653987db03ae0454765407587220bdc291850704c2240c21b8439029a259c0d5807500f6094c0fe81fb02d2042c0b38c50822b2d6412d82af02290e3629189030b760b8c4c543879d962d621bbc2af131a21bc1ca81d50b961b041c38319071a3dfc1a487c286730a045b641e596a2141c651890f03c9082e56e820a84f3299413c42e187260b841c38319071a15547bf41ed8d0e07b45528ab313c6285c62341ed8f4e24042bd8aa303d9057e17b802d04c2050404e822b02be259c14383e916620462186c387071a0c620bbc17716b10af67bf839a84b73b7c0ea41158b9604520dbc6c10579045636081b6805f00bc12d80c306e20452155cb4d0c7a0bb407183c305560a1c34b8686807f1fdc01f42798672219410f82788557216c061837d061908a66ea8b2704620c320dbc29f131a0c644378395053105de0db81771d060aaa113c22704520dda038c1bf00e22d32170cf8305c10e6e7c185bc85433e0415043959f020b821c9cf5f1ed9074674181d0871b3e24304429f9f120a7a151cf8905450e1e7c485cc854f301c15341d583aa0a9a1c2c4df054d0dfe60386ae812f025c2ef437996c6177a185cb6b1da909ee13d8b4c806b00d410442fd85fa2d4a0cdc1b90335082e588830a81232be4048405784162d3200bc00f00ad0046008801686172604531861483ef08c4648810b03ed06ee5c0833680031c14381862d06f208b40dd8001058e0c2a1bcc2570c0223ac3a9822b052e04ea16acb5315862b942774029969a12fc1b8804900520b544554377874225d44b9435d969a050413089a90fde0d7415f4045932e0112171c0d102c907366d58b4d19b206fc6b980711b6608340e641ff96a61d1430941f9969a12fc35a82e30b7d024e0a081f90502024a0fccb4d030a05043c9878d0eee07e40d68837037a24cc4a481ff114a2d7c2fa8640859f0bdc24c82a513ce1e1a10dc301059d07c65a88423084a086a0edc8f311d20e0a0a3cb4d16a2051c2128b4d050207c20dcc1db1699011617c8c488087050402281b9020a2d94115804300ad0dae6df836482df2d340df8d7300e205bc6f582091215014e2cb805285d70bac5a943698daa2be450d8a83100909f676f827c86cf2d343e88d731abe37ac104867486cb35cc5a6820a839b07343e8435f904218da04cc09914190d7631185b086a33bd4176863d124e306c1e1434f884a124a1a6c867085506a626381a8869723bc08343499d960cda048c73f0f1e1b5404841d383d2074c29a423d8bce08f21a1cbb50f4d0a365a7874515de0a343d0418b90ba062a1a0c29b06fd0cf642e8a1e8677108c093896686731c144338a52866f1b7c29842af978a0aba13ec27d17490cbe130832e866b09840a0828286672a0c600432f800e29a2196c0ed0a510ca61cf8b50831f1b0c0c7420b841a082a18fc38507e20fa2189c1df04a9063e37d818e8437051c11541f1884607c20a3cb51058a051a076c14116da063414380ec834b26a410d81a50bee18742d7868f0d110696577885d150626a44218349034a180c45b83a9116216bc2d6844b047e07fc49e42bf8d222df210dc21b116e0afa17ac0d312ce0e7418942d585aa0bd41b1406580ca08ba18bc8e915e2300a016c14105ee013c069802c862b23c435b43119342219418888e714490c464d08865144a23ac41940598e0a016201ac0350f050c3601c80668617029c115430990aa135a182c0bb0015088e1b88222828f0fc40a34303819e102c2714235819e08d2111c0390445083666c820c85fb113c40d42918c460a4206cc3f102ca0f841c480d8847b1a3c11e42a584c20a9217dc0d101a62b32177c2ff0b75051e5a8838d028d0bae58f857e82ff3e047ae8f6d0566)))) (q (q (ReplayFast.packedGroup 6 0x19c59182791cf229cc6e08b4f16a23d5c13f801d05ee0fc401384c700821d1c3a489a309863b2c6af8bf10fa201b43ed825b16b20abc19080b50e0a1e5414084a9153e2dc40558141169e00c40118f6905da02c205ac05f00ce2c8c13c8b4d16a201043a487471346130c5a7801d07160fc407082c702820a0417b8b3f169e019c00e802303c902c61aa829e81573b7c773404180ce017c5918b4d00821c144e082728083017c0338b23169a2d441f8801d0716009c02081410fb22d3c14084c705ee09e431680ab0e06087c4af8181000e12a4096856107d206c41a28175066102ae02f8067164609e45a68b5107e200741c580270082130c5a781410502008c31982f701c20b1c0f28b3e808318cc53d89a102a21f641058b23148628bc4d1896913821b144af87f313fa28044f6893b13c2278c63f82c70509009e02f8067004e1d1c3a489a304b9009e02f806716462d441f882f704f226840a88b4f169a007431681410c660a040138b23169a050414080230c6600741c583f105ee268c48b895f138202ac0038041016204b45b883e9036208bc204840509d6146c125402794a2244c52a841d0e0a0a6c0ce80e116e221044ba89bb04f6284407d8ae7004d02be5a68b5100be019c5918a8310da26744218595016a09441f888ff05ee03ec4588373167e0b1c33280e114da18ca033c05f00ce043a01cc37100722e3a04bc26501273d5c14a82b880cf017c0038b5107e20e2c3b8405f80be019c00e823516a1017e03383930c4e017c06d89a30fce180c57c8a670d9a2d3416f82ad128e16942158591098e319449f8729037a06b202fc39300ce2d345a8801d00be0504133838b0319017e1c980671342180c02f8b4d12d6188404982e505b9024e1438b6c80bf2d441c980671d96189c2f58deb110633b466c81bf0372072c6af809707ee002c195862113420b7c6b98b4d0fa2125404d81411dbe099c7ab8603003a2be41b381d100be268457c862115060afc0e2405f9d1a2d6c0eb81d516b20abc773832101261b745c080af00be2ec41438b6c81272d342aa8f57134218845d2829f01263da415b84bf03f20aaa060c36b1521024e15982b10531019e03380cf027a2d32033cb5105ee0e4c0338af907e2024c4d683e7071e07fa049c06707262d4c25282f716a20fc457c85b903fe0e3c4b88d73041a2d343b8860300123b7c2f58093058a3b2c66c81bf19da220c0dc81cb00163c246f587d104460de40b783f70656026c0608e8d04ca0e1406b833b1699035e7b4812501ae03340618797131a0d6c0db89291dce2d645ad87db06ce39e44da8a710352093c146823f0e12151c41d81dd06bd04967b4839300ce2d4c57c81ff0b723b7c2f58ecb094a3c244a3822d06ce1d0436b8b5b147e28245ac8925055e3b9c77a898d12520d6c0db40cd8d2216a445e40c187e21dc418d82f701822d3419d83e08183069408840938726019c7658b5319b206fc67688830372072c0058af916a20fc478485e91bd63d5c2aa85b903fe2c54586838f0bd60bdc18d8edf12e226b40b88b4d1ae6357c1b387d1092a09a404b8beb0656074404d8bf1070a172c06080cd16a20e4c78480671d962be45a985b9162a2c341f881ff071e17ac76f82f712e20c6c4d6817106ce2d343e88d5f19da33646f588831ae612542f481bf0372072c04b826917d607445f88f5700160cac04d83850b9603040a087450c0612fc0fc82ab0f2e26340fd89291dce2d645ad8e8d06b2024a066cf690d820a8c18c80b3072a21bc4c687971dea033408bc92500e503063018691057e046c09988bd1d1a1fd40918b5b02b62d640608ee7055e0d54180406796a20fc41c9838b042e019c17b82e3128a1cf43018af907160c6c4d6874507e2085c17b82e3128a1dc41628b4d022e0bd40934117822e0fc41c587710c460c6c4d6811b050e2db208bc08510760b5c3bb896702821ffc6338aea810b180c57c893300e6151c0f540679e123d5c0a68e791d962d4476f839307160fc410b82f705c60c6c4d687710c4604940b88d73041a33646768883037206fc0e58a67010a1f9c11e872f06f2002c6f583f7065605bc04d81791d1a09941c285cb169a05042ce837b12ee1b34301806701620e2c0bd40679ed205a44c687971de63bd44aa894d022e1c243b080c313c214241b8803900ce0b1c34b8c82822f1b34348811b022e1fec3fa889713261caa0a6c1791d1a17ac66c81bf19da220c0dc81cb001637ac22b86a716a20e4c1c583f1042e0bdc171831b135a1dc4311812502e235cc1068b4d06f625dc2aa8f571e1202c43e8814102de0de41fb814d1ed205ee25f83910dd214744b3833f08a613e44ff888108ba08940c1830882e31b3453387e70c062be42528c97193605c40048a1b0af6251c15688bd01fe16320bccb5107e20e2c3b88623063626b40928a670fce0e4c0cb836902f202140e74179872604945a68b5107160fc417b831b06ae0d1c1ac860315f205040d6817902f60cc20e7c23d047d05c63a28acf0b4e23b2092c5551eae2d441c583f1042e33640df8ced110606e40e5800b1e1237ac6af80b1063a025c1fb832b1d9617ac17b897705c60dec0928b4d06ce05040b7809b03a22fc40b88b5107260e2c18d89ad024a2d3457c8a83032e07120b8ce8d16b6079c08a412596a2) (q (ReplayFast.packedGroup 6 0x1e940ca40058d3a295c0b9800501fe2a0401040058d3a03d407f81ae800700c4000802f16a602440468f09009a000401780591dbe33640df800b1b5602ec67688830372317c6f583f7060a0b240188219021a3b2c7468b5116a602445a681cd04ca0e142f586030412023c6df808300fe0d941be80050062063c00185970d2208bc331866103421c3c445834b1841001600280eb09ca18f45488040800b0504005820916a633640df8dab060a37ac164810d00622be4384802706fa00140f1822f135a01240f9805e804f12845488027153a09840188af9047e068c1438254811b063c58e82df059501360178b53001606d458681ab00b200c440d80011dbe33640df8dab017633b444181b918be37ac1fb8305059208640868ecb1d1a2d440c78091169a0734132838507e217ac533860315f209841048141166201346df828706ca023404b80310c0602345a981b5161a06ac02c8deb01c603a431e8a950f2e04bc2d48123131a056c116835b036e23ec0838929152239e40b34097812e002c00281d31526292c28b8223181d025e2508a9116b62d6401d8ee7131a0d6c0db89291de63bd431e895714ce1b54322809714f61522020c79716b62d64020409791ca1c2419d88d513c6074c24d4091805e01640188b530c06032c06e861b0eb223c417e8c4d052e2d34047404396a2299c1f3823b075a23744d682c705820f540f18042811f00b4130850916a20fc406c8999020a02844b340419dce0102017c001006200bc01f8b51000e16ea043caf91dea045c31e402f805e00045a6807916a20e7c0438b510716002c28389a10c4200c4301826116da318c2a2828706fa0f5c5df8c1f03e5021e01882df15f22a0c4218191016e22ea03cc62114ce00c43018af9031e2c744748b510a0e0fc41c582df062e03e4165875908260a5c651824911ba0b1c1608043878e30ac468402f801637ac784804316a2141c1f8838b0b7601ac1f3862305f62d340e689ad018e3b7c7658cd9037e002c6d580bb19da220c0dc8c5f1bd60fdc18282c901360e7c018860306ea2db414381af06661a1c49f8e8d0d2e025c31e80e3005d01c601880cd047e0b4404380ff0c9d01b64d6803115f2180c004838b0a0e2d340c783d5158201b414387f50ff601c414b869d045a0ab407f8173004101c656383f10c6204ec28983c5115609dc0b0406d935a00c43018af912020ce2021cb4d16a200e600582610a8a188c5b682870282082401886030a0e0fc41c583e7135a3114631811b0d0e307c34b8039045e0014160823f136a0d0c14e8ab307a90006000805900022d4c018860304c2010c10986211342313458e88e911661ae416a806712e5010e7848cd9037e002c6d580bb19da220c0dc8c5f1bd60fdc18282c90066026c5a883f1000215541b381d100da002c5a88001169a08246df8cd9037e36ac05d8ced110606e462f8deb07ee357c019836703a21f446b982e31e120c14164809b07e22d4c018860306d2210c4d4835d070218f41d38ecb03b23b7c20b837f0f2e151c4c689b506b606dc15d892900863b9c593817680db3a342f58b5b1dbe075c0ea803b131a0d6c0db86c105460c64059839510de3d5c11182ed12523b9c5ac8eca80b32d4c01886030fee187c0a8813f18122c7c3aa808d11e223bc561805901ee0222033cb4d12ea050412a82870d0e1a4c1478186804f074478483f11d96009c765803106d20e0431e8edf04a5009e74685eb04662d6c76f803b03aa094c4c682ed06b6088c0fe400196a200045a6861f00621fdc1c5800b06ea0fc42838603000e16ec1f48b2304f21aec10284090d2e324401c81a118c608ba000c027000217ac7468b510716002c1ba850719b200c430181bf1b5602ec67688830372317c1828deb04c21cf41cf83f7059200cc07e809b175a3d5c5a683670a8a2db45ad8623050e0a2c0eb825b192200ec1908169131a3c241eb820503e62fe2013cb51002e00042f58e8d16a20e2c005837507e2141c66c80310c0606fc6d580bb19da220c0dc8c5f1bd609841fb80331d96318c132837d1dbe2d34104854516da36fc3118287051635cc1b38b5b16b200ec773802711d208141eb8b4501bd009e3e88cd9037e002c6d580bb19da220c0dc8c5f07ee357c0198265060a0b2404d838516a200c430185551e120f9c4c689ad06b61a1c08d8c1f0d821a5c0178229125218d45c2802680bf028c03c8138802f2d3401887f70c06187c3aa8af907160fc4003808f0b760fa4474811880032d440188af91506000400b87f70c3e0e7c1994017969a0d740e2400187e200c45a6838b0a0e017c58f87f70c3e1bbc1998141127e001c04e80170b0a16ec000855080bf00c45a689a91506180c57c826106ba15140768b6d0c461c240d78463100a16bc2864041931a24a41ad81b6807f2c8c01f403b855e0e1a01ac2f7048216ea018cb4f011e2d32013c35305c1002e02f80671646002c0138af90c4e00ec0118b4d0512268c01887050536038442089d11392026436c82b5048e102c223403180be019c59180270fb22f32013cb4f001600d45a6400b80be019c005802316a208d400e40238c4e00ec4d18b230d7602441a0857b11ce2052005cb5100ce007411a85eb015e3a3466c8d7300e206fc10081cb00162d341068ced1106066c19586a700be) (ReplayFast.packedGroup 6 0x2458e8c4d11d222cc3ac875710ae0b545638b4d003e299c22f8a7b150200843108603030e268411382db0d0d0026004830316a10026765800516a600c4005805900022d3400f818f0c062d4400b8e8d1dbe17ac6f58f09003635cc0e6801116b62d647738009066e24a45c080c30696166c01380cb062a23c417e8083011d009e11682ad14e2163a004cf0916a200c4005800516a601640008b4d003e063c2f58603002e3a347658cd9037e36ac05d888319da06e462f8deb07ee07341328edf1ae600445ad803b131a0424086838506b62bbc13781b703f63da40f8834f02420914027815509c6112c03489ad050e00242cd841e800b00040028027006200fc00f8b4c804f2d4411a802680431b444d18020804f2d44002800100622d3400f8af9004e09bc018800b12d6258c60180f905e2020c0b68c81047e09d40294027800200145a88b4d1d96268401886030016007c1888c891bd635cc0088b811106073473c813119b206fc6d580bb19da06e462f83f703a23a3411982af0dbe09f4084809b16b6096c1ad800b003e1884137810b028209840fc8c8113ae3da4041807b00fa009c14f82c504362c12013ca670c4200c40c7830708220b2c4d1881518b215ec38787110cc500860ac84c700a100165a8825916a20e2c1f880350016141c2f58f090002006c018855519b206fc6d580bb02560b8c1f382171dbe33b44d688830372317c08483f7169a00147b48021001600045a882e307160fc410b8b4d000a3da400f803519b206fc6d580bb025633b444181b918be0fdc08480310c0616ec3118af907ce26b41bd8edf12ee17ac784801b0aaa063c00480171d1a04346b981cd1d9609941c2802716a20fc4095838b07ce26b42dd862300022d3400f803115f2180c004818f05c6085c00282c50476040c4a2808312ce0c5416b822d019a0212013cf5700222d6c5ac8ee70b9600ec360898d10de0e541868f7f05a61f0c34880cd0266046c49488bd0896113c7798ef5024601b44aa894d02b62c3416d402192f635cc0e68f570022026c0e88ecb17e2024c08a80c316b6065c7464011936e36ac548820f00ad00161c886e9045622ac080400180022d342e9400380220b8c17340018062000c0028b53000231343ac808c800300c4001800516a6063c57c8603004226b4004859b14ce009c478844b055a000454d8ac715861a7452b817301fe2a0401e4001800a2d440018b53169a00047b48031031e0fc4013838f07c20d3c57c8603004226b4004859b089603341718017097e299c0148b5114ce00c457c826b0e1221e438686c9136a08fc1e3827080530df4014883b151607a420b40299ed21064075875f05a20a1c49f836300ca1bb40144027800600145a98059004226b40188af90c0600240c7859b169a2d440008f69004e0d3c0a381f1048a055419185a0804f00047b48031004226b4001800516a61f7c4fc88450c062be40f183d5031e00242cd8017169a12fc5a88a67004e2b1c561802f0006001402c8021135a00047b4803116a61f7c4fc80270a12180c1ea8b5105c6063c57c80090b362d341f88a6704d601fc1e3804307560e241e982c7115609346158287083d00be1be81c3127e012460f88bd045e1fec34886950d1e15ec40883c112b230ac396815b12b6223c2e284c8804f00c43018af903c60f545a9818f0012166c53381b50356278c17e8b0d0d921c0403887f5083d008600280310c06000c5a9818f002e2d345a88ecb00023da4051885b113e3b7c66c81bf001636ac05d8ced110606e462f80591bd60fdc18282c90062180c5a9818f002e043461a8e8d169a17ac78484e3069e3d5c2e58d73039a09943cb898d03f624a47738b5916b62a4402b8dbf0411005e4d4819108f900160008f690652000c03c8003000a00c40008f6901e20e7c5a8400580023da4002839f16a100160018a670062180c57c80011ed22d441c583f10b760e3417183e7042e188c37489ad12062d34239846d08e207244558967084a114c08981ed050e0b0c189893f19461a241638060800700c43018af900062d4c02c8261000a084c31089a1189a23a458e88b310ae0b540338972800b33640df800b1b5602ec67688830372317c00180591bd60fdc7658d5f006600147468265175a0c14164809b0bd63b7c1538f0900023da45a6802d03e23d5c2e582091b7e1f446b9836716b62d6401d8ee7131a07ec49483490c7a04a431a400596a20fc40018b530062180c42189a9074e0f9c0188b510432210c5358b4d0c0626a41d3836907e21dc41ae81110a8e29940c589b515360b1c19283270311000e0008f6916a20e7c5a880030c4200047b488e90a96005c1f8838b072200c43018af9169a01d40af400380023da45a8839f16a2005c01c8b4c80030004017803116a6063c5a8860315f2024404680030c4618742cd844b07de26b42714003806200040178b53012202347848b5107e23b7c5a68003071e0f9c4d68ecb19b206fc0058dab017633b444181b918be01646f583f7060a0b245a98031031e112c0c8810d1d1a07341328385019a23bc1568a6704c208240a08dbf06ca00145a98031031e112c0c88e8d11de0ab42f58b15161a2ab40108af9010e12fc1a840218f2e26341ad81b712523b9c5ac87db16b639e45488a711baa375c2f284a10c9e))) (q (q (ReplayFast.packedGroup 6 0xd4773898d125221bc3e182bd0055008e002800706362d42004c00d0002055c53382ff01a6034425c8a03074a038c0758a1b0daa30ac20c8b51058e142400483f1136a0eb41898003005a0f540a48a0e802300340008005169a055c00c8a6705fe006c06980d10972280c06a8007046e180c1d2811b1016307c384823f083209bc36a8c2b16a2142416383f100b61f94422802714160044389802880370014000800707062d42003c001002e001c0a782d8802f003400d804b002d006e0028b510082000200cc603135200640028b5110860e9c00082ff0706279c5a6821d093100660028b511352180c42183a7003626a410c8001003200145a883f11352180c42183a700020bfc57b401980320a1c3fb82f28037000406a83828033003400c805f0046006a002c001000900d62f5803a80673b2c76f8384804b11640124031800203145a68141169a000400680350002098c0be8b4f002e1512015c03f001a0a8200bc0e70085003e00e81cc801704240864007800e0e245a84007969a259c00780c50002011c0a9801d16a20e2c01b80d507b20f4c02580cf02c6001c10c84b900620114130800b020a275c143828b0462013c269802700e624fc00b89ab101e2a543b3819301d2074c545803314f600aa01fc03f0631012e1cc816a809300746d58cd9037e02ea01fc00d0165000e0018b52806f2bc45a9403583662d4a019c18716a500be5358b5280531e9c5a940278fbe2d4a011c52d16a5006e2258b5280232a845a94009958e2d4a002c009079a0012004cb4d00122d3c0068c98801326cc002c00d169a001464c8b4f028a09841414005803a2d344e1862104122d3c3018261001a2d4c4748aed05fe12e458e84ef16a20a9416782f30a1204dc1eb82870516081419981f706c1000e5a88005182e000c06288c080070004004800500022d4460b82ff07e223cc020800312e20e0c0168a41063626b45df828705e500265a78008800b23cc5a888e9004600041c183f1042e00b47b48e8d0bd601046f5803f1b5633640df80bb023e33b444181b902121a9c62f83f70972055c17f82e314063d5c06a8edf003600440068f0911e223bc7658087186a07342e582650f2e263400289291dce2d6401c87db06ce39e40c780270012098424c874f164e0302011cb5111d20314460401b91d22d4400d80c51181006e5a780010011004601f8b51006a2d444748edf001a3c2447888ef1d1a00fc6d58ecb11e600cc6f5802319b200040df81db05fe17ac00f83f102ae12e408f80bb01a603540688a0319da3d5c44181b918be04241fb86a71ae60734008826516b600e41c2802d005e172c7b480371ed23a342f58dab19b206fc05d8ced110606e408486a718be0fdc7ab801b1ae60734008826516b600e41c2802f1dce063c2e5898d004e00a40024037931a06ec0024035969e3212016c71f01e6259a011c0c51181005e0cc819f04a900564748b528027055c1418872801b003401a826316a20e2c28383f50102185c01183b100ba02941178013006e0392009c00d00a21a5c00980150d762d3c5a6830e802b00344188b4c802700345a880c517b500365a68001005a03444fa8051009a26840008157097200b41cb80d10026003400a82ff003a2d4428383f102c60e7c035807b00de0c7c46280a700920b0400b82810516090c0fa804b012a02fc04f401780aa005c1e48ca5127e0a4c5a7404d800200b406882ff02ca2d42016c01500022d441c58507132a00b200ac04d00a6005447788cb16a20b1c1f880a6802b014c00a801300ae2d3c5fd405780a6034412b801500262bb400081570c0608540308053002a004c5fd80510c3a014c068800102ae0854301839715da007425c8057127e16a402c8211026a2cc40c2823909c22d9c03d8b5080c3113c11686d70bae2fea02fc5af13b1016602980d10002055c12b8427011227d202bc7eb05522684206405396a2017c054805300b22104000805700a6055c17480510c06000421d843d0ad2259c12281db042a168202cc05911d209b202fc0010c461884177405980020fc41c582170ad20ba202bc0010011014e0008b4f0011014611a8b50809f210c34681ef183901365a88001009a055c5a6404d969a0004026843b087a259c11a82ef12ca25bc2188001148a013c27b8334809f2d3c10a8bbe809b00045a682e88093031c05680bd0eea2cca021cb5315e2022a01fc035003900ce58f8033007e00043aa8af10a7601060038382806700fc00084b904de2bc40ab88e900a200ca01fc755006a020401f8b2115e2321c1318076807f2c7c17b875515e214ec0a1402396a20fd41104017838e005a00ec01d0002008c5a68bff05d1008e5a8801d0002008c17c825880472d440008b4d003a0ba421e843b00462d3419a4023969e008c1c580c8803b00045a98aed159e2d340ab8043003a00fc5a6804116a20fc400082f905c62d4c5678a41001200b40228b4f157223cc18d8971135a2efc143800a808718444548260808300044e18b4c807f2d445a9874b00020bac00381da807b2d6c2f581d680732d6c2f58b58806b02e45a640338c720472018c15d140500be2f5803a8053030c49440218a8e052a00bc1c1045d002e130814f04060bca004c32f041100165c28f570aaa05fa000c2f7006200040028b5315de) (ReplayFast.packedGroup 3 0x6c06980d11bd600746d58049110633640008019000e08dc67681b918be0fdc0058e8d05fe3c242aa8b4d001e055c25c8bad14063d5c00f800d169a006c00c800714ce180c1d28023135a0f2c00480ef01d220ec50c81e3005e008400181e9004a26d2004c00d0032005c0028001000e08dc5a684b902ae006c06a860300220a1c3fa87fb04aa00242bd88bd127e23840d3802700062d4403181e103be0fc409d8966804f0034002801b01aa000400c8007046e15ec45e893f09720bfc0138845183a2a143f2836f06da10241e583de803f0d9c108801f008a00f41768f690066172c3608b5b1e12155476580391dbe)) (q (ReplayFast.packedGroup 1 0x2d3c001800902ae27ba001cb51006200040628007000a0e0a000c003169e2d34000801304c10026006813e800f00340b54005801a0052001c005002e) (ReplayFast.packedGroup 0 0x169a000400189b30061000e0188b4d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a40090000000004000a0000000040000000840a0000824200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a40090000000004000a0000000040000000840a0000824200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a40090000000004000a0000000040000000840a0000824200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 50, 53, 59, 77, 79, 86, 91, 122, 157, 159, 174, 212, 215, 226, 229, 231, 235] 0x8a40090000000004000a0000000040000000840a0000824200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j7.mp hpred)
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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

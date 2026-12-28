import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21a433829) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbcd722e2)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023f4768bd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x149862))) (.fork (.fork (leaf 0x101153) (leaf 0xf3de0258)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239454869)) (.fork (leaf 0xf61dc39853) (leaf 0x142854))) (.fork (.fork (leaf 0x102145) (leaf 0x12589a)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xea1cc2a853)) (.fork (leaf 0x13225c4a889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10ce12266)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ca31452865)) (.fork (leaf 0xfa1b435865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xcbd9031e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e27c4788b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x102159) (leaf 0x1308b0)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ea1d432855) (leaf 0x14585a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe5dc4250)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x14227c4e821) (leaf 0x63e))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x11762726c)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e639c718c3)) (.fork (leaf 0xf61b43582b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xc4581300)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x79072)) (.fork (leaf 0x19226444809) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfb5ef3dc)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023c4688b1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x145683504))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe05b924c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15687c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x11161b434)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xde1ac2782f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x123816)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x106e06262)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021e434859) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12a8a4)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11a804)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x11e635270)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 31 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023846f8d9)) (.fork (leaf 0x1d21e434865) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc0d7a2f2)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x7)) (.fork (leaf 0x18622c41803) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xf7de825a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3345686d)) (.fork (leaf 0x1e61cc31853) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xdd5b324a)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023e440879)) (.fork (leaf 0x1762744d893) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x134838)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de39c71867)) (.fork (leaf 0xe21bc3582f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x122814)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13e25c0f817)) (.fork (leaf 0x12e25449883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x103e00260)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x129822)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3cc728e3)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11a62d26e)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc7d8830e)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x12620c09803)) (.fork (leaf 0x19a2b44688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfedf625e)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3cc71873)) (.fork (leaf 0xea1cc32835) (leaf 0x148689288))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe35bf24e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c578a7)) (.fork (leaf 0x17a2744a81d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xea19431845) (leaf 0x114621440)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021c434851) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x124818)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x720dc1a833)) (.fork (leaf 0x10f195) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x10615d) (leaf 0x109e0c416)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12b8a6)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb7d68236)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12263d272)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21a432829) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11d88a)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x20220438841) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf5de4258)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1e61ec39863) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdc5b124a)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xda1ac32863)) (.fork (leaf 0x1b22644a889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d239c71867)) (.fork (leaf 0xe21b43282d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xcdd94242)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x7a0d40e815)) (.fork (leaf 0x16224446889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x102dfe260)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xf21dc33837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe75c7250)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc6a8d3)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x118629450)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 29 6 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca38c62865)) (.fork (leaf 0xf61bc3582b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xc658523e)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x640a813024043084)) (.fork (leaf 0x19623c45883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfcdf225c)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xfa1d439865) (leaf 0x146685508))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12789e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2744d895) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11361f26a)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x108a0f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd55a3246)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x108e0a264)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23dc738d7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xee5d5254)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xb5d64234)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x139842)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x102169) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xc2d7e23c)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x6704e)) (.fork (leaf 0x13224444809) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12e82c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x144681286))) (.fork (.fork (leaf 0x104147) (leaf 0xdf5b724c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17627c4d893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd619431843) (leaf 0x110619430)) (leaf 0x1be35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ce38c53867)) (.fork (leaf 0xde1ac3382f) (leaf 0x140850))) (.fork (.fork (leaf 0x10813f) (leaf 0xd1d9c244)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1422741081d)) (.fork (leaf 0x16626c49883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x105603262)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1021e43b869) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea5cd252)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb1d5c2b6)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11c63126e)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 16 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 30 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ea3b472865)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xc9d8c240)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1322240c809)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14c868))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xffdf825e)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21d42a835) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xe45c124e)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x115623444)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d239c64869)) (.fork (leaf 0xf61d439853) (leaf 0x13e675282))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xd8daa248)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0xea1942a845)) (.fork (leaf 0x1ae27c4b893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10ae0e41a)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1021f43d85d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf1ddc256)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xb9d6c236)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13a8c4)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 7 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 2 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d21a433829) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbdd742e6)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xf4de2258)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e23b4728ad)) (.fork (leaf 0xee1cc29833) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x105145) (leaf 0xdbdb024a)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x20238440861)) (.fork (leaf 0x1722644b889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1da1b435865) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x121892)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16224447889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1025fd260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf21dc39867) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe65c5388)) (leaf 0x3783f0600bd1682b04e03c))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c6a8d3)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x117e2826c)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 15 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da39471865)) (.fork (leaf 0xf61bc35863) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11f80e)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x610a212422843084)) (.fork (leaf 0x11e23445883) (leaf 0x14b866))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xf21d439865) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x111e1c436)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd45a1246)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1aa25449815) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10760740c)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1021e42c839) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xed5d3254)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb4d62234)) (leaf 0x1161a5)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11f637270)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d21a432829) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11e80c)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x5602c)) (.fork (leaf 0x18624c41803) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf8dea25a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1e61cc29833) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x12689c)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b62744d88b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10fe18268)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfe1bc35867) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd0d9a244)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16625c49883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x131832)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x106a0b) (leaf 0x14685c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe95cb252)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xb0d5a2b2)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11b62f26e)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d2394628a5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x120810)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x18620c21803)) (.fork (leaf 0x15a2744888d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xff5f725e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e638c59873)) (.fork (leaf 0xea1cc2a835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe3dc024e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816010) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x2b5))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x114e22442)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23a473869)) (.fork (leaf 0x1021c428831) (leaf 0x13de74282))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd7da8248)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ae2644b893) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x10a60d418)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x102a03) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf0dda256)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xb8d6a236)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12363f272)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 32, 8, 56, 88] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x116a2b)) (.fork (leaf 0xf21a432849) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbfd782ee)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x5)) (.fork (leaf 0x12622c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12d8aa)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3945686d)) (.fork (leaf 0x1e61ec39853) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdcdb224a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xf61cc35863)) (.fork (leaf 0x17627c4e89b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10e615266)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xe21bc35867) (leaf 0x13766727e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xced96242)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x13a2540e815)) (.fork (leaf 0x16228448889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1035ff260)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xee1cc33837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe7dc8250)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ee3cc6b8d3)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13783e)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da3a472865)) (.fork (leaf 0xf61ac2582b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc758723e)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2444688b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12f82e)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfa1d439835) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2844e81d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x113e2043e)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021c436869) (leaf 0x13be704de))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xd5da4346)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1622b41882d)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x10960b414)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xeedd63aa)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb6d66234)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12163b272)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e6394718c3)) (.fork (leaf 0xde1b43582b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xc357f2fc)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x73066)) (.fork (leaf 0x19224444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xea15422815) (leaf 0xfadee25c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023c4778e9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x110e1a432)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1bc3584f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xd259d338)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2644a893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x105e04406)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1021e43b839) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xeb5cf252)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb2d5e2ba)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1388c0)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1ea39462865)) (.fork (leaf 0xe21b435865) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xcad8e240)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x19222424809)) (.fork (leaf 0x15e2444788b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1005f93f0)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfa1d42a835) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x128820)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba354668c5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x2bd))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1368bc)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23a472869)) (.fork (leaf 0x1e61d439863) (leaf 0x13f677282))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd9dac248)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xde1ac2784b)) (.fork (leaf 0x10d197) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1338b6)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x10ea1b)) (.fork (leaf 0x1021f43a86d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12c828)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xbbd702de)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x125643274)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d21a433849) (leaf 0x126645274))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbd5732e4)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1021fc3783f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf45e1258)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1428d4))) (.fork (.fork (leaf 0x103145) (leaf 0xdb5af24a)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xf61cc2d853)) (.fork (leaf 0x1422644b889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x10ce12422)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xda1ac3282d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x121812)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14224447889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x101dfc260)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ea1d432835) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe65c5250)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ba36c668cb)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11762744c)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e639c718a3)) (.fork (leaf 0xda1ac2582b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc4d82302)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2102202402803004)) (.fork (leaf 0x1922a444809) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfbdf025c)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x145e84286))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe05b9370)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be35c4f897)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x111e1c268)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x123896)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xea1941a825)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x107607262)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3545a875)) (.fork (leaf 0x1021e434839) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xecdd2254)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb4561234)) (leaf 0x3483905a0a814a28842024)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11ee36270)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 31 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023846f8d1)) (.fork (leaf 0x1d21a432849) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x87)) (.fork (leaf 0x14624c41803) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xf85e925a)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e23bc738af)) (.fork (leaf 0x1e61cc31833) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xdd5b3364)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1762744d88b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1348b8)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee39c71867)) (.fork (leaf 0xe21bc3384f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x122894)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x4207c0e81b)) (.fork (leaf 0x16625449883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x103e003fe)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1298a2)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3cc738e3)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11ae2e26e)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ea3a472865)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc8589310)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x14620c11803)) (.fork (leaf 0x19a2344580d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfedf63ea)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e638c69873)) (.fork (leaf 0x1ea1d439865) (leaf 0x148689510))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe35bf37c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x2b3))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x114e2226a)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d239c72869)) (.fork (leaf 0x1021c434831) (leaf 0x13d673282))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x124898)) (leaf 0x10d1b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xea1cc1a833)) (.fork (leaf 0x115195) (leaf 0x151872))) (.fork (.fork (leaf 0x10815d) (leaf 0x10a60d264)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xf61cc3585b) (leaf 0x148860))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf05d9256)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xb8569236)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x122e3e272)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 11 1 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d21c434865) (leaf 0x128649276))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbf57723a)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x20220430841) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12d82a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da394668ad)) (.fork (leaf 0xf61cc29833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdc5b1360)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xea1cc32863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1b43282d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xce595242)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xba1540e815)) (.fork (leaf 0x1a224446889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x102dfe3fa)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x14c691520))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xe75c738c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1be36c6b8d3)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x118e2a26c)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca38c52865)) (.fork (leaf 0xf61ac3182b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc6d8623e)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x160eba572))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfcdf23e2)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1d439855) (leaf 0x144858))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe25bd24e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17a2744d81d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x113e2026a)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021c437869) (leaf 0x13be70280))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xd5da4246)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xde1ac1782b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10960b264)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee5d53a8)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xb6565234)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1398c2)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61bc3686b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x6a054)) (.fork (leaf 0x15224444809) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12e8ac)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1101ef)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdf5b736c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3345688d)) (.fork (leaf 0x1b627c4d893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd619431823) (leaf 0x110e1a268)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1de1bc35867) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd1d9c336)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x14227c1081f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x105e04262)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021e43b859) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xeadce252)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb255d2b8)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x138840)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ea394628a5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x133e604be))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xca58d240)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x15222414809)) (.fork (leaf 0x19a2b44680d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xffdf83ee)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfa1d432835) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe45c1380)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1be27c4b81f) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x13683c)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd95ab248)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xde19c27847)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x133836)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021f43d83d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf25dd256)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xba56d236)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x124e42274)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 7 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be36c6b85f)) (.fork (leaf 0xe21a432849) (leaf 0x13b846))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11d80a)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023fc778df)) (.fork (leaf 0x2022043c841) (leaf 0x159eac292))) (.fork (.fork (leaf 0xba15429845) (leaf 0xf55e3258)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1e61dc39853) (leaf 0x14167b284))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdbdb035e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xd219c32863)) (.fork (leaf 0x1b22644b889) (leaf 0x153876))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10d613424)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0xfa1b43582d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xcd593242)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xde13c1780f)) (.fork (leaf 0x1a224447889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1025fd3f8)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf21dc39837) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe6dc6250)) (leaf 0x10e1bd))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6a8d3)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xda19422825) (leaf 0x11862926c)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ea39471865)) (.fork (leaf 0xde1ac3182b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x11f88e)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2402803004003004)) (.fork (leaf 0x13623445883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfc5f13e0)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee3d479873)) (.fork (leaf 0xf21d439835) (leaf 0x146685286))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe0dba372)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13583a)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xde19c2782f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd4da2246)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xee19c1b827)) (.fork (leaf 0x1aa2744c895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1328b4)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1478de))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeddd4254)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb5563234)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11fe38270)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c728e3)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x5b036)) (.fork (leaf 0x18628c41803) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xf95eb25a)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de39c5786f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x143856))) (.fork (.fork (leaf 0x101147) (leaf 0xdedb624c)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15587a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x110619268)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ce38c63867)) (.fork (leaf 0xde1ac3384f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xd159b244)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1a625c49883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1318b2)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1021e43b875) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe9dcc252)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xb155b2b4)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11be3026e)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 30 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x120890)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x12222408809)) (.fork (leaf 0x19a2b44888d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e634c59873)) (.fork (leaf 0xf21d432835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe3dc037e)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x17e2ec578ab)) (.fork (leaf 0x13e26c4b81f) (leaf 0x2b7))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11562326a)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23a473869)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd85a9248)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x20230440841)) (.fork (leaf 0x1ae27c4c897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10ae0e264)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2023e47b8e9)) (.fork (leaf 0x104a07) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf15db256)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb956b236)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13a844)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21a432829) (leaf 0x12964b276))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc05792f0)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x85)) (.fork (leaf 0x14622c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf75e725a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1e61ec39833) (leaf 0x14267d284))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xdcdb2362)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x1b627c4e89b) (leaf 0x154878))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10e615428)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de39c718c7)) (.fork (leaf 0xe21bc3584f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcf597242)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a22c448889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1035ff3fc)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d239c728e3)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1378be)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc758730c)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x11620c05803)) (.fork (leaf 0x19a2744688b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfe5f525e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0xea1cc32855) (leaf 0x147e88288))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da394568a5)) (.fork (leaf 0x13a2544681d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11462126a)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021c436851) (leaf 0x141852))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd65a5348)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1622bc1882f)) (.fork (leaf 0x10e195) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x10215d) (leaf 0x109e0c264)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12b826)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x11b806)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x121e3c272)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61b43584b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x7506a)) (.fork (leaf 0x15226444809) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xfb5ef25c)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023c4748d1)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x145683286))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3544e895)) (.fork (leaf 0x1b627c4d88b) (leaf 0x185703604))) (.fork (.fork (leaf 0xe619431843) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xd2d9e33a)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xda19416825)) (.fork (leaf 0x1aa2644a893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x106605262)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1021e43a869) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12a824)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb355f2bc)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x11de34270)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 31 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ea39452865)) (.fork (leaf 0xe21b43582d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xcb58f240)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e27c4888f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x130830)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xea1942a835) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1288a0)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x14227c4e899) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x116e2626c)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d239464869)) (.fork (leaf 0x1e61d439853) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x12581a)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xf61ac2d84b)) (.fork (leaf 0x110197) (leaf 0x152874))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x110a1f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x12c8a8)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xbc5712e0)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x125643484)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ffc401892c876b133c48b43a98f560ea21d5c7eb0fca24b217dc2fb05fa09ba12dc25b0f0a0ea63d7828a874f0e8c48e43a58bda208c2e843a38c7626c431a4395820e042414443938e8a1d2413943918122245a12dc78104b61e12178c2f505e209ba1c7c5ed12390e2e17c82f704dd0e261bd8381070f1d0c3ee43859b623702160c2c117e90e0e1608bf286fb0b045f8436f85822fba1b5c2c117d9069e0d38b0886d3069c5834365834e2c121afc1a716050d660d38b0085570aac57d435185562be21a6c2ab15ed0d1e1558af4867b0aac57942ad855a2b7219dc2ad15b50ce61568ad8866f0ab456b4333855a2b52198c00b15990cae1678a7a86530b3c53c4327859e29da192c2cf14e90c8e15e8a5885870b0c52443218586291a163c2c714750b461638a38855f28ac16882af14390c7e1688a1885272444149403b921a00ea18ec463123a0c5e2f58638862b18f42ee861a86270a442b187510ab50b2e603870718110b065f4800117d500e607c803901fd0afe03e80748577186c4cb8618855b2b4414a8ad285572bbc57882a98bde2472153cadf12c22b820d3cafd053a2bfa07acabf157a256454a40ed81da2aa2005c00b15722aa40d3800b059a0b3c55c80f514d629ec546800b059e0af455c80f515762a845518a95151229e41898a68834f29fc4ab8a8081eb2aa4530895114c5002e18a80f5059e29f41668a6f0596297c1618a4f034e0aa415582ad05760a9c0058dbf1b7a277a005c00b13d90a9e15389fa85770afc50242ad8576284a155c2ad14450aa61548a32834f0b0452040f5859e0b3415e82c3058e2a445498a7f150229ec5358a6d14c2296c5248a3b01ea0abc1558a1b143a285c50581a7141103d651580f514490c5616782cd057a2a945538a9506062a3453d8a6d06272964528894d14a50c0e54a8a7f12aa2a02168c2d1140e0a3450442d18556282a167ca71053629ca166c2bd0596297215ec2cd059e0af415782ab145a28bc5138a1b143a285c505819914110b3e1638a3c859b0b0c52542cb85960b1c1608a3e85970b0c52642c7946a000c51b42c394860a4452242c185520af451842a9855a0aa451042ad85760ab450842bb857e0aec50142bf857e0b046de8dbb13b90b0600589ea857f0a9c4fc42bd85520abc50f42a9855a0aa450742ad85760ab450042bb85760af46dd8db913b50af600589e885770a9c4fb42af85520aac50642a9855a0aa44ff42ad855a0abc6dc8db713b10abe00589e6855b0a9c4fa42ab855227f415582ad1b6a36cc4ea42ad8016278a155c2a713e10aa615482ab1b6e36d44eb42ab80162792154c9f3054f24444f7400b921a2782004c009132a002a152c0091326002a151c0091322002a150c009131e002a14fc009130a002a003c00912ee002a002c005127a001a14ec0051276001a14dc0051272001a001c005126e001a000c001126a000a14ac0011266000a148c0011262000a146c001125e000a145c913121e24a2144c911121a249a139c90f12262492137c90d1222248a136c909001509ae480800a84d323e40054267913e002a132c89d0015098e408800a84bf1c5c003425d8e26001a12dc711000d0966387800684af1c2c00342478e12001a11fc6e1000508f636f8002844f1b7400142238bea001a110c5f3000d08762f880068433173c00141f98b96000a0f6c5c9000507a62e3800283ab171400141d18b12001a0e6c587000d072e2c18006838f160400341c38aaa000a0dbc54f000d06d62a680068367152c00341b18a92001a0d7c547000d06a62a18006834f149c00141998a4a000a0cac0070a4600120c8c0070a4200120c7c0070a3e00120c6c0070a3a00120c5c0070a3600120c3c0070a3200120c2c0030a2e00020c0c0030a2a00020bfc0030a2600020bec0030a2200020bdc0030a1e00020bcc0030a1a00020bbc0090a16002a0b7c0090a12002a0b3c0090a0e002a0b2c5030011058627c800882bf1394004415d89c600220adc4e10011056626f800882af1374004415589b200220a9c4d70011054623a8008829f11c4004414d88de00220a5c46d001105262358008828f0e2c0044145871200220a1c387001105061c28008827b0e0c004413b855a001208fc2ab00090476154800482370a9c0024119854a0012089c2a300090446150800481e70a7c00240dd853a0012066c29b0009030e1378000818309b400040bf84d60002053c2690001029613380008147099400040a184c6000204fc25d0011027612d800881370584002409982be001204bc15d000902560ad8004811b0564002408582ae001203bc155000901ce0a9800480e30544002406f829e0012036c11d000101ae08d800080d304640004067814e0012032c0a30009018e050800480c30274002405f8136001202ec0990009016e04b800480b30254002405780e60002028c071000101360368004809701ac002404780ce0012021c063000900f602f800480730174002402f80b60012016c02f000100ae0168000805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x143c49044e7922e04e42734433801210ca1d2c29507490f0614a83c08627168c332831286f31174004837909e21412309c7d913561f8224fc113023e0f4a24dc921093e260c24d444d889a04021f0c82307c102a614d80a88bf3127c4904497892e2482250c4a11241001e00386d88bef000437245f58542228a2f9c869123917c6431891c8bdf001438c45e590be24722f1c867123913fe15284fe84e3000413845d5853e20522e8c29502410e3614f838c8b9f0a742fc45cd852201d2018c28d0061058e14e8162886310c448f4435886a247a2e5c2950ba108161028916840f081c48b42038406245a130c00704c10826104891685ab0b5448c44398872247a2e4c2a512090b7616e89188b8f0b4c48c45c58012242a2dfc8b9124116f646089208b6f22f449045b39176248224cc499124116be148855a8673002428243278c86221c30c42c786720b1c5638abf021e2af2163c5af064e16b41638a9b15060c94299854506420b442a8831f142a250450b45af864e2a5454c82c70b5b29fc0588a808b5732ac2428cac8b171a6c4db869e8b131ad426842b185620adc1374587851e0f1448e4585817202dc13745838c2e088c33083a88b031f5c4e187dc8aff2cfc3228b408afb0e6c13743178c7a0c5a110c3a304421904145457b8f821f144964437923e10dc4bf84348aa3154451444b3896636122b9c4b31b050c9e1938ab28a8b151452a45338a6629922b8c1e112c607922b7c1310136078a2b6ccab0f6232b22aec6d1100e15662de80fa8aaf1fcc26287d90e3a09ca2aac2b905661f622a9cbcf0da22f32295cba116fa2e12231c8ef12390cc636686988653168434c43238d5a1a6a181c46312310b6617d84a2859f0eac3ee42cd8f5a1ea449642bd922e083410442ad88c205a421d42ab8a621cba153c13509b1069e16c891881db0a3429540eb8ea21d3413940bb98b20bbc62d400b854e154c0d382ab05862bb415683290646002c15e82cd059e2b3455e8acf14fe0c0c0758a7f157a02ec52840eb94b229b40768a7f157a03ac53040ed94f629a453c8a8f154203b455a432386462a2419880f515390ca619880f506522a8455b800b159d154e2a18b16854f2cac594855316320a9a2a9c2c315d20d441b4833b8a862c52161c33b0aa60c9c55b82c306522a8a2a9cacb064e2ac45548ac9157e256c55e432785862a7c54e8303058f0abc54242c3855e0c8c54542af864e154c2aa82c3058e154415745558a8a295a2a9c53314cd15465128055144d153e5ed800717b9153660a8005182d152e61182b918491526673880719c913066aa84451aad12ce2608d81096635fa260c4c11241151e6d082a51b450cae6d480091b550ca61918a8f065614cc1668a6a86470ca42a385450645151e2998a688a8b29440448a528a872c2c3028b0c85970b2c48e42018402245a11acb91046a2e4a299ca610126298a294c71d0fe614bc397452785360a22292c9210e9e143a291c5350c3914862f586368a3f1fe43fb892c881734e42058d3a8a3b0aa404982008a3718d411081b7051514663bf89c90f0d088631982210c69145e49088b9139222fa105c20b122d145602c805d03bd127624e89208a27013c1694511837206ec137450f919e205c460450d9256092c10682068a17083c09681e4897312e410981e08a1306ec03a450788860e641e743ad875e0eb4137450392320b644a282dc8a031ce43a0828a89fb1bec3f4874f119e1e0215cc91f0572246227dc785137e1e1a27cc4af072e128a12fc7a704be1e72273c20f04111396100820700e6138e108828889c3090c34d44df9a7221cc69d44dd8516157c1d4878689b7193449644d983be25240f14445888a247a26bc91f086e25f4218405580aa2462112cb91044a2e4a269c65f0cba24b21f4c76907d11346300866d0d35133e1fb82730c021a82266c5970d6a17f4368869c89931c6c13944c58ece1c6c3ec447d8d6a11f2260cd7f1b022352255c6b50d3512163df87b9051511f62fe858d0d9a1a7216bc2d7123110ce404843288f32d145ad4477972208545c944758e0611ce3d389a30f4111c61cb83ec88df12dc0f1446d882224aa235c60108cf17642e844338daa242a217c91f085e2624219431d88c20c72232c42f123d117e48e88ef077e218a22dcd69054235aa22cc5d904e5097e0e6825e88af34e469d887910f60a2a22ac24f0205114e14586f50f11114640283ca889b253c07e43f387e6247a223cc7d192510fe679829f19e9100e6c58402884b260424f4423872e1262202c91908c20b5a151c2a31b29100e1518d92880321b4435892c87c317ec2f683e084af219448e4247848e095c39642238c2e088c30a43ff9232118416c43fd8cc617421fdc63f0c8624b21fcc6250c5a185a151cd8f054636421fbc66f0cda09ca1fac76307e907ee0fd891687eb1d8413943f391220e5c218429385260fc6383891c87df18544d9861287db24840de83ec84bf097c145421b9722086c5c943ed8962127a1f5c6cd0d390fa63b3827285b70b6c48c43e78546139a049c093122d0f9624d892087c714dc320861c87c30a5433585d70ba10f7e46988ba87bb195c32e83a887b717b431943d98e061e721e5c7a513821e8a1e2c8ef0e8e1e721e0c5fb07490efe410882304e50eee47789208773) (ReplayFast.packedGroup 6 0x4cc1ea41d18f1207443c047e58dda17da3ebc03f0f391f1e04780a88e6314dc44887308f8b23bc48e47c384ee09ba3e0ccd50ffa335a3dfcbf70dfa2fe23ddc7a7039a1e723dcc6fb10851ede29d80e08e6b174c2e5411793361cd208acabf157a045408b82888a37172c139428f994632e20d7c18d030e06bc28d403f851e09c201dc03f007505260a4892a836318540d8861a8f6726b430b47959a3a1e4e6988d408f1f1bdc33a82a30cf61dfe19d840306d117fe2fd85ff04e51cce5b78b848afb15f448f47318e6226f4399477b8a6209ca3bbc00104e515a629b8731036e185a296c52d01d906ce39781b30e6d114e12d83a90ad2114a3b8c3a905161bd43c34769923e110c26b4767896a1262156c44305591d9637d88e10f011d8e2bc85ae8e9b113c21d4741889e10f421c473d816602d4137473b840a2594103473984e61ca4076472b8c161a6234fc699136a1a7a297c52f01d91ca6304860704e51c9e30584308e3305ac13747178c06180413947158a6203b2389c56311c21c4a233c60108cd1c4e37d86c28e23206440d82728e1f1bbc2fb470d84de1444090470b90de21c414547098c0a12aa2bec43112d610e2128c3990af90926124825112551b2e36586a90d39067e13b8270833b06740cf82888e0b16642d746ff903a207c139427984ee09e4361c7e90f011a0e2fe86ad0d41184630485a50d311836308860d0d4119ce04180e28ce33454694437d9a0e336c1be466b99623312334c50d194119866438ca08cbb321c64d465b98be31d2165c2cb1891195e61a8c488a9730d46274325864a152a2a7c54f0a9519565cb8baa8ca72e5c5d8464f89662e02326cb6b1701192e5b58b8686670ccc59b4631963e2cda316c3331661176e58f8b308a9315243398d2a8a9315242ed86711a1115262a48d168bb715341be866b19b915362a38669198d151e2a186611965150e286865d19391436286865b191114361b5865718ed0dae1a6865518c10d36165854d18950b2e1658325069a0dac5ff42cb859630da192c4f7064a194c5e144f789ea193c5d644f589aa19345cc44d58966192c5c144b3896618c45b644b3896618b45ae44c192e612b448b84a70a1912ce1ac8543168d0d66199835916650afe148801307160afa199c33d06662c820bac175064511ae30486cd0b3a1a621fec60710360a542f685db07f911a614a881f0cda11aa152c6c3054a1fe444788df120900fe234803e850b1354142429989ee0a6220cc4f508310d0627a8340850313d414042af855e1a0a18fc2af155a0c7c2a38ac4867b0abc19e84c1155d116e22d84b28cf319e4259467d88b619f237bc6790cf91bc669b8d468dd734d46a346e99a6e3512373cd351a891b966878d228dc7343c69046e199a214ca36fcca9197d1b766538cbe8db732a465e46d9994e32f236bcc7d19291b1e62a8c6a8d8b315463646c198ae31b235dc36f18810b065db82c08d672ee416046ab971a2e8a351cb8f17491a4e5b18b768d1b2d945bc400b80162d4a345c00b16a11a0e556833c855f1a0c1578a868d072a0c54d432b9b320caa1b4cd9706550d466cc8d9c8677365c6ce42c385862cea190c2c31671002e161800b16790b1e1908b2285871a0c19d836906a20b1c1618aea8d070c84593468186422c92195cd9b06550a8e6c682a2896735f4259467d9af612ca2b9cd790ae519ee6bb857288b7354c22d46799aa2116a2a8cd4f0aa119d66a685508a8b352c2a246739a2615263388d048a67338c299438399c20e0a21fccdf087e1524676443f887e33ea338c66b0ce233642a48ce88ce310fc67b466b998619a6657866199321976642865b98e6195e62e8655988e15361658c3286df30141b7436598060d921afcc0106bd152e5fe834c85970dac2a5854d17f60b2c605454d8a9a30622a5c54b184d0b065e582c0868f2f241a34553978e0d1a19bcbc5066d153e5e0832486d7194c1b5854f177e154c5e8454f8a9e2f7a329cba90c9f2e54326cb7f0c972da4318cb590c5b2d0c2a1cb2f06b30ccc58e433d95860c7a199c5470a860d6419e8ae315820cca2a1c543161d151e55584c195062a5a168ca1705a10e1650a82d086570e1419585471b4d0cae1958dae870b0e1426085471b4913061958dac88b7116c6b384c11ab9116e22d8d708aa315446b284c11ab5154622d8d6e8a8b15146b184c11ab1151622d8d6c8a6714cc2a48cf08a6710fc67f4383870615246774383887e33f21bec37d0a9233aa1bec43f19f10dbe1b7837d0596304a1bec54d18410dbe2a58c2e86cb0d941b782cb18210dbe2a68c1e86cb152c616435f86be0d941658c0e86cb153460e435f8a9630aa1a6c34d06be0b2c606435f8a9a306a1a6c54b18510b06160834d0aa62f621a6c54f17cd0d1e1c183470aa62f5a1a3c54f17c90cde1be83370aa62f5219bc54f17c50c961b783250aa62f4a192c54f17c10c861908365058e2b9c1a643218a862c4a18fc31f06be0d1c19b8ae4863f150c58842d1864a14cc2a2832105a20c7c2a845099abe0c0c6b043818702246226dc7ad0f52136c1d444e589ca245a09fc29101221422090c29502e204fc090455b8522157c2ad4565852215942ad45218c7a148203ac29100f601d2315c6cd0651148e32085228a1f0a44055809100e9119e14a84668a0b))) (q (ReplayFast.packedGroup 6 0x169c2d285a30da22284139834104020a241ca80930006205424287a50702235448c411d8ba2233445488b9082e000c1e7830f01e6042419f85a70b4a168c0728273005e17f440a8917023a121446c844c84bb04ac3ad82b90ba2077435c825d116a247446f85a507ee1c0c2fb86ef0dfa0f3a46fc75b05721f643f4425d8572162c3ad85a50b460972417c7031239081648b8209129e081213ec0490ab9097614a82730552047448e845f077e09742fb882f04fa0f3a46cc3810f4d235602480fc9143046409d88a107ae2474468825c9193226434148b19162048c2e840738246174403981de918b027c15c815f0eb6049c07985d1082e22c41e788b9061e0cfc2d3810910fd057e093814784760772079c5970fe61f6204fc0f31192027c35682bd00d610d204fc0f30b4a0a542d182730b2e16842d388c50eb61a8436888d5118a1a8436880f30b4a0a542d185970b4e1d6c21a806d02d601ac44c820102be024c04f88d10dfe097448e409f879e0f54187811901360a2440a80030086121404f81470796247246ac8d50dfe047419148d58eb604ac0ef81dd079e0f540af809f061e046404d8289072a051c072802f0206024c48e88ef07b123262d282950b4609cc3ad88b506821c6c19185f70dfa1c3e09583ce86831c0c48e43238e361c3a08ec703123903ce46280f30cce0c8a079c0f30d720774035843481e710d42c589170bfa1a74036809d1132057c10780f311920d04175891881e70a24079811d0a0523163028434828f0e0448c804905ae051c45fc2eb12550cfe33386ad0b150af612181dc83f7227c1ca413d810e13cc27484ef08f612242478421083e106c09e812b0ba102763338917057a083404e81e08287093c48b413d80d204f445888b900d2105c21e88bf07a21fa43ad8017052a0cfc2c088c50fc104f60ef81dd02be01cc04f88d50b2e169c2d0843d1256227409e8143065e0394144802f020207ec07e48d5919205341a048cd8bfa0faa1a0c75b0b020e0448c82d7115a01241a048c99256051c09e832f0512246402482d6918b16942d184c8917f1d6c3568667052a1bf448e858b0b4a168c45ec273077e1c0c38d85f6917301a414481190276105c1e848b1826e245a20cc5970b4e0424073441791a2199c3ad88a91186205c48e434181e60a2219fc91902b6007400d8003070201242e382d705260b9c48e82970682106419f841710f61212456c919034e251416e48a991de2472452c817114723bc46148a182760f5c40b891c80b703f402d80f88ec716941f4425d91de0fd446141b38e6e06cc12e828a8b37166c3b1474d887a1d3244fc1dd011a078244ec10b021a24aa211c921095e108a44dc83906792266368820890a31134070882d8fea0e041a187e087d716841f547c18dfe1c3a3c1c82d0f0514262cb858a863f142418f462d90922cb41688a950c5a11e42bf478f8a121e3a33cc5090cf115263e0885105a21efc42485488dc31f04370437d90a21f041be45458a12151221fc7c1087d1a0642486808a9f1efc2a7435f8f7e0d7a27ac84905a213d45d843658f7e0d9235dc7bf0d750c864248320858f2124163433385a2212419942c390920b0a286c2d10f7e21242868c9a869b21243df82d106990c9616887bf10920c92165c2d110921efc165464f90920b4432744d590920b4426a454385a21efc424854286d70b4442487bf06d631d2448c2d1109218b227bc84905a213da446c2d1109213d45d5433d90920b4419e40f590920b4407a44b390920b442598b868d27002c349468d80161a32334c8490f7e0b4433446f78a121bda22dc50908b519f6284867c8aa314242a846758a1219d2372c8510dc91b8e42886e287071f041c145338f82334c299488590a2342a440c8511a1916462c8859304e521be13987550dda1e0229ac477173d148e29185350c8221ba43fc0e5127e038a43ec783137a1e123aac7550eae09ca439c0af01fd21c630e886f935e185a436c91f08c205cc232486b972208cc5c945c1957e170455e41cb8f5e072c3d1435985a221241ac857f08f121a611d80de90cb021c044878090c31c7442fc7e90fb10386070894901c90796040821103c9217634e86a10b3a0fda42dcc4518d221666268c311871215e42887c11a22311461d8c4d18d231ec6478ca3197233341c18d0d1a3a211c68c8d0b087e332465a8c9f191631e4429cc651862195a423c5091a660abc378867d0cea20fe151867b0806211a345c8731239002e424868b10a62cb40d0883f0015214e190800a8343068458c4851923e34041ce8d0290932b7c09a8ae08a13142448f48479b3e0caa41fc2c7058520ee186830901bd01160228033006120e655f810f1579096612c85e28b3f166c2cf8272906f013c41ac035006120ce2eb8614905b267c3c4425984b21792251c4a50945207e2218430822f045c39b480991de202240ec2e50511205631e85dd062a266c30e4813887a24aa408c63d05150c7e69986f10f1e0abe6a18d251a5903d615780f5063d0e1629d853901bd0b461c2853b05a1203e61c8c4c8087038c02180de83432cfc0d08b40901b136c2ea892c90130ea423983cb0e0215dc14548079a3234b213fc6fd121a09fa114c081045215c23fec33b06d11dfe15185730efd1fde25884a2839b07340e387848fdf) (q (ReplayFast.packedGroup 6 0x21c11d81dd120f25c40ed49058606178a1adc35b06c60d7449549038e3a14b23b3c92107161d9a2cec16d106d0afe12e82be88e311c449045998b321674139479d9232014c1bd85c680cb1e744e2879e80c301840328059015124065a4857e8bef1bb407585f68ec31d841ec48ff90be23f62b68cb491f718f42ef861a912f1be43c1488587520a2c38087a6906b2e441178b928d471a8c5be8b8890671fa43a787e28e7f02c434d46e598b21cfc62d46e3906a0a3401882730a7620ca370c6e10dc914ce29986e486bf14cc3714337866e0d7a190c321169922061618b4e8dcb2204372454d9102347a21fc43f1962332a1b7c37d0f7e0b44424854c86cb0d943df836f1885219e1b28c3e90c70d9461e443f887e22121c1cccf07051c1e181891e85a7246448e886710c6225c38382d28be700842f948f98212097407247c183021f0247bc74f027920de056883691772484467881711750afe00682be8b371d742cd4073882a01ca318c6810c6123c604780fe84af178c3cb825691db23bc2de48e391a616da46fc6670b65236649083ad093123561d68270919323bc48e4393999a0e0a11ec39304e608f43d348c58e9215e41e548b98e8e24822f3c5e70e690e7e1cf83a104dd22de1bd835a870f1fb41c348b381fe250c08048b18dc21b8a454c4df1239228e17487e5125522861ca80e2913720143ee488981fe2514081405980b201740f04879996a217e4428cc9087d20be01080190d3a1b4427286b9811e245a031c0630d711cee0108019122e138c047873a90231fa42aa40678e76245a032c06300ce0782030c06100ca07823ccc64110211ae6033805f03c21ae43cc482d8042007c00c84e30be50456010801f0229204e46d85c88fcb31641768c5a85d3316c62c82e912310bb617689188cd719ac1be47c79a36211a390c72118b51e6634e86d1040d132638e84c88f2b344468c4763970a2e6a358ca951135089633a88810f29086e112821b125517ce1ca87c689c7083c27145f18422245a2d3cd89076a361a282c7590eba09ca262c27307ee168c34c446d8b4211b2255c441102512263f4874f10c21314139446d8eb620142c0442d91de141220fc3810eb61602150c74f10bd09b669c8d3b081611b2134c3bf1145097605580ad04dd01ce209891d051221e4039411d91023472017c2a1085a0474241847b09e6107c017848f0e9e160414a869f0da209b42c5825d0d521adc044886104e616bc3ff879b0f32230c48b82690a3a24b413285e4890b1ac444485c8885b047427987e9098904762d182950b4a09cc38d811d0ec610b4410891c885b17dc417441f916a22dc3f4841b0b4a04741fb871b0bee20ba20dc4c50fb21c741fb4419810e13f21f4c567051500be01782a0868316942d18272854322d445988ab09e611ec24782a10b4616042c5825d010e022443e87910b5d0a8615085a5077e2472150c2950b16097404380890fd22184437427d810e022436140fb81f2254c07d41198b4a0462131c7910f1500be14a802f0ec616942d1811d052a09cc417871b0bed048e181891d11de17ca08ec5a5052a168c13986ec805f00bc2798123052a0fa43f484c507ee230c454402f852a13cc09183e9005e13a4277847b091e22bc13e811d0702160208ec6fd052a0fa408e88d30256021c15e858a823b234c09584d9118e232c34f86d10b1617f419886cf0d92097448b8089023a084c10687e90fba146448c8263125a0a8444e892b061e0e3405e80ff098a024c2b2827284fb123c23d848909e6048c45788d3119e04ac26c88a7052a0fa41e783d10842107c20d809b0b021744154869f0be209f448e82890e0e047c456430f82260b9c144413b8e2e12aa091c4f30e9e218208cc17d02f20c3a04ec053080901b648e85f3136217c2017c4f3013a048c01783f70e9e2182017c12b02460274279802f0e9e0a5423d84890906123c2c0886104e61a7c368811904fa01b4302869b067e08041a082bc8233245c2c5833f023a0af41448089023204ec27e83d08683024c2b2427d9232174419f891709b207c4084827c866b012422641cd839a156a197c91d05ae0b6c18187070bc90c3e35687170d3504f633388d31185048e38d809d09e61d3c3f487d8813b24742d285a3077e0a54139874f0e06027208ec123041e136204fc0490201027638d87e4811b04ac0ee407380060a2a017c47b0912120c2478087027a027c214809d0b4a0a542d182730ec600bc034871b00e61c6c1a087c080e70f3c37e891d077e105a017c5a5052a168c139871b0ec6174403985a5052a168c139871b0b42169c2cb876302120c3c20c8043005e20b4226891680e70474039808d0cce232208ec289023204ec48e83d70e061f0204ec09f0852021c27984e909de11ec2448483091e027419f832f003a006c03481dd03be1ae42c588b7122e16040f885fd0d3a0e5408e855c865f04ac2e8409d813a0cfc0398289066a0cbc48c844f1256162c35c81e1041a245a20bc7030bed0d06381891c861f073c102411d8092246204ec66700e6245c1448335065e2464227892b013a083403481de813f04f404384f309d213bc23d84890906123c04f842d02390976356812b05790476462809f04ba1d6c45882b9052a1ab408e88b100d21ab4333875b052a17f419f868307d6) (ReplayFast.packedGroup 6 0x78a35fc1330d611ace1cb84b10b811ac611d81e48d1b1e844e5879e8abf165c2af412182560482105c4e304150cf631d833d0d6118ee53f80b1150118b65b88b85039917fe4318c508beb12bc1cb842312ea1282112c3930449174e44e844c8b83110c3f745ad8d9e22542e245a9826624222d3c6630cca09ca2cac13103bd0cf619e80f50b822aa22bac7e90f11157e35a869c8aa705c40b982fa8a9f05b40b582fa8a5f165429745498d5e162a294c6670b15133e19b8b9b175d12ce42f8d18895b04a41e7433791020cda1b7c88106dd1256440854e88b322042a943ff91021aca160c88105810d36440834c85972204165436b91020daa1efc8d30f010e762c787f30fc50c7e692891d0a9a34c418f86f11a321e3c68884df1a8107de221843483e307dc0f88570870f0acc230842e868f314c42d432592421d3c1ef426b92421d6c2df415382aa054c1ea4257897e0772123c39d123d073623b8b9a839712b427f414d8f5e071c3d140c39102349448e864b17362ebc19b8c39189a318c63c8c8b193e32d442f854d1a621bc432686550a9e195c32d865d0cd6346c6968d430cea116c15187fd080615cc2a280c19a7a34fc26f8d110ce1018e06082f7002e004417d8c31029a2cb46a4849516aa121c23f848d0ebe325c05280c3000211b455485ad107203d434082c3166a2d844808b5f16ea072c58c82470afe2a543168b71171614ac259888108da16b455480f50d020b0c5aa8b610d1a2cd44808b5f16ea1a8c35986bb0bfa15fc41c87e90c3a311448c8c710b4e15b46408cc1123a349447781d51a2207344698b6709aa2e745da855310c6314436084470db222c40318341074a04d415383d101362e9c48b8b7d175e11dc1088325066e07b461d854b10b615246318c7b18f2323c6458ca3193e32e465a839310be047468c8d31055e34b4378877e80c722042fe8c451232022466084e103ba227c09a83c10912157c48b847700c6194c0f6833718ce30e463d8c4d191e318c6518c791972322c1c98c9f023a32d4698885f0de2095a0e6c88101ea1a041618b5516c21a3459a890116be2dd435186b30d7617f42bf87e90c3a311448c808918e2320466088c310460d0424481cd0ac62d9c48b84e109aa11dc031889f173a194c5da8337068e219c61c8c51189a1b0442d844718f61b6464788b1194632e41c9811d1a621bc40f68c6318f2322c64f8cb510be095e68c82af1a5a19d422d82a30ffa100c2b985451a7a087669c8d3b10f624320f6cc5918b602ec40e41d5919e22920e5c001002e004417d875f0fd218740e588cf114a24720e5c91f08fe0294099850681830bdc48f847f014a13f406081330a0d030617b801700220bec3f4875f000217f430e86bf08fe0bdc00b801105f613f405280c3026a0f3c22283d100021d7c0a685fd12321fa448f821d018611fc05282f7002e004417d84fd026a0f4400080c1017e1d7c24a8487029a17f43f4891f0bae174c0ea81ed054e026c0e5838110061ffc12b863f0c82190c294825a84af15f4364826b122e061c001838700c60a24039811f04ae0c0c48a426b85ee1d7c3f484fd029a247c23f825b114e231c46585ff1259072e27e81350bae0a9c3f485d304d607540bf817b0fba1f841ff863f0c82190c307879904b60ea445388c711961e1c0e5871f101a1b3c26743ff87a2057404d83cf087a110422285fd12320e1c1d48787122e1c9410686170d1e18ec31c80550606171c1bb8458843b0d042c082a10712122440187ff0b5e15d43c8879b0f0a1e1c46988ab118e232c38f872507fe24bc30b86a9125a16a42ff85f5043a01ca35fc9350fd218742fe83410b020a8424485af0f221e143c388c711961c94391892f0c31187620d866d068117fe06180a507a202fc06085a90c6e01542e3890510ea24722d4c893123915f631d863900aa0c0c2e34529918e232c1dc445986fe24aa1c3c3cf088a0f442fe80030a6e185c44b868f010218ec31c828900aa0c0c08f81a6864f18744cd861a8577047c48a426b831a06443b842478a721fa404485610ad6159c2ff82470bfe1fa4467857d11161bec48582bb0a521162123c26b114e231c46588af0ee624cc49a8135079e225c222892f048e1e62135c56b011214e43f489370ad6022429c87e90f5a1eac4858897026a0aec193861d04d61afc2d483b9070d24de3c486f51216225c09a82bb0c3a1c8c2d482a0848f091c3d34935874a2472499c2730b2a122244bc3cf03ba111444b477f9a7e1dfa498c6a90d6e24b2485c63d0c82242c3cc492f8c7e190c1dc4929810203a2493c09507ad225e121861687d30fa412d482d810220b22bec7ab112d0ffe48b848708fe1254031c08100c620b20a6c917091a030c06080bf002e004417d8001092a11fc243814d1232247c0298461083e171a0a6c57d123e0d042d283f712322474029846111de208c1ff85c711ee05341bf83770882180449282a70b960aa41024925842608344954923811e22222adc5750ab5246e12186a0922b246416e8945034d1dfe33a85450efd1a9e35386c90d41244e62c850118b51dfe22d877e92230dec0278031019603f2440cbbd04862eea161c8810586243c59a42c385862d32487cb3f168225bc596490d9a7201cc69d45938b2614ba485c56704b51c1e38384649213)))) (q (q (ReplayFast.packedGroup 6 0xa8e151832a93cf09a42d187dc93cb23bc47b87d9104620841a049e3837e199c24b49e18986234c25049df896212824eeccb50705276e05788b68bdf1b342f749d990ce31421d7c1bd075e0eb417d89ae93af01541d1499b9336244a4e0c7e9138127560e4850e8a371ca428d45b18b621422191c711064609ca4e8c29d0a01268661d8c3113411bce2d285a306821c44324c6f3082d0da626188cf09310cee19d836881af0d8c06b89848c8f191c324892c939f03d42ed49cd98a22726633886a938b12d404381e0932b32d44ca8d4093871dfc64088569383075430e871b0e0613aa4dfcc311341112e61881ed089523fe33088fe93232d9c5b7864b132117566528cb88a3f147c2ea49a18a9613fc622865692870a541a0493d853a0e52446cb6709aa1dfc49b888c8fbf19ac21f87de8aeb1fa42ba893593421e1a488c05501f906ae0d582608bef2e445c9823512690ad605a82b512210afe0098015057d0ffe38d81850bed0d961ff836485830b041b246bb87fe1aea1a8c2c10d750a8e151835086770a8c19d46d7927a1b5a4a0c93d192121ae49e8c8e86430c844a142c38586250a22ccbb508b11f065a58940894f129c49045f58bea24822fdc9190702014c16b4387870e247a20fc37b083d17ce00f85f289d705f43e0424589d60912297c71d0a5d179e2fd85e68c9f21ac48b462d8c5a245a24ac64f092908966518224937b10342078394936b04441ca4959913a256449549b3913a21ca19ac109066914f60e2807b03b914b629e852c935f01ec28749ad896212624d5ccb9192e328a4a5ccb510be153469888470de234644a58d10934f30c44a649a5850e09c24d1c39501f9264e121869a8117024407c407f80fe04fa03cc08b00f12236446849492bb257469c487590ea34ea4b1c8b11972258a4afccb9191a0e4c64f8533196a1b9c42f898b1297137c27a8d411aea257a2e2c8f30b8921ae5be862c906b325c64f47df8a9a0df22b9c3a90e1615cc14544f587ee075219bc4f5066d1e4e4a8865b106a21aa1cfc4b1073e126237cc6e70f251b5636a87de8cab11e43254451831e1142327c64f08ee19522f7c5410c65100e33a84028ae71c0437c85ee89ff31944a544a98da21a82225cc391325100e22d8545054615cc1a884030655091622584a906c6091427f499f913a03f24cdc29d03d90f4e1e984948a4f34e469d8457082a104c2934999849e03e210dc2e9092a086c32a41cd839a245a4cbc41307ad262e2a68d3087a725e432a43cd87a6262c1e649959a620e0c08e407390f601ca4c9cc4d1305264648b84771735263e058869893132ecc22c471f82661c7a4c3cb491281261649281e09307318c4a5498183820714137497f87020d3c3f0495d92ba34ea4bdc47916e1058e09c816292f311e432649778ae6100a435c86b03d925d661d8c4c92e719343bf497198c6252c645496f98b20b9462d480b9016252a4b5cc9f10f1259e5d7833692cb11e45b88b8480f301e42e641e789c6079a4b1c3930dce04744b0cd311a82257e33a883e89ef13dc24a47938f261e3a4aec413082a0a22345cd390d1634ea4adc63d0bbe18624acc24d01f9255e44e888882cb113407d81651139240e29e89028e1f12c438749558d9a0cc44dc869c92a330c41b5494f86c613fa253c4c7094e17e24a6c6570cb52396376841688a3061c1d4857708a1237e49088d311bd229e1ca844c912f248417985f48b8b1b3c2e245438a8615b4335488191ca16f22e8c12b0ba1096612c879890a70c5c145853f044121263808472901b169c2a4431b86120c6c25044fb8752159c27d44dd89ba09ca0eac74703a9202e6228c3b189a214a3efc80b0b8908be5c8822f1725151e09985468947131c25142cb8596196a060c91d1a4a34b4060467b8cf6100a3e3c921094a131c2fc47bf894a12a4495463b8b1e20143ef45478986233c1e7431f914e0c7a061c8a7112e030a1bec8a70f8d0dbe44b863b101a0dba168c8970c762034440837d0f7e0b4442485471989211e453884690af229c44b885686b3203431d83588f1f229c3c7465b912e196a27ac63b101a13d236bc8970dad111e44b8446866718ec199450d912e18ec40688810a190d3631d880d06990b2e31d880d0595193e31d880d0c9d135631d880d09a9150e44b880d0c7622042a148918c76224227bc63b101a13da446c63b101a223207ac63b01e911e640684788d272034349400b901a002c5b18b788cd3225c406863b110219a2151c8a70545100e45384029297225c63c4943901a2d824a0c80d16bd24f644b8c7a9277015422644a1924212844ba8498825304a42e84939826612c41e74137826e17420a4c3d3029205661e7815907a50dae40688970c7631141b5483f914e19f441f493788ee2dea49ac22b1255194e3298336926704ac12b490d8df615d2485c9210e9e238a480c13304ad229e48e8d8711ea362244bcc6f0ebe31c2119cb8b0a55027604e8918845f08cc1178288901b2d540df8b568a6b245c5be8b890a691ff649084af05e612620dfc1bf122d1fbe49084f305e6108a3cfc3d712c60f4a313c4e30ae112ce65a84b28c431b3442e42598c42189c12c4225997208923cdc11d1a611e061d587888e3305b438c477f8caa125210fcb91043e2e4a391cb6708ee2dbc3b1471f8962) (q (ReplayFast.packedGroup 6 0x12c49087470dfa11840f282ab123a23bc2c180530fd2208441183bf06820a441c480568b0709ac336866f07ee132420b42ab8e3a0aaa231c9210b422014419871d0e360fdc40289210e8e118c48e85170b6e0efc2cd87731189139e4958925046e07820dac09503b5058629b81b50c3105160b08144850b1b4448d414586320514142827e8367014c37e87e913e202bc0a180f90cbe024c14e868d00ca1f3c0d94405895203e2180c6b50b1a1a7217fc0a10b8d0b7e20b891c83ef05a40fb4299900a16842c042838e36169a118c605070d079622284388307114c1d4893482ef05cc0f24067888a10d202bc4610b0a02842e3404b80961d0c02b80b11021015e4e3846100a6012c159874305721fa43f0838110da27dc05184b1072e05dc033804b00ae27dc15b80a30902060c4d7891683070e5c1378121122d019e1f2830b04fe0a0418082ff00a2019a02bc04b05660ae43a187e90fc20e044fb84b1072e271c02981770932245c090824f0562014407c404b938e014c23080570fda165c1c485c70142012c1cb8917037a048412e404b8b8e02841f884050e7a1ad41cb8539122e06f4090824f089a03e402d804b01260244144826f09ce04e40b980310bfa0ed40cd843503061a342228582845b172c233813507a9071635682bc82a334e469d840b082227fa02bc05709e61d0c4e3805308c21cf40a880a506161204245827f05020c0417f80ab00a2019a0a8c39708c208b421a846102a2071402985c7014205cc0b8826f135e245a116c39702ee12c44e3805702a207141f2805308c2171c05084e909de10f41e3822d015a02ac3868916845b014c48b844d098e22720e2c1bd122d068e4b9885682c708c4116828882a311844e3805709e61d0c39e8c45174e2aa407a86810586002c54a8839066627f45ba86a318620d443f48cc109d213bc2b68c9709620e5c02981771aea0e041bb897f07121c6c38e80b11a920d0414a815100ae1fa41c485a30e8625fc38d871706820ddc27484ef09620e5c0bb843d02c606f448b416387ca058c263891682c712ac44e824d122e08dc21e8443088a27cc49286ad0bae07141304151886a05cc0b48b1906b22dc45c5852b1312218c62886c102a206f448b415187ca0ed44e881a7123a34940a880f701e2245c4d784c70e6a068c1378c5b16fa09dc633862d19021b5c4b3886b0db230e46518c4d1972260c1c98c8b0a66327c4a541518162014c48b84c708aa27fc0848395029e0544271813102c5092632c82cc838b191430d40578e86271c029817708c22804052830b00ae0294029846106f60b7c13f82490b8d015e39e827f05060a0414c830105fe071402b805114060e5c230837f06ee10e4220843d13fe1f1c48b4a038b8e0a4a500c397096205dc250891693ff2274495824d1111019e48b806708aa042427149fd914e06844c3438d821a0e324fdcd490ce9134e269861693f302842e349d187e20284032826f01260e160e2807486e3020407342ed81c60e141ca89d10e590a161b6828506e109261498281052d018604080608347044c17682ef09c624ac1248289046e068a4e3c397138d27c61f885c6938f27c427982b302ee118448b84650aa612c425040eb938e1d4407584c9055527c63a189f0831308ec0c481dc93ef07040e282b093eb090c35a80de93e320142d0858093470fc40d3499f8d5a169c34d4923837a245a3b1cb6f0ec6259a453c6310afe261a0d1c1a304c105de1cb85fd02ed21d61df84168ec31fa4264897e8cbf0b7c4d143c38262136404d83d4861f229c16fc0cd02260b7a0bbc1770fd20f0c058830f00a61d3c2308917049e1cd432f82b901460adc3f0838101f603f44368091072a04c4386465f88c20c3c0bb8053122e093c1e1873d037a168c2d284b10f8a24741df88f7036e197a39ac1071245197e05883950512113444480030702024c1ec876106810f0e32f830f02ee050c3a7881100a611843f4841b083e119421c869b02e205d439e85c7048602842c2825d038a01ec07e83950786227a32fc7350cbd21b6066811305a906de10781b68e6b12341878177091e245c4d784830e7600bc1588053049e139c2d180b10e9e11843f4873d072a0a2407e845500060e044bf8093099224741ecc7e90b4616943a783bf11de0f641e5861d075217a62f487348e7b033408989148cbf0c3c0bb8143091e120c48b873b09ce00bc3a7881108c2014c3a78581083e17ec2e3811301420a2412e83348b0b118443681e508c9147e43a8d38861f05dc236408b82e605c41378585011507960b8826e836f04c426c4177922e13cc1598461072e05dc2a9846482ef12c41cb81bd09e60acc23087f70946132c21c8441087a0c3c23082b308720f1c21e84650c0a05c44f885a1100a05dc1ba883306b61c6c38e873d07ee02840ba84e105ba13640f281b6861f093c1bd80af00a6267a0dbc20f061d06d632f84d3036a06dc166851e93e7110421e83c7124a13624f8c46508721814220843d078e249426c86670d5a26a22d9c5b713a616ca478c10711e126a634d89a90d411abe35789ef8b2e1a6a4f6cb9b08b1273643189cc86070c0c48f49eb98ce1b5a4f4c6fb1271253e37d872e8f0707b414d8912897712ec1f4422983da08a445146518752194416644bb8dea1e0a195c4bb129d) (ReplayFast.packedGroup 6 0x7d40f040eb89620e5c09a82a7079e083416f40c38bfa118406186ad0d4217841cb888b03ee18a430d40c382ae030c4158825072e118414c8829104e2094258839708c2247440d8435079203ac13e8463122d0a6635081f70c52186a0abc0c302ae205c48e415782ae05a4061882b104a0da41cb8743104e20a413e87e900a612c412182990b461694388891c85331a7c1c487c50da203ec48b81bd053215c21b4c6a10c52186a14cc1f507c9055e0ab84f30ee5055e0618157072e1d0c413882904fa12c423084390792118c48b41578d36168c2d287111239030e445873b018613cc3f4836909d213bc14c805309620e5c230874302ae122c1c7805308c202c421a843d0792136448b82130c5e24921c7c581071210d42fd85c7087a0f2406e84d9046a245a0abc0c309e61fa41b484e909de014c258839708c21d0c1c787df09620e5c14c80c306d20e3c1f284e909de014c23080b1086a10f41e484d902ae227448b81f508a91f7e2c08389086a17ec2e3843d0792037426c8235122d1cfe35a89ee8e13165c384473b83aa247232fc3f10b8d18be44e837708990e3e0de891686d3030c1b4869b05321d0c2d186a10da21cfc0298461071e21243b0862f08cd0e3e1b4869b0cbe245c4d7817700020d041c784668cbf06f448b436981860a645d38aa901ea05a458c88a70d6a2a5441c83591322259c2798b670d020b0c5b98b6f171614ac4c48867188a314442d86930d460d9436086d70ada325c36c8d7506d235240b88173198212c46188c39189a210c240838b190221ac6518cb9072614cc48b8b7d0e7611dc326865f0efe322c32b81b703da327c32d8cb50fbd210e2798c45174e2aa407a81691632229c35a8a9510720d644c88967186230e462686fb0fd20aac5b3868105862dcc5b78b8b0a5626244338c5110b61a4c35183650d821b5c2b68c970db20da41218d49198213a427784b1072e0f9448e84df122e2df423b81b7098e26bc3268d25045205dc32f877f0002250432b8ca30cb6257a3e2c17100a6118434f83890da21f142e347df8cba1f7a3e2c8490ecf02fc12e4369837a245a061c76708c210bc14c83690f8a1a6c42180c28ecf075448e40c3872e15b40b981710ece320464b8b67155203d434082c316e60ab458c88a716de2e2c2958ba71312165c54a883906b226444b388670d261a8c1b28cc108c2311462886c110b61b5c43586d9194632e41c98533087230c41cb856d192e12c42fc8b6708820f2426c8d4902ae245c5be84770996083445180c2909303e42e38051017e05da421c1bd122d1f16230842f09620e5c2a984a1122d0da6230842f02e205cc14c836919822d9c55480f50d020b0c5b98397055a2c644538b6f171614ac35a8ba713122a5441c83591322259c43386930d460d946ba87c5037a245a3e2c767192e32042b68c4518a21b0442d86d710d61b646518cb9072614cc48b8b7d08ee19343bf89a11916327c65a885f1a920c7a018c0ad00610da6230842f09620e5c2a984a1122d0a6614c84f30ee50a661b482990e8e230c3e2429989620e5c230892309321d0c217855305310da61b484f30ee50da61cb846112460da43b98553085d04ee0df813a8ff3111c36c47d7922e06f42638213040d1e764498930846b138c1738924833b05a40ce819a84571674137422597222e4c11a822f04560b9c45f418996ce311462886c1186230e442d8583189a1b5c64086d9010e22c40c486e716321bdc1ac82a30c9a19ec32f82248ee71d0c14c40a78d6e029a386c37f1249197e4c189a112de02ec117877e8cb31d0c46b87ad12191926265837f0671191640c86488af30a442bc87d70b0918b615c87e90fc1036645380d90679118e12184628c27190430c41458f5a05122e4c4cb06f116461f8879c8b1b1dcc3d042df894612aa150c3a910920a2a02bc6ed05bd012e025805705660ae437e858d12420a842d185a50fd21d3c123891d11de21d430e85168b1b012c02b82b9056624843a787e90fc2184c1c0891708fb014c127830f01f6024415843259242199c19240d988fa2a5206ac0d901a9134e4908667078f234c2d9406189c6018414443b191de145a187c1b9024102a604080a881ab03540ed42ff84de144409042ed845a1764426884283671ad40d940578bfa015a0d9c5910d35032e2d0889a814f1fe41d840578196012c02b891d0736091c49088ef0a2e06fc3a385bd0986237c053891708c206dc0d9804b1242032c123891d11de145c337866d019d06ce029825d0b920c3a067c5a1100a033a0a2c7a9075214dc26940cf899220ca065c057122e012c49087470dfa11842c68053049e247447787e90196093c029874708c20dec07d82ff0b8e024c04583f100ce1e843d781b281971cf42e480fb05fe171c04e8093012205dc1f8814500ce10d43d083c70f5e1c340568031089a033c06580c505d917263f48921083e25fc2d285a30e360efc1fb85168b37248433388e28b1b012c49085a1100a20cc38e871b07ee18aa2c1cc39068e314c43586c119461b5c36f896288c7241c15e442d812205da112c94104490ece490874708590ec646585c880af245c02589210e8e1bf423087e908c6014c02b8247014e237c1cd83b10766247412e88ef04d606fc336866f09b213241078417061e0dec30e40578fd2))) (q (ReplayFast.packedGroup 6 0xddc2fb838b1902215c3bf8b7d0c9903c62b783d0812b30c455480f50d020b0c5b38b731632229c5b78b8b0a5620e41ac899108b2218c4b3837f06ee02c42b68c97096227fc0a8809501e2320418283e70426245a078cd11155203d434082c300162dcc35183510b06349202ec5fd072e01e408c814f01621d0c61880eb174e2aa407a868105862d9c5b9846103ee2c644538b6f171614ac4c4886300161a8c1a88435087a352402e80530d3e1b4407d8c970fd21f642b680d5013a03c427484ef0962330441c80c31a221cfc2708a9506b226444b38155026a0edc69c891d1a4a245c04981bd046a15c44e28565190213242c183a51ae9055648b81bd046a13620a7c04b018603ac029805d08c2035407bc231049e245a054c0fb116609340868109072a04c41e783d1015212aa078c46100f210ba06ac2df013901763f4846100f20e5c03380eb155203d434082c300162d9c5b986a3174e12c408c8cc11072014c0618d1100960e041bb837f192e15b43a183890fc2311405885970b4635240fb842f086a1c6c2648a95163213a421e8c310e2e0d6445385f706a22dc44c88b8b0a5611644b38863187231441a386c10dae1b6445880f1012603dc0a78045006214ec02e83d1026a186406a83f10f4a1ebc3d5879881ab1fa4075838908c20e5c08c83810e8607dc03c806700a6012c21a85a30fc213240618cc1174e165c2d28d49085e13a421e8c3101e2024c07b814f006214ec2588c970ada02c45548b1910722a541ac837f06ee17dc07a88a71322259c622868105862d9c5b98b71171614ac22c886318a2344461c834700161a8c1a886c10dae1b64458804500ba0f440988d39122a035439a891681ab0a24172872d122e2df448e81bd079634943b7818904d235d202ec4b11982014c1db815516ce020428a873500be01742478b7b01aa35d4326832d1385055603b8289023e04444564077813201dc0cd414f8962019414a826f130226bc48b406584e200fc2c38065076a0f940de891681e30dfc1bb80b113fe1f5c12789168153103c0ae815b081a0e54054828880f303c403c80eb02e61814258805308c21fa43e2809d0b8e02c405f80dd109205dc4c086d100f6014435088b3048607ea078c0eb06fe0ddc1c0817102e601e41c58c81155203d434082c316ce2dcc0b48b19114e2dbc5c5852b10721c2454a8359132211645d3896710ce002c351836500960e5c3a1856d192e12c408c8cc1018634442308581188a35240588c510d82216c36b886b0db2328c4588cb9072604740aa84e908421234245879f1aea0f0c42b88471a32217c65a8c9f191603c407b805102ee02fc48a814f0bee1dfc3268b7b0e6a112a078c37f06ee054437480f082ab030c688811919820e5c075817302e215b464b8ba7155203d40b48b19114e20e43848a9506b226444b3868105862d9c5b98b6f171614ac22c8867188a314442d800b0d460d9436086d70db222c46a4837f06ee01e41c58c8108c210e421e84410bee0554028817700c635d45be81a282ab0e5c07581190e8611841c0843908820dfc1bb843d0b0202c44ff81970fad03c66928960812b0edc0ae84d880f301e41cb804b0962030c0f28421079e1e7c04a8d4909d213bc0758aa901ea1a041618b6716e605a458c88a716de2e2c29588390e122a541ac899108b22e9c4b3886700161a8c1b287430ada325c30281191982014c6888461188a02742e38c51023e0fc4360885b072a1b5c36c88b102ae02c44c784e10b022184368855d0126047c112814f0ada12c45b3891716fa06f411a80610c9a15c44e2804d05ce1dfc2b28c8104c224ac42b8155082235d4078820882af027408f8053032e08c2078c2a908bd01e6075837707020e5c02584b10186079421083cf0f3e025427484ef0e121d0c08c87e90b021f8405885a30992055c1c083970962024c15680f1012602c41bb838100960e5c0b98605096211841f8803f122a0b744c08079023e053c11b82891256000c48e815507b20f9216ec91504e2047c0bb807900f60a2402380e6855b01941da8917123a06f41e283e482af065c4448157080e0e520f2c3970e861814258811900a611840f2809d0b8e037415680b112a6138434f85810aba1b4421c8917037a023c3fb84a3036e0a2426581f5009a0b9c13084aa855b03ac02581e5013a014c23085c701ba030c0cb823080f305c40b981771302097403c423189620e5c07e839502620f4404d84d9037a245a0f2c0c300960e5c07587e9096211841c0837706fe0e240588439087a11040cb81570126245c48e81bd094226bc1e2803f02ed055e2588397070a22244ff817704e20a1c1ca8131081e0f4208cc46109e610bc1cb84f302ae05d43e985a30232154c258891709422784134891c82af13cc2308157085d058622684a3099622720abc0eb09620dec2798053072e05cc0b8855313b6245c068c0af049e11340de80fb018e03440ab82d881d71dcc2d0846109e611540758175085d03ae27984b1072e168449184990e8e1fdc1da823109c20ab4061804b08c226a434f86cb0d6e1b4c48b81b70996079448e880508a220cc2bc871d09920efc13485e9118e2214001816100c204d407583d106ea0b8408882dc88ab13cc2a9842e871f014c25480fc86d30b5c16fc0dd0b8d0a662c883c482af) (q (ReplayFast.packedGroup 6 0x1b3434f4057888213b4120832a809b04cc0a340478162002449084610b42014c1bd8917049e03e4049891d0b221f441e2404592420efc1d8403b8cda1222004c461001206fc022803b00a601343338917049e02a433286630d5a0e5c0258067054a01643a984c90fd21f643f080b10d2e16941a0838110061cd43768057008e030c11f829d0272067448e8145064615d4257807880b3245c12786650cc6014c1cb846100ca13243a187e900b2245c0df839709e602bc1bd89db0e9a278c1b1816080b31f643f080b107021134061810b021a04e403b819b123a069404286f300b102a61cb84f3015e0dec3a6843b0f8e113422085c9113901663df83d0809b00ec48b8009037e12c40db8397061e093c02984610fd20134068804d0076245c3a180a908c201141cb80670fd2325c00481bf096206dc187824f174e014c05885a30d2e1a4406183810fc207dc264805903d2320430a838b0a7600c2068c3890b8e1d9c061404d8076245c3a180a90fd200240df84b1036e093c0298045072e1184026839708c20024022803b0152245c21784ef0e8613a464b81bf096206dc1278ba700a602c42d181f7086a10f406183770ec201643368c8107ca021c26384e6809b0e2420d80fb01aa0b5c1f2808f03fe0a24026819a818703f406a8394817f04ac26c40a9808a13cc1c3409585de207201dc03b08c211543b9403b80760022032c91709de132c4f14045801211843f480450ea6154c3b9805300ca198c33289170992093c3ec87e101620e044244065808a154c0b881730ee6014c1c58c81192e1d4c5d381690012118425880590b8e02fc12e8849049e245a02ccb19058e0b0c3b98aa901ea229c5ba8b6716de2e2c295800b0d4626241b28839188a15b466087e9037e0e041c487e10162165c6a4871b152a187448b8b7d06b235d41278477036e1c8c326873512ce1dfc0f688671876268436383471282322c22386db1946327c65c8cb50726217c299854d06fa19ac4d3865c808b1fa4004803b00a601143318665122e1324127874300b200240228667037e0e5c27984b1093101663ec87e101620d041c080f9000210b2022c0090076014c3f481bf072e012c23084b10e86011404a839709621fa40df8381071202c448b824f135e06dc0bb89a500b2019204ac0d5013a245c12789af036e03ec0bb8395011e0004144861d05ce013417583e50932132c26381f509d2139c495894904c101661ca805181262222022c37b008900ee01d8772808b014c0b8817309e6276c0688916807712c40df839709e61264336866f019d002602286ad001202c42c540098bfa00ec02286ad01d6014c061839700961184028846100760e5c03387e900121d4c02286ad0232014c1c085810fc2168c0fb871b09921b8c14a85d7071606c430a83150e4a060a028c405071e03bc023839500f2130c2578094808f014c23080d4807712c4023804502ea168c3f480090ea6046423080eb0c0a1ab435086d100a621241c087e10992175c1bf870901860e5c025803b00a21ab4054405188720f5c274805880771184368805310920ddc0b98171071622240288177017e00ec0d34059880e103444e4047808a002423080eb0c0a1ab435086d100a621241bf80c3072e012c02c804502ea168c3f480090ea6046423080eb0c0a1ab435086d100a605cc0b8884907021f8426485d706ee0e2c38480c3009622240288177017e069c01dc16902e60e5c23080a908720f3c27481d903ae038c073836d0a76011c01d8372815305a430284450c52186a04ac39700ce1fa4356874301aa0e5414e807708a614dc3208617088604bc1e6407980ee0f44042806f0335017649383ce8013011435680090162162a004c05d072e030c07584b100f2024c00480530096118406a809501de0e54098807707a1025602e80eb00a603f4127891680b3042c0868059072900262588045054a1ab4075805301860e5c025846102d21814350838f0da2042c08687430b8e03541f88395053a04c402c83cf001213bc19c8445076a05143d0407980a6012c23080fb04aa0354054405d81d601143f486ad0232030c1cb804b08c20e041bb837f0e860e243f080b10b4607dc38d84c90e2e0a542eb86a10da20174049807900960e5c258806502e605dc4c089af122d01e603381b1062a0ea41e5891c80bb12c4029839708c20e14081810b00b20e544d2817704de019c371405982620f3c1e8840f09550116022805d00f2014c1cb846100b2171c21780bf09160974090891680b3011407580530186012c23080d501ed0116075856d00ba325c1bf837707021d4c03c8aa901ea1a04161800b16ce2dcc3518ba709620464660883900a6030c68883970096118403387e90b021f846a481f7085e10d405885970b461c6c58c84e9091a1204245843d18622a5438b88a71aea0d441ac8b6f13222e2c295845912ce218c04a814f008a00c429d8059004225746928b7d0311016602c8243046e18542558163054d016602c8289026203c20a7c05d08c20e5c06180eb023233045d380790ea60e042c08d4903ee10d421784e9087a165c54a85a30ec212346ba8d110ada325c6188aa901ea1a041618b6716e62c644538b6f171614ac41c835913221164431800b0d460d446228c510d82259c61c83470dae1b64458829506fe) (ReplayFast.packedGroup 6 0x1a8c1b286c10dae24643ad847b091e330427484ef123a0efc13481c9002e30c434482a716ce01e448b8b7d0116202c1098793128206246468ca3010a327c36f8cb71976217c1c9854d0a6635240aa8d1b1a661bc406041c9992e2e9c03a8b1901462cb42bf85fd09e61cfc54a862b155220e41ac80e7188a0b1c1618b35130e2dd45b88b8b0a5626244338c5110b6002c35183650d821b5c6608c810ada0754469886b0db6344403c8ca31162202c65c8c8b0726327c08e8cb510be346469982af0de207242b68c97165a15fc41c835901ce202c6458c9f196a217c622891912ba02ec6a480c10cd6197432d8c310cad07266928d2d1a7a154422d82a312ee35242a241b18042007c00c8027922e20b40308285004d05a628681558cd615b20a7c91709c60a2426c806f040903ee33683a481cf053c4b340a38012246200bc087002d020e0048918802f005c3ad847b091e13cc48e87e901061c6c47240838106169438e87d8810717f41fb83c10682267c15e869a80bf245416b8049009e0a24143826e80771ae433386830da2081a019c5970b121cfc3378556804f006402f84e4802f005c013817d0cda19bc37680a2804f005c336875b09e60fdc1a08860802f020c00b817d0302061437681971239005e019858b0486123401d801700fa275448b4017802e097413785fd051a00cc34f86d10eb613cc4cf802704e6160448c8381009e02a42d7877d118623bc48e40a3832e2472041c6b50a1100fe0048918807700cc247802f010617f434d86ad126500ce241848f0b2e02c42d183410e2e172c154802703a60812013c5cb05520a5400b875b091a11ec241848f09d213bc4c68027135e245a013c26f004e090c0e788990d41009e043889f004e09ec01d4027810e078444f8033010e078448b84b9004e043408584e70956101c1eb88cf0df6222c46182ed1239009e10680e701c60094013836709ce12ac0b4891880670e54073803309c6245a01dc3191141005e00b84f3007600042d285a3068200041fb815d123900ee34f866f0075005e13b8017000200543ad848d0906123c279898d12320ac401f88c9123a028c2d285a306821a540ae40a3922e1b3c03686d102aa1ffc051866f0075028e461858b118e1dd449887a104ca14742f2407580ea11ec247804d00ea03ec359898d088624e408d80a308f6123c1e18081051201ec38c80a3003200bc0d881c9056e24620e4c0330266110c11d8193007a00c20d8c07b04dd069e457862a834b0b8449241a38112227a07dc0750146123423d848f01f601d4051847b091e021c0af891902ee0afc048891681f713f4044815f1232245c07d81768337020c43f41978eb622f203ac4f300ea2474469875b0dfa23bc47b882310420d043f484890b020c4c2b1826282ef0ac411540758fd21d6c03a866702ee247203ac98d123201d42aa847b088612b4051848d091e065c051898d08f6110c25689190b3a09bc0488916832f167412e826f00f6173203ac919014611ec4c6819b0b3a01d4137819d1232066c2ce80a300ea09bc14a83410b461694333819709e6132427587970fc1067622184ac80eb02c4246848f072201d20cdc4f30572279448e419791a21bfc461417791a205da0c4c1ed042e228a0bbc75b114905d620f85c682e31ca43154169889e10d20b0c597016221a20acc6c90d9e0b32091c2cd0f01028e48e84f30002056405180a10dfa11ec247898d04ee09d43a789c108861fa430e81690e9e270422189190fd20e0409188ef0fd21d3c09e89e507be208c3e681608247013435983c3011202044328519051222ac3c687af009201cc09185c682d316042d2834113ce208c469804d07860224040851905121ebc00187710bcd058e18185ed0bc905862b1848882bb17b428d415b8476138c030812d09b1056623d815709e61d3c4e0891c82af04cc28340c19a4a346c69680c11a86100a0aac7dd0eda1e9a0a8c243037e1a6a0a7c33d0d022cd44c3864e828f35040a1c675107d04e62fe8814824314e4445861e82330d844ed40fb839226ba07bc091133103c603d804c81df2aa441c889081d7094417f40d58dce322c3c78c9f1329034648c82d512fa0b6a061c7510e2502a604985b901f1027649088ef04d5025e03880970405022e5b3891716fa11dc1a6408596ce245c5be84770a1901e654a8aa91072223203bc7eb1025019e0de891680970cf43408b35130e176c23c899116ce135419b89370ca5011e29b88708013002402387431021011e00482b3056e1684029804b072e24843a789170c5a093c1c0804704a1012e00482b30b421d0c316838108fa245a023c09101f500260048921008e24743a384d2808f002423080470096014c0338143123a2484477874f10c21fa420f841b0b8e03ec2d9804507e2024c2c685ae80cf16942d18009124224741df804507ee1c0c1ff404b8ee6011e02380091242050c1bd805301f62474477874708c20ecc05780fd021a012c061806708c20024490804702860dec02980fb0126247414c874711de16443d087af015e030c04e829d0a020ea43e7873080cf04c448b8091041e019c123839904a2145c2de808b056a06fc26181e280cf04c405780570f3e056421c840909e22562032c4c9073901660db8060808f002449080470cde19b40674047808e))))) (q (q (q (ReplayFast.packedGroup 6 0x58c07b83810012231c465815d0bda181c03681350bca099449783d10772105436489d702bd0806482850282bf04044da85c6810b09bc0318084829f021c25a81c102bd04f61d0870e81ef130c1e640158b4a053c16884930ada325c64083e70d020b0c2d088391552165c54a8333005e2dd43a388ef052216941df813d16ce14d400586a3122e2df4391845906ca11dc00a800d130201ec287847f091e2c641ac864d0ca6219c20184470db206dc0a782fd198202c468888b106720e0448c8c45085a0cd44358ca319720e4c08e80f7165a15fc1da820105220efc118420190160d0464580fb193e0a9c65a821110be07b44ae8d19174e1ba46998c311a92080219cc015001a1d1c4c0807b122e143c0a782fd0fd21f82168c7470c8a13d2100c2d1018103de02980f6829f2464148814f0bda13220a7c14f08d213220a7c0b111de123424985a10b4a245c14887cd0f92132400a800d0e8e0a441df813d130201ec287847f0bfa121c048866d01f604d423186a10da208040a78015001a1d1c14883bf027a260403d850f08fe121c24880910f5e053411e851901f61bf409a82a707a214f41e781eb0482247c0a5888906720caa0a7c015001a1d1c09e898100f6143c23f84870922024433685e701f6221409a82a7000614f410881eb029e0904444822d021a247c21e892506730dfc22e8338892701f448b448f802a00344c080f0891b005c48f43ab87560ee43f0448b8cc223f2094c719025106c60c2866d0362230a241c2b905620a541188272845b08b4240c11b079d010614483950082113223ec1bd0fed11ee00b84d288eb1af400343f58e8a11d2127c18507ea093a23cc8050fc1117e222873684af021c12b445589fe311432b44538476142a225c2510ed10c96490832513a6242a21dc3bf124110d615f88ef0455085610a8916885b31142164285923e24841cb8284880f110c203442f880630c4431442d90ce314442d41479a62051a212c12d066d0416084804902090b8e17181a481d3042401b80e8884314643c286fd0a8d1066083892882e30fdc0b84411965a15fc1f4440d8a6a26221f2c49d131a0f92203c39705bd101602a82d688071b046228c5087ff0cf42ed41cd839a259a1f4cb35130d0f9e07a833d1552163c54a43df902e02721ecc2bf123a221431e83a287af022420c43cd91de1d1c46143c5849626ca1e1c7430f110f065c48b9e876b2d9c23b84f687631fb42b585b485ff0bfc490439f88ba0e7a191c27309920c8a032c80500c90e962ef8120873f132c19c439d923231140f686c687372484336809c87331f6c4e587d880e301c40c94391898612c40e7438f8a7218521c3c275134909263a3874b05a904de1ee8248811b12c40464125824a04da1c2c30303ed0df613d899686eb027448e4373826a04cc1f7436d8322061c0c784c3096212fc1f4874712410d9e26184b10e9e073a1b1c17909920bb21a6c53f0c820e8a1a3c04f12310cde0de84d8865b02243aa85ae865726f444e43238a0a009a190c3bf013904a6137825102510c563f4894e861f02bc07042f9837e0be217fc8ef03f626ec2df42f9892616fa177c4f305660b72176c6030e290b9615f8471122d0b863a1880311e61e8a16fc6fd13d10b76179811883370e540cd828885ab26b449042bf91ea247215ec477122d0ad629c86b50b690ab613985410e710aa600b84f8836305ec0d8429986422cfc16182c7163225b45a040d786ba035a02fc05f123108b6300822c850b277c490415d82f60572138c7fb0975098e1cf892084ab161448f424f830221d2013c819004d0936159862c847f22542e242318e8a2392115c921084a125a112c8c1124101f617c807c81f7181c07d40a98da202a2053c88f014d082e1cd830e84130e0432f4207837626ba101c2b70b3907fe0be83fe83f723b449041f7923e11944b4843883d30fdc13441e5870632d42b641e38f320e8a0ecc81711d9075e46b88db1259074e35a83ea839f16cc49041c991de1e9a021c04300b1055e25f827702ad06c648e85ed02ba20c42f14189826612fc483890082eb041c3394155837a24940f140e78d3a26e434c40bb837e199c285891681471ad42fe85228117082c48b408591aa09ba03ec07d13a901d66b9891d0a9a0ecc3ca8846807724641c08503128e0b6a017c9870afd009e3778416802f009c48e80170cda19bc45a875b068213244724027802e1d6c279841b0fd1005e48c85fd091a11ec241848f09d213bc4c6862b004e005c14885a3067e138448b81b1005e0ac401d8c97174e01d458c80a3165a15fc2fe84f30e7e2a543158aa910720d640738c45058e0b0c59a898716ea2dc45c5852b1312219c628885b004e005c2d1833f00f2202c4a08ca316ce245c23b891916fa25446468c9f1976002c35183650d821b5c36f8cc1072614cc05d8c31010a055465b885f0a9a346c69986f11a92030201dc14f00760974137804f0116013c214844f0062107c226810d018a2612045c0231232107c0ba80dd00bd00ee48c82751349009e279875b0b4a218200bc483091e005c01385f10075009e010801f003217f423d8483091e009a00bcc97174e01d458c80a3165a15fc2fe84f30e7e2a543158aa910720d640738c45058e0b0c59a898716ea2dc45c5852b1312219c628885b0016) (q (ReplayFast.packedGroup 6 0x8020a1cba702da1ab45b3817316320b1c2088b6f0afe2cb435a8a9507fe1034305862b00f230ec14a853513120bd40b182f908de00ac0148d491ae618ac6408d1109aa12ec256810718763114626880b065a320468884d50c5635cc256810912ba349437381431a8234c4245811c897732041a784ba86eb091c1ba44d5987631144058c4d19160cb465286df06be15b465c44bb992e33042b68856891718ac41c8aa9174e202c6458ca50ada245c65c847707062df44a8848a895b113448b44a98402168c34d449d869a0a82116c5a112a9004e48f8013001e05ac11644998d5a118a056c0ad0081125e010801f0032090c356806085a330e4168405380aa014a24ac839152a2aa45d3857f16322df424a41398d5a04e2249cc3b0a9506d622189388137026c0da41ed83da2462237c46f064112462bf89cf12f112361078594890b03dc07844838afe25e223fc33308df3114626446986f60cd222fc561021e0ad222cc6cd0bfa214a225c7f30c7506ce0bf81810cde06ca216c1bf0da21a6212fc25f130e1f0448783fe882f000c294440d8caa133c160840388ee0dfa1f8c987034203d21f3c7e70fc50f9625f890887c3222c3dc40d981ea0364554405380a618ca1efc7ad0c8e1942175c6090bdd06960d282eb09c508d64c4842e834b069411a43cd8af61e621e0c3a90d190ed648c82b10a2609ba1d0c28d133d085610a85ce86ff2dec4bc4363925624942374359970a27b21a3cba7163215fc16383e9036103d607a89870f82243c4e7433d829a10420b1c69302c506c613482950d4614d40d8433398d221aa196cc6912810c8663486d685f3219c20142f590ce314a170c86308050b464318c5285872e7422c42c1973a259a14cc29916e50aee14c8b7480170a6400542ad85862dca14ac2c316e909a6161800a84cf0d64325426586b22dc212fc33d0c61093e19e868081eb03d431840db888a0c0c21c40d781b6035a11ec179065908b6225891e84030c8449041e98b320ab20aec18502b907662fe86c90d521a920e4c1d91241071e1ef8920838b2374242417b82f60d8a05bc7490ab501ce05b807282fb05f4127415f87ca24820a0c24705f1040e3a28644805f2e9c19e86810586040c0178140804f1c6c3ac8026828305040af41638d46058a0afc2c102be26220d8c9890581058e20682c082bf2dd429a4155922e2df423b86aa829b03d4340414b922e2df423b83c08283002c5ba86a282072aa441c833281ef130c258822481bb114415040858c0e0cc203fc7f30b2e0e62039c2f500fd000e2d08002802b17b4234400391de247c00b891901ba00540a080030162245c3ad80730b4616941df829b0f5e23dc25881bd036e1fa407b8103010a233c168878b0f9a0532042c0b111de005448f80dd1232050400185a30b4a0efc25883970fd203dc2fe87af002e1d6c039827b010a1f343dd823d07960fc4381866d02ba17b40498135045a0f441a382ba820717f41df80870eb60e54144833500920e043f0823d07961c6c336815d012604d408181c5095102161df8397082e1f8413983f707020a540ae85ed026a0f442098111120a021207bc0b111de005448f80dd1232050448b80030b4616941df88f7096206f40db87af072e00243ad829b03a21e1c45788cb118e233c0e3814d0f420b841c087ff0f9a0fc4381833507f617f4139828902ba17b409a857d045a1b2422f83b9012a099c10040738fa21f2c16e87af00db05343c34003829617f42d285a3077e1d6c48b80dd123e0e5c48c8017002a23bc0af8441088a10f40cb8185052a19b40ae85ed07c217a423483a101ee04d419b806d042217b42fe8919016201cc1e881550e02212c3cc828b000614dc271861704ea1a3c12a863882ab24640b1873d0512000c0aa833480db2414036826507e201244a2891509c6044c042415f8b4a168c1df875b122e037448f88ef02be0614264841682bf0efc1cb801704e60fdc0ae85ed07c211a407b8135066e0f541088073120a10e20aac38104bd052e2d285a30eb6245c48f83971232005c00a88ef08860e140a5871909ad052e22183bf072e000413983f702ba17b40d8826901ee04d42f1850707aa09d403988d30032138c19b41418b4a0ae4158824f128503763ad80dd0b4616941df86fd123e0e5c48c80150162057c15881410b4616943ad81e8828307241e583f10e06024c1a083f70e5205742f680f7026a21041e883cf029611041f08347122a02140a0837f0656222436886a10486055448b43478882052c181846108ba0cac44486d10c72183c350426587e224644d185c702821c320f4c6ed0ede07a20afc5a30b4a0efc14a83410e0607fa06ec5a30b4a0efc48f8919002a120c0af878d0b4616941df88ef01ba058c1a081fe81bb057c3c682650702245c2d185a5077e1bf406e8295068207fa06ec5a30b4a0efc48f801501620214137834705ae113406e839503fe0e862d185a5077e0d041fb83e101ee0ce60de81b684cb168c2d2875b00020fdc134876e810b24642e3804f0109057e1c085a30b4a0efc3ad86fd123e0e5c48c801511de02c40af85a30b4a0efc38181fe82bf0d041fb829504d203dc158883d02be0fc40ae85ed122e04d419a83d107c20cdc2718413023e08020afc75b0f42024c41e8919052a0ac437e83971232) (ReplayFast.packedGroup 6 0xf0a0b8c74308f105b622a8c8a828f2cd41f8412d910e185a08fc07d02ed03ee333892081f3260c19640f3828609945c240e593b2122a05bcc39016d03564bd865481832dbc1ac40b785ea11fa03ac91f072e207a038c9771a92151202dc81b08cd01060968070805b245c5be847707a500ae2798896804b01d405b84af005600a4016860b0fd2035406084ef09e613a42148773123200942cb873f099a0e2407281bf122e016c16b8369034a01040438594804b245c5be816d02e62c6416384110c162cb40e9831100ea035406084f30ee601e44058c970ada33046888d75174e0a5429a898900161a8c1b282f9188a276461d846f0db222c46a48c4d065a328c65c8393023a211c68c885f196a327c6468839152a2aa448c842909d213bc3a187e9123a15fc0158029004a00b4146847712a22d9c3568139054a03942d180f9030a1c6c3b08851066a041c4ae80f281f30d042d385d70d421a9c19383e30da21b3c32184db01f21f341e580930fae222444e87e51862253207cc7430fc225fc1d58209015223a41e040f38dd234940a340e58c160e6438d83a081ab02dc48e8075005600a4012828d0c16000c25d833f032e13441fb89171232090c315869f037a20ec4e286d1055207d420f80f881831d0c3f48075016e12bc64b8ba702da05cc58c82c708220a5429a8989165a002c35183650c16074c18882f9123a0e5c0158029004a00b4008800f051a246406086b50b2e14e439f855f119a06fc36889170ffa108c1158435071203cc186844d00b603e438d845f076207d4139848d03be08640fc804106e60b4c222837c81830354060807881ab30ec2b68d11123231144ec82dd101633042378c4d0db20cb44588ca319720e4c08e8d491aea0e5c48b85f506360c3447c80e5020e257437c8d2481830c643b940b7922e34442b68c9719022e9c0b6817316320b1c20882950a6a2624596800b0d460d94305828d00ea10bc22386d9188a24640e9831113b2122c6518cb906be1d0c3f4857f005600a401680d51a2215b464b8c81174e05b40b98b19058e104414a853513122cb400586a306ca182c1468075123a10bc22386d9188a24640e9831113b2122c6518cb906be0e5c2bf802b005200b400188ef067e35245b38b7d096211dc0de89790efe202c6458c9f196a0e0c08e8197152a06dc2688243092e07b425d83f70d3e03ec05b862b02fe087455486e9083e20e425680a900820b2c11e83690cba15c4227845d087e084c44e8d2500ae34c46608c310a86030207dc919051a0efc0b8827301f617b420f8135065e010408f83d081ab35d406a84f3085233043b98d4910ae01e42cb84cd01e60e245be871b00b60da4406804116ce087c1e940d5974e05b40b98b19058e104414a85351312182c48e8c45165a074c18889d91902002c3518365085e111c48c87e91a2215fc0158029063e1b44366840b0d6a165c29c8389089a016c6a483b101aa08742e183ec881705cc18f86cd1a2215b464b8c81174e05b458c82c708220a5429a8989165a002c35183650c1610bc22386d9188a074c18889d90916328c65c835f005600a403c8d4908150f4608983d089771c6c25d44d18d3613441fb866f099212ee376817c832f1ad4284858903660fdc37681968763043c1d8431f8c1605b40b98075123a1d0c6408d11005600942af84bb08a2352418f44bb82da182c2af8d110ada325c6408ba702e62c641638411052a14d44c48b2d00161a8c1b2842f088e1b6462281d3062227642458ca319720d7c015802900f2352420544a989620162205cd11188a24642458ca31972202c6458c9f196a0e0c08e8d7510ae33041bd8469089a041c4ae86f91a49074e1ff89cf152a074c55443ed8ace0ad206acb6701a90c7e2b68ba716320b1c20882950a6a2624596800b0d460d942178447192e1b641cb83ed057e132c23b84b109421d0c6228d750afe2a541ff831113b2122c6518cb906be0c7c65a8c9f1916202c03c877f069a0a8409c8b6716fa25e218fcd250706047418f86f910be34e4205821d1982020402b83450656039206acc45091635d448b8b7d192e11dc4bc856d194634943bf8cb91016135406a4495939e1b34554448b90b20cca206c4770ec50c462bf897b06210dc644986388633225c48b4311974e245c5be8b85028711dc2674079892a245a03ac28d0c1601d403c84a91239011e44588fb0f32011c145407992420a341fb891d10421c6c1184075851a01d449083f70cda19bc49086ed032e247203ac4bb004a00ac121816d0d6a1ab40b9860b0c560dc45d38b19058e104414a8b670a6a26240b18b6f0afe2cb454a83ff081a0be403c8c3b05ea11bc688848b123231140a18c4d010e12fc19689f518620d846608311063232ac36d88b1188a0dd464b8ca319720e4c03a885f196a327c646894d03da04c404d83d0897724843a788bb1239122e5d3816d0d5a2d9c0b98b19058e10445b7857f165a1ad454a83ff081a182c3158079187626fa03acd4900e90dc60838370828705b40b989210c1600ac014828d028624746a4848b0976107a245cb19165a2e9c2bf86ad16ce1ad454a862b00f20b1c2088b6f07fe103414a8535131230ec17a816305f211bc25681070212257461d8c45189a202c1968c811a2213546b98d250df2122c08e44bb8b46))) (q (ReplayFast.packedGroup 6 0x1b940ac84070ae906ae001833e82870e5c36889190922247436682b309e60dec0578319048a13940fb80750e6a276c227835d03a61c641c382890286000c19f4143894212943df889d0472085c0d5410f9a4a079c152856d19020df43668aa9029a2e9c19e81b1165a0aec4c4814305f21fe448e86ad078e24644db831303ce1d0c1be86cf0d921ab44db82a5026e15d4376856d19021b34554814d174e0cf40d88b2d057626240a182f90ff224741e381231a222464368837b015e0c6439a895d04ca1fa42cb856b101a0ad4297810f12210c4e660807f00a2311403c80e509c20e0a132c07909c2327c0c2828f03333114072418586be137a091c1e70e861fa448e837d0d9e1b244db83fd004e061432c80c30df623841a0832309920f0c091852d04ca0ea444988830bd618dc0cc831483cf325c48c8313082630c41778c45123a26dc03f81e700060cfa0f3ca95082a2e9c1be8b2d0d9a2aa419e82bb13122df426b81cd13b2203c07c8023003608ec099808703cd10566928cc11a2215b45d3837d165a1b34554833d0576262462289b700fe2a545be84d7039a27640a681b1085e0b2c15280518a3e1b3c36486cd0da20564028441392320bbc66083131a2215b45d3837d165a1b34554833d05762624622814313b205340d8842f123a1ab41e386cf0d9226dc368807f054a01e409b897500a20b3c1658d24859f30c419640518e8634e469d851f082621dc20a83b9072a0b3c1e580b100a113466558cad0b561ed43de84d50a6e223c096444990b21122165c28f07261e6c22f82a905460b2c37388b110b20b0a189c91d07fa009c1a0891905de1fa43a186fb11c20e642c084c906261e44268449189de11743244283965a124203fc07f0d5e1c7414143c18596201c1e044e589e6153c03a43c1878213920a2c2430289088605b84f8831b06340c381070e6a1134368822089f3203c14789710726327c27c44eb86ea13aa27ec9dd192e327a27cc87909f9137e37389dd09f105b60b685d5072614cc26f837f070513f6299898b063613aa27cc79b09d70b4c2754321931613e2038c32100e113ee43c84f988be201c1908d3d00e301c415144eb88be139615482a286770d641ba82d306760aa42378d25100d137e14783930f361bac16982a305521a2c22f416580aa059220bc0b10b2e21fa1e3c667082e0f1a157cc9f0706137c15744e19862122a0e9c9d50122074a1d3c641074d0376366834d08f2037224ec5fd0d9a127208cc2f10231124658c8490899b1d0c228414396fa245c266814289ab14dc32087b309a9136e4e782c0875720141d544d795520cf459680ef0afe259226ac5370c2513463f485630f15086e07c821b06590e36173838c820b07d408244cd867a2cb458c857f139e259225dc56d0ba90f1e490874f078d12ce1e7832a8927094438c8124836f08bc0db443391d610ca211c45f08de0dfc403431f9a7a0dfc18f4383993e0c441c9853310f20c6c4c5838286ff22a4688400b8532002a160c0d502860dfc160422f8046006c11743e1851e15b20ebc1d707c108fe401823e81730dec05c8422891b253421f448b892605b2241c56d046511fe692880688f314844ce83168707117c165838288d3201c23743c19a7a11a2161cc970619093e06a82c28343093c0d083c0828f0cf40a6814688df350c4fd44699a861542165cd410595117e6a089fa88b7346c69642f598760bd2169cd4905a50b8e6a482e28643352433c430d86420c3222ac9eb0db1112619086d884670c8436d4219843208ca196c4550659111e22a8c8c887f260c6464435848e10c21fdc2430d350fc61f8892087cf0fec49041218d6a0482172c8ef05c90e961f3892084e3028c35a85fd074a09c21e6c63f0c860f32211c04f0151089649088ef102e233c3a38224883f21e42b6440b906a0c42201c9030515048631e85df0bfa04821d2c63d07490f761ee82cc87f713cc1cb84a0879f11241e783d50236102414443f187ee011210fcb671632087c15e84ce855f2484688891f1a9213cc1578cc10965088602a822087db1324118412d87f604b449643e7918e22021efc5610ee104565b3894d0046006c0f6822f02290dae4e4848b0046006c11784ce822b04541b543d389f60a2a161c9ed08060b0a1e8c5fd0abd09c61d482708783093c20842bb857614d21d8caa91072087a0c1c743030506860d0825e8757167c2c043a18cba0cba1bec91f12320022157cd11055d04de09b888705990c660578468855f0c64157867505520df415141a183420fa21c1c2a90545051636886a0826f05142ee8137064d0df622d83758dd634921accd1906310cbe65a843e863f19c469f431b8a9a1ba208ec11d0dd10c6608e8d328623329465d430d99461b72134c2690d45002e00586a285c735cc37b42d79ae619ea169cd750ded0b2e6ba867c855335d433d428d87021b442ac4267811216ba132c7a907bd08f60bf823c84570e5c1ba41a585c606920aec17f02b900ae0158920843f0864133417b8b4a05ea10cc25f04c903ce5548b1901ea2a5407941e7837a12c40f341f98ffe0f9a0efc4470db5074e06380fe82e31fa40b84155801605520e2ca9501dd06de241877e8047008c01081ec8317061c0c58912832f06440ca89128037006400d81ec830b1fc40e241738fd2) (q (ReplayFast.packedGroup 6 0x24741448201053a1824481877081bf110c09780df098612cc1ea40df839e247205dc0b3035213b427883490336248405780bb07ae024411580df0212038428486b481bf02641b3891c80cb1684382808500c902662e08133088608ec20c8289079e0264195819301c2182c39f40bb847624843ad80df02c2152428480bb098604cc23140bb839e2472059c1a9069e0d541a4819b12421d6c05781bf0cce19b4337823b040e049c05d819b03520d241aa834f03762484057875b037e199c336866f040e049c1eb80b3098605ac48c40b39242021c3f483d701220224337866d0eb602bc43785a50c12240c05981c704b502ee07480bb0512024446781111239071e49e80e083772484333823b0cde19b40df875b015e14ec01b81bb0112021c1eb80c50122033c3f48059089a130c02a827d10de1694490866d0cde13243ad891d0e72089c0fd41bb9242199c10380af0eb606fc336866f024e04cc01b823b0176077414484c30122044448e41278476132408386b1010210640718127082e14ec01a87f304de1f8c000880512761ce2059c9210cde19b433381bf012208ec3ad85970fda24640b580b309860db41448627123a07ec432829d077e1bd420141a9923a245c0cd89210eb605944778919014a04641d9816b088603c20b5c667047619bc33681bf01220164059411992420294333823b0cde19b40df820311de1d6c0b2816b0232149404880b300b2130c07b8821077e0d0435f860b0476189c1448089053a1fa4481825a8167033c18c40a584060dec49088ef0eb602bc0b2826b0b6e071c12388231042130c0fb87690682110c2fe844f08ba1cac4c9862b0da20c642cd85470e6a015c05985c109c60164144832b013214442078261014a0d6a0cdc10f122e13cc0b280af0336031c4ed8918834f1e7422c40c78e86001c0de823b09e605943fa8343072e110c23e84b10e3e0134203872703de07d40638865034e03fa0cdc207037a13cc48c820304c505961598918825306fc0de81ce822306a44904091923a02440e681c91231024622181330236127c059892109860d9c3a1866d0cde132448c82b3039202443cf811103f60efc1bd85a505b6015417640f1886a03da048c9190476046c49080b30e86134c1b381bf0fd2130c37e88650ae209d4337866d096e110c0488719025207c40f581f306f207ec15984c900ae208421a843703360d3c22789b28167110c09984810b81024648e81c9039a046c490875b09a624740e481cd023624843ad88ef016606ec14884430566015c0788391096e03dc3f4866d077e208426480cf0b4a0e24048820706aa14c421c8739089e05920e6c247072e094449081bb11de1d6c17f848483930acc012883680db0ea4036828a836315c40ed84c3037e16da0d5c895086506a63ad81c883470da41ca419d837a245a0cdc77b03d106463d488010795045625889cf16ce245c5be802d067204520c7c70b0f320a2c2f58214831b266c0f687af03a21e1c26181a2830703540a140c1922e11dc5be8b67029a0ab40a580c082ef1ca4216415981ea2cb42bf84da818303d40604143857a27b209ccb67029a0ab419e8535165a2c642bf89cf049d038e040810701c504de1ff89cf152a0c04554411f8962123a08dc6b3023606d2038c45b08de0c7c038411d810e090425e81e081cf063c0c883d281870e5c16a407f89620f9a03ec79b078101463cd84fa805f11fc2374007922e001c48f40138d9a17f419440078bfa0144003807d072e004c07385a50e36169c221811e802701f43f480130e861f841c08d250ee601fc54a802f06fa2cb4554833d00a2039c2d280b1123a030c48c81ab188a3304688856d19022e9c64b86830b4e2df415d823109ae26240e6842f01ca1fe414788b107261e6c08e84ea823f1d0c35082df023e1a1c3614013800e24641cb84f3015e0acc1bd8245021e004c1c281f7116e113c1ae837d00a2001c48e891901e60e5c073822d0b46169400184a1094a1efc44e824b089a074c02a817707b61dda061c07d018604dc30486070646247209bc07d00a21d0c3f48765023f19fc34286a0821f0d4c272407d80fa17f2079c253073d01f603e80071232080c1d6810f00a201fc073822d0162168c2d2891d000603cc257813707020cd409c81bf0b4e000408f871902520674092827b03360a24183873503fa057a09cc0510d0504de02880e70b46169408781370cc6141426487e10fd104de0288682821f0bbc48c40f387fa0c8a003c37d00a203cc48e823f0e861fa42fe86ad0d42198c09c80e7054a0d043768575030604dc1f18641074e19dc0d4800681e701442fe86ad0d42198c0798759028503ce48e837d0bfa014435686a10cca198c07385a5064634445968347174e2c64163857f07d20aec4c4891905de01fc41c8b7d07d603cc17c807905ea0d040588139047e043c3338cc1192e13243f482310fc231141c08975059e04741658d2482870d0434e412392ea0b3a08ec3351a76149c4ae88450319043e2d584d107c6190433b83a3035211d2028cc9706fa247448c81e70246043c0a181ab198215b45d38b2d0d9a2aa419e82bb1312311464089b700fe2a545be84d7039a039414783931a2205340d8842f0ff222c41528051023a0b4c15182a908be0d6443c8c9f18621d0c640880f12e2) (ReplayFast.packedGroup 6 0x325c45881690079005e009846d155205340038b67055a09a45d38c3106a2005c3ad891d000616041c0891901e63114258833908ee06f447783971a22349401c8113072a00d45be814b0032006c024833505ce26241ce80ad015617fc01d891908c2082c07582b113f100ee19e8733099e203c01d812b00e2083410981a50956090402881ca807703e43ad8581000e330425881bd04ba325c0318277061a11f464088b10ada1fa44b8828f0836327c1c9869910f21e6c14686eb03ea0c8426c83bd1a7100e6009800700721bf4009800708da1d6c48e80030b0224641c084b10672006400e804902120cd405680d101560284137812b007612c4003807101420e5c00b81f5052611f414b828104fe0c2a01dc28d0d321a74457827d08c500e62b68c5918622d9c2368aa9029a0ab43ad891d000616046228919198211dc41c88ef072e34445d38d2516fa052c4c485ff006a008408d827b019a257458c8c81006615fc4088a95007600e2028c0bd03b900e60a682ad04d20d443638b2d067a1ccc267880f01f208cc45886e712e212ec334839300a100d62588339037a2474001803500b20a24271824307f60a6c153869d116a09641934013992e12c40de8d11123a000c5d38d25000e2d9c19c801f16320b1c15680a5090e0bcc640856d123231140048b2d0afe17f429a81630132004c04b898905f203944ec844915520c640f6828f139e25741af802d0dce138427e8c9f064200e4618894c814b001c5b3801f16320b1c156875b09620ce464b805708ee06f441c83971a2224745d38d25002e11f425184cb014a2cb4208857f0bfa14d40b1809913120be45be87330ada246462282b305ba276c4ec84490e823204618835d06d6139c06b880f051e020454a835f03da0ffc4b8802d193e25340f280390f3600f4375836f06422aa4228821c814b002448c409f85fa081a04cc0d9165a2e9c0ac82c115521b3409b409384ba017c1da82c50125025e24b882e811f0844047829b0bfa06f417487e5032e13043cc8497054e0c9a049c1a3089901163d587ad034d00de47788950da9004e0228013006e19bc06740918fae255a03ec6b5071d01b625385d2808b245c2d080b10fa21f4c02281bf0b2e021404884b10672325c1cb84f3174e007c58c82c7155203d414a8839152a08644c4826906ca087c17c86970d221a543ea87cb12323114177800906320dec6408b2d0ada06643fc8079051e138464f89dd0a66024c6188c9709e600840028023123a25744a6800305ca00e418d8d2500fa344444586fb0ad223ec036409389c60e541448071054e113414d83e300aa013c1ec82d88123011449085a507ee1f54376817d1239022e1fb8920810b001c07d40458b461694042804509e60b9448e408584022472038c1b9017d019608182730bb20572022c0450fa6168c2df89210b4a0efc48e405b82ea05144784045923a168448c82ef0ada30c400f8b190b2e2a5455482c7000e2d9c156883904320ec40a18ba7043e0b446408c45101e0ccc0048b2d00f2122c25d857f04d20d4417c848306f616942d184f30fa61f543e587d10162000c64b8c9f13ba14cc48b84770632011436888f116fa254401c805b0b4a168c2f683231a220cea02dc0610e22119c1914045992e246400485ad0bfa15fc5968597152a16845548ba716321a8435486b716fa254401c80450bda17ac4d883410dda1c0c08b87bb035e2212022c919001217f402287a70e060d0402d8d1106750186688895d1a4a0612022c7ab079a0dc416640418212027a01ec6eb00e100e6640856d074100de3368084806b138c11d842500c1007e00f892109e6059403a801f12420e5c25884f30a9e128448b401f80ca02bc3a1801f0126110c052834909e20d3c2768917006a247423d823b02660f9411288ef012202640598089006e0a2414e8039047602bc36886cd017603fc08680c5032601040d68097011624ac0a08152807300f404881bf0252050401c403d80b2130c1b380f710fa070c336882107520efc3948341120500de11d80af006e01140c9803d015102ce099823b01d2138c0d84099842202040d84045806e04241e8830e8073130c057854701321bf434f860d0a761f2c3ea872e806b247403283b30166245c3a180a508f6081c38c87e9026608ec215860b09da0d3c2788349088602bc00f8093012200d42d2871d0fc616ec05d8039037e031c080805501da164c3db4039826602bc3a1801f012618441c886d10b8200e443988f1096500d63a180a5122e024405982070e320004215860b09da0d3c2788065015e007c04983f70c5600d40bf8044806b1314368803910e623c401a40c7821204341ca80590c4e0d8c2618089081209e43cf40a5922e246448e88ef00ca08943a1844302ca029205dc16f02ce0f12059c1650e8601941aa89170166110c48c891d11de0296052811901e205aa059c065044a2472032c10f09e602bc0b28917018e276c48c403581be0e5200fc917033624843ad80b3003e073c48e401f817600dc01a893f016606a41a78349033624843ad80af0986007c49088d2803f038400f8021020e02040718061082e16c403285110b5e23c4000817681c3066c07085a30b4a080448e40e18b1608ac261819b12421d6c22185a90266118c3f488cf011208f421080910f5e)))) (q (q (ReplayFast.packedGroup 6 0x349464b8d1119822aa408089cf089203544588017000a247c1cb8007188a30c45d3823b00122d9c5548101101e2c6416382ad0a6a26242ff80d9020615b46928c97046e09042588d1119820c24182891706720454087815d105a03e4079826d12ba0ddc1c6401799020dac0b4839301e21e6c00d818b01fd003e5b380f9036e0cb2002c91f1232247448b802b002e130c48b8007037a008400280af013e0dec01b837b122e001c04f8029099a0084004860b0d9a0d3400b84c30e8606f4159800f004a009c19b8211041e00e424e8573057e0254056842700bd00de1d78037015a01ac19b84e303de041201cc1950bbe063a013c9170042005c01284c3056613cc1cb80bf00ae0f2401384388053001c48b8017098600840de8005063202bc04f837b09c60cdc03580370052113419c8394806f13cc17d80bc804f008401480b5122e132c15f8743001206f430584f30606113c21380c5069601b426684790939005e0108009122e001c0de82b3000a13cc25880bf00ae01fc26582fd06ae0d2c01386fd0dea1bec01280d700e204f40d281f509c610740208405002d009e00389170042182c00f800900fe0d2c1a2835705fa13cc05f84cb00ae12c417287e90e8606f4159800502e609f40e887ab0f32009c1388043008d009e01280d700e206940fa84e300821b3400b849d063a1012010c91d072e246401382b309e61194010837b015e245c18c845d089e10c4002844100fe02fc036804f05f604942e8828903fa1cd2013c1bd122d008615984f308ca008418184610d9a13cc2fe82e504920d3418b8451054100860de8916803b033408980d0800b00fc48e8005122d005e2fe86cd099a078a002c00505662462002cc31003a001c0de8ba716ce007c58c82c7055a104429a8989165a325c013856d0046001401084f300ae0e5c063895d0072033c05f843919020d2c692843d002e132c00384b1047e17f432c83c9066e07bc49281f5053e26cc26681a7008d005e6888127016e0a3c6228016804f2464181844f08ba001c2798917004e1b443668037015e013c07182fb00ae12c405f807103ea0242013c023000e2d9c00f8b19058e0ab45d380090822058c29a8989085e3114159891d024e276409785fd192e15b400284f3062e047401b82dd00aa320431a80e5051e014c48e8007003e00242f68b67174e2c641638411024e15fc59682b3192e1d0c00e856d000a008427986230f3219042668aa905ba273c640802d09c2327c03087e9004e05ec37d84dc806f245c0de84f3015e0dec02b839700d9005e5d3815506a21b1c3fc835f0dce03dc0758c9f08be25c43cd880f0726049c0948164802b0fc436685fd01621aa435b803711720eec2358541002a0e8c449863d07ba12742398017109e0e94496402f9a220d641ba802f01d503be5b382991862068429a80ef02122d9c0058c31053214d435d86c51a2205dc58c8203023e06d20bbcb6718622aa40508839101e03cc07c8123045e13da0bac3cb04121a320b7c74307721f7204cc57f013105b6618848c82d72e9c5b3812682d315b44d54167816e077a097cc97025d059658c82c707d215fa0b0c72103da1e0c24b822282bf25342238012809b04cc11d89070099057617487e50452252427340d785f6035a0adc0230036056a0a9c56d03bd053e3b587790b6d051664b828e82872cb403c40f1901e25c464f88790dc2262c07886eb06fe11a407540ff8a4e0dd407f4141993e107a09bc0f907c104be22a856c8253007c6604019963217f400c4127922e2df42064109821217fa08fc14f023e1f0a08ec4cd10a5046e0de84a88233138c08e84e68087090c02140a1955220e4025405980b202842db40ff88be03aa042c085000e0c92075c0ff01d60b8a001c6e100060aba073c18701cd045e2588367124104561298490822300ec1cd410f837a000c253410996ce060a081c53502c608d2080cb1902b103fe15182d700060aa201cc0030071005600a892080db000c03640618006018201bc037124101fe001807e81f7000c0b640f780060612079c003059503c6001822081db06ac49040eb80060b4a015c003005503a60d9892081c7000c14240e18006057a06fc4211241036600182d4806700cc49040a7814e248206bc00304c5033e00187c6818f000c3f740c580061282061c61d124102fe0018470817b000c46c40bb89122482059c4c5124102c642e8920815b000c24d40a5800617e2050c8e71241018e410892080b3231c490405191962482024c66f124100f63a789208077208c49040398186248201ac9210cde1d5c0e74019892a04da00bc577032100563a385fd0d9a0fdc2a083a30c86188435486b705d611e41a68003101223bc36a83a9100211cc49688550749000e001891e8027325c2b6896a8007245c48e8013119e075400a801f0bfa19b400b875b00060064191890d1206222c298895b0751006648c82ef0029005e009891d02f2060427a401580262474001801503aa19bc24440138bfa004c3ad84b1037a24740018017092e1a6c3f4841a802f24642588007067207b40048c3100261d6c6228007072e005c0da883908da2aa45d38033152a087c4078b67029a0ab458c85351312276407c826906a20be466084771a223494596857f16fa045421f866906220e4c3cd82c3083e) (q (ReplayFast.packedGroup 6 0xdf42fe800d119a0cc401f8007099a000c02183f50f520112012c025123900662bf8b67174e0064016400d923a168c2d2800d00620fb401e4051810a2472027c08709b2076c38b81508097020435f804d037e045a024c51108a601ec249826e802b1ad42fe869c8007000c00a4035800600d2023c003029d010e00183ba8083000c02c403b800600ea01fc00301d900f600183f08073000c1d24037800603a2019c00301bd00c600181108057000c019402980060272013c003014d009600183b28047000c0614021800602ea00dc00301650046001808a801f000c031400d800610ea004c00300a1001e0018048800b00f4001c007000a021c001823b0312245a002c005000e2d9c3b98aa9029a0ab448c8535188a000c6188cc1190200341c9891700122e9c4c485ff139205a2006c00d190200140038b670ee62aa40a682ad04d230c448c85350d763114001891700122e9c3638989139a054a006c00519821b846928017001a245c002891900062e9c0038c81123e1dcc554800f188a30c45b3800912e2049c407400d800a33040094009800e06f400686fb0fd21d0c11d80230036056c0c684e3098602042f987b11219000e48b80050ee6001c5b38b1915522e9c1be8159186200140038b6716320b1c1568535123e2e9c4c482d104d21aec1708c970006003444585fd198215b448c8c450012203c2248b2d002213242ec807d152a050c0918145072614cc0028ba7000e2aa441c84770afe30c45b38cc116fa25442238013002e3492008c00d11161fa437d82ab00062474388800d000a0c8c2ec87430fd21f843ff88030732222c2fe80650d220c9c03b86430c7e10040eb4003800a001c5b38b19058e0ab4134857f1862247c006817f03021d741d58aa91072246462285350d7600443ae85a31232247c4088917000a247c0038c97096a34943ae8919030205fc1d58115037a11dc5b38b19058e0ab41348c31155214d435d8c4519822df406082e10bfe000c2638029025e008458c80f5000e05aa010c80f026e0e4c2998017174e009c48f8082800700142d1875d0b0231146188b19030205fc1d58aa9000e03d448b891f123a349414885fd02d6203c05f8005000e06f425a80e105ee2e9c6228c3116322aa406085ff16ce0b1c15682690a6a1aec1708b7d192e246408a8477001a222c66084e90006118422784290506086c3bf830d0042001c25a81bd034a0b244e28205066e0a9c121806907de0094137402198b204dc4a683930a66111c0a08016800713a400381bd096a038417b8097123204541c08aa900060694102833700de01a40494003974e00146228c311632001c06085ff16ce0b1c15682690a6a1aec1708b7d192e11dc6608c590bf603e4097813705060e4c3bf894d0ada111c0014011990215b43f4800900422cb409c8a9505c2004405081df00f230c4407856d000a00346928cc1192e03ea014c08705d21f94011801b0231009e141877f129a111c0a040258a7600c2010c12101ce028c1ef401793161bac21180ea80232cb458c813900960392007c33d00110036002891f001a2464004800716ce2cb4005801118623114407856d1902003c6888cc1174e0d4400b800716ce2cb414c8534802f262417080b702ce05a44588393005e004c4b880230036046c48b4011802200143b940119552247c48c8009067a001c5b38ba7024d00360438011001a2462008c00f000e0704046400d800a001c5b3891f00122cb414c8c31174e0e5c013800d0022009415b8743188a00a41f9891d05ca1c1c03a8b19004214d408189890bfe005c5b38126802f005c01580790a72003c00386b506e6067412b402b8e8617f406e4029804e001448f80090afe2cb45d3800716ce1dcc55482031632273c0168d11000a330464b8c45174e247c004800716ce009c3b98203155204045968299020615b461881390bfe1124458880f09d213bc0028cc118620cb40b48393188a001c043800f0962245c01781bd067212e40ae815e802f30c40028c45101e0cb42b68c97000e021c00784b11a22330448e8d2501e634e404d8016804f009c1c5891f0052021c055813f122d00a6137802902ae325c692856d188a00ac0de89168057001448f8445001217f42bf8b2d072e001c043800f096233040ee8135076e2df403e8d39152a03ba014cba71862001c5b3891f00122cb4005835105322aa429a898905c215fc1cb84b104de055c13b8b19020201743cf891d1a4a273c1688c45005a005a013c0050ee5005e68880051982325c2b684491162203c091828f01e60e4c69d802f10f6004c3c1848c801f019c48c8c45186200140038b6704762c6416382ad123e2e9c6888cc1001215b43b98b2d02062aa42bf89cf020204e4168880f16fa00b40078483028a22c41c98027000e12c448b8339002e247c11d84ef048207b40ae84c7011d009e4a6843f005e0014660801280430b1c07a841104be2aa412a8a950572112a00bcd25123a001448f8397000e12c405282bf01b21d7c64b8c3116ce08ec58c82c7055a2e9c6888cc1001215b42088c45020617f429a89890bfe005c228880502e21b341a6849d049a115c14e8317122e049c06d880f02c203e40794017800a247c0038c4518622e9c5b3823b16320b1c1568009082214d44c485ff123a15fc0818b2d0ada) (ReplayFast.packedGroup 4 0x1e48f8003003e00140654003923a0094688800d00a22d9c1be8b2d05322c642bf85350bfa00145d380990032245c5be816313120be417a8477188a25d4091848300062aa441c8169008600c41af801119020024009801119020d8400185fd000a245c03980af12320dec18c84bf010e00c401e891f001a20440bc8007006a00dc00d858b04561df402d84990b5e04c409580b9051209bc1788287033d004e00180af12320dec1be85fd122e0c640088c8100a22d9c5968299163214d45d389890132006417a816305f231144ba812309060094688816906be00c42b68c97007a0034139817b1206015429384ad020e349437380eb08be1e6c4ee8c9f002a07b40b6400999820e4c01780130042001c01a803703b201040238009152a05bc4a886e5087d005625f8131041e013a008c05116ce0df45968299163215fc29a8ba7131217f404c800500320bd40b182f9188a25d40918483004a34440b4835f047e00c4021856d192e00f400188391552247c00689191022245c23b8b7d09c2327c4ee802f00260cbc660865d00ae0c641bd80af12a2009c54a86b50e7e00dc00a813b0a72004426486d10d9205ec0fc80550c4a0fe409680fd01520c9c22280390f5a042c08680d3019204d412381750c4e117400e8148807b003c38181fe8007))) (q (ReplayFast.packedGroup 2 0x3940a985fd0afe012c48f8919040601240f68d25003e04a401581c5005a138420583930a66005c47f8c311299001e3f480068013002448e803b001e091c028800302660f940448341123e000c221801f000a1fa42c080210066008c3c882668013247c48e803b001e0d040288003003e013426180350041) (q (ReplayFast.packedGroup 1 0x2400380010fd2008c014400786fa2cb40288b6700160a64002814b08ee2df40038aa9028e1ccc4f68365085e000c09983e51902311448e8ba7024e) (ReplayFast.packedGroup 0 0x917123a247c001801f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008a060000840a00000000000000000600040100004200000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008a060000840a00000000000000000600040100004200000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008a060000840a00000000000000000600040100004200000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 53, 58, 76, 86, 101, 102, 173, 175, 182, 187, 205, 206, 213, 215, 219, 234, 250] 0x400040008a060000840a00000000000000000600040100004200000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j18.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j11.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2f45d89b)) (.fork (leaf 0xba16c2a84d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc39837) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe615429843) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac32863) (leaf 0x11e88c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d239c728c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1b235462895)) (.fork (leaf 0x1e61ec39863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a23344684d)) (.fork (leaf 0x1d21a432829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17a2744a81d) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021fc3b86f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2d452895) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1be17c2d81f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3a4738a7)) (.fork (leaf 0x12223c46889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ae35469853)) (.fork (leaf 0x1021c434851) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x5602c)) (.fork (leaf 0x16629c51883) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e43a869) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xca18c22825) (leaf 0x120890))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be35c69897)) (.fork (leaf 0xf21d439835) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc214427849) (leaf 0xba16c0e81b)) (.fork (leaf 0x17e2c45788f) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de33c6588f)) (.fork (leaf 0xda1ac3284d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4781f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15226444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc5a839) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfa1742a84d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3a472865)) (.fork (leaf 0x15e27c4780f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c234466851)) (.fork (leaf 0xfe1bc2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c22844e899) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ce1a433847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1b62744d88b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235464859)) (.fork (leaf 0x104177) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xde19c27847)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619c31843) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2744c895) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xde13c1780f)) (.fork (leaf 0x1722a453889) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be35c6785f)) (.fork (leaf 0x14622c41803) (leaf 0x13583a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1021842c851) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a228448889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61d439833) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x640a813024043084)) (.fork (leaf 0x10e1a5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a433865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17a2744d81d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2023e440879)) (.fork (leaf 0x16a2cc4a835) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1d432825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422644b889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21d432835) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1941a825)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e27c4781f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e6394718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ea3cc6a8d3)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xba16c2681d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15e27c4788b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc3382f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844f89d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x19e3346588b)) (.fork (leaf 0xee1a433847) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646b899)) (.fork (leaf 0x1ee1dc39867) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x20230440841)) (.fork (leaf 0x1622bc48831) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a632c61883)) (.fork (leaf 0xe619431823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2744a893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe618c29833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043c871) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2dc53897) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842f859) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de39c63867)) (.fork (leaf 0x14224446889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61d439863) (leaf 0x12c828))) (.fork (.fork (leaf 0xda17426845) (leaf 0x6a054)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba344668cb)) (.fork (leaf 0xe21a433865) (leaf 0x12581a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422744d81d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xea1a432825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xea1cc32855) (leaf 0x130830))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1422741081d)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21b43282d) (leaf 0x128820))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce394718a3)) (.fork (leaf 0x13623445883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1a233c668cb)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfe17c2d84f) (leaf 0x11b806))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x10a16f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba14426845) (leaf 0x85)) (.fork (leaf 0x14227448821) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17627c4d88b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e43b875) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca334648c5)) (.fork (leaf 0xda1a432863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x13e2644b893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xea1541a815)) (.fork (leaf 0x1722c454889) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de3446788f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4b88f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x10d1df)) (.fork (leaf 0x18628c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd619c32863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13625c49883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61dc39863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x12620c09803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da374688cd)) (.fork (leaf 0xf21a432849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x102a03) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1722644a889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d42a835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb615429843) (leaf 0x620bc1682b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d639c718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1da3ac728e3)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xba16c2a81d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1da39471865)) (.fork (leaf 0x19e27c4888f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4e899) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1a433827) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13e2744d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1dc39837) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c457831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19631c61883)) (.fork (leaf 0xd619431823) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2644a893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea35462895)) (.fork (leaf 0x1e61ec39853) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61b435863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17a2744681d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1be17c2781f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16224447889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf61dc3a873) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x5b036)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744d88d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e434839) (leaf 0x133836))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd219c32863)) (.fork (leaf 0x1e62dc598a3) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca19431825) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1d439855) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x10e1f5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e639c728e3)) (.fork (leaf 0x1922a444809) (leaf 0x13683c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822e45b899) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45d89d)) (.fork (leaf 0xc217c2d84f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1d239452865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e234466851)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844e891) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d63346588b)) (.fork (leaf 0xde19c31827) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1762744d81b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3746d85b)) (.fork (leaf 0x106a0b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d459893) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca354628c3)) (.fork (leaf 0xe61ac31843) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba1540e815)) (.fork (leaf 0x1722a452889) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x14624c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x10218428821) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13625449883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a23346288d)) (.fork (leaf 0xe21a432829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17a2844e895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xce595242))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22644b889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1d432855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x102151) (leaf 0xde19c17827)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3582f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19a2444688b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfa1742d81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1da3a472865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1a233464851)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4e821) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x123896))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1762744d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc33837) (leaf 0x107607262))) (.fork (.fork (leaf 0xb215422815) (leaf 0xda19426845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c634c61883)) (.fork (leaf 0xd619c31843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa25449815) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61cc31833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1161a7) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x20220438841) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842e851) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a224446889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ba3346584d)) (.fork (leaf 0xd219c32849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13a26c4681d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1d239434865)) (.fork (leaf 0x1722d459835) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca1a432845) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ea1d439865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7a0d416825)) (.fork (leaf 0x1de2fc5782f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d6394718c3)) (.fork (leaf 0x19623c45883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1f22e45b899) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1be17c2d84f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d239c718a7)) (.fork (leaf 0x10d18f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x87)) (.fork (leaf 0x1c22844e821) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ce1bc33847) (leaf 0x124898))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e43b859) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xba16c2a853)) (.fork (leaf 0x1762dc598a3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ca354668c5)) (.fork (leaf 0xda19431845) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3b47586b)) (.fork (leaf 0x16e27c4c897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21b43582d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10c147) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2844f897) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023846f8d9)) (.fork (leaf 0x15224444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ba354668c5)) (.fork (leaf 0x1722dc5a899) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023045e8b9)) (.fork (leaf 0xce19431843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a626c49883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc39833) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21e434865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e634c59873)) (.fork (leaf 0x17a2844e81d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f42e83d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d234464889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x122894))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22844c889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ea1d432835) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb615429813) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e2444788b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ee3cc738e3)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5989b)) (.fork (leaf 0xfa1742d855) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19e334658c3)) (.fork (leaf 0xee1bc34867) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e2744d893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1dc39867) (leaf 0x105603262))) (.fork (.fork (leaf 0xe615429813) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc54831) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x18e31461883)) (.fork (leaf 0xd619431843) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1d239c728a9)) (.fork (leaf 0x13a2644a893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61cc29833) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3346284d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2781f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee39c71867)) (.fork (leaf 0x14224447889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x5702e)) (.fork (leaf 0x1c62cc51883) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de39c5786f)) (.fork (leaf 0x1422744d895) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e434859) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x20238440861)) (.fork (leaf 0x1762dc59833) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ca19431845) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16e27c4b893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1d439865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de33c6584f)) (.fork (leaf 0xda1ac3282d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x17e2844f81f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d639c728e3)) (.fork (leaf 0x19226444809) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822e45b8a9) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xba1542681d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d239462865)) (.fork (leaf 0x19e27c4780f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc2782f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744c821) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1a433827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b23544c859)) (.fork (leaf 0x105177) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba15422815) (leaf 0xba16c2684b)) (.fork (leaf 0x1762d4598a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619c31823) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a453889) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12781e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x18622c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1de39c578a7)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021842c821) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a22c448889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b635c69853)) (.fork (leaf 0xf61dc39863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2a4538a3) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1da344668c5)) (.fork (leaf 0xe21a432849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2d459835) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b232463889)) (.fork (leaf 0x1ca19422825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1722644b889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21d42a835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be27c4781f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e6394718a3)) (.fork (leaf 0x13a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1be36c6b8d3)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ba1742d84d) (leaf 0x11a804))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e27c4788b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0xde19c2782f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844f89d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19e3346584b)) (.fork (leaf 0xee1a433827) (leaf 0x123816))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13e2744d81b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23646b859)) (.fork (leaf 0x1ee1dc39837) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xba15426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c632c61883)) (.fork (leaf 0xe61ac33863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61cc31853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xda1341680d)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be36c6789f)) (.fork (leaf 0x20220438861) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x14227c4e89b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1021842f821) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de39c53867)) (.fork (leaf 0x16224446889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e635469893)) (.fork (leaf 0xf61d439833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a23346588d)) (.fork (leaf 0xf21a433865) (leaf 0x12589a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4748b1)) (.fork (leaf 0x13a26c4a88d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec59893) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219422825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xea1cc32835) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427811) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b42682d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13623c45883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1722dc54839) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xbe16c2781f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d239c718c7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0x12b826))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7)) (.fork (leaf 0x1822844e821) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021e43b869) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62d459893) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0xd219431845) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x10e1e9)) (.fork (leaf 0x1ae2644b893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be3646b897)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b435865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x105147) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e2844f897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x116a2b)) (.fork (leaf 0x13224444809) (leaf 0x114621440))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023045f8a1)) (.fork (leaf 0xe619c32863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16625c49883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3446684d)) (.fork (leaf 0xf21a432829) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746689d)) (.fork (leaf 0x104a07) (leaf 0x134838))) (.fork (.fork (leaf 0x109159) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2e45a835) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b234464889)) (.fork (leaf 0x390360680ca18822024) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b22644a889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1942a835) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xda1ac1682b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac3384f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2744680d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1de3ac738e3)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfa1742d84d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea39471865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc3384f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227c4e891) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c64859)) (.fork (leaf 0xee1cc33837) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c457891) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c631c61883)) (.fork (leaf 0xe619431843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744a893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61ec39833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043f871) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722dc598a7) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x10aa13) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a224447889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b635469893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x6704e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e42c839) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62dc59893) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1a432845) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1d439835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc214427811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e29c4782f) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be33c6384f)) (.fork (leaf 0xda1ac2682d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be27c4d897) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce394718c3)) (.fork (leaf 0x11e23445883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822e45b839) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc217c2d81f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea39462865)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233448851)) (.fork (leaf 0x10616f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x5)) (.fork (leaf 0x1c22844e891) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d63346584b)) (.fork (leaf 0xce18c23827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17627c4d893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x10c177) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa334648c5)) (.fork (leaf 0xe61ac31823) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2744a815) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22a452889) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3446788f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x18624c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16625449883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c69893)) (.fork (leaf 0xee1cc31853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21c434865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e638c698b3)) (.fork (leaf 0x17a2844e88d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61cc3585b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2e45a895) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b232462889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422644a889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1d432835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x10c151) (leaf 0xee19c1b827)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc2782f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d639c718c3)) (.fork (leaf 0x19a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1d239c728e3)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c234466891)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844e899) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d6334658c3)) (.fork (leaf 0xd219c23827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1762744d88b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646a899)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d459893) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd619c31823) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23a473869)) (.fork (leaf 0x16a2744c895) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1be35c6789f)) (.fork (leaf 0x12622c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1021842e821) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16228448889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61d439853) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2402803004003004)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1da3346584d)) (.fork (leaf 0xd219c32829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023c440871)) (.fork (leaf 0x16a2cc52835) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ca1b432845) (leaf 0x121892))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xea1cc2a835) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xda19416825)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1942682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d6394718a3)) (.fork (leaf 0x19626c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1722dc4c839) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1d239c71867)) (.fork (leaf 0x11518f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c436869) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x4f01e)) (.fork (leaf 0x14e29451883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1b633c6588b)) (.fork (leaf 0xee19c23827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de39c678af)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e43b839) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762dc59893) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca1d432863) (leaf 0x120810))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21d439865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x4207c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1b435865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023846f8d1)) (.fork (leaf 0x19224444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1da394668c5)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x202304588a1)) (.fork (leaf 0xce19431823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61cc31833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x12222408809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3446684d)) (.fork (leaf 0x1d21a432849) (leaf 0x12681c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2744a88d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722d452835) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d236464889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39867) (leaf 0x131832))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578a9) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e639c718a3)) (.fork (leaf 0x15e2444788b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb0d5a2b2)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcde47d88fd166905ce0b981c6866b11ec5c7847c865307fc19441ad835a071a195cb2711da2fa447542e985d22ca2194c56b0ab109461798250864f221c5364325964e0c6c5c8834c863b2244536431b86a22c9a18bc41b164d0c5623b847f00ce12b40e2419192d206444b743138e86070a180c7410ee10be6435896885e727f44ff81c285e323fc47c81c685df2c9c4518a9111d50bb64df89c716690b9e4bc82e685d70e141c381c085d306944a682e792fa071a172ca5d0ee90b8e2c385890fa10b86091812503890b7e48d891f03850b764788b26834b2ca44a481a512990b6e1be837903810b661c1838103810b5e1ab835d03890b3e7ef8fee845308a470e42bf8452386a15ac2291c310ace1148e16855f08a470a41f383e634d2156c1f31a650aae0f98d30855307cc69742a583e634b20fac1f51a4d0a8e0fa8d24853f07d4691429983ea3482146c1f51a3d07e60fc8d0a850707e4684428183f2341a13ec1f91a0909ce0fc8d0284db002c67d426b845a3292134c22d1945099e1168ca084c708b464f425b8416320a10bc21718e5096610b8c708433086463242418432318a100cc550482080462342578482310a12acb190e5d094e58e8618813b2c5c04e425195e6092e4368a2e848b046458f42359c5e21bc71842299c22000470942138fb21f6c3ee87df038e243c4898b34841f280450181c2840b31ec63e809b8cae026c59441f999fe075468041f59a3634743a441f39a520764695410599d633a45b48cbe81ff334c07f8cd48017002c6728cd319aa07c4005822b045a33940828c95194a32dc005822d041633940828ce71996333465f8cb31946091464941f199522d9c655410599aa334c6458b5d1919002e1258105045a329c1158c990452322410b8c7903ea07cc0fc8205041e07c40058fed1fd63022005c00b182d07c60f88c24841f083c6174205840a30f20fcc1f9189907ce0f98c5c83eb084c6354105845a08ac1058217043232ec65e8ca91956329464a8c97191632346428c7318ca041410081f5188a311c6208c35021230ca082cc55189e31440828234849708b4115820b199e334465f8243196e329464b8245990631ec5ab8c7c848732fc6548b63195509061208c3103a230ca120c1f5186908d63728b1e845b326c0eb8c9c8457082c1148c86841708ac116820b040207d462b8c5918a231146238c41186a041c619422d8432319a115c21718e908a61148219042631a2114c21718ed086662f800318c1085e63681d318dd084e0f9820b18b507ce0fc81f3189507e610281f91875081610782051859083e10782131fd63fa4603421380163052107c1f11845082e0f98201189107ce0fc81f3187107e610281f918550816102820b1fd23f9c602420b8016304a102c1f1184108060f981f5186d07ce0fc81f3185107e60fc82011fce3f946014201801630420fcc1f1183d07d60f98c2703ea07e47f18fe117fd07e60058c0c83eb07c460d41f383e607d47f28fe3180107d60058c0e83e730740f8cb1b1831002e58b8c0a801300245da800a83db00245d9800a83bf00245d8800a83bb00245d7800a83b700245d1800a800f00245c4800a800b00145a2800683b300145a1800683af00145a080068007001459f80068003000459e800283ab000459d800283a7000459c800283a3000459b8002838f2c7458c8b30838b2c6c58b8b2e83872c6458e8b2c83832c5c58d8b2a83632aac00541af954e002a0d6c87f000d06a643e8006834f21ec00341a590ee001a0c9c875000d06464398006831f212c001418d9092000a0c5c847000506264228002830f210c00141858eba001a0c1c75b000d06063ac800682ff1d4c003417b8ea2001a0bbc74f000d05d633f800682e719f4003416d8cf6001a0a9c679000d053e33a8006829719cc00341498ce2001a0a3c63b0005051631a8002828718cc00341418c62001a09fc62f000d04f63168006825f18ac00341218c52001a08bc627000d044e31280068223188c003410f8c42001a086c5ed0005042e2f58002821317a400141078bce000a081c0070bca001207cc0070bc6001207bc0070bc2001207ac0070bbe0012079c0070bba0012078c0070bb60012073c0030bb20002070c0030bae000206dc0030baa0002063c0030ba60002062c0030ba20002061c0030b9e0002060c0090b9a002a05fc0090b96002a05ec0090b92002a05dc0090b8e002a05cc5c3001102de2e08008816b167c00440b18b3a0022057c59b001102ae2cc8008814b1484004409f8a3a002204cc51b0011024e21a8008811b10a4004408985e20012042c2ed00090206175800480ff0ba4002407d85ce001203dc2e5000901e6170800480ef0b7c002407585520002038c2a5001101be151800880db064c002406b83220012034c18f0009019e0c6800480cb062c0024063818e0012030c0c50009017e061800480bb03040024059817e0012022c0bd0009010e05c8004808302dc0024035816a0012016c07b000100ae03a8000805301bc002402780d20012012c0670009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xace2598e488557129c72b42a985520aac11a8e38855712cc72342a9894e395214fc29f055208d471b42a98966391214fc4a71ca50a6614c829f046a38d214fc4b31c850a662538e50845308a414c84d11c010a6625b8e0e84fb0afc13e84d11bfd09f625b8e0c84c70ad413184d11bf9098e25b8e0a84b30acc12c84d11bf5096625b8e0884af095c15580d11a2a0a7a12bcd371a79090612082a9053209f468942419a6e34ea102c263092a081412c824104ae12e2212c9d5163e10944e88b26862f224444b8887062e0fb2238c86308e114e60e986450c81020e0e9808b010511a6416834e8197074c06580a901051066027805100b6106459343ab8ad20eaa208cb21007611a21d8c4af0821014e027805100a62c9c54d877083730ec4593419583b212bc0b581e302ba06520dbcb21036e2db40dc45378ab22e842aa4119823204721a8c351164d03260eb80c8873b0e7459445358002213a299c005110114c64758b2683db07b42df452f929e2ca2296c94b165105e63a48b1b02f102b63368b1b01590ac600082b08a572534594452991ea2c9a21bc8ef164d05360ea814c87430e8459443a5874a2ca20edc1db086d149e0e98082805f0744017452583b206520dec1bd1641148e0db8b2080e7000c03941b383662c82290c1b9164106ee0dd8b20854f07543924007800e0a9a1a5c34b164d147e0f68b0c86a70d4c593434986922c9a004c0091625045608a8b1e8a3b1bf458f451b83a6190228cc701163d13e637b8b1e85031bfc58f42678df22c7a10cc6fb163d07c600485c4807f00fc59040d185020344679810519d233ac67a870d19aa3364661821919521a5465540d189f2099c66a8cd303e2099c66984f901a208646628cad04c612541028259048212e412b8c3f169231020f8ccbf198607c410c40d19952034465541b5836a2c82289c305061a0702287c0d901ae070204ec09b0139111622281c08237046c58f45099526141e5388beb14d112e625c8c5284cf099c66e449d893a3eca282c49d1f6113e61338cde840b081463f4495892a323a112c22116e20892275cf8f152a3e4226ec15f00da088a1afce8306be3a1226bcdbb0fc236f226aced512fe3b5a269c78903ee071c00281c489a337dc4188df4898f37246dd8dbd170d131674189011d0912ee1f68b6107ed11864168804869f1a74402426d87e62e4c1f64269964e0bd420d846084b72a6c2198a6884870b142bd8476845b25ec4bb8b3484570b04256847a8417140c0cd84d883f319a437b41f58e8a1dc20f9c34f164d03fe0e885f081fb3a0c1b78e84801712ec26281f303ea085c68c81f904d2096c005820b045608b467d8ce919fa32a412180fd195633ac3518c7c81fb320c64b80ff195632a46758ce91916323407e86d7163d03fe6528c93194632e466580ff19c1096e12d8cb304da0414663426984da04141348ccb19c6002c67e44c59a6e350225dcd451aa50a0e69b8d3e842f0a0c25d826719c6085c1348ccc897733e41338cdd19a6335467b8ceb16d633a2133c2171992331c1218219840232ba10bc20104b632d2100c2670976131410b821909720802262c205190112ee24a8c90897312e458f8c510c22313a25ccc4f00b6314225bce03000e3812259ce3d000a38fa253ce4b094e392c1858e4c894f2c9c4458e4c8843129c58f8f0f08423c42253cf0f13aa3c4224fcf8515023e1a24ecfaf0ada3eb224ccfcf03da3f42135cfd700123f62134c25b197209ac24a822b1929096e1348499040a096a24cc4951925125e3a288270fa51256645866d1919124e6748ceb0e321c4c0e34491912626a42fb88ca891f075c0e244878fba1f6c17841a98352071a239ca7117da29aa238ca51147111be18081c288db251c59441778ee205dc3ba446b906e1cfc3b8446983ee06ca233c0350086087a232c06300ba087a231c82d0ded118659382d7038a012c192445f93da27bc0e1445d80a20d220a4cb1f0df6052422dc707038d11660fd81fd038110d61448b208867226c45081c28863138c2218476885f12b425781c4885b115c22a81c0885713742728b328853243448b81c6884f2ca44a68be1129d052658f86fb02921bda20ec949165106b64b981ad12d1098613081c488332a7c3b84413843e2d4c111441182ba0cd2207c4af02ba11f202dc05b0c2a2c9a018c03116410f6e3cf879d111a070a1ebc98d130e071a1e9c57b07390f3e5238a4b16690f1e4fc89f703850d361a68b26878335bc6c243bf9b7609946de43bd97761c021ddc86b077325cc5e3896c823b047458f43b592a22ca21d9c44106510ec64368a9f06550dde21d8376875f28cc5f28a3683bb3e640ee8f9a835b053c0d643ab8882156a1d4cf631eca294452981c6823f047c58f43a7838e215c4a84119963e2d6c08c43a387e22e741f6439f9d4e3af21cdcf1d03b63c7a1c8ca9b14e90e067dc8380871f15ac2aa438b8882154a1c1cb270a060d321a2c3451f850e061a28fc086d70dac59443778ad2156a1bac55b170615421b9c56f0aad0cfe57e833e86d70e845c783a286c72a6c53643619ec612c47b2435191ea2ef4479434791962fa446443459f7a077c7df434397420fd219ec33d163d0d063d587a903850cfe3a287ca867324dc19c433d8dee2f2c37c433b8e7e070a19cc9350385)) (q (ReplayFast.packedGroup 6 0x44c09f82668213042408384f88ddf147408884f88dd72c7c0e3860502911ba658f87050cba1472023c031008e00ba373c4fd09b11afe53e86be8dcb21b451d46e395022332370c2bd0dbf0b4c15846dd806e00ba19ecb1f0cd20cf20c9c193145d01ae03581c48db70bc40e3885911a51b6633487d68daf0d940e241a792d2069c4b9814f038d1b4e33489688d9b3dbc7b883611e9e3d5a331c0970d5d09066dd87eb1b79080633187ca820b080408282408d9335a40f58d6a8c8b1914593463d964e23fc31e46c79a1e058c68641838e7628dc0c187788cbf25f432f896e8d8b1fbc0e342c99652217c58b82c88d7f2a0420e8b208d7319b43e5467b83ea1d1433d46b79b22366235ac7390ef206043ea46b38e721f4c0c087788d63052c0e346af82c20872354ca010d451a9e6dd87ef1b791a960ba81530a5510760b0847c82f71f440bd87ca82db0ed40b6841c8d47214429a443786120c0c0e042dd964e10dc5f182dc8d1735a43c18d6a8d07387c1638e208d03387c42f8e208c8312ac320467f92e6053c4b4467d8e8a2a4c0fa867b82261de233ac7d90ce919e63078b1e8cef0a9c0e146758fbe2cd2339cecd1dc519c620d8b1e8cdf01542f342d585aa0ac2090c121021e099a0d3cb2710c225cc0d385288cd70b9c4b7465b964e0bc40e388610a51196620283ee8c7b18f45934657952607d2327cf5b1edd19363348b1e8c8f106c25d464590da2a4429446438aba12541a2856505060e04156464189522cca0a0c1170282099a31fc3f3172a0fba31ec63d17c62c9c3038a9b05b918f65938607153610da0c8c60f037105ce58f866912de06440b9851c8c772c7c4e78b1f0cd2183c27c45f58bea03fa31cc7390fb61f4a0c2c18502fe1f4a1d3c519178e086209eca7d10ba232c09e88d285d32ca417482e70ca60e9a31bcb1f0e0a197c28e46358ade154a319c4e3041518c627984d88c5f180c3ba813f043118b63a2866915fa1f2a315c2bb038118a606980d50381189e54b80088a472c842918b6f0379189610382030ba1188e54f81f48c4317dc07f461f886a202a30dc19d0381186621f843d0381185e0aa8171029918560aa81970299184e54d8a688bff279c4f481c28be31f545ea87d08bdf290452181c68a73196429c45ed9642079c01d81b6888b110c22245eb82c213bc1628243174a11d22f4c2b90561179e01980d5033200ba2f2c15d0375178e2b782070aad17862b582030aa5177e0b7814c8bbb2c8427781610bb706cc5bc81b48bb3078c0f381c48baf025c1ce45d5964200ec0f385208ba71a5c28d45d1861e0c440e045cf90ce14d20c7c189031e28ba2e6cb29134a10722e5c6a1100910867b384208b933cfc7ac45c79e7e3d4a159cf311e0a0aca2ddcedb1ddd0abe1578eca8b2b3ac476545939d623b122c8ce891d3d08d611a8e728aeb397473944b79cba39e2253c4b7094d153e6e08dd48a9b37046ed454b8a7a36aa2a4cd951b55151e6ca8db08a7714ec6c245459a923582139c2731ab513466a48d5a89670abc2a78ec6855f0abc2a68eb2855f0a642a58ea0853309642688e8a84b308d42598e74846b08d412c8299055e389a11ac2351cbd09662a282590a9237b22a2c5430a8e375a2a1c5410a8a370a2a0c53d0a8636b229ec53d0a82365a29ec53b0a7a361a29dc2a50a7635c2152c273054a3572139c28d04e6352a269c78303de134a24fc82d0d322012150cb0b0e6102ce15080b2893b16542c944998b7616420bec5bb02f9080610085748483080466c8241093e33c2146c201051a126466d41dd83ba12722b6c1dd0ad915762ae856c8b8b3d7c7ba45c39ec23dca2e0cf5f1ee516fe79c8f4a8b7b3bec15f45b99da63ba22daced11dd116a67698ee68b4f3b4477345a59d4e3afa2d1ce7f1d2916867408e948b3f3a0474b459d855639a2114cde10451166e6f182288b3336e46e6458d9b72373a2c5cd8d1b41002e0058d7c8b13002c6bd457599b20a32100c575040232c22baccad198909ae7e3826a855b3f1413542a39f8e3f2a141cfc51f9503460688d6484af03446b1400b81a2002c6b3421784ae3532068c57505060ab415180d1042e345a2bac2571aa115ce12b8d4e84d73f2413543459f760d1224ecfab093915b67d4849c8a0b3e9c28245659f4a14120eecf8303b915767c081dc89733dfc25c44959efa12e2210cf7b09290afe78682be856b3c2c15a439b9e120e6c2108f1687370e6c792454f9d5e153674e854b9d0e134673884b3846a396a155ce2d05550aa671582a8853f38a414f44a79c4a0a6211ac2af094e12cc71182351c6512ce2598e40894f129c72742299be608a213ecdf104f9098e6f78262896f37ac12c42af8a920abc25b8de909a237e225bc4b71c0d15266e985479b7e15166d485439b2615066c1853d9ada14ee6ac82a584e6351a146ccef048109ce24f853b054a0a346888ced04e514ee69b8d38893f335c24cccad198108166208204859f30fc102426b859e09ac24c8fd484d709ac7ee42cf859e127c24c8fd2893f09ac7ed41dd83ba3e5c24f8f8c83bb07747d044b989723e5424f8f8a897307747cf4495892a3e4c24f8f88892b07747ce42bf857e108478d42bf87363ca215ac2b508423c6215ac39b1e4d0ace15984211e290ace1cd8f2285570aac15982351c75) (ReplayFast.packedGroup 6 0x212635a8bc90d65211e41387b103861cfc3ea463b8c7620dc58f45678ace07b2422c89f0c1a14c2421ca2f17ee28c2420c8370e8a1f5a001cf631eca294c001483f9d063a1407e86d6907b024407d483b80ce11fa27cc66509f116fe30485be906b17bc4328a388f7b029c3de482590262084406482394f22a2453a48039d0610a47424801964e142c02b83488fff1db426e81c48ffb1d0c153439b9bce0a246f240d1873603443fd8d5e81a303446bb47fb9ad235ac5bf8d5480073d8c0018f648ff31a3c310406f843a01bc10f47f7812e0a1410e8b8104351fd6590803f050a06f23afc6690ebd1fce33486ee8fe322444f18a9314fa29d23f7c2d90c6903360cf80cc8e5f1a5c34c81c28c932c9c02b841b069107a60f481e516650326324851a80bf25a45f7896a808b011402f87bb01911bd641486870a3918464e4842507e1016e308805b163d1b863a28a93145d1a062038b328b7f20dc0fa433d963e273c19e45999b7609dc6de458d9052201215fc5990b1a36ec6de8db3170e369214fc2bf0b7d098e131829e873703446bc42ab87363b6c77a42a985521a041558e6a8dbf0aa473346a9855239921cdc39b0e5d0ad677c82b48a1b14345938aa485130a24590437986060de4370453581c214d22ebcb290af6175a2b9c82d0ae517962f28b20829303cc0a440cd819a1bd2351c8830d45192e44786a88ba71e5432585d28c2f065c30b4305860a1b7a391c8950e451b2602786c880071304001452d8a5a2ca22a2c5430a89046e58f80a702351fa645388a50385113e42e8a7d11951136226844f03811f9e21685528fcb01541a447e38436058459046df889a1b7a3efcef705691f664fd89f50aa505de54981768e47182439147d18326071a29ac0c7123621ac29a451f95ba147a3e4c8650cfa071a2f9c4470892070207fc5f301fd1f1e20d83f88f8b2c7c08d8b4d02390b3e16785be8f7f209c45380628d9303340cc86f0854b0a9429d83c10d9235521dbc3b709aa2ca23decb1f02362d3c08f47bb806a010c11047b39dbe1cbc779839a80c71ec4402405f80ba018c1104045808a017c11047b18f3e1e740e143b79daa0edc76b47af99d633a4098835b163d1e6602287988f5b20a458f4435886a1e9e4048bdb100d14d622f88550a691e967428e8306d21e6e2628b268b773a0c5cd8e8486db0da41b68b32856716ec159479980be087a3cbc6a10d3e0f1a3c8cb1f139613e23c7c9f914d11e1e4d389a285df2c9c43682ee8f0b2c840de8b4b03751dee4028bcd10191dde3e88bd10f9d092e548824a86170c2c4458b26810b02140e2476d843a016411147679b4a135c6d78dc48ecb3dbc24a41bf8072079c0df426184be09823b0c58703fe14da3afc6ef02f605ca3aec92d1262070a263cdcb098e36946d7475b84821a9c0e34003897e071452880028e5b1cb47a347339642067439947598d421a7c0e14757812e026c2e64755938a25a23a9c7a115ee2afa3a8c8290f951d3e02b83828e9b28e45e98a328e97012c08c47339642139c39947478f2e2b4455f4733807a06d2387c159043912160a6848508f9000e00181c68e0b21ac29a41b9938a06e2318c1550b970a1410e44db904e172a22dc9e515e62afa020c24500820452140c4db0c6107be6b48d6b03de07dc0e242198e0a116a094cb1f04322f141404065843a01941104127824e04a459946c7811207121c5c569071512b62568659858211d2321c05f008a086a2f1c64308ae178c21646438ade15642ad820305b1178e16c85e285b70b6c32c45bd8ade0e722b9c687101d13ae2758642859f1c3c2de42b3859e1c3c159442189d610821cdc70f0735150e3638572894f1a04253429f8d020a7a102c6c7040a150c6ed42a98d020aa22cec6810b39034636380d084b31b1c340820504b108d610286c70d0208d22a5c6c7040a152a2a0c6c7040a1502259c2050d021b1c2594299840a1b1c34082991d3d09ce10286c704e51cc610286c70a86375229dc6c7040a14ea152c6c7040a0a92146c6c7040a0a32082c6c7040a041229ec6c7040a14f46d8458b8016162a157c6c70d020814157455d89d615720eec4eb03b915b6275856c897313ac25c449589d612522dfc2cf0b7d0ad638782b4857f1c3c77e82be8e5f0b3c79a472d859e3cda395c68d0d1e070a163c85f058e2ca224fc49f105a070c34b8804804f06d401381ba8e4b071421782c108f11c8e342862082932c7c07a86030291063e3ce879f104e1d140c781c3021a07d2390c82d10211a8e43486a28a5b14b45ee852a8e3f2c8401e82850bb91c76593860f153e14c238dcdbb04f636f217dc2fb05fe0702386c66112d90d6e675870d19d10d661ac835b16651c5e4e289a28cc715ec331471586be39dc388ce591cc11a0e7468e8f06be39642ba45898f9a2f5c3e5420190521e7c10041b1910622240e141af835e06c451b4257910e29ba10bca7d14e5002e363858904ae355434182170015095e12b800a8d071b246a142cf9e5627ec7964205840a17ec16746818d021a0c594470f9e0226f477f4217842e0342380c4fb09b11bfe178842906491bf6590803309c61bee0b081b48df31ce43c187788bcb078c2f2469b83861a6c30480fe8327064c51b46f7880a0fe237ac0510de11bce57b8b030ab51bc6019802e84cf))) (q (q (ReplayFast.packedGroup 6 0x24f665f8d4516420f04152868b092524ee21d829289a7134c6b549379d1a1aaa148c203040e0702003c291000d24d601f803d119524ae10384368e6f221c39b49278f421dea10fc21f16da0882492c5071247213453649178782152232ec8270ef61e743cf83c704b514665408a6c8a0b197428c43818a0a0e021b2ce8306ca3a12341c6830d55245633d87d092271804002875a8f0735a46b581ef03ae1e0a3b3cd9b0ecd24463d188bf904e1dea3b3cda50ece36bc45f490f959a2afa486cdd904c5021e0438526827704ec599438f93f627d41c7421793c6085a2b3c2870acd241e2b5816109de17cc23b47d183061f42327c4ef052513ae2e0872d0c9e13aa482ca810525233625f84c1038917e62fc88cc8e6f278c54882168e4f1c9c39b82a68bbf08242ef49038e7a294c5184901934a22444d1466595ba2b5c59a45d38386118633285d286ff20b42308bd9101108d611a825906fe23fe1af8e5891f310340f6474793ea2bcc3a348f58b0215842ac48f382ba0b82478c57506fd2146428870491df2bf43e486e091db25f429648eb86f6220a470c86511c123a6417800882cf05440b348e782b20532472c73f054d238e21289c9097500be0178b2091c3294451843b990ca0ee243cc87910bd1c364be870c81931e7c06448df8f46201a46dca510a650c8e43688c48193199c06441b7864606da45dc289101d22de1738651084d21564de89a707e1173e42a85ce90c729f44438a748d631acc24b81930d621f2a3c4cd4505491a0e7378b271cc639dc34146eb93a6002209ec91902791ba637486ea8f071e0c3c481c680d30a24034451981f203dc10c851917761ba2300cdbb04f636f20a4c2190292180c5e3851881ff180407f81c2875f17bc51c83af10c61cf40e3477582aa053209fcafd04950446088813f0ee91be639e83ae8c6b0dec31a46a58df206ea0d2c1a50d4a071a266c4cd038518863058620915729440e3489790da273c439c66915fa017a2b2c5650701157e2af85810ab11696433835089870a24403402f805e24742614591916e22aa152c8b7112e0a92275c8bb09d50dfe1bf8590840b225c45b82048a970dfc2d2439f86fe0e7a11ac897116e08d22a0c897116e152a259c897116e15021cdc37f116e225c1cd84b284e7225c1394731912e22dc398453b912e22dc29d4105912e04121e0c8b7078114f645b88970a79162e45b858a801722dc0058d8d1b450abe1bf88b7112e0e6c157434591760d121c0c8bb07011aae1bf8ea28ae722dc6c54535916e3622267c37f1d49130e29a802f0992130c3d587a910fa133c1494535805e058426184c913ea15ac23b8acd15e62afa267ca9313d629f453a439184fe07940dd429994fa27ac4438390827b227414c405382c215ac240402f805e0e2426484c30996014c09e8b26899b0f1c3a18a2e827b2a4c0b0856b05260dd42408483175a237a017c53500a62c9c44389b50992130c26784cb152605842b58293005e120442e8a7d027a232c5d688db0bf6237c0db81b509fa120c1448375104e0dec37c880f05ce1aac29740538992130c0b0856b052612045d68872805f132426184cf09962a4c0b0856b052612045d68873164e236c46f8483005e0dd42ac8289040623840da402f8992133426784cb09060dd42ac882704060bac4078573006e1a543958b1f00a600ba470c03705d5237e57e89e311bb21b451c40538e7e014a46dc7a30f62154c29b81d1070e0e142418b03038205344f18749049521ce26484c3099a133c2658a930e021d144f1887291ab156c5c2855287ef0fbc5b283f6918f1cec52188728a6b130c26488c70a6a0a4a0abc1570299231e07080e710f9231657e86e0809f00dc027429382c215ac23b412d852604b408d416782ce0532460c50f07d90a664d386930e2d096645b837f112e09642c885bb05311e161df8da480d32c840ad878500d2088a45fcdc71b2215222fecacd012e2ca22fac9f50a1115362fe85f4810b1534131406189de06d2014c0610052021245ec161043916ee73685bb1cdd22ee7da8aff1f6d0dfe74c837f1d32248474d437f96520dfc74d474f8e9e2c9a13dc27b04ee07122efc1570bbd22de6bf87a31b0122d62b4837b0aa522ce2db837b071521ee43d855090eb26d443a48b18812227a457c72d1eb5186e0cf861a8a9f153c25348ad858a15a423f48ab912e2c840f787af054922a62b58222914f11042b5841c9147106c06783f0913f106c06783f491330e241f6428d851a225e65486951955222e3548e7a910715a4220838b170a156a440c12702311076271841c90ff101406783f290fb223c44a81c290f72e9c2ab48798f261e540e1435b85ae09c41ac428d851a04141ad8cd490ef2ca44d283b490eb17dc4684873946a2f9c51b415382a6109a0d1c1a103460baa1ffc41507fe0fc2340c19f033a0baa316c8370c590ff61fe868090e30714161831490c31a44310485f902e201a42cc2631b8a3762427c745147501761ce805d0749098e1cd8262894f0e6c253427d873609f22cdc39b0b3508a61cd822884b30e6c12c4235873608d214cc39b05311ade34489a91345013e06c804f005d0f6e44983da898f057c257847c815f372426384d70d6d02ae05780ab08f908762bd821c909b2a0450289fb08ed212e57e866700bd) (ReplayFast.packedGroup 6 0x2a4c14989fb14d1135e3b681c4897b25c458f44a79d22133a24ec54f09ae129a23dc02f05991146253854109ae153a086c85d05250266590863b154623e404c84cb104e07d4086893f14d229b44fd8904821b063408640b7924629a204cc63b11f21e8c2288aa30e8a2c8401787a1071202642288aa3005e1d144f186b1127d026643d81610ad62c0405b80990fb2063c51b851514de145c540849d08f612f42c749639502139c49dc85d119523e62288aa3104e1d1433e8b2111f22bf4424833f0cc2064c0e389fb11c215ac23f48f98c76114455188270e8a2bf419f8963108514364cf880483271d1433d87cb0fa6052c0c944519642143422888bf0f3a1e7c2db887d127520e635387918e36134a228c63b071223e422887a310722ea42b5855288a311443168b1e88a3264427d8b210c760e2447c879114fa247c286899513f6114418b8a6e932b18ec1c488f909360dd218bc87d062e07542874791887615ac3c8837493231434593802f110e24ec59048f9923a18ea42fc83f03ae200a1a3c9b50bee0d1a41cc7a310f51e46241847e8013271c57d883900111bee14286fa8cf31cac42f4193946e064c0c281c68aef19e43c84137963e335409b42a38aee23e2135c2a304d525be4488a6c8c7718ec166496d8e7e1d62346c96f17c625b231cc8270f1618e231dcb210d1a1104271829288d72c7c307863b08d61cba346c02f0d19064659389cf0321052656f81488e3b2c9c43689cf0e3923b604284d68ca718343fc41498ca623b2079c0f302910ad676f82b484830904249486b819e1f1a3edc82d10d51ce636f8e7a8c731ce43ed8638931f2c9c178865b0c0e0b720a9c1530f992636413860903e9262e5e487d492ab17bc2ff8a368eff19444aa45918e8a19ec3bc877f038d04de6d28d911aaa351465f828d09a216442a48136896f39bc5938e63096e39dc72c835f126d23760e1860d104e07d2156caf311b90a0e14182ac8d571d1435549898e7628c231cc7d5179218e23c0c72303851dfe3bf87811669261e06c83f0930b18d45d4837293072ea42a9468585ea1f1a09bc54f04821c6c3428ceb19d2124c09b80050c0126060498b32928727b42e74929820a1342452ce910ae51cd61bd840107ed0dce1bd83728e5315bc04b82208d1b2a4c34642a793de1e743948735054d0cf658f860f106e0cf23b3c4cb05991aae57e886d1085192e6c88d990a8e1d9a2bac8670c9512de25b89370d5613147378574912715f42b4852c8ec310ec2b5876090ef1a7c4bc44a79b2212cc2a78785094d1c9e3c588be8c4f2bec313468d94fa29b444a8943019115fe4d28877178614ba086c10d0f6115862bf85610a6d0d6e1ad826f06b1032634680c88d0b3514590854f094e1a9c269c4d31ad11886175826c81ff1a3c06180fe8687269c1a145058a0a2c7a2cec9f90f261c9a2cdc8890d0a1882154c59b055108a611482a88a97166c2ce434584521672151c34505450a0e1a28282899f133c2a54861899e3aea2b9c4cf1d710346068857284fb377c13e45359aea14d21dec3bd163d1a6e3f4869a8b9f246c2e7439187222c82422c845164d1bd637a8b1e8f7f22943df45df8872066c27186e689e311242ef428f8b5a0a3a203c4f1080d10f6449886086f310f41bc464b9252192a129c05b04a509560b1825492b30f1c4ac497f8c1a027e41386568133026404f847a90ff0dec43f4979934a1c5a4bbc87d14d925ce3cf8667104e0cfa3a5cb1f024a1d2a4b8c7430ea1032e04580ca91df2bf447742cd95260b34346868f078e141a025c04b026e09123a8c6690ea11b6657e87430db125960ff832112c124962b58552859b2a4c59082cd112a141c1e380c8859b05842b5892485630b3415842ff85c20912027c2ff009d23a63a1813e8e6320a437740a381ae021e0518086832f06640cb81c0894f1cc425348b185ea102445888a39742228a027c199009d215644e8a6886430e1c4b241b7864206da205caf911d10d0e205834310a9259617585f30bbd1ac657e88270cfa063c358485b9b8a0212096c12d163d098e17385ef10b6071a0a4cb1f01ea0522102c20504c51e363a1878d0f9d25862b5895f8be6154a10cc865043125764e4890091df060c477495b9eca0ea450d870c8d5f15ac357495990fa21440e1481d936a29fc40e49578be60a4a4aac97d0a5d254e1e08546903b207428f486b8c121dc2370cafd10d627dc370485b90ca216c299458995fa19a441b87450b1114860dd8b470a4125464068bcf100d1aae74786aa8dd31a1c41486e8929f20c440646dd89ae371217dc2fb0db9158e675813719d111fe23f8b6f08f10a3e2768563081a0a3c0f6494d8f1616324a5c8170e56201a2c6c72f0b1904ee09c813a897f0f1c283448f9ec63d941d484c1097e123a49ec4930469177e0cb85de8f870a5c08a47c1897e11fa295c7c10f8614aa1a7c829069d22d62f988b488f711ec5d384748b2332fc6a2893d078200142c841298c0a04a249dc93f14da2a0449d47ad9296033c3d6494b8d2a20123b3c767077e3712030cb21007a018213bc2770a4925266ee827c8dd31e2c40b880a877b1ba410c83bc880f16b42038566928f1ec4414877a80a710ec2178052915305844544945904e1ec43bd494388be29c24a0cd730a6924fe5368bf914d1)) (q (ReplayFast.packedGroup 6 0x2a4c42742d3964e0b4c40049dd822e14a20b9cb1f105219a40b9417b905219a40bd416f82de18521d6ced5075a3b5a4e1cafd0e17032426642178616085a28ecb1f0e16270c28e4833905a03ca1d3c3a7163d1bae57c8833151e1baa4edca93118d239e47081c68477239c0ac823a93b31e843a849d789c200bc26c42b1856e0ac24eacaff15ee15624e9c0f901ea040c57e83b8924324744908924889f17dc22749d18eda01aa387c56b0e1d273658f84250cd21bd217bc44b05ed15de58f882d0d3a15da4e5c1c30362194a4e0c27103891f062b488cd0f820cd40ae81c48f830b0c3e047d582b2005c148856b0ed91f4e58f89cf03f1018e413806282971f4c0a587ca8aa31f542a887cc931310ec320847c9303294c4c4474793ee1d1a4bac66112fa25d2485cafd10da28c225bc66915fa12da431cb1f0cd22724414869d0a390296052898085ef139c17b45ef867e198457e8745109219ec0e385ef10ca28ea17bc2f70e01117e54d845f10c50ec61d888348d930bf4485450186221b2227ac4f50a022cca4ddc45705d526ae0e0844502ad24ee4d2893a89bf15a421d84de855b2a44156498b84162c824c1c9f5152229a24bcc9f5152229a2084c6690211220e2db8307110523b657b88ec9287226c4a1490f9306155a476c91d13d6243a469c43b106b0714217883491a317ec19788d0821b0b1c086488386f623b2307c60f153e0c02044c07f011211d243bc9ab11a51f0e2db88828cc70a143314047808e0702373c19b0dcd0a961528b20895f131c5c684ae829f05d40a787cc837306e4593458f9602163a042c7c3010919de06286768a7b247c43b432b88361094436832a8a7714ec29e4069902e01a207ec0fd164d21ee070887a92bb24644ae40ff818e03fa428c979163d0b6610382d88df7205c37d445193ce1142151c919054507e60fc8b1e8f7b114c3de420b85ee082a3bfc77f165105260a48b2888172a74205474792362142376c91d0e8d17962f28b208cdf262c3e9430d90621bb20fec3090cdd032e0fe80ca819b0c3406640c9923e0322230c91f08c11cd62db82fd0e6926e600e801903dd26de54888628bfb15f456785fd0c6118ee548863a8aff15fc594406b88fa01ac0dd474d8bde071c432874c8487058427782428bb7176c59049b38f4615f455985528aa31e8c5818ab50aa11b4e57e86d28f131e245904353964e0c6c5a8835293630a4431a44318af60af421849af888218ca41ac2c308fd097e12f81948d3303e407a8a931069118e58f86090d32118a080c19b164101ae013806a81f7040407d49ad964e0c1c28186488b5f2c7c20d8057008107b62d781ec93572edc46747f9912a1fe24d0ca910f2e21524cec80917b220124cccb21050a05843258b79036519d633a8a6c932f2bf4330805e932b101444f4991938a2bcc436892f0cfd214e53e8a6a88a3214c382424188a209042a74315838a0b0418a44218b8e10824bcc29700f912de4e482f883c3144c25b416982d207822f2c19b0bc925c6410882f045919de3a08676886305842184909863a19d65fd8a6a842719d44848212815f36646da80ae8d572a7c355489d964e271444e886d0a61256618588910745241634a83ec8bcb138c2f246dd950206ea2b8c571120914f614685431abe25046cd853d0dba0212476c40510d51f8e2b5843b0aa514e629c81c68f8712cc47640a9963e02a43e145218a422c822e5c08b0b951e1620f841703d11bf621c842f08390b6600682d9011e149a0f7c1ef16411bb633686ed02291bee14487e2836b2c84144816103690816593888715220812325c6fb16410f0659082850df90816593886d139e14c2042c28d0a86357c4a084d10782192c6c884b3040a1e140424637884a106c31b490b8c36139c26c466b82f619aa33ac6751216084a26fc5870aa912be0af84af08f10a8e4428978808b1ac4022428b89be16bc14582a28b9705842e5494f813614ba323c5b70c8d24fe0ac84128daf0dbc36b483b85be25623f7c83b08ed1bbe58f8057129e09121adc34d00f20d220b9c9c902e50d5e1ab835d06b50a7614887ee83e30a740f841738dde05ca0f0c19b0bb2078225bc0cd03810d9631483ee86b709e41ad40fd926e12dc1b280fd0c02153a211c585084607c2386c29112491ae657e870c87730b9c1dc81c684c31ec43a8404584c201140e2423b845e08ec111441590621ae211fc23f046e104a0edc41503b5248e033821a920b09e410d45d385be174a13cc27904ea071230bc2030c2d207e40f880c91f305ac0f047cf8f9a1f3c5ed48c1840e020a323c3070c8d011604880448417139c10541f9905207e243dc2f30e091ef60d0820302e2239a03ecb1f02461ef203bc07700fa0d2a358c25f0d611d9e20d88c08d63057c209463b910e29f44f18a748997205c3498806862f371413e4099862e132c04c8a930b6e247c2a0c895097d132e5498099099615045408a6c8a8302642658a93164224fc149851793f629a225eca3917aa28d218bc7670133026425e847b0a2e142c57e891f12360e241858a93112a0c5c2668015002217cc16a4517897a221c593451595fa25c225eca93005e12f45408a6c897b00bc54984bd13c6141a25ecb2108f60e2428a818d0526111c48f831795fa225418b887d0f6212f228acb21005e) (ReplayFast.packedGroup 6 0xbbe4a08b1f164e2a444438b290f160bbc2db878f0a0d0bbe593837b080a21fc12582ef07ed253615e819691472a4c538489d9146227a43fc425138a21fa408c89d164d07e602d81f88fd31a843ae87e883f32c7c34e81f88e07181438387028ed7205c3fc876b10212506125820490c3092c3fc83c6903f0dec4a046df8a92216a1a5c6df06962182063c0c5018e253238ccceb0e3233a2409c7a30a6d045e7368b270e72045a023c437008d200e409881e8f3736f43f58dba898b008c01085ba820703e408188028037006400d85ba822f1314452410f822e043c46444eb8fbe3e8c275474b8f362c7a27ec4fd08961d2a30bcafd0cce185a408c10b102128063ac82a28e97066c3a541a38876068c27e84e11401285e4cb82f0935f013c175494b8296071a125c78b0ed61dea0bfc86d152228e40bf824a864307f419040a989e202a40e047ef8f2620320b4c1690389162e18385b7135d029e58f80cf014d04ae095824486672ca42b484ef058a10044db8a1305ea1fbc16b858b00760cca283c94b13ee141a50aca91097d00b658f841b086e035c016498f858e0b1443b402d805a045244dc693131d1d0644d874080e301c436d458383a2174c58f41f18b06107c0f84a13858a15a402e4a118e7215ca382c91b0e0927c60ec85ba93b3066c4c14655936a19524e6ca910f1d26de59482c50ad20e92109c82b0425047e59482c50ad20e72053cb1f014e048c08f498f925e1fea193ca81064d260659081c10c360f02475c37b08021a12438c5b711d51c562b580448ae7229438a8572877f0efc42c45b99cc639bc3418e771d6a218476785b9053e135477144c7898e21c21bfc69d06fd16f604b85bc913b2a4444e492b8afa243a32ac8170ca90fb61f685e1125624924a0c56911a9144e02d85129263091c127811492530a444c249238ea227643d188b2921b066c0df47fd8ffa070a46ec5d1141922ae2e885de8baf175c594483f937a0fc2369c9cf0da51fee4d48716834f069c59347f389c60a4a3cdc8290fe501b603689228bdb152448b87af09a5139e590819b09ce17b23a5c4e7140116ee41f879a899f129c1a584ce85b7034c16d45259a8a0a321a5c5bb1ced07ce0f98b9506950b4e58f841b0e95083e25a8524802f083c3094015964e005c00a843705a51b2e14482850d9514d651889811155103e4fd843b11d10a3614689410a6a1fec2684315881e0c520d3c9c5034d22b64a988590a8e21ae1df886a8baf10142eb47f78af61fda289c0570ee11176593851308ba070230bc9310c2d21ee59389c5131d21ae6d289168f97209c3e5447988fa2e3423c458b915a1fbc3634105820a250429a87fb125108a62c582288ae73a4c2b948619d262182267ce93099d1b7e74888608b3f1b7c2cf46a98d52167a13ecdc704f9151e6e3890c81a303446ce400b81a2002a152c2a50a8d152615285488a8b0a946cd428d851a15122a1c28d0a850416082854488df031407380db152611ba1e9c42507a514ee3cf879d11b9021629d80848cef039c33b453d910a14f2382c9f70e090686448887a82a306840a8484585ea21aa3bac19d0ee905c60b888448d3724b434d488d88362732444c9e3136d03fe06280fe8673031c19c44038022100a0b7c1fb02dd1f5600787d48e8f223c3a346539112194a420c9c90eba268a228c88d125a114238bc8850e2d08a615f89f10451183e3348afd108112ce416860e893b12cc24e489b963e106c4ca42d980260b62382c89b0e09283e21788cd05591f4641389268e8313c421b411386021d043bc81130fa12836271861b09b11fa634f87590fd21c12425c425109518ce3198b20834f14c40d34a09812e15bc318c2030c61279e03a895693bb191c58f49ab95260c024cacb1f00ae02a22e5c015001a0a442e5487b8616221c4ca8b26882701b420944678f32119c3e247318b9e01aa351ca9f11b9108630d89aa870310841c045cf810211da1ddcb1f0e5e1cc20b2c91b077505460a8816508ae053219cc0e7067221ea0c6c9e70b9e0634351453193ba14c24c7cb27110a263a503c74902e204fa435c40910d518be0ee828283072c7c0c1862f038d281607080c301b61d640314403802a100a2bcc2070522100e15d890687a719a44b542879652023c1e941ed8af20a1c20181ec94071ec41a74a0185fa16dc26c477588ae1dd238ec30b060e1c724ffc389123a154a47fc08f0381168e7378b270b3e168c47f86a893fb0b040e249f3858e232a169cb2708360b4a41ec123107901e659389ad060e106c02b8079070527c605789488aaf155c5d5855491a30b1c46847898f1215224f4c81510362cd2422c749104e1dc23aacb2710da2a7c422461790da1d52229c4530c2d09de0f1815b04ed0d9620283648b4315ac21d85588b3f167c2d085bb1cf5279639f82609387221c436874713851df6064883a847b08e411e811489a30a3426847038cd2273c38146db8b5a16cc5994621809e188232dcb27110e196a2fcc2f10bf21b6a1bbc37b06ed07ae0f5877c93c3174425d478792321e1a4efc021004600742b488d292d327d4284480f905a203a433ca3317f628c241bc82910151a6e4e2886712d104260638b1f106e1a6c4e481088aa320dc3348550922736cc6e446d58ac6244a10bc307042d195632a86d4909f)))) (q (q (q (ReplayFast.packedGroup 6 0x21458f81af0d0e1d840798164848327ec28442138ad605842bc82bf130d021600b841b165226d4413856b15261d1457e8513010a209c33e8a93019226d42fa856b002e1d8421d8165048210ec3a388270cfa195c57e8745152603242b587a3040e080c424814b086e071c3e482e70dfe215c46d85330d7e287c1098a73112a094c190861d05420952120c5a1091a126c25086bf04ae0d2418582f514e62c841e3847f0bee27ca042c911010a2244349896f12322c8428b8787001210d45408a7f0d7e26fc357810d11c2026c3bf859112f614ba042ceeb104e2a4c33e8afd1652032426a8eab0bea3ddc79d8017197e150c6c880d10a4a02bc0058f4f09a639bc488835d1b4a02141ae8da50bea209c59480c909a639bc7a78eeb0e8a005c54985130cfa106c26a8eab0ad63ddc79d8cbf0a8636440688525015e002c1af8ec102ca0cc466a83390482045c39c82a90b46129c27540859cb214242a589fb078e24842df8ec112b60c5c66a85a311160e7c27580850ae5095e329825686bb17d459480c912221d1c4da856b0a1227ec4fc83c706521cac2fb82371642087c454809b0d950596334882715261d1457e898d0ef21f34130818105ce059218bcd91197e14946cc8daf0a860344057831704821e6c35383b919a906be54988270e8a1de457e86e1163e19a42df86870dd614743d883c70c1e24540d787ed13d21c82198c2f50e8a0ea4247835d063621bc46289fb0a5109664fd8a2e8037364447884c5003616ec3008258865b22942b984c50036180442c42bf865a0cc423b40fd9b2232fc49b80fd02061e2424987af13e109663d78258850715ec2f540039e762ca475581171d6a0afc76482cf0a0e1f7c1b088af0f66171476a8ed7076e125c4c9800305050df625384cf06be1c4207acd91197e134448b80f48673364466a8b211b4a355465f8d4509a2122c58f85251b3236bc42d80850d4e1c6419c427d916e071a0c6c18d04f902166c88d451642355465f84d106fa14946cc8daf10b61c6c042448b9a8a0df2139cd91197e14946cc8da51b5e3554139427d904e278c29d85ee8483364465f85251b3236bc2a180d1015e0c5c13e82410f11005e00b8889164d0a66359894a802f005c3e8848b053114a657e86b9071227fc46a87a30295122e5908b271536194c4e185b7088215ac45389110ab2243c241848b070a0e1c0d088dc853315ac00b8b271536194c06489c30876095e54d8afd10da0f1c427829904ad134e191897f078d12c618b886b04f903a666a88ad01d233ac67487af0e26134a1dfc77f075109ce294827310b2090638c86d481eb090407a8544853312c435f4017802e0a6439b8b2685330a645938b2906f6194c00b87c3153e16dc4b988270d5617fc4c287a30bdd0a6600b8b2705310df665f837d122d02166c88cbf0a4a36646d7808501ee03e435383be810b36442928d991b5e355426884d30bda02121dfc4930dbd021604286d510b50df634585490bda03e424943399b22355442d8791010903a61be8d4501d106c62498548802f005c45f8b29164e194c0d887a3116506c6593865c802f22fc3d58b270ca61ea44e581b1002e2c8422084e302c22ca42bd8477058e0ce21bec3bf0a510a1e594837d050d0bce57b8a9f10da1d141798a3a8a8b36442a786d5093914a66d28daf10b220e4456443f887e142c30c84370fc912e63488786870312e41c0862e8a33102431f44b7925a12da243c56912bd0dc625c837085570aac7a14371890e14a2039c37100e502ce059859686c33cec1b041dd9e760772174c59d05d1132e4158626892b1d1c500431589de0c52169cb1f019e0b4a063c0c70f16132a1cec5d911f20712135c86d0da5077628c86cd092a0e740ee826a80070e7400187648a530e7414143619e860d82275c5a70ce60b3c275451b964e285c29443619e7614643668495073a0a0c0eec1dd0b8a146c1b08f4e85573b7c155451f8b8e3db228dc72d0b8514663968f5c8a0f3b3c77242bf9d9a16d2005c00b057d125e7d1855c890f3e8c2b6439d9f461592193c09b0a350c861e387fc85f7003417d42db80260b6a177c78b10050b765098b2883e316cc0f842a589c60c9a125c5bd1651042606180c50211089e06d867682a3080c0a840e981d20a920f6c4e503d90686101877481ff228407f41179422045a074c28d0a89031e0d080e908c21d1c3c58829018e16344a883c70ffa1ed436c42139522095a077c81914fe147a076c8290d0e1c0a074cb1f019e03a414b80ed0836015c12280ef16421d04190889e82c714640d940ed81d22c9c54881a10dda092c3fc8761164e270a074cb1f019e06843c5871f15fa1d1c16e841b00ae089c5d08817103a1dac4da80c910c20e743fe87ef0f4e1bbc0b1830d0d5a03bc07680e90f1a227c2ed821306161b8a113cb2105ba07f40d086ed15fa1e2c17781d505d6089a1cec78b0ed61df216ecb21073a162c59388870f16092c57e8a9105ba121c24b439d964e221c0d089cd05dd089e58f841b09760c0c06781fd050a05842b583ed052217cc0458527044e19b43f0877685df092c3fc877c848f138c2e886e683431ba40d04239848e08e429b41a196520dec1778b1f0836033c32381a10ad210143c5881716422c7c59486750dde2a0407280e901da0e742ed82c311e5) (ReplayFast.packedGroup 6 0x16dc590816111220fac1f389a90d2616cc2d68b27163e106c2b5801b00ae03a448c8901138e1e9c21a8675102a206c01a8a8114f20bb411685db03be17ec0818075040e1abc04d802b0a5e1b443e282c70272026423a80a5069903a600185b71642058444886930ad6006c5948a931222059418e80b7086a2a0416182bd0d5e02bc0744103820622f429f8291057a0a4a081c08f0732255a057c08f032d000e5938b1f083615ac00d8b2102c202bc00182f503622c9c58f841b00060bd405788eb16520d0c00d8b21009e15e42c5810283630fc43108449057d040e59489190d26240444889c70f4e10d433a881510361abc53c88c3045a253a001c0af00362c846e88b270b1635142b581b109aa000c18183090e820a440818eeb07ba1f642844003964e006c590858b0362000c0e880c9152612fa001c1b109aa396405787d1163e006c5908dd1164e162c7bb8d45083607bc6d280030d262c9c00d8b210b1606c448c8901138e22440578b1f02c2106c2b580570f4e10d433a8815103600d45408a79045a084c1bd87c7072e0e5445e820712ad084e03a8207070e1f6428440039dd60e8c00141ef963e106c4ca896480eb2c840b08a810bb626d42b58b270be6255c35f810d01022344297806b0136065c03680750dae0c6a0d8c2130d2606c40e8810483631a4c5908b290362081c0478435117906c63e88b1f00362c84593858b015e106c59489590be626c415e8957150219d2082c6e100c502be58f801b164215ac34a80d701b217cc05784ef0806241c2bc8197058210d407440af8fa22c7c00d8105015e3bac1f486951642036406b8b270b161e9c40d8815086a26d42f98161083615ac02b83e3079a246448088910e1a17842ad89c70cea0ac45408a790ace255c05581ef021a176c11682bd00ea14443bf88d10a5e0c6c1b7842901360db40ec89c10df502be08284d50fa22c7c00d8b211ba2351472c80d901ae25946d28b270b163ddc0578910820b2c7c06c87d101ae2ca41bd84871221040e72c8f770ad6369405783870fb21422057c7d1116a000e7608cbf0a863644005834501a2335408280af1292168c755839f1cde222c6cc87d11e9e2c9c79d8daf065a13ac7b18f6514a206c47308e771e9e39bc5938f3b09d6000c7b18f65126e13040814213964e006c3e88b210b162ca41098303061226c44fd850884271f44594837b164e2c7c20d83a301ae03642438910836304146cc8cbf1b5e21642a3879b036101ee0e28659164e0b5c0e2807b06a502260448b28806b190c01a811c8113022416183a4806b010c01a821a83df0fa406b850f13ce19220afcb2900ba025415e836b05221192098c9fd01e7057c26e847880b32ca4162840104860a1c222400b81a2002a00dc01b02ca01642db81ee80b304c42b5805901e6244429b88bf0f3e1e7443e813683df1c8c28489f7128d05964fd8bab0a1104de24686bf0ce903ce2db801a80b304c42b5805903fe03cc28489f913ee14dc3958b21021707fc11b8435115103ce2db801a80b3335458f81310ad632fc2a18d9101a214940578dd1129208a400d8f3b002e35546d2897302ca209c3a28afd0b3e16dc7bb85091526134c32b89110cfa0f1c2a08a6d0ef239bc0858a810d7e1ce421a8b211a8a04dc26e88e106fa1abc45481610526398c341875b00b202041a585bb038a07bc2b1841101e6396475b82af0a0e088c79d838d07323b5475685a9056a0e6c14f821284472ca475584d50b720e6c15a8213855607720c5c05b06b504c600d85b712d1046e1e385088207294c42f40fd88020a1a042c3fb07f1012e081804b0389006e042801b0fa222cc3d188be80371f4407e801b010a005c5948b2109c611042b580c9060e1c040cf8681121e1bcc386811700021cfc3c041178f4607fc3a840fd8fa20214590801b0d0e1c8c3a28161105a15ac3708afd04c21ec40ff83b3046e22ec11140e9964205844e8401b810a1f4400b8b210036138c22083070e02244434087e280371f44042844116421fcc16388a71652006c4d3869312321dfc0748afd0e8a209c549867b0ef2238448a8535038e062c0c088490f9e1ec40c78967097103a60b0856b03fe0ecc11b84350445006e7558dd11a8a2c847a787d1010a11043f982c7114e020400b8b1f19aa2ca479d8eeb08362a4c00d8b21010a1f442208017060e2a4c58f841b1dd63aac65f85431b22034429280af129208a46cc8d551a8a1344074859f073e3d3c3f988a7010233542b58b291e76101c41387450cfa144c76084d501922bf447085a709a61e0c1678e6f0662045c2e086730fbe22bc7b783711ed63d5c7a187b31d923ad43418213063e04dc24e8559069a157c6758ce90b0a13cc09d401b9cb226d426a88270e8a032457e85130cf623843c18ec100362c7c220856b03fe0ecc46a824d12620e141c380d90841006e6d2891109a624841df801a81eb262423e8135085d006e65f85431b22034429280af001635542688d9912a612c415486a9073e169c16785c11cde222c00b88ad065a03d407e801b0ce63ad42ca85930fbe1ecc15988af1e86172428f8f6f0701040e58f81310235006e6c88cbf11e2006c08181d90b3224f20b2c273164103f67308e6f1cee03f2079c9b90ac608d2042c5f5010a24441208634810b209c2fa8b290192)) (q (ReplayFast.packedGroup 6 0x2c840b0840708f212a425580230b6601d401a831508ca1e643b6827f0c820d641fe81da804715ac21d816108f2114c20184ef164e012c3f185a1070e0bac244819700aa0bec1e880228057000c005856b087612bc593801b163e2c840b084ef0806114c115804f0836143c134857908cd008e59382f50a160d2421f80550c5611da005c0230036000c3e88b21087615ac0058b270ec2162c414802b112a1dec09b881280571d1c034877c8047006c5938b1f00ae000c3e88b2108a610ec2b5800b0a16162c00a841b03e2143c0648023006206640cb82eb05221c342aa85ad005620c43bd879d10fa04da015cb1f02c215ac08a8245005604d409986af03562622018c01b1642008c0f3800b164e03242c58161117e00c43ce87f90d1e1dbc21a86dd12ed00c600587471289008e00587d10006006c593843b164203242298b1f002a143c28581f10836015c0b0856b136a011c217803108fa11fc35f802302d6065413b84ed09d20b1c13c826f166601340d58199032e0a44032802b022a072a026c19503c61d84593858b08a610ec2b5850b117e24443ce853710fa2bfc4658a6d10ee17ec3b483690a461f3c1a682150cda0c2421b82eb0a4d011e58f841b0b5e119c41887a30ef500c621781c500ee11fa005c01b164e002c0268b290af6000c28587d108760de4590816108a600c40cc819705220a7404785370b5a16cc10e806f03560cd44c4848900e100c6593801b1642000c229800b003200742ec816116520de40238687105200c43d182910c3e01aa018cb2102c22ca41bc8435037a22f401888fe808f000c3e88b29164e006c590845300160de421d804d0af6142c58f850f008e081c29b84a1091a07cc324847f0d7e0dbc185898e80e30d9c0f9406b806206f2016c829124d002e0018b2900160a0c590400b805a000c038800b012a2c82005ccbf0a8636440058e590036000c594802d00e237441a2843b0af63ab47378f3b01a210bc2638b210dfa234c4ef84e91eee16640b5819504ee097c13782791b4a20a448989490b46222c1cf8ec10cd201ec36d87a5075a351445285a7051a19cc6cc829f1b5e21647308e77126e3ad476482b503ba01ac0448f42812b20a43438099012a1e8c402409996520dec3f18910812b16cc2d68b2906f6058404a843b0af61584232806f07420fec36d809389d22622044ceeb0f6501ee1bd87e306ee1e8c1714071805a20a4493402d81122ca4001843b00362c9c58f8b2108a6005420d837b0a1e024c1f6802d106201c43d1877a80e3006c58f800316522c84593807b011210ec20d837b0126114c00a850f07da00b414a81610af6158423383b1150213a436d83fb07ea0c2c33a402d88a62c7c00a850f164e106c4ef843b00ae15ec28585af00e20ec41ce834d0356065c016808f1179024e2298b1f164e0054287841b0a1607c402b843b0d26224404c85ad07ce0c94400807110620a5404987a3100902664c28910812715ec2b0853706da122423f86bf131d01c658f841b13be10ec02b857b0b5e091441a83b101260654274827900e102264b4807b80362c9c2c58b2080eb20a434387a31009012e2bc803709de1a1c2bc804b033206d2001c0030d0e1c8c082406b8d0e2c840b0882916520dec2db856b13520f2c44889c9134624b42868a03121210d43d181d115021abc3b68089011e17644ab894d0db901a63d8851480971e8c41b4035807610d42ee402581ae0364148896080072c9c01280030b6e2e8458f801b1642013c03580c9006a1a3c54984be806b2c9c58f841b05ea006c0258ba1009e01ac1a1857909de05842d985ad0ad6015c3d38435006a1abc45485dd01360d5c2fd803b0da20d3403d84f700d209d409d81c9048901ae5948333058a100414385f280972c7c027840309de1a5406b8907032e0cbc0da87a6804b00943e8800300362c9c58f80570836012c0ff856b126214dc0b2404b963e1f442b58b21004a07fc34a80d701b217cc29b810a804b01d43a38025086a1a3c4a2402580960c2c00185b70cea2a04593830906060a441f2801b1642058458f841b0ad6015c01a85db0a12059442686bf0102137403581c5039600941224075964e012c18483030522000c1e2830b164205842db8ba10ad6006c594815f0a122a4c0b286e112e625144fc8977016e1a3c54082c3086a01ac05786ae8097006c5908161000616dc5938b1f083601d40258747128a02643478434813324442b58b27163e015c01a8747019215ac5938509152605944a289f90a8225dc05b8a810d7e0b1c04084dd10ea01ac36b81cf0699012e5938b1f0836012c0018ba100ea0fd459081610b6e15ac594850915262444370897313f2150405b83930e5610d445e4075922201d43e880030d2a10d458f80d701b217cc59081610b6615ac29b876d11521abc05a809d014212642c7407580ea000c2db8695086a2c7c06c8b2102062a0433a8895020901d60018695086a2c7c06b80d90be60f2459081610b6e2e842b5801b1652057c2848a9312e627e42a08977016e2a0416182bd032e01aa025c04b03a21a4c082404b8fa2000c590816107d60f9c4d48693174216cc2d68b27163e106c2b5801b00ae01d414b81ff015204642d78115088e14dc1588581049208cc2ec88a9043e0a2404d86cf0096083c09d40758006) (ReplayFast.packedGroup 6 0x220c5948919134a209c3c5880d0f6e1ee433e81a48057142426d83c6801300a459388270f162a6c177880d133a2064350869f164e271444286390f1621ec00480490cc21f745768847066e1692014c07500520dfc58f802b164e14243a38797133a106c067883101d100ae01480ef054500a607680d1165201d41bf8b1f11220f841ec83eb080a16cc2d683e70ad202ac07e82d301ea2674418807d164214243f8867513ee2a043e080f3122221e401a85370ff22bfc2c0805b0ec60464433812701ca21bc015836b0636057401440fd80ea224459383631536271407780730c8a1e3c3ae88b90e2d03d603a869f0d42046a079c4df102e237a077c075134103b603a896881a32ca403a80ab103e01d44b440ab93f6142203ac07506fe2c7a03ac0d1165224644d280ab00ea22440778747133a1d643cb87931046089c4068825045a14aa068c7d110e102ae0558b210b6e0c1c0688b290dda110407686810ad62352076cb29134a03bc44884e31232136423d82c70afe25c453c89350c9503a63498879087a17dc02d812b0ca9034644180aa815f16c427f842281572084593886d037222144e2835111f623f4057882f0c0e02aa057c8710fa102ae59489a51232125433282e881532dec0d940a5963e180c08883a681432a6c4a1846a813b16dc422409996520b9c361852c812b24bc0d3408d811a2cca047c4e302c21cc420e408987ae0f4a026c07b009a008a043c425111a08644394085952616fa03dc7270006278c28440778faa071203ac9c7081501ce59389c50ea901c60f5877080d72c7c343810910c61efc035400d801a0b6a037c7970fd1009627d8024808f011c58f406b8d121e9c1a786bb0f3a2102034c61b05ed019648c889880bb09f45944059923a27ac56687528047008c488404b80962c7a02aca930325012633087dd0eed00d644386130ca6273408d89f70f2a19e2011c0230f1622fa011c023000629f44f185b71145008e001804900aa00d45938b2914fa21741a38887136a03244a181c3054e17e43bf802307122474495403580062c84024805500b22ca4064803500ba223c44a87b1117d0176429844b09f60c1c3f18387070a283202ccb290f4223b202ac049130a1f42011cb2912fa008a024c049000622245934049800601545908049165203240d789e30b161422024c0030092278c28440498006015458f87d11642162c1b98aff10521a1c4f18a930e8a1dc448a805b0c6e012202ac00313c61424590858b08361f440018a93104e1d142898049904e19f4549821713c61424462832313b623bc4378349099218d4594885d136a0b9c328877f08da15f44ff403b8fd61b1201bca430df100d64da89ed13de070c43e844e804b2a4c46340238ca211b200dc22f0299002e18387008007006c0058b2109de100c01d868700061e8c1038579032e00dc0da88368007006c001800b004600ec4148687139e19a401286f50e12132c02c85b7006a27ec21d8054806b2c843438035086a012202cc9cf0996016433489cf0dea1c2441486870ad6154c3f189fb0882015202cc38904d50096590840302c215ac02780250b6e2e8401a8059087612bc22980650e49009602e802480cb028c0e0403b80162c8400d8b1f00ca00ea024c1610ad61db4098864e8077006c0058b1f1642100c27781610ad6101c0278069174216cc035843b08a612b423c81c10a1e021c18a85d9007601242ee827f0c8203d4039406b8036002c58f800300d216dc02cca911642013c02c80c900d627ec207843314d101ae57e8a9110da2c840b0856b0c9e0b1c16087050e161a3c01a843501e6135a02cc4ef16520164162895680d3002c0118b2100362c7c02e801b0016008c0018b21163e009202ec05d0fc500960b08a9110da013c2b58afd004a0dec1c4838705d62ca435c85f30c2a032423c8749140e240c47083c701fe071a012c961004a0162032c04f0af1017622989ae804b2a442b585530fb200942208854804b15ac2a98447004a032457e886d1522154c3ec826d1472103c0bf8425083610cc4cb86450a6206a2026c2bb0886275a020c1cd0081008e00580030036008c590804d0d0e166c2ba83410986221c4c185dd08820cbc3f9404d910e13bc0b08b290af60b142008283048611d44fd89d9152217544e7886d15e60ab4507817f009a24e402e405996520b1407e40238006008c44389788047006c0058b2109fa110400d8b210336002c27781610baa000c58f804f00b22a444fa8af302fe15ac20e8a0f08e2075c0e380ff1385002e00180230016006c3e88b210f7a10e42db85df048e0c3c18883870e19015628e8afd10da221c5488a7302fe12f453f83cf0779011e3438046809b19fc0d682f10c0a23da025c7070251011e4148504806316dc22088d48017006c001800b006221b43698389112e2ca44e78afd0cd225ac54880ed00462bf433488290f86248c459873d0f4617c40ba8b210b16196a018c00313ea0c8a015c4e908ee11f404084b50389002e001800b0047194c32e400b8036000c0058b21114e11042718887021a2a442c58afd10da270c48187f910ea235c28d400b8fa211042db8b1f00362ca4459837b0c4a0dd459081610336138c0f6843109b202ac012839109ea105c042400380362c9c001800b0fa215ac21d802b0d0e))) (q (q (ReplayFast.packedGroup 6 0x209c3bd4027815201bc0048441005201242db803d09c6058445380670afa0a1426c8055070a009c03c87fe80cf02a40378009050a16dc0338049007a01dc45384e308821fcc163808300ee02a4037800908821fcc16385b7005e019c0cf86810c36258421887a300e61732041c4d900aa0e1403c87570d5d01e6004802f0406260202ac56b06ea23544928aff09061e8c4138a0509b60f1c02a407781522174033807700f2220c03985cc80f32c9c151853d0d42117a03bc0670152002442e8757050a1e8c35740738d261b044034027850a009a037c7a1117d019e49780670f4624cc2db891907162ca2033c8270a1901863e8806101520024017861b0002110434088270b6e249401883750f462bfc402896d0f95018601e88270152002414285b700921f443f884e3005e110426c806100de0e141e0806680df11042b585b70aa600c43d1833e80cf11042b5809909c60a4c0b088a70b6e26c416481c105220b2c0d08485115213740be823102f101860b0828500c1012e0cf80d50de101260548307164e01242bb83dd009607543ce873f0ba2032c57e87ca809700f41838b270092185c57e869b0d4501261838b270cda2a7c024814700ce2644039804b10f61cec128406780921e8c33683e907ce0f7418880a901062582024c66d060e2c9c1f483e707ba0c44054806700922c7c1ea83e9060e06e402d830d015219b408e812502462c9c4368073153e0c2c579809503b20714037892f061e0f7418880a908b2032c05185d10bfa116a037c973030a0bca033c8c10c4a10b42e8863503aa1254594404b8f460fa41f3830f07ba0c440548083089a1e843864049860e0642022c4e50acd00f60548727050a066c01e816109c615ac220858b037e026459389c5008a0124175815100ed0126045803d0b162c9c4e2804508821c9c0b084e30ad611dc16380a9005e16dc2f088ab00961e5c474806e808b02a4188850103f2179a01ec0a9007a267c022803d123202a459488830c762c9a022c8630d7a1e9a01ec693007a02a458f8863139220a435b86bd07b6202a01ec0a90a02033c3498285033601141e182eb06f6055453e8891165200f4151883d00f217640de40458d2602a422880cf008a2bf4058885d05462c9c4d68079060e106c02b809d10de29f41c1806702b62694054885d050a066c0ec81e3037a012401e88c9133625d4214406785c20324248806703861ec412287c50e861052058c0a91652220c3fd8b26809716dc05484410b162c9c1518b2906f6012c4d8408b9136162c593404583fe022c2b5804481172224054808b164e140c58f82d3019e01e402b829710a205a2045c0a90e4e1a740b087f712ba2ca2022c0a90e4e0a14051816109c6243402240358e4e0a142db808b0fce10b401a408b81160e1c06988c1044208cc2ab40a98b6e005a051c4410051026627181610b9e107201fcb2103d200fa046c6750a2e1afa03fc07f0495021e33d86b30296239a02cc10f0ee6050c02c403f8856148201ec03f007a24ea03acb1f0cd20eec3d8866a80d7039c4f24069963e19a403284630675019e57e831304c1019658f866908c6098202ec441060e18ca02cc12f1191013e0a780650cc2054a026c1c30f62199c35a8b2905ce199c34689d50afa02641da404b96520af42eb4049807e2c8414280a90fe9011e59084e30c9500be2b585ca8057019c20940038e4e000a014c8a701021fca011c0b10172023200bc7d100f600a4011802b070a0e1c023801700d22c82015c02b16522a4c011807b05fa00a422583750b0e126c25184a10e8a209c59084fd0342005c32b877900b600bc035813d08360d22017c04908360fdc3b3802f06a901263a2807b00460bf458f833d0aa20d240c08086808f008c0d1807a805f0c64182402b80f600a4225802305fa0dec4c28375040e2c8424d84a10bd21b22014c7d1005600a4413867c805300a41bd83890e4e000c4f189db16522bf434c802d936a0172014c7270056005c014841b005a01ec01182fd0006011c59489e315262bf44628745104e21bc48a867d0a2601241a4831b07ee0c640174049965224644d38727000603dc07c805c808f1c9c015801700f6008c17e8029000610043e380d901ae10b42f189b115fe0ae416a87451526210a014c029009600ac58f882d0e4e000c4f18a930092011a025c72700060dec59489e313b60e2402580f9136a0172025c7270006278c4ed8afd0e99012639380030f4607fc2f7404780f600de2208924805b1c9c00186aa80571c9c001802b005a011c01b8058808f01ec01182fd164e01e420d898b02021d3c590845508ae013c148850f03820bac34280a30bb206da01bc02b01922bf4393800313c601ec01182fd10da2a444a1813f099a1d240e88b21033606841758441009a1c3201ac16f05d500b603d8023005a2c9c220898a805b00ac01640318ad600c2016cb1f139e1a1c393800315fa032402587d3008e182c2ff8037075e2364131402b80f6008c17e8b2908020dec015802d006a008c03d8b2911361cd201acb270f8e036406b842d04162c82016c02b163e00b2015cb290ade0dec011840100f61384162844111660b7408f89b70422083424085e509ce1b1a014cb1f0d0e20ca004c0290f1625cc01580c70052162458f88270f161d1433780090c72) (ReplayFast.packedGroup 6 0xadc4c081d50342080c0b889210c1a013200fca9f03190066003805d164d005e0048b20802b000c02485b706f600ec202800f002a0fdc187844101a1005658f85b706f600ec00780c715fe001c00a81ff0e3a003200aca9f09661d1410086a3000221a406880d904b1004620d862d163d000e008811b002a2a4c0018b27104e1d1457e87a30e4e07fc3a88b1f0a260cfc33682031706081c03d81d1112a136c1488385086e106c067889f0be60ac408e80e301d60b84036808c802b2c840088a930a82058403d8285104e15ac3a28a93011a005400b87270056135a00bc08d010202da00aca9300f619d45408b21011e0a140b0803902c607dc3bc4011802a2c7c0088045123e038406d879f0d2e274c07740158022199c022891f15fa000c5938745152601ec067841b104e1e7c4b985130cfa1de43eb818105ce1e7c07080c301b6018c055849f028a08f4498889301590046393856b0cce011448f8afd03a6000c5938745152601ec413879f12e61f5c0ff8265004e10dc0088b1f05a6033c20d8513052e091400b869f0029005e03d889d01d6038c11240118d2e004402a400380f62c8400c8285008a225c58f80cf104e1d1454980030e4e005c4b94003803e27ec4f183c700061834152856b02c2242c038808f08fa06ec466832b0396010200fcafd0e8a2a4c12d813f0dca11cc3ce88e51416000a00cc0190e4e005e0ff8045112e2c84413807b0ad60584066823f002e0e3c191401992fe25cc50a4015806a008a001c727164201e42b5807300060a140b08747002a006400f80210122190c3b6821b0ae21e8c13d82710086015c44389cd0126000a00ac0731642000c3a380cd00f210ec2b5806100fa01fc4438b2703fa022c00a8b1f0a2a163203fc0790ce9015e0668b2703fa015c04585f1002a193203ec7470f62225433a4073964201e4022406180062a0435f808f085d011e0308b1e808b2c8403d8b290e4e2444331403f9652025c2b7837b080a01fa01ac891006a0024590401b82b2006c0134035806a2ca448c8a93059a15ac040808c806b1c9c0ff86631641008e01a8727163e07fc2b580230d620a240e288091062033c03e40358e4e07fc2b580230d620a240e288091062204402d80a6804707fc38a401396420a140aa873280230a2440740078076012459080070a0218ec03940079642012458f8007061e0c4431280e5004600ec39382850b6e10142b7801301b202640088729018e00d43dd8629016a0fcc05c809c80472ca444b4007964201140cd803b000e02ec05e80bf0182058401f400780462c7c01d8007080a2ca444b400790da2c840f280470b6e00ec0248b1f0192039425d8425050a0fbc069869501ba037c21680b315fe001c44b80950e961e8c5c1817b0111008e590803b0b6e012458f80c901ca12ec44b85b700762ca420280970ade07b406380230741022604483a0800f09740034045807610340224047964200ec0cd804681932c7c590803b03fa179c02d8204801b16dc01d800d013316dc01d837b0ade003c064407380761c9c14281610336138c0df856b08820264017828b0b6e01dc03981bb05d6278404885710f0903961c4826a8027004c1bd856f0b6e080c064405d8b6e017203cc03b0b6e01e2062c9a5107d013e0278b2881171c9c045406b818a01aa055c44101550046008803a80df01bc01d40458b560112025c311009502be14d80ae8153220c01d40a383fe1f4447a403b815201ea00bc56b0e8a2c7c00b8ba110da0c8c4fd80a301ca08dc127802705d6074420c83c71096045200bc38506f60e241ef8017019e2c7c3348b2913a62bf431481d501da1a543a380f501e6225407c8b2903aa274c3a380f5164200ec3a484490c2900ee0788afd0cd20a1401d40f98a9a2c840e3873d050a00ee39384f1115200ec3e740f581de1d1454987db0f6103ce0ea87270e8e20ec3d88837051219a4193870e81df20a43078745152626343bc867d0386060429c40ed87be0e1400b82030c5103a657e82f8806f1f442db8036812b1f4404a40e78fa200da01ac7d1006900ce3e8803280631f4401840e58fa208e206cc7d11251035e3e8887081a31f444d840cd8fa21d82065c7d1076503263e887e6818f1f442f140b38fa20dd2058c7d1075502b63e8853681471f44194409d8b1e02cc05640958b6e225c1358b29071218d4007842c81270a3c3d6858d0f8a2c7c20f841701262cca02bc83110522c7c20d80cf00ae0bfa047cb2100722662045c02f08a60702041cb1f0ebd01fe03f83a080f31c9c3de802f115500f658f869d007901de2b584410faa2c840ce80728023034c16c400f801e0044188836480e7000c5908285011d01be1c380ca80cf033417540618e5e13e40e14055864e0892024c009164100f658f817b02e500ce58f88f51101009e0fd893e801302a40048027163e1a7401987a30cc625745944033804e11a458f402780c219b402480a9019e01bc2db8009050a009c594840506f6282444186f70ade025c16c8b270cce00cc3f381c10f4610c426d845e8067067c01980fb0de1009e037805500c22f24330803d104e02a41c2802700ce15f4024874500e6016c32b407380960bac4dd829103422a4c29b84a313c6245202ac44100ce16dc4d988270d262012013c0670b6e110401386811366)) (q (ReplayFast.packedGroup 5 0x14004400d83fe0002004cb33006604b402881c502ce0baa003c0d700032bf40068001104e00ec00a8745164200241428017163e00445498019002a16dc00083071642002400b8b1f00222a4c0aa803b113a26f445886470d02106c067828512e61d140078007001a209c42e8a7d009e210c02c895510ca071c14c81f50d4a063c0838962803301dc453878b010d005e00a800d0cd21b8400e4015964225cc00084fb000e0034183803b00121d1c04f805b0096005417581d5034220ec35184a5010a19c41a44015800200ec4ee806b0cd2000418385b7000e0034413803b11c6017c00a85b70f46039a00ac015000200ec2348646802b118c16f80750cd600f404181870312180c133814102421a541728519119d003e0038001060e209c2db803b06f602a458f866911c6118c007837b0b6e2bfc058400f80d60b7c0748074800f16dc594837b000e2bfc058400796520004183837b007616dc0548b1f11c61d1400384b700c9003602e8000800f0dec2db803b001e00340638aff022d000659380151652001c54f886d15fa1d14413801f0c4619ec3068017164e001c311805b0e4e00ec0008b21050a00bc02580770381005e3d886b302960a6417882e710ae236c4538b20800b001422080291641004e416830700760dec1c2868105d62ca431481d10de21184549805b060220ea008c03b00ce191a005c20902ad00162db803b00162c9c183801707120dec1c383851652217400980cf08360314002897d029205b4213857d01362c8431881e0800b002c5938011002e004c00c837b1652001401081c7007616dc20d8307019e031442e8a7d021e027a010c00b164e0c1c009841b002e0e141c38b2713c62a4c4ed802505a20d6c22e805b02e20684590401380162c9c1838019000a2c7c4168013084a009c00b800507120dec01040278056006400b837b004e2ca2015c1c713c605dc012818a804f2c7c301882d15261d1c237872f0149008607880f7005a2ca200ec82d067e02143d84013802e0dec00c8b1f105a2ca41c4800500262a4c57e865f13c61d1c0c181130e5d004e0668012802f00ec0058b27002e191c18385b7097610940188013963e00ec4b98afd0cd201a401f891b01d1004600b85b70076002c5938307002612ec01880110f4600da009c03b003a004c175401d807600fc00c800b164e005c4588b1f105a16dc204830703a203543088b210d021bc402d874708de011a005c00b019a1aaa005c0190d56112c41380151652217400b85b70076250c0508b2109c60074323868100150076271803b00322a6c443844b002a2ca4010801d0b6e1c9c31e802f00a6) (ReplayFast.packedGroup 3 0x30002001c3408b2080031104003803b000a1c9c5908285000207fc0c88b1f00de16dc1c2856b019608ec4c0400780620002002c005060e001c59480010b6e18cc00580090061002e2db8001007607fc2b580cb00620e1c1c2801b1301002600481d500262c82004c747105a00042e986091642110454980d716521a041c28387007626ac3b88749001607842c182ea800b0c1c00080050b6e00ec58f82d3019e003401183ff0c8e227420682810011003658f841b0076033c18385b70d2624141ff889d081a0a04004c5b70002028c58f80af083600ec067800d05a6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000802000088094002000000000080020084000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000802000088094002000000000080020084000000420000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000802000088094002000000000080020084000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 86, 91, 101, 115, 157, 170, 172, 175, 183, 187, 205, 215, 231, 235, 250] 0x400088000802000088094002000000000080020084000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j6.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1b435863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844e899) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23646b899)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45b899) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822c456831) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e639471863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c436831) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19224444809) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc70881)) (.fork (leaf 0x1722d44a835) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ce38c53867)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb4d62234)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 1 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be344678c7)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x121892))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1c62ac51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f636c6985b)) (.fork (leaf 0x16625449883) (leaf 0x1308b0))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2ec598ab) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x110a1f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ba36c6a8d3)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a233c66851)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1622b45582d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be35c6785f)) (.fork (leaf 0x1422644a889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023fc4087f)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19a2444688b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x5d03a)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xbdd742e6)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x120810))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14e29451883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6585b)) (.fork (leaf 0x16224446889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea1541a815)) (.fork (leaf 0x1722d44c839) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e635c698c3)) (.fork (leaf 0x102a03) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762d4598a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d2394628a5)) (.fork (leaf 0x17627c4d81b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1da394668c5)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61dc39853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722c454889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xba16c2a853)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b235c69897)) (.fork (leaf 0x15623c45883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x5)) (.fork (leaf 0x17e2dc53897) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x14227c4781f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb8d6a236)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16a2744a893) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1b235462895)) (.fork (leaf 0x12622c41803) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17a2d459835) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb0d5a2b2)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c234466891)) (.fork (leaf 0x1ea1d439835) (leaf 0x12681c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x202384688a1)) (.fork (leaf 0x13e2744d88b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2744680d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc5a899) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4e891) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x11e80c)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3346284d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844e891) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b23544c859)) (.fork (leaf 0x14224447889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822e45a899) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b635c698c3)) (.fork (leaf 0x10a177) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b627c4d893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x17e2ec5b8b3)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61d439853) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d22a453889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xda1ac2684b)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x11e23445883) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e470881)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1398c2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb6d66234)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be3446788f)) (.fork (leaf 0xe21bc3582f) (leaf 0xced96242))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2ec5589b) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x2022043f861) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1e62dc59833) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1f63cc6d8d3)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c234467891)) (.fork (leaf 0xf21d439835) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2b45282d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22844c889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822f45689d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15a2744888d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x610a212422843084)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c54869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x128649276))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xbfd782ee)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1b43584d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023c4748b1)) (.fork (leaf 0x15629c51883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a22c448889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e636c69893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1422744d895) (leaf 0x115623444))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ee39c6b8c7)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61cc29833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13225c4a889) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xee1cc33863)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be35c698c7)) (.fork (leaf 0x1962ac45883) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x4f01e)) (.fork (leaf 0x17e2dc4b837) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xbbd702de)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 3 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f63cc59873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2744c895) (leaf 0x105603262))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762cc5583b) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b23544a855)) (.fork (leaf 0x18624c41803) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023fc778bf)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de39c71867)) (.fork (leaf 0x17a2744681d) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb2d5e2ba)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822c4568a9) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1762744d893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2444788b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x18620c21803)) (.fork (leaf 0x1822e45b899) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239454869)) (.fork (leaf 0x1822844f899) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xc357f2fc)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 0 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3446684d)) (.fork (leaf 0xde1ac3184b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744c821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235c4c859)) (.fork (leaf 0x11518f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1f22e45b839) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e6354698c3)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12781e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622b448831) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62744d81b) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1722dc5a8b3)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de37c6788f)) (.fork (leaf 0xea1cc31853) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622a453889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae2644b893) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe615429813) (leaf 0xba15426845)) (.fork (leaf 0x1f62ec5583b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19226444809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023f470881)) (.fork (leaf 0x16a2944a835) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de39c53867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb5d64234)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 1 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21bc35867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63d4798b3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f636c6585b)) (.fork (leaf 0x13625c49883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1422741081d)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ea35469895)) (.fork (leaf 0x2022043f87d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2844e895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1be36c6b8d3)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1da2b45582d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1b22644a889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19a2744688b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x79072)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b846))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11d88a)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21b43584d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x2023c4778d1)) (.fork (leaf 0x16629451883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x16228448889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e635c69853)) (.fork (leaf 0x1021f43a86d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1be35c678c7)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61cc31853) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22e454889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb215422815) (leaf 0x20238440861)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be3646b897)) (.fork (leaf 0x15626c45883) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x10613f) (leaf 0x7)) (.fork (leaf 0x17e2dc53837) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17e2844f81f) (leaf 0x13a844))) (.fork (.fork (leaf 0x10615f) (leaf 0xb9d6c236)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 2 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19e32c6384f)) (.fork (leaf 0xde1ac2782f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x131832))) (.fork (.fork (leaf 0xe214426849) (leaf 0x720dc1a833)) (.fork (leaf 0x1762cc5589b) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3646a895)) (.fork (leaf 0x18622c41803) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16a2cc4a835) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13a2544681d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb1d5c2b6)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110619268))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822fc5b89f) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44680d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12620c09803)) (.fork (leaf 0x1722dc5a839) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23a472869)) (.fork (leaf 0x1c22844f89d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xc2d7e23c)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 5 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3746688d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1da3345686d)) (.fork (leaf 0x1822844e821) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1a224447889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722d454839) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b859) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2d459893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1f63cc5d8b3)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1cc31853) (leaf 0x124818))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722a452889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xde1ac2784b)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15623445883) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c470881)) (.fork (leaf 0x1722dc53837) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c4b88f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb7d68236)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de3446788f)) (.fork (leaf 0xde1ac3384f) (leaf 0x122814))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16a2644a893) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2ec5583b) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ba3646a855)) (.fork (leaf 0x2022043c861) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1e62ec59893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3a473867)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1378be))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3cc728e3)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d439835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023846e8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44888d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x103145) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45b8b5) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xc0d7a2f2)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 4 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de344678cb)) (.fork (leaf 0xda1ac2682d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c629c51883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12e25449883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1762dc598a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ba2744d895) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1be36c678cb)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12589a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1722644b889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0x13a2444688b) (leaf 0x12c828))) (.fork (.fork (leaf 0x9611421803) (leaf 0x5702e)) (.fork (leaf 0x16e29c4b837) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xbcd722e2)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 3 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3544a855)) (.fork (leaf 0x13224444809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7e881)) (.fork (leaf 0x1722d452895) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee39c71867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11a804)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1dc39837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622b454831) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e6394718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x104159) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e27c4788b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1322240c809)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1822844f891) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xc4581300)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 5 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3446688d)) (.fork (leaf 0xde1b43584b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844e899) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f23646b859)) (.fork (leaf 0x11018f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722dc4c839) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b635469893)) (.fork (leaf 0xfe1dc33837) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1e22c456891) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1762744d81b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x17a2ec568ab)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19e31c4784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15229c52889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e2644b893) (leaf 0x107607262))) (.fork (.fork (leaf 0xe615429843) (leaf 0x20230440841)) (.fork (leaf 0x1762ac4d83b) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15226444809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x2023fc60881)) (.fork (leaf 0x1ea2e45a835) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb5563234)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 1 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c6388f)) (.fork (leaf 0x10216d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63d4798d3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a625449883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2ec5989b) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1aa34c62855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1762dc59833) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17a2844e895) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722644a889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15a2744688b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x6a054)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11d80a)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1de39c6786f)) (.fork (leaf 0x15629451883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f63746d85b)) (.fork (leaf 0x1a224446889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e635c69893)) (.fork (leaf 0x104a07) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762d459893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1ea3946a8c5)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe618c29833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d22c454889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19623c45883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x85)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xb956b236)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 2 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1622b41882d)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235462855)) (.fork (leaf 0x14622c41803) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x16a2cc52835) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c63867)) (.fork (leaf 0x17a2744a88d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb155b2b4)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e234466891)) (.fork (leaf 0xf21d42a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4e89b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822fc5d89f) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2744680d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1822844f89d) (leaf 0x13c848))) (.fork (.fork (leaf 0x10a163) (leaf 0x11e88c)) (leaf 0x1da374668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 0 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a3144684d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc758730c))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227448821) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1be3746d85b)) (.fork (leaf 0x16224447889) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xde13c1780f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x10c177) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee3cc5b8b3)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61d439833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622a452889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbe16c2784b)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13623445883) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x2023e460881)) (.fork (leaf 0x17e2e45b897) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14227c4d897) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x11b806)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc35867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13a2644a893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x15a29416825)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ba3646a895)) (.fork (leaf 0x2022043f841) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422744681d) (leaf 0x13783e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1d239c728e3)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1d439855) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x116a2b)) (.fork (leaf 0x1b22e44c889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2d45689d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2744888d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2402803004003004)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xc05792f0)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 4 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b43582d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16629c51883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f637c6d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e62d459893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17a2744d895) (leaf 0x13683c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1a233c668cb)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12581a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762b45588b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x2023c440871)) (.fork (leaf 0x1822f45d89d) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be35c69897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x5602c)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e25c4781f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xbc5712e0)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1de33c6588f)) (.fork (leaf 0xde19c2782f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa3144a855)) (.fork (leaf 0x18628c41803) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2e45a835) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb355f2bc)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc39867) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce39471863)) (.fork (leaf 0x1b62744d893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1c23646b859)) (.fork (leaf 0x19e27c4888f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12222408809)) (.fork (leaf 0x1822e45b839) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844f899) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xc3d802fe)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 5 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a23344684d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844e891) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235464859)) (.fork (leaf 0x12223c46889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xda1341680d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e635469893)) (.fork (leaf 0x104177) (leaf 0x12789e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e22c456831) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e639c71863)) (.fork (leaf 0x17627c4d893) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3cc5a8b3)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61d439863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722a453889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16e27c4c897) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba16c2684b)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023f460881)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee39c63867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x139842))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb6565234)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 1 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de37c688cf)) (.fork (leaf 0xe21bc3584f) (leaf 0xce595242))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1a626c49883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x2022043f879) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e62dc59893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x17a2844e88d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d439855) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17a2c45682d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1722844c889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1da3345688d)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19a2b44688b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2102202402803004)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xbf57723a)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b43582d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c629451883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be36c6985b)) (.fork (leaf 0x1a228448889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021f43683d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762d459833) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1de39c678c7)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61cc31833) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xde1ac33863)) (.fork (leaf 0x1822f45d8b5) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x19626c45883) (leaf 0xf15db256))) (.fork (.fork (leaf 0x10ca17) (leaf 0x87)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10aa13) (leaf 0xba56d236)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 2 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be33c6588f)) (.fork (leaf 0x1de1bc3582f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2b452825) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16a2744c895) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f62ec598ab) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3646a855)) (.fork (leaf 0x14624c41803) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ea2d459835) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb255d2b8)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc39867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce394718c3)) (.fork (leaf 0x13e2744d81b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13e2444788b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4e821) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xc357f23c)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 0 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 5 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc8589310))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c22844e821) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba36c6985b)) (.fork (leaf 0x14224446889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13a2540e815)) (.fork (leaf 0x1f22e45a899) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e43b839) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ba354668c5)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61dc39863) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d22a452889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1a233c2884f)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x13623c45883) (leaf 0x12b826))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x20238460881)) (.fork (leaf 0x17e2dc598a7) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17e2844f88f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xb8569236)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 2 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1de3446784f)) (.fork (leaf 0xde1ac3382f) (leaf 0x122894))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xde19c17827)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x20220430841) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1722d459835) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17a2844e81d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc738e3)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1cc2a835) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023846c8a1)) (.fork (leaf 0x13e2744d893) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2b44e83d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x109145) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4e899) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xc157b2f4)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 4 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c6584f)) (.fork (leaf 0xfa1b42682d) (leaf 0x121812))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3d479873)) (.fork (leaf 0x1662ac51883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b634c6585b)) (.fork (leaf 0x13625449883) (leaf 0x130830))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba35469855)) (.fork (leaf 0x1021fc3785f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x10f1fb)) (.fork (leaf 0x1762dc59893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1b235c6a8d3)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1a233c66891)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x10f1ab) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15a2444688b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc611421803) (leaf 0x5b036)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239c72869)) (.fork (leaf 0x17e27c4781f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xbd5732e4)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e32c4784f)) (.fork (leaf 0x108a0f) (leaf 0x123896))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2744a815) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1722d41c835)) (.fork (leaf 0x1f62ec5983b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15224444809) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc78881)) (.fork (leaf 0x1722d452835) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ce38c63867)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb4561234)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822c456891) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62744d88b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c64859)) (.fork (leaf 0x19e27c4780f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x15222414809)) (.fork (leaf 0x1722dc54839) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c22844f891) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xc4d82302)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 2 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x252c2df4303927216042df42ff82e60b5c3da885285f32b740af842f03f50bde47c817285eb237c09088e485e72b7c53b86de85e318fc0b7428783a20a1a176c7bf11bd0bae4738b9911c90b96539887911bd0b8e50982e1835a2b7216fc70705ad0b764278b9710a50b6e5238ba914850b664c1898502dd0b5e42f885902e50b561a088df14e50b3e47782ce85a70ec41cb82d1868e0d240b642cf91e605ca166cb3f0d910b1e43b887b02dd0b1619f833b02d90afe182823685770d141a1816c85733dc47c0420b8416374a15ac20b1ba10ace1058dce855f082c6e642ab8416372a0d3c1a719d10aa60d38ce6854f069c67242a5834e338a14ec1a719c106d60da8cda853706d466c4299836a335a14ac1b519a90a360da8cd28383070465e4283838232ea137c1c1197109ae0e08cb684cf070465a4265801632b2130c20f18ad097e1078c548493083c6294245841e3142121c1cb1869080e1018c248483080c6114207840e305a10cc2071829070e603821903862fe211fc21917e908f656882ea829b2b440a6405f95aa017a11cca730f82272211bc3a9072d08ce2c78a9b0ea908c62fe85ff15e108be3d489db133d08463d489db0fb1082e6e380011b9107ee0d48adc8117022c04041f595b619cc5b18670838f30b461780998a7e026457141c1996205e465941b5999e33440b0cadd02c2190456f41ab997e2cac66041a799ba060c66f40b9993a326c5928c708017002c64b8c84801708bc05c820f18b20834625820b1876080c61581b5035607040e381f5034e002c7bf8f7d1775002e0058bc8834f069c5eb41f583ea2f820e3c1c717dd07060e08bfe835706ac60741b583f6307205cc20f041a072c101820718da31bc62e8c57188e312461f8c37184a305c10881c3036a2fdc5fc8bf317ce02e45f24211980e300c108422f841e08340e58c81190631c41158c6918ae312461a8c2d161e30ba115cc7118b62c7462e421984322f8c0ba8be4843306d45f342118bae2b62107cc4d02fe313a106c1cb041630e20e5c20d041e072c0e181b51812302c6018bf717f22fcc5f380b717c9083e1038c18841b080c613420b8416081c0fd8c1a8417080c61442079822000c6094203983e05dc61041fb8356072c60641ab838206ac5fe41c1838e07045f641c783ea071c5ef41f583ea07ec7be8f7b177107ee0058bc683eb069c5ea41cb8356070c5fd41ab838206ac5f541c1838e07045ee41c7838e072c7bd8f79176d072e0058bc4838f069c5e941c3835606d45f441ab838206ac5ed41c18382070c7bc8f771769070e0058bc28383069c5e841b583562f640da81c11eea3dcc5d841c180162efa0dac1a7179906ae0d581b51eee3dd45d941b580162f020d5cbcf034f2b545e5400b95a22ef2004c00916c2002a0cfc00916be002a0c8c00916ba002a0c7c00916b6002a0c6c00916aa002a003c0091686002a002c0051602001a0c1c00515fe001a0bfc00515fa001a001c00515f6001a000c00115f2000a0bcc00115ee000a0bbc00115ea000a0bac00115e6000a0b9cad715a62bb20b8cad515a22baa0b7cad315ae2ba20b6cad115aa2b9a0b5c00b159600220b4c00b159200220b3c00b158e00220b2c00b158600220b1cab90015054e559800a82a32abc0054145955a002a0a0caa7001504fe552800a827b2a8c005413b9516002a09cca19001504de50b800a826b2854005413392e2002a098c96f001504be3eb8006825b1f54003412b8fa6001a094c7d1000d049e3e78006824b1f3400341238f96001a090c7c9000d047e3e38006823b1f14003411b8f2a000a08cc7890015045e3c3800a822b195400341138ca6001a088c651000d043e3278006821b1934003410b8c96001a084c649000d041e3238006820b191400341038c86001a080c61d000503fe30c800281fb184c00140fb8c22000a07cc56b000d03d62b4800681e7159c00340f18aca001a077c563000d03b62b0800681d7157c00340e38ab6001a070c559000d037e28e800281bb145c00340db8a2a001a06cc513000d035e28880068197143c00340c98a1a001a063c50b000d031628480068187141c00340bf89a6000a05ec4d1000502ee26680028173132c00140b78992000a05ac007098e0012059c007098a0012058c00709860012057c00709820012056c007097e0012055c007097a0012054c00309760002053c00309720002052c003096e0002051c003096a0002050c0030966000204fc0030962000204dc0090956002a04bc0090952002a048c009094e002a047c009094a002a042c49f0011020e24e800880ff125c004407d891a002203dc441001101e61ed800880ef0f64004407585e60012039c2e1000101c616f800080df05d4002406d82e20012035c16b000901a60b4800480cf05040004065827e0002031c0bf0009017605e800480b702ec00240578172001202ac0b70009014605a8004809b02cc002404b80fe0002024c07d000100c603c8000805f01bc002402d80d20012015c031000100a60178000804f00b4000402580560002011c029000100860028027000d007e0028025000d00760028023000d006e0028021000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc72161cae10cb21aac3a542878fc605ba140cae10eee1a843a7427f8ec61d2a088c90511fe05ca06fcadd05c610dc042cb2d035d00ee3808af0807327844f18af0806f14e4571403585ae204a013cd251a7500966b7825b1ae1008e01b8023140a2b6a011c02f006e00940118035007605d40138039010a0f2406f8adf15b209fc2a9811084ff00ec01c8025004e00d40428335006e05d41e480df15be2b6456d830906720d743c0876f15c209fc354833682232b7c56e8adb05020e9c088828706a20b0c1e242818ec61dbc57082810f020fba143cadf14ea18f408881130dc61a9c1de410b95be18f418f40df95b22b6c143810b066a0ce456e83bb0f42117c06f816f0cb22b8415b842488bf10ec4af83c0879300940428ad9004e00d401c803715b600ec00183c915be117c3b1876f15c209fc14086a90f020cda236c5470dc911ae31f83bc87df168c2cd83ef08cf2da42f5433795be00940428ad90006009c0ba8553066d117e19a8339065a10ec2a98a7712be23921e4c335050e0ce41968a7308760f245b880e108be23a21e4c95f0791118e53988910f7e11864748b7111c5117e201817288bb0f84216840688b72324571445987c20dae217840686ab09fc5704085806e2b6c5028085005e00dc0128023007600e4001817506aa0dac56c445395be29d431e86df0dce153408a83bc87bb17cc33c878e878b2b740d98b2f05c10ef653a82d9071b27345cb89d086d725945708adf15b629dc2a9836b0ede09fc14081e10f021b941c686df0702041c1dd83bd064e049c1be436b95be154c53b8add06d60e9c08883510dc60b0c354827c86d725941b5411182222b6a1b5cadf0aa62b6c1e2878106d60f741a9834381fe0d0a1eecadf14ee0bd447288df02e61eec07c837b0dc90d560428adf0d4200dc56d87630076000c0ba8a7715b225942b987770aa60f7436f85e70bde05cc17a835506a50f7656f8adb074e044437343db8cb20f463158622871f21b422f432191fa2bc218ccf29031e3caa143c7630ede0a1c5708b3b04fd0b2e315816e825f03ac0974085806e00e401a802f0076009c011802502ea0c6456e832115b62b7456c845908b625940018573010a2cb415b82cb035e0e2c50983290cb20e3c07080df05b205bc3ed87bd109621542e682d7081a1ffc1ee438f95b615cc1c589650cb20f32042cadb15ba2b6422c845b12ca06cc17082e302c20214194845d081a03b41c783db0f820c92190cae1056e109218cc025006a00dc56d8add08b2008c017803b004e05d422d8add15b2259419c89390632118456e894307a22b8c4b087c105aa0c845968ad9035e15cc509832908a6171a230cae1056e0c821abcae1056e0d5a22fc5f512e50f363e08a7307990e3e4ff8a0b141a10242148987071d117649c83210631116e56e815f085e06ba22cc76315c20adc14344538b9a0c92190c1b305c60584190854f15b10d3e3b1834e889b255c175444b94862e34524444987322d441ca44458aaa2b6221fce5b1ce10cde21f833688873b0c0c68ec487f73d2c1fd44418dd22b7a1eec113074e273a1c7c40d0bea17cc1ef838e87b70eec1de83dd07b6044c0b9443f95be0bcc53b8953172a1b941ca8399020e22545a888e3059e2b8a19bc3370877222c44a839486ff0dfc7aa43fb86fe3d4a1c7c38f07f510e64ec89d715e10b0e3be82c315c110ae2ba85c0884b2b841408b3704f910363b185730b81100e08e811f101d0ffe56e83f907ea06ba1fec83b105a204a1fdc7630ae60f7c2e080ed0be617d40b98af10f6e29ac4f189d287df166c2d185e687bf2a5c538877b15750e3e1ef8af1071e27944e843df87b627244f28a7115e1042e56d866f021619b2089c11315b50f763db812907b7272c5d789ce865b03c419641118222043433543d98b3a16942f3432d865a05ca1d3c3a715b50dae56f836b0d4a0bca1e0ca7307810f562b785288227044c087866a87a718c40b943d1929624e41cb43cf865e0d741a78338879b0d4c46f432d865a04ac40743c994e60bac17a80f102e50cb6078832c878b2b740d982e1086e0584217823906422ebc44983c18f82237a1dec8231066204a1ddc8111736203a1dac90115e10dfe7a781911ea10cde56f8a77066e239417a837e87030e0456c436b95be0d4c53b836a874f040c082866a873b1ab4355816e871f29ac4d7834715e227fc33d8a1a86a7224c1a9438d95b2167c2d685e687171d345c68752871321744ff8812870317845ba85e286ff0dec17986e5020e0df607c817286f71a9c352816e86d71b7c46f86a70d4a1eec0b7435d8ec615cc2df435b8af616fa1acc95311cd0d5e57081eb04f90cbe49c832e86ab19641a1c0fb0cd90c2619a83430ec60c221a9c89102dd06ce0d98adc86a32b7c3748b8b0dc10d3e570876f069b077c13f40f381e604340b9434790b62174578434395c20a0456c876f067316fc5ba85bc866f1eec46f4335929624e41cc428795c21dbc143433381ea05ca18dc31b15bd0cbe4a1894b15c60cf41cb432d824e05ca193c8e7174e2382097c12f02e509766b7825d1ae10c663e08318864b21345cd884a86071d8c18143238f5a295c4cd432185b208e213ec27d15c10c7e53a86de863b225c0b7431b8d420bca18cc94312962b8c16a839686130c0c56c83990ae6) (ReplayFast.packedGroup 6 0x158e69c85619a461376687829d84ce33ea146cca10431099e25e84dd053a0a346618c9f04cd13766758cec897b322425ccc5f18e5071e5f981c685732fc40e342618572098425c8f6684c309847b742b9857212f425c8f64897b09847b6431986323c9c25e8f1c86330c6479844c7898e3c9425e8f1a898f0c6479744b5896a3c8c25e8f18896b0c6479642b5856a12fc76042b588863b32159c2b3097e3afa159c4431d950abe15784bf1d750abe2218ec6854f0a9c15784b71be10abe2618dfe854f130470642a5854a0a9c25b8dee854f130c6fe42a58982382a14cc299054a12dc6f642a5898637ea14cc4c11c110a5614a8299096e37aa14cc4c31bf10a562608e068417082c14a84d51b6d0a562628dc484d70ad413584d51b6909ae2628dc2848b0acc12284d51b6509162628dc084830abc12084d51b6109062628dbe847f08fc1538207198e0a6211fcceb19e1086610c82a5052a09ac662421999d633ba0e3c245096a071c1208219047e131a244cf1f14263c82240c481091101ae0358ade828705e40ac8142895300043f387bd0f31128e1d684dc89330eb45718a5709b902060bb8089010111c6238890b073511ee0bb84a887df09540a4848708f50f460bc83d081a305dc06843c595be05541f743bd93ae27641e283bc886305e40ad8142863f15e418f43df82ee0f521ecc3d915b1002600483de842300141084419886200241e384a2833f17045b685c683330ebc0cf84190931065e56d8197165206621a1c34315b50e2e1c58ae0818305fc060455f8dce2b7a2aec6e315bd156e3728ade8ab31b8456f4557800e1e3a1b0c36115c515560008798831f063c50d419183222a322a2c0050fb1150e0cf84988a831d3c570453f8e962b82297c17f0ad914b64618ae28a572314571452982f2050a1afc35f15c50d8e1b18ae286cb0d94571436986d22b8a1b3c36715c5149e0c186568a4b05dc040403382ea00ca0d7c1af15b905ee0c1817a833b067456d4523832e2b6a0cdc19b15b514860bc86228497092c56f424d849a2b7a127c24f15bd147e3358ada8a3b19cc56d451b8cda2b6a28cc19f15550a161428ae08a2f179c56c451582ee14a2289c5eb15b114462f08ad88a1f17a456c450d8bc62b62285c75315c114262f28ad88a0f1d24570426f8012128a103c26f040e329464d8c9d0bee2b62103c2071909141674481111d150c4e5708763058506560ca8ada861b0c34189816c8a071a1416742e58f820b92206c4ef0819140654d839489ff256c3ee8852898f131c6024207840e323a25dc4bb1e8913d625d8f42838f071c61844b5896a3102270cae30f5a251446041a981ca07740d444dd95c60edc3d688c8866338dc1988e38835305dc19f81a889b735bc37a8d7089b33a2447a8e8a89af255c56c44d59b5a097c6d544d39afa35fc6b78d711ac62d046ad44d19c6e218471c44cf8dbe2b7a266c39516360e7a265c4ff15b11326217833689630b5c2588172836306c456e43cb94aa293c57843c387362d1c1ca4337881e2d2420342f391e223b457842bd87460f0c1cf428395c20a3c142426595be154c179425f84be1df456c425f95c20af456f878115b1090e570829706a908ae0f981f102d9083e1e58ad9041b154c2f041cb82960cda0e0c0cb01ba203a0dac37311ea2b8a0d5c17509b5052e0a5863715b5069e56f863d0dde1b8a005c1ab0506069c0da8203199a070412f82430016072c106820f195a32bc115826518ba32742cc8c2e84cb30d4624826518ba327461f85cb15b1099662b8c4518aa31ac63e8c851925090e1218c6504ca02e463c425f84ca02e412f8c7d192a002c657428399d633d20d5cd091a0e0a0c67b81ab19f10a0e1018cc905360aa4124cceb19e5080e1418249040e3254101825f18fd09266558207191e3212103c20318f631e411581c318c1080e0e1824318cd070e12484c90996080c10384c70385132e0e38c32899312d462144c795b2300427f8c02898b36e40038dba898737cc0028df4898338043f08e02897f2b6475b89651d7112f678b8a071e2912ee7a08a5b1e7d12e67b0819f1ec509867b480091ed5097e1218c6b04c212d41068c468487097c25c81c7048512e625a8c44896f37943e18de6848f091c56f42739ade09cc6b844b5987a111461f41ad9c6239147238e371c7238ac5a78e2283530234040406995ba06a403481ac896713bc49c83ba89631e9c40c44af8de21bbc16b44ad90aa213c09184fb02e512ae43184aa876714dc364403787660ea401b85c2895721a40b944a9910e14cc29444a782c2111436e8246894b15bc2b8816e8943267c5c989a0893f126c3848346893b22fc571449b8e161c3c16b425184a22b7a24bcadb083a065a24acad90bca117c249c5f102e5123e0e981d502d9123652b89751491122e20a841915dd12263e088e8890f2c44111448595b605240db819a88f709540a4822481a3075404040cd819a03440b6447787da0fac0b6447192ca2b6222fcad90bca038c2f0443791822b8a097c8e9025e237a1f7c255049d01ae123824d00d60f2612b8170878b181c3048af0877b27744ec89d713b605cc300860315e10d4677d89df1df90cde10f8b0d04450cd64c0840684c735bc1318d70863f14cc2df431d8d0619fc57843098d021a1c57842e39132))) (q (ReplayFast.packedGroup 6 0x1e26095811f11d11e1e01e803281b7031c06d850c8f0b145c06285108f0705cc30c87a9025a20623c0c5f109d619b43becb6b0b811dc62f985f515e11db65b6845a8a9b2b640b984fb0929013e56c85ef0a8e145a011c023009e00ca1efc54d07bd1d5e3b584ef06711d4e27980328ea32b6427d83808e9f0104019438195b2154c1c045fb8bf617e4578474d89f62b62361c2d70d8605ca3a5c2d702e61ea440c47438e862b7a3a4c97514851d0e53a855e8e7b154c375473b88fe119239bcae1056e09f239aca770e63154c46f47259dde3bfa0e6cd1f039a3482236cd6f0dfe35c210ccd0d098505ee0ab817a83872b7c16b84af08d902e60e180b904311c8e68f867d1a411c7677d89f91df91c6668f81bf1a411bce3798ade8e270b3c23082eb0f7215240b947118a9e05ba387c8f30a922392386cedf1ddd1c2e12482a88e1335146a647079ade1c0c6b847058ab6041c267470188b603c421b430b8f3e15520f4c311061605b20f3c1e703d205b237ec1db03ba05b237dc84f172a214237bce611cd11bd66ea87af1bad1bce2a588e501f2156a376c8e901d6237a374c7ad1349189631285208dcf29dc2a98265020e156a36ec6ed0db91b9631989dd1331157e56f86ef0abd1b8e27e82dc8dc305cc16786df8f6a23aa36ec6f315e11b667408e948daf0c3c33146d380b21822368c0cb01861432362c3ad072d1b0e3d488148a3b146c06b851c8d7f3bcc78146b9836a05c2354c5df097e0dfc2c1824907f60aa234bc6f102e50b061608aee87370e6c5a583968d2335346b1468390262e3c40a467f885e101a199cad90aa6239417a83330a2d19ee29d88ca8cf31bc42a5855a8ceb14c428a46739336043c4d146718a262dc4284466f8f5a036640880d9103119b627585f10b8919ae56c85ef0a92145a334cae30f5a29a421b46678a9e1452332c94309de14f43b585be8cc710d4203465f8bde14dc2e1465d8c1a186232bc41d15b618d450489a08c23184456f423b846a08ec0fd4037876217bc01b40d3819e034c0b646559426102a329c92f127610e2328c9a10c1a032c06d851e8497092c596824c83db07bc0f685ea8abf18f42af464f9426102a2f3c2d70dfa179a326c1e503c617aa325c4e5035519261de860d09d2067a323caf1087227f44cf46458ee61dec21c40dd88be142406e860c8c870adc144464188b22b7231cc65b0cb205ba31bc4e7035518be0a3862382b614a2310c1470a51187e32c83d08c3b14e42f785c28c3705cc16b87b710a918664d189a10f52185e319817282532684094899a8c2b25dc4bc816e8c271e842aa46118a8e1bc4307c4411702156a0a1c16d091e050a306c9db13ba05ca023cadb0376011c0cb408595ba0214170403f860a034c01f42b185620b24577460b8ee61d641c54609807a034c019460795c611bc04683608c0b1ddc56f46038ee61d5c2a0460182b214a21f3c3e907ce05b22ffc1b7037605c2068c08901a100fe01f80328bfb161c28a43bf877e251457145eb862a0c5c0b645e992fa25fc0b745e7868e1bdc16b45e592fa178e3dd85548bc33b7477842af9da63abc15745999d1a3a7a2bfce651cfd15ee7328e788adf38f4729456d8482389a2b5ce131c4d13167098e2c8983131426045699aea362a2b3cd751b2115962358d5e8ac735246af45619a9235921c7c38f1a75099e1338d1689bb33f468b44d584ce3442261ccfd1a2112f625e857f1d1d12f625b857b1cf512de25b856f1ccd12de155856d1ca90aae14a84d51c7d0a5612084c31c51090625b8241052a0aac6ee44b7896e3852120c4bb048215ac6d144bb897215a46c644b98922159c6bb449188d615946b0446b88d6158c6a5446b871e158469e438f853a1374693429d84ce0a74689408b82ee004c15d808a84cf0a341338cfe831b24fc0c6838e87bb1da400383dc87ab224c29881770d36153c1ea43db814a028423543d782f225fc35583da85df0f5c17744238922108a0e1c1c30b3108660e18c8b043212f4651428d83860a3425c8c8c86330c6425d44c7898e12ea2c2c3190b09177e26385848bbb3be478445db9dee3c222ebcef91e0d175677b8f068ba73b6477445d19db23b9a2e6cea70569172e7438e9a8b7b3a1474d45bb9d0e3a622dcce851d3116de72d8e728b6338cc72445af9c6a39222d6ce351c9516ae1538e1e8417365c10545a59b32082a2d1cd6d1b0116866b58d808b3f35b46c1459d9a863552005c00b1a65166e0058d308b33322c14641c38b32070c631459998be31da130cf5904c10aa67ab826085373d647ae42499eae3d72101c2031a3508fe1018d188017080c0058d1c840f08fc68042038b320924154829b040e080c6654599847e34122cac23f1a0509867ad826086ff3d341bf44bb9e7a12ea2c2cf3b097513d679c84f48b073cdc27a43199e260c62263cf11063112fe78784c6896b3c3425a42b59d6a0ad2159ceb30565110e7588443097e3af2221c4431d9115fe73b857b9cc615be728856d9c76135671284c3896e3842153cde3054d0a966f082a48533377c14c44c19bb60a5225bc2ab0982130c6ec84b71bd1130e2618df689831304702420b9b52082a135cda704d509166d28244898b368412042ab8ad60aac2628d9f09aa36ba262c4c51b7915ae6c485699ae6159e6ae85659a8e) (q (ReplayFast.packedGroup 6 0x2bba28ac5330a2925b646f8b9f11c125ae4b08953073d25a649287e1072d24be4af8ad880af05c412a809300ae016c02680c085f70bec497496595c20a3c37e83548c870744321495d8eee15cc28b47558ae61d52176c89105d9256626c8e90819b2b8414880cd06a90ed647c83b4873325841cc495595b2154c4aa83bd087225443cb495595b21dd42f98512929b025410e452d8f5614b24a3c2cf02e61ee4474493d875e2bba49dcae1052203541aa492f87520e7a435c5390bde17123e8ca570c1a1f6443586310fa124b61f183e50edd249e56c895f0701248e1118b110449247627185c6910335bc1368d7086d32b8c1b38b1106d1168e53081908b3f168c2cf8d6f1ae2359c6ad8b411ab1209e52c899a8c8b24c4440892a81db170407685be8ba7077c14445d195360d5206ecad90c8a03722e6c5cd0ba50ad615a85d285330ad42e84245848a0a6211fc23f1a59080e1018d2e8ba7209c2e942a7904e3b92152c2a50dea0a9c7104917854a3872462c2a51c350ace75282b28edf039446245778aee2b622c9c59315b10a8e151876f15b516462c88ad8918302b4460491585220354321413982722b7a185c7db06151b9e3738ade8d2715cc3b985f30a11180e3018ae08bcb22442f245358d2614d42fe460b8c162b82045c00d0115188e1f286228a5714ac57144dd8b2a13723d3c7a715bd243e5398a48921b257c56c490994ba2912483ca77148924061f183e502d923fe073839691eb13ac40b48d58f5a29a446548d390f229cc3a448cf94e60b6a466cea305650f9e07383e691930164019441f883e150a463c29305162bba462c0e702d9230e1e3839e91831834319899c917f18b429048bd93b61ee44e643798b9a1742028c37909b22b8a026c04d00a2088211ec7af047920a6748844390523a84221424b9a3e0c2469041cf9a3e073c69040638bee2b6202ec24b15bd016e02d80630441015e02b805d044122e62e18b630b8922de3bb87548a07347c69087230a0522d634f869d02dd0de674483791d15220e3fd8ad88fa71f4c25f47e59c6e2d3c71c45998b320aba143c7e5050d1a364418adc83372b6c0ce8b07033519d634685510ce922c656f8d5909b61f3e6b18d7887932b6c27787ce84c703942f5425d84c60974577425584aa0f22457c33d08de1192456c631133522ae57080d51001229e56f87850e0a0cca451c889111a05ba44fca590fb1134e6bf84d31ab2358a246ca73091911b6236870702e5226649c84ef0b810df6382855b06fa238a44bc8271dc5220e21a81fa8ec31d84500851890ff2d141b2487382962662438c95311bd09fe570863904fd2196051809f10ca2b82436c777099d21ae52b897510c521a63b1814715b5219e3af853d0b7d21963ae86390a7d218e4ce8b7d134521863df8554909f051c423c29f043916360b785e90b190c0e2778302908325d45398a4a906f25d441b483d86ca0da404682e702d920e60498364906f29cc1a98a4a906b13447204833875a0d041cd412b903203640958172892717bc249479795b214245b7850e80db087403682208edb0b1436246378b16196c27e86368d5311bc1b0415795ba055c0db81ae8bbb24fc4a48af08a5b2b8c3b6852c8913122477a85dd0fa61aa2103c2b91a1a2b7456d8cf90e32081c68a8d288f2b122435444c78912131a2e6c7950b990abe3cb8795055d12d624484b488871e54221459585721652260c6f50981090615c86f5038e090471642998dea0a6225cc2b9038e12e46c842a58dea0a922d5c6f50b5508fe15c823e905f0ae41034267838e0ae413342038572080a25bc1c70dea0ae425b8e78852b0ae437a81c7052915b60e382b90dea15b22b2c2b9038e1592248c2b9038e1242155c1c705721bd41558e5289ab071c15c84d489770ae40e384ba9057071c15c84b91b150e3e15c81c7071d0a7615c81c705390a3615c81c7051902e615c81c7017111ae15c81c708d635922cec00b0b39177e24485de8633122418c45858912161225fc489097d174e3cb85d28ba31e5c2e842b38f2a0aca15ac7951d520ad2414c7971da9209e3cb8ed6904b15e42be816e9047252428c415d82ba14a2017c195005e066a410c69515c21a3c56f82b70509207e0128d7c903705cc30687b7139d202e509840686171ef4185452b8a5a2e3c295415b885e056c0fd474994ae1d22403cd6f04e235c2180c301060e05b2402c6a114ee28fa400cae105220d523fdcc9d0bee326a3fbcc5b0aee31723fac60d12ea0e323f5c14b0c6a08923ecc9750c1a26823ebcae10fab0adc14247d386a23c0a3e8c7ab02e51f3e3b5851a8f1b3bec3c68efc8f9b071c15c8d0d071d1f2e20e87c988122d5c20547c78fd21f164a9892a89bf13dc26f81aa8f872b7415b87b382be06c23d8c3311c56383c70b479386fe160c1fd87928f4f15645c284ce8f4b0e343e08439142227223cfc7db0fbe05ba09cc6f10a8e157209bc137027227423cdc0d505220d523c8c7a31335166e4b089530891002e15c859b0f36342c3cc879100151e6e11f800a8f331c6467b47979d9e25ec76842b9997e052c66041c7838e13cc15c47959d5a252c75547939ebe09823c8c20704051e3e06a86c48f1b27e44fb81728f170eb41d0458d8f42266a2c4c5890b1a05ba08fc12b023e238233cc67915bd) (ReplayFast.packedGroup 6 0x2cae26d8d5a8f6f2cac260419d833a052c4cd41238f6e048c4e94b3585460d52598c9db0f6e274a30bc61709412cbe15b84a6903702d405780b310352cb61538ef296572c342b4449b8d16126a594c4fb0f2d032e06585be962b33e456d8add1a1a1c6458a4835906a2afa593ce2b16352c9655680251af1048e09681229647010c0ce4b219b2609aa58fc6890ebe150258ecd2915752c0658084c09637390455f4b198462183258bc4fb10992c5626180268d07250c34145278c7a277431986ef0a4d2c4e2e58e9506f2233435f421f843e2ca41104b11804e353a587c77315b12c3601385628a27151c289470b8e1612d4584c4f507f52c1e70c8e2a960b390455f8e68958b295c5624b038c1a273a55bcab7000a11b2580cd5915be31c456c8c8515fa1fec415856909b63512556cd4f1ab222c46b18aac95ff363c1224afd98e22b6464287fb0ac91e4e46685d5112e3bcc78184bf0f2512ee25d84c08d7f175444b86bf0f291a0e16b868295f713ac4094af98f5a295c3804af79df6277c77e449b8c7e22fa0d5c96f02de13f40d542df89360b7a29ac54f0a692bd61988e0e8adf15ac2b74af381560b3c2a4844c8a5723cc29549f195b2257c2a9851693d727ac4f88af095db13a42f8819e95af0adc56f4ac7958e2b5a463c8c705112bae3dc846085170ab4145828495d3124c0cf4ae78f5a127228ac69f0a292b9608281f495472e045514ad795462b2a065c0cb0b852b560ec86a106aa0a3c5704ad381f20b5a2a8c94b126a0e5a28ac5510a292b462b98ad88bc71e8c2f146698a7a19a20d2c1a5032d2b3e25e8ade959b2b840e887d68b070c6427a8582936b21e44da4aa3815e02cc5514acb809e1532564c0af0a992b1e05680b115450f7e29983de958b1eb421b4ac3815a02c431987d895831eac546412382461fda289c0b30162124c2898b69009d2ade6b7826d1ae12a965b88512954718344e9838d0f6e18f40b94529828e14a24c6c63d07191a0e34184eb096113ce16788ca832b22e42e284f30329214627e8796903f2adc0b9456d8ada15ba3fbc85116d2215237ac4fd0c9512f63e084bc8b070dfc1fd870a897b257c15cc55314f625b2157c58307f5071e55187f7103e263415786f5038e0ae425e8e9e89132a9424447cd903e1fdc3e64795954a1e522b7caa30add090640f87f7131a090225cc7f7103e12e22dbcaa30b6d10fe551843e84cf1fdc13344b795461fdc40f898d096d15b63fb881f0ad915963fb881f0ac912463fb881f092113563fb84d489771fdc40f84ba90571fdc40f882a871f1fdc40f838e853b1fdc14e40b98fee02e2013c81f004d11ae40f87f708d5167640f859c8017207c0058d431aad0dfe552837e87f72a941fd4abf9546395a55ec81f1a812aee40f8d3e95732a8c72c4669928619a255bc7b70c362da44284ab595b21ddc249846788ce145a559c2d70df52ac64af84fd1095127e3e089d285bf127c16f83468d2f29f44b642ab8dde1a5a08acad90ae6257c335854c820f041c08a89ce852b207c55187f7052a15bc3f282aa8f272a942c28792955f00946ac4007800e2bba556cd7b1a8a158a555ca57012a2b8a554c62d104d2a9e40f87f709aa009c3cc838e84d309a457745678ace09123f2c7e51c452a967a38a7d1e912a8e7268aa31c9a21f47274aa395c60d0472744d39ad2134a550c25f04f2150254fc5c316ca171a138c57315b109b6138826d02e1207e69a81d91a6d1a8e20e840883c32b7c6ad8d67103d07660f08ae10d46076456f4a3b928628ea50dceef1d22286a54ec8971de51f9e3f387e902dd2a364ed89a2844b1dc43b48898805f00bc1f78224951715a42604a898af61662112c25502e2024c1124a8793b6218a542c8e3174a2382541ca07081515560b788a30aa92a0649c894b073d29fe3fb8ad9190a1fec14e4a7184aa0942146c28d0fef1fdc56c49bb9a9e358c4dd4a6f918a38ba535cae3128614f424e4a679b0e1cfc6c2428d851a02e43fd8c86949f154c4754a3b89ca205a51cc41d081528ce1bd839d13fe2b7a4e8c9cf17322742515c14b133528863068631094124f6570828f15c2077c1aa43a5874a24f250ec2451af2363a037c06f02e1286e2218ede943307441424245931a0912260c98d098109ae4c6826a8b4b26342d2420b931a082a14ac98d052915b64c6856c855726341554a17949a1dc250ac575127224aa506c92901d20e5a4ffcae1056e09f24fcc971025204540b9404b8062012c12349f7899607ea3a9c0590ea527d6147864293df1cdc56f49e9928613bc2df49e792be0b924f2ca5d10f2290a4f1ca9b111628fa384cd7d09a6136c38449e194b6296410e49cb940e12824e3c41d0811270657087d716321cda4decd1f0d0a34824ddc0251af126de4e48bab139526d652b88408eb31d643b28af0936300140b949af95360e74420497f8546097c142452d95c623bc29643d192fe0f424d4c25904a62bba4d3c161049d1a6e34c869b02dd269631f85209333225451f498f95ba0adc17c486b90d62d8c30e498d9b3a0a8c6cd42038406343468a498b867a1b124c4c6350f5a26645d5899a930f296c52b836493030354224421b812a0a7c10e8b350435181612f8289084a074430249738aa61e124b8c99d172226824b7c5870b1605ba0dcc1bd0372)))) (q (q (ReplayFast.packedGroup 6 0x28b451a8a9715220c3c20183eb07da1154223845701a61334169839b12c20edc251870f140a26243d6832317f223c4476835d10c62e8c0e081cb063a10e43ac8bd688070c3c21a840686bb0f4c52b42c7858e18ac3b1857315da2de4250889d10d61832196c2cf15d605ca163c7630ae62bb416384e3033e17bc306832d10c6228444d835c865b229444e835c828b1d8c2b98aed140a1eb44a184ef13d224cc435840d101e2ba419683d30be617d4201886f14be04f44528af1028a11825fdca6913110b4e187803f05a52fe625e8ade806f00dc3878961073d2f6e2a98ade87a718344d08ac107a52de65608b790c6227744d04b798ae62ba40b984e310d60b1c44d8bda95d31d8c5744989940a2622286c50f16f21432529c94309de0eea3aac7630ea9241e3508906921305b402c82f8838b07140b8479384be0adc5fb44839282120a28cc695121106b670b81ad1c622af42d68e810b6e172c3c9448d90f21232241ca9114a6146220cc483059210625fbc7630ae60e2a5fac961114d2fce34a89b497e306445784bef8d121ddc2854bed82c207ea5f5c62b0a3518be0f1862e843308643cc8b1c97cf3c2c25f46498c920ef429c88b8971315642ae8b8915bd298e0f28080926718c44ee899e91530c3c1d883a103ca0224292844510ea113447688ef11e22bcc4b081770b1e2fac3b9877b14c618ac3188173115224cc49588610e562f9a5f5c7850c1a218c52b4be789be05ba499c62b0fcd22a649988a917cd298e3238a030c8e298c4cd4be98a9e237a5f3c43910c52f9603a82549633275c4ec8b1897c7132c2884be183c607941864bdf94d22a8a5eecadf08fe057c12347cf9a9a1f3c57f421989ba086455d4bdb8c56266a106c7770419189631d862497b310d4203403f80b200fa5ebc77304b6155a4c1c98306152f566bc826a84db1bfc4d8826c9703158c1468b14939f274c5c089ce96bf2b7c53d8b5e970723145c14bd389960c925e8c4eb0be21702433c57d10cd183e3078ade979f154c2ad4b9f95b21ddc5654a6b973e29aa5e6ce450b6d2f0e56f8bc297672ecc56c4afd98e22b646428afd0ff62f225e5c5770a252f2654584db16cd2f1e1bd80ff04c92f165b3856509b62a2a0cdc1b703352f0e25e8ad897831eb44084bbf9c4613442b74bbd928613941dd4bbb8aa623925dcc6a114850a6e34789e4819b1bf4066426185360982471c8e5172a238a5dbc7e10811251e56e8946976b2e4c3064bb392be013a4a3c435085e284c3e08ad912be0c9427d897505ca29cc154854913ba251a5d8c57705462a7a5d7c7db0fbe2a8a22dc3ed07d6116a595c1d7115d069653481a48a57159c595824488b72b843b7893c834b14ec295412b8e0204ac22d403d95b600f40d287868c370b5c30d84fb05b92eae74882b2974b2b843b78356974727ec4eb89a28d470c143514a1995c20adc50c4ba192c219125cec9171c5d065e021819697373a4c159467b91e619ea5ccc17708ed2e4e29c88f311951afe1bc86be968b10fc55e8b44971f18b44b84aa382de1854316899a845708ac14b8288938f1e8c430449f860a03940738477138d0aa6539849e84930924154481b9546206a5c5c76f13e922c64588afe90cf250c2728866970b02e42614b839c5e2df67228abc96ef39d42bd47d58faa2b825bac46f012a08825b9ca8b09892dc67078b6a96df29ec3e089b6964b35146a6856116492db67418e9496d713142688b1a87f73bfc1fd4b679a8a12445458aaf1055239e47988e68a2b15e428a42699ade35c413982689437286c77f4ab99df6277c77e45138a262b6237ac7df0ae21bd22d2cae103be24ea152c5a50549082e10582a48b5716942d5437f841616aa14dc37f053509261bf82488b6f2ae42db4b63957239ba55ecab91cd908fe11f8abc8407080c55e426b9b2a09aa55dcd2b157526be44589ae946707645194b1f963e2b82562cac515c52be657c8ae28bc721dc2f14b3d883a281c3d683ba92bb257456c48c181622302410c1d9104124560e8891487e325ec1f84aad967a2b8224dc979093519a63348ae29543164455046378fbe18da0adc15b15b91a4e3498ad893771a744bc863f0c3d017e265805e829b052c0a6474f8e9e2ab22b4c9bb155913062b484c096c311bc10d4b5f8c7e21b25aec33d075a0e6a436cadf0aa621b239eca7b0c7e1cf25adcb5b02e6183411780fb13a12d6e4ee863b13a12d661de860d0a722a7a279c4eb09e52d5e56c8777022920ae41584c08eb71d9c3ad84388f270de474a879296ab35e42b3474f8e9e26ea5a9ce751cf92cfe167860d167e05ca5a8c39d13692d3e002825489730cf411b4245897209125a6c63f04c92d2e30689d28d172b7c31f868b0ab92866570828f1431013e56c855314f6013c28b87850c1a27444e9863d0f72124a5a4c0bd02dd2d1e570828f03be0a12297c5490a5d2a9656c8493154a12525a2c5b91d020de474a86bf919a3bac76d83510d7d2d0e013856095e702c457945698aca00942b442fb867a0bea5a0c69b13c9160e25f84b50b052cfe3dc87ab0a89081e1038aba957f390c55f4b3d8ae61ddc58f474f965635e2385cadd1a1a1c6414a430186021d3a27acedf097e3bbc18c8eff06fe1c2a1fdc319096a0dfc27a829b07f6098259dc6110abe05ca59ccb6f034d) (q (ReplayFast.packedGroup 6 0x86010801d0389091e12f8777048d06562e182a30329079e57081e70e6d305e1ce89751001189e3138970982b25d452c865c83330a4c0cc42b385663a4474984d91cc215ea5fccbf915c5304e4ba890e8e6329ec39841838306141250bca51142d304603880d280df06c45eb806e91d329cc4744c0f8fc22a620c6c8f712a20632606c49314bd302e1518acc981302cc3f54b4981fe2d22603c95f15b130163d78360980711fc5954c0195c6025410d83610f5e28aa35cce8b00a21ae25ffc3c7073d1fae56c849302e6152428744878296121c3f54bfd8d2a29645234bf985ce0d825f8c05305c118a656d8629079120e63c08172902b2d9440a437595c611cc1ba883897db132c1c04beb94b218625eccae308de0cf41b0422383ae26a41114483810a06c4029848297af06c401681fa97831d7c2e085c309d614dc3064bbf82c207ea5ddc63514b204a2538ca7115bd2ee654d888b120f241c5d6880497331a545c9ca5914852dee1f6833696f3254c53987c111161bb25acca7517712be631a8a5913411b76049821e8c1f2b7c36e86890c1d2bae7818ef3112e2334574cb531d2d2abe52d846f148d2a66503840894bf067c2e385c10132252c1b0494d852211bc0ef894c80db077c237806c947723ec4818af0945b1e844304a218d1e29d416d44df8cb2137a25bc09906c9071e25b8599038e27a626c8e608d971d3c57f42cd888a0b3436486cb00b9053e04c809506050536749844280eb283c154406b829a08f4177814e80ab21fc1b0807502e2006402a806a938f283c57848278f5e28144cd44a980b202120c8c25b0321065e0cb817085c718d441342d985b205bc17184a8833b281c0ce4155836e05540d849a58cde05ca3b2ca5911162102322cadd086a1d922dfc7dd0c890a5e15182970b7d21fe571887f06c508662ca8add1a1a345410c47099a9a07846b48708931314f449a85c2809315dc1ca4031806201241ca474f851a165468a8b1d1a9e11ac3a78026930b0f941f180d2928b13bc5028676914b0ba41b4410f94ae1eb406b87e1061e0c1443c894501ae1f841878a5715ba2e34452810f11a525164ba8a730f82250c4c286ed11d213cc4a2498592be2b624a2c2d7059e1eb440b80c305ba257c56c44ad95be1ddc373410f95b2257c3d68a350b6a281c4cd89a3021e0b5c4d684ac914b2b644af854905c9211e4a18b928d7b2b643b8895c833b2b6c0dd804303391a0e4a283ad025516d621783e1081d13ce05689dd114a1fd224ccad90c1a2c6427d8508886f10a4208c4170815100e214840a81af104452b8a9b171a2a5c548840315b62b7421a840715b225ec3d6840b140e268c4cd88d31746035a201c8790822295c56d8a9b171a234c51a87c1080621e43d68adb140e266c4d1810f09e5100e204865508aa0fac1f68457076e133406983ad09c2258404c83250996182423b840305c9035e087814b10f21eb422a83eb07da115c22383b7128a0eb424c8b3d15f210dc16782f31632026406b87730aae1af442344f392862cf42da84f288232e3434188d284ab2b7c2478255082123d64cd89a3021e12c2454c3e306d51a0e4a187ad14ae28dc5c98a37145a28d452b8add152e2a443418ad112862b6c47a8a07167a2b0427588a891eb0c2c4c289430f5a284c32a840f0fc20c1418b847702ee23b447a498592862cc445484eb0b820ef415446838f5a116421783e10fc20c142078a071336268c087868291eb2d643fa88a9133a216407d8a3b02dd23b642f88f491531eb45ac87f502e62296081899c91430f6c0b7452b892214aa415cd5b105522764af854911d51be637c85e69137383c5df486f8f7a184a15dc00d0576023429241cd92ae2eea0e2cd1f1a422b740e681c4849b2b7c0eb844f0499218e3508a3e900329cc4f147a395c20774400478583b220023b2c1bb00a6021234bc7c10d2d1d663e0895f10950f2e19e8998848b0f2c5f84027851a165468a8b1d0986009c5928d450922091455785668eab25843354715940a2f0201bc30f006d192652b86488e1f18dc0b746498bd22902290c2d91349137e4c28520807f097c5f64037807e00dc246419988ea06621aec7770d421d52163c493117100fe56c803f09be1d8c576895f17b225ec50282c706b9137e2b98ad886bb0b2c16782eb0a920d72169c62b12f2266a01fcad909be00fc3d68bd912f60fac1f6847701a60b4445480d305a513c61f68bd889bf28143d6894309de0eea241c15502e1104604e805c881b1d942414403888a14921dbc0d3072d0c7e39189bd02e50b2e31889dd09410b065108b3e855b0ab416041cb89de2faa0e0c977138d00de01b8b8d11a500de187803715262a645bd8925122624840e0897b07da072c1c882d1140a05d402c8033138e13c45e0803f0ec6192418f82cb0941072e0e0803712262dec1db8a05006e249449081c112f6271c4898ad915e60d7433781cb007e2e6431c41cb838200dc49289130cde00fc23b8177086a0c3c51c8ad907da0fac069897b12362dec26f8a63115211143d1878502de1c540e543b7940a25ec56c876315da21ac1ae41cb8c5614720e0c30f086a101a01bc03715b105165038410806f289c51b8a2d146a0c3c0e0814508aa281401b4145861e10d420340378ec615cc57683d3006e05120e0ca27146e) (ReplayFast.packedGroup 6 0x29cc4bd890f147e294452687271211121e1d48199086a0af44618a3908162b6c503841509c626a4243851a921329cc56c895f0f8200243358499117e273450781610ee227dc338452f990a242456c443d8a7214ba137c47d087a09ba2facad90bea254428b49f78996284c0fd48d9942607ea2b2c9a316fe267a015c02b0d2910062b280250acd00ae015897b0b22039c0728ad9125a11dc52c8a730da6290c3998a91152e10042f785f111ba102c50988be880324b406a82790b2223645398a590ebe25ec56b8401140e2b0c4fb89db022927de50389a3139a05843d489f715492b5e2058a9f142614dc45f48dd940e1972338c67115b1236646e88d90a2d22fe56c895f09320aa2325c09917b101ce5df88be8057101401580730fc225ec13c859101ca1dbc23b817900ca07ec52c8a7309961b3c225864b06a52a9e7228b4494f317c42758a5e948314dc54f4a319426103a516cadb0c720f2650286350791282e265815a93cf1efc4e646679126199a4eacadd03762fc24cecadf0d4221b2314cadb0cb218a24c1c4ef0a3514be2f788f30a5d259e56c89610aa625724aac7c114f228444e9469f8a9e2b7c3bb8a7b0d3e1c12484cd0d15ba31c43fd8aa691eb2e4440948f18c6a138245bc60d12ea267209ac84b026a214a2accad912be0832220c44114621562456c6fd1275228e43c883315c5207e2a588f311d5070e308855f0386207a43dc30d080d215e56e81b1161606ca3cdc1df0f3520be35088b68aab05bc3dd85549033141400186b8902b268c503840a9023281c509840e900719e416b47e991462212036c09500d9192643c86488f8f17a452c86d28f671f8422c45b5940e16d23caca0505c51e1e5c888168e3710a42198aee8e2b217c16e470787da0b42380c30f08b91b3e3a287390da51afe56f837b14ee229a2e9ca7311bd172e76d8e830b962ba435f45bf9cd23a0c2e583790baa2bac3ca459795b2097c15b8bdb0a21140613e89ff0a0116265078a168a570fe40fd450184be249c56f44ed94e6243c5c38a3e866b110c118cb771d2503d607a8ad8817702ec2808929046213f456c40bb8176140449484ed1116254c3f480bd0f82212c187885710b2217c5708a7315b216243e0884b061e1fac2958407066a24b44ee82a88b13165c5708589066a27744ea863d084a2b5c56e459782e603d644e854901ea143a2c4c84b0a5710d456e40bb8a0224a45478a9509da2b844a9893914e605d45098a0f15ba14ac05d80bd15b216241c980d501ca202c32a833508ee24b450385bf14e60764512859715be1f5c1518bd101da18343ec87f51346040c3d487ea8b7f0b6c50b87970b822b7c1518acc8b132b6427689530a0224a429580bd0b11165e1c089550d9e0e322c4c58915be154c288825f084916265708add056e1092295c23109fa2b62280c88b12a624e43f480a3014224ac2c48ad889db2a6c2cb888b12721f1a060c16102be133a031c0630181138656d86390a35135e14785d2894710bc1f0840e877f28e401b8ada87630f942034009942200221d0c95b0b7d0e561828a3882af132c0ab400992ce0022172cadd085e1eca121c815103108c63ef864a81af00943838ade80630fb422b83eb08aa034c56c80310bd602241188524806321e401887dd01ad08c622289e681af21e41f683eb01a6295c22b845513160edc1ca84e112c2026406b8525088a0b9206bca7310f20fb41f580d313161eb452b8455076e0efc38083b109ae25ec52b87ad07c221e41f683eb01a6262c22a83b7077e1c04279887b02da0e544b084a307422e8c22b8adb04860e743c38a4b09962a4454b8ad911e20b3c179823101ae1dcc38d850889af281427683ba87432b6422a845707da0fac069817508ee0e84292844512be0b921d0c175011211da075c2d705b900f607a80eb0a1900c601e83ed07d6034c3d6844708ae11544bd852b15b6090c01884d70a02258422a845707da0fac069803d12f6111c2958adb04860e841df83ad158a0264292844505c9135e4308b508063115422b83ed07d6034c01e897b088e14ac56d824307420efc1d68ac5013214940188a9b0b2e135c49540318062258422a845707da0fac0698525088a0b921d0c3a1072d14ae3d68a5717f62814456899b0a5602240a58397043a0a4457083a18742165c417403d87da0fac069845708aa05b40ba887911ea0fb41f5816d07620efc06987ad007a0eb41df87ad14ae1c0427683bf075a1eb452b870107da0fac4bd8adb10062b7201ec7151022281c205803d15b923d64178ae105220d52417c397153621bc5a844ed940a13b43e8480382da034c3c384cb07620efc3d6831115b2257c06c880305b90e861cb83a115362e82194c96106520c92341c2a30ebe0d5211fc23f1a3e080c4178cf919ee2ccc6904421940e108206cc0d911e914ae1d886828907120c56e4255802a0952013c52b004d1d3e4848adc8df30f84601438f871e1d3a290c0a10a411b2e1c786ca89bf1d8c605416582ca1be215dc6ab09bd07960f282ba82ab055456e486f92ee21ba442c977145908361068ad88e072fdc57041a5834a2b8a369ca47174e2902206ca0b081914362868ad886230c44369426d8e0609b243dc8851305145643d85148a6b21ec29a4471929611c235cc6b91d11170e00d80190389))) (q (ReplayFast.packedGroup 6 0x1ebc4c9836112961e921ffc1730222151218dc78707f909561b2836312961ebc40b41a98f821f8418782d705ba06a427d8ad883530c3c3f082d710aa189c0b987a90a8a21040b9880105ae0c5c56e842f0fc20c3c3e587a9151a281c5438adb081e240400282dd09960ffc2ff83e507f206ec1fb84a31402270c5078a11138a23f418a831704aa0c6c22288d10352112c570431b84be0c6c35e8a188637133c18d8ad50ede2b82420cb3f15c520063f0830505ae265c4ca82428f9726fc4dc88548c4f26cc4d688548a87277431344899db63b7c244447586e20db40dc43ab88ea0a841d585428efb25844ad839e8a530fb429445c58efa1712270cadb0146027c50284e709c11bfe18287ca884f1bfc12d8ade8823109c20847e9876a18323cdc79b15c11e7637e80808ddf09b4317ca77179d17f635685fc8c3b1c24590416991e62272086c94b0735015e4fc810d02d2268a00cc019003e015a303c9430f5a18745e8867302e5060e0c186b88bdb1f0443845af9ab6358a1a2cae3068a181a1f4c3e90c5d0ede1d683b68b5b16b42d787e51c5d179e21a887a89870a34261445d97c211720b2c55312be17b201dc85d10b6059401d85e6895f1bbc257879c8f6b1f8407547a585ae1e7657d874a8f231ea44ed85648e4f23b442f84eb11e91c5e68a8b1c8e2b284c203470592ea2002215c49308551bde4bb87908deb359c6be46cf93da27cc578469f9c461344593469d93762b6a342c4770dad186e49682748977351401284ba8bf302ac2fc451b9c1e231428d45c98a7a1722014c90100520be2300c7671522208a2fcc0ad159114ae249836e8a373b6c71184d11c5e16c4553450994b62aac1b043f987ea14aa1e5c43505fa28e213cc97b14260fd44e9424792f605841fc89cc82cf059c2fc8b18835b2b64284850f088a091a0aec14b10e62eb44cf40fb8cfa2b2a015c9db13ba2b2a000c0010056164456c80d512be05744ba8a73035a2a64405842d0472045424987270e2e1ccc4da8ae3079609e428d884101f600ac56e86d7035a202c3e08ad912be13ec19240fb8fd602fc1a980fb13362abc3d787ef14bd146e56c802b15ba1b5c000815d14e606b4405842d022a1dcc4ba82a900121f044af8a510872146c0ae8975005606b440582a914a20004539842d022a2b643b989d700121f044af8549076a238228dc17309562c5a13cc02b15ba1b5c000815d14e606b4405842d022a25d43998ad912be1f040048a990552276438b877310aa0d1c5288822835b2b640158add0dae257c06a81ad15be000413d82790b221f84131817902b2180443482ff14e61f0456c895f0a3602cc2f787eb153e13f407883531139146e4af851b0c350bfe27d871482bb2b640158add0dae257c0d68adf000209ec13c85910cfe10bc3f08263081e05745058a07029621a4172818115b6173c277872d0a3e117c34282ff0996263a1b7c75f148104b60968242800f3a24745836f000e28ea0d6c6a104f2164453b81ad15b2156456e87770aa6132c060842f03f519f63d482428b9f260c56d41ad92ea19f40d68a770d4209e42c88ad910da05842e787b9139e27dc2ac467d93b6173a333c0c910a918860df8856835b06b42e7c00116ad06b653b87b5016602bc13c85910ab2132c17c87f512ea276c0d6442d92ea2cc213ac42d04e9159e187845c8a5f255c398451b901627dc3f082fe84eb0c3c203416b92c2255c17d410595be1ddc2a987048003041456f82790b222b642ac84cb09fa09d434e88b500021dbc0ad863d02d509d656f85530eee29ec382416b95be277434f8a7b0c2a279c0b741058a3614bc01587c113ba09ec13c859104ea2eb45288a4d14e60aa44e68a13146205840828ad9121206c4396872702d5146e28d852f805609ec13c8add0cfe0b942178219081e281c07285eb02ba052c434818115b613bc28f451b8056040e4ee80b1015a29cc4ba87f50552040c40887d88a23136437b4487911a2fa220fc2c517f10f5e23a841e85b30564310402b80560fac1f6876e843306fc33e8ada83eb05bc14387e8835b274c0b089f68323132c0b0868c80eb33dc0c58cf8805725ec13d82790b2200ac39f873315222a5c496807482d7281c31d810303ea267c0c089e10f42026433386f502dd05a63d4817280eb29cc56c895f121219ac0b5816913b2293445f87a5148605844fb83810a222b7c22288d103220942015cf33005635142ce8c85017216541018d510b3e2b64785897b1db609e42c882d91c1e03544968eeb06a2123473082190e1216ac00483d714a2293448487270eee1dcc400852f15be356c74e8b250ac600941358567118a01d473a81ac87af1b3c369890f0dea1aac1a940759d123a2c47d8a3b087201d216cc97b04f2164418283d714e6222c56c89570b220c144bd89e314921c9c39c86ab0d5a2944335892d0f8202ec00482d9073a126445f8993132e1e744e68a13022a28e457243d7925a12345398ae30a360f5c4488ad90e721bd41ce43d78da62abc0158ad9149a294457183a9112a0e7c4b0892d15ba25ec13d82790b2209d4484872d0e2e1ddc56f85cf086a121c1958a3906a600fc1eb8ada8b9f29445268ad9125a00242c8827912f6035448487170e5a1f0444a8ae307521bd41a981790ede2fe404c8a9f0b9e285c50783248a37) (q (ReplayFast.packedGroup 6 0x386426247798ef22c7a2abc25f0eee09f2118c557046123c63bb897291db00dc1888ada8bcb1e842f2449595b215cc24a48e792862b12023cadb083a011a402c891100923165e688b50b6d033e067876c8dbb095c36e48bf96fa210445ac7e51c55174e53884450ba5228e147828890d715cc435402d8f8600b44c7488d8ab600fc5c4417195b628142e7406b8bd61162022c171008a010c035428d851a2aec68684c28bef154c3a640f795b203dc2b985f708cd222653e847f13a5221e3d48a86910b2a2c0e28b0c91032d0c50e87e310f7009442e487795b232143fd84d490e72c743cc80b88eaf0eb44a5875690e32c343cc856290df152447346e9940a1ba2273cadb140a139a434c76903c1219623f81d704a91d364af896c89cf139c3a6485d9ab22c321faca9907ea2a0a309c79f0c25215e56f8d5b004a213e6b18bd4817302e455d8d0d17091bc63348ae286cf1374588836719ed19a63d68a6914d619a230ec59d0c3901ce4bc8072895f1bc425742678dee099a420ce47157920ae7238b628b6f391c2db48179c8a2d8a2d6c9170b59203648b8e30900323142d6426b9af609aa3f1cd7b15fd08fe11f8d508f9b08fc6a9400b847e002a101c2031aa11da61018d528b2b080c00545618f9a15822b1c7cd0ac513763e68d4e851b0a3426e4401851a165205cc0b909b90e3e1c7840089e702c4279433f92c20cfa2aac7e70aa9009e1c780268a871da457045258a4a2b8a00ec9790a85006600e80188a13295c284476194ca1d82352c88b11451486352852088cf119c56c40df910e037a16cc1d305b1121e4ab84868653284c19447cb8fb621ba0e0c87703811f163f1888911091e1e3ee87c48ed315f4432474d95b61d74478473b92ea288233ac8930ce918762cf861d04151bde05c85948deb2b7c6ad80250de91af656f8d5909b61bd2353c6f10879199e3e088e889cb11f44d4434d95c20a3c1a642979286139414b46279426098c20345938c7e27bc56e44918922164a0f2c01303c9178e2b98ad88b970d1c5788a0f10a916ce0f6873a8b4f025423781e3109d164e5e4882a8ad7220440c45698c7e0f32077c095109d038607080ef0ab5155e2bf89588a8b1da42ab416782ce10e2292ca6915cd12262178a3887ff21e453b844a8743163c54d83a087e729a437b42319cc215fc118430b94b225d460a81731722230208dc9770bc6046c18543f18cce212a076c4ef01d90f7e56f86890eee18421c1cefb13be3bf21b3c71915b904ae339812a8637164c2c0827c846f004c00682c5046d0956237823d87c211920f7cb1b157e1f942b541959516170c4de8ab6831f224c48340df8d4e0f7a05bca7b149d02764eb818e810f08f41ff830f03521f8416b82dd010e065443c8ae2810f08f41a4830f172e284c0d487e1060a2b7416b82dd09960d9c1f8825507e20d9c3f0830510de25d41a48177172e132c16b80b7018605bc0b9860d000a08443d483db02222b7c24481ef15b6037c2ff8087013a14941c18365130e111c1f942558ad22b7c53a82550fc20c3c16e84fb15b109560b983850d861fd4002821115b6281c0b08111146215140d741958692023418282d70fc2095456e8349145228f40468a37145e25d450984cb060a0b5c3f081ef01be0c6c06181730c1a1fd400287a902c207ec2448adb00260c540dd81b702e2027429289a312e216440698aa1140e20340a585a70b66065218dc30505ae1f8418d856884ab2b7c12a80b7018618341ed835284ab0c6c12a84fb15b109565cb830505ae1f840b986c304222044088844704a915a6265856909f62b622b4c349172e0c1416b87e102e60e14361800504222b6c50381111462037c2a2c4470bfe021c12a43f39022268a1f8c7e1060a0b5c18d80c3167d0d9e3f0830505ae2b8c18d80c3167d0c6e4a1831a847b0ffc4ba8367061e0b5c3f081a907fe0b7411e84fb15b10d9e5718a5710f229cc22542ef94e62e6211ec2d7167e0c1416b8b9702e6084408887a9000a18340098317058a25d45098add09960c543f0823d14262b7426587e105de1ea4306817707b62b6427e85e502dd0bbe56f82b703f6058453987f4847b36142448adb0a8a29d41ed87f502c206bc2ff808707e21f84177823d06c60d9c52d894b16b2205c05b835287e30fcc1f8881104851516686823f0016081c6a9859f1cc20c3c785830509a2388c70787e11ab607842d58b210b62231456c8c85087e38bc27e80b9162a15a457f8e6109a2383c70b8e2b163639a47228abd1e66172c74e85e5182d1226502824287ff2b843f0830f060a0b5c16e801304c60c5418b874d12ca2b6c2778385940a1b0a19fc55311c106a63f0830f05ae1f2c16e831703521af43f0830f05ae1f2c31381a912e20cfc3f0830f05ae1f2c31381a912e2295c3f0830f060a0b5c31387cb035239d4785897114b63b6c686823f00162b742688e231c1e2b8c730808d0a8a267c1c287e1061e0b5c16e86270f820ffc27d8ad8870b281c5028e8906ca2b6c67c8207075a0e1438c84a31aa631c474e8f330b3e0a3452c8b151a8a2c94441870904d616ac46285b11c5e10fc72285b9157a0de47408e95119a225c24484431d2239f47348b1b1c56385c0138c848d7b240435e8811045e05cc27d8ad88d7b1f0442a433f867e295c571454594b6) (ReplayFast.packedGroup 6 0x1ffc2b240c995260322025c7ad14d22a0c29f86e5134900a6025802889c318d452c875f140a1384314858c8c2f10e42b2460990121e022f2ca970ef1178e5348ac10c1a185a295c723137a14aa166c57301620b322ecc817116a20aa2d7ce23173a16ba2e4ce191c5620d22b6c4d10ad9109e6b884271add0bbe4ba82ee8b671a5438245af89a22df21ffc5e907fd157e53a89828a7f101c541897b0f2114ae4d881c4825717a4095451b9c1e2dc4262882a819324dc3b040c38192030c40743bf85fa0efa204c8f115b1045e08b84088237046c6b1450b940e128a27cca690f5a19cc49888750cde19ec3c144b5862e1822258c5fb0a2d03161d38172810f040c27c80c50afa15e404384a2818b13e400581030992250c06284b109f212d433444b195be1a2453d82eb0cf2116425187e1140e12c227cc4f900162b7c3448a7b0cf20bac081845903522da456c44f995c612d6081833d001610bc1f084070b66103c52d8a07158625d43c88114890329cc4f2444392ea0d4c17741c395be29d40e14405899605840d743f989de0e121d9c65f1506197218cc939021908460f78e688207040c56c83d48263345443941038d2a040c30a84fd15b1040e56883190206002c56f8a7b0cf20b5c1fc8a0113f61f0456c8115176627c42a98211142204c43074103820615cc56c410387f228044fd83190f82002c3af810315b204544ed88590422255447e877108ce234446b87cb166222f41238b4913ee0adc285410387f2281c0058319076620445db8a7302050fe618c800b0f2204521d9c435061e2a0c3c8811486332774319897114b10bae56f8a7b0abd0b36059852a8367132c0b081b2855707ac07f422b9ab625dc56f41638c7a1baa0adc2eb0902129a08dc4dd0f322c4208cc2ab13d9045e13c840a82072b64091811481ff0adc000828881f31a5454d8764817b2c4442b400b80161a52039cbc516e1002e039800b0e5629cc4c14073899601cc12f82f915be1ddc56c4087940e046c45f407380161cac5f98ae300e60fb44bd87c1001602f4394872b0ebe278c22b844f106e296407e801d01fe25c411c8163108a04640ad85eb010e14dc1d982cd01f20c9a039c5c900161a8c52c8ae30f8202f4394872b14e620dc4ba810302f203f407f8971136e058c422882d10761c544088119048617ac3d7808706de0eb41a2400b801619a45714069861e2562005c4cb0b92178c08b897b04be29cc4f18e9d0e3239d4686800b190a1bdc68a88730f9a167c3af87c107f23c2c0348a13086a101413c89b713ba05840d981b7037e20644c98cf9170a2c44269807302a61ccc548810f077a36147308b21054a056c7998b990a3622541d4896b15b21dcc2ec87e880e71d7c4e1853f09ae2ff2034cf0b099617242f1811704be0fe43e0897b14e6278c74e87191cea34340058c850dee345443987cd0b3e1d7c0fd803f00e601a41708395048e27240dd81bf1c1e277442288490d72264c67c8b851622134c2d5822b0e66043c6c28e611642146c7998a37025e13ec56c422b8f8225ec4e4816304be1d7c4e1853f17fa20dc08c83eb02ea13e4115836f0fe9056e4eb89d9067a0fac1f683b717821774587411784be132c5398a5912ea045c217815b06d60be420780730bd61f8456f8a0702ee1794561879102de13e40b982ab0a96223208bc5c90d46383c78583510f82097c2658a7314b23b6c4f18e9d0e32134473a8d0d0016321437b8d1510e61f342cf875f1dd6040c4f787331b0a0dfc08b8a13086a26dc71181610b6206cc0db81bf1032264c67c810f170a3984588843f09a616e4590837914de17545be8e811d2a233444b8ef31e0612fc18c8249161212d477f8eef1dbe110c7488e7d1cd22c6c7158e17116225cc36a85ae822f383c686800b0f9a167c3998d8506fe054c52c81031e1625d43e0825f099629cc4f18e9d1cea32143af803f080e103c039806905c20e344e487e1061e281c0c5881913b2275c422882d0bca33e40878243170a39844c88b1109a62c8428d8f33146e04bc37684f90f4a05bc2ee8531022e1b224f7c5c912ea097c539875f138614fc26b8bfc93db0ecc0b949e7963620aa411c75f152229544114813927e216c40945c98b92281456d45c98c52172439580bd106d17263af85c893c7160454d8786917f1eb45ef4119823222fa4f0c56514b630124e7c0d316b9270e2c880010a7d26fe22186b91d211ec65ce87b093733a241bb8e8a8db7385c36d4977962225da4d1cb111685265e222824c8fd313ec26587c109fa0c9c1a9807314260aa44eb87e8932b1bb45a540c7818e030c28f43bf886a0efa41bca59106d22fe4eb89d9077a17743b046db901a22fa2dfce610b7d17262e48ada8dab1b6c36a89b689930f8426445c98c6a05c2062c0c5018617224c9c6351289261e3198970930725d45fe497996123c2c25a461f92f2187a465c0ad016202d418547db9b0e00046c245338fb6179223dc47b0a66235c465478791161e1a420c3e116051ede56f8d5b004a1eda3d8cb7d0f6221023e7c0250f9d25de6b18973804a28724b6cd45110108c611884428d53025435449658d7a35143844959886a101a48bc30f09e117263af85c8921f16441cb47bd8f7a2244484c95f0e6100d607680348f0f24e43c34907814e02a43cf85e491eb))))) (q (q (q (ReplayFast.packedGroup 6 0x9822b6ce230ad9152e1a8846a86fb02cc0558adf14ee0d4c2a586f3172a0df22cfc5ef153d1676570828f06a9165618284b88b1f39842c68e6909a22c6a2c6ce75075639f41f284e08943233415a82a7165a0b2478184a10491161e2a9895f0c7e0f343ef86e28b0b29dc4f241e18f9a07822b0c2af0491151e68f8d21039e07140e4836c897f256c2ba8aca8963284c29f4403882a100a1fdca9d1e0612fc2dd882906f23b7c1538eef07f512664ec89d70962126205cc0b9051912c62a384b08abb2bdc0c18a1a848b0f1c122453b874e157228fc03d0f35036e06d86d10a3d10a6214841286e3134440b41c79c1e39d47118563038e2a2c2e1889b03062a221b6c36d06e22bba1b9ce6115c620a40a68e891d1601442bd8373110a226a130c2c904c114d62dd8b6d09c114a63e0890881731e6438b408b81721e64045452592be1c441e644dd8bb6137225ac2c909691486157824888bf3b7c22f451d9c4613442d8450d85ea05ca27fc7bb0e6913e670787ca84c30984273cf03094113861bc88cd0baa2a7426ec2c91e0612d612484a1897e0aba153c2a70bad120e1538ef488d7225c2eb445f912e3bd21f2ce831d2d0eae74085bc86ef16542d0431d8b3a1682180c5950b3d0b7e2ce859e85933ccc2ef42bb9e661612157cf33055d0a1e250876484eb25ec420426f801a0c02053c0a70c25033e00980ce84cf1dc4570425d8bca2b82122c2c904dd07b63548ae283c7239c571409f813e139a0dbc13508d5069609a85608317106c1d5416783c614a2052c0a50a41053e3d885ae826b0a3426e413392be1a5a086c7770ae60592075c021103103767448e8b0a0a0326481831c8117099c58e40879c1e19a2025cb711cd100f6043808b048a021c4bd803d0f5a29a418784351506266c31688ed15b214d41f583ed05a2034c025803707962b6a025c04b050e13e2025cb5d021a06945d7804a81171a54469403d810e00f434a88d2807b021c122827507d60fb41f080d3020600f4122897b07c2021c53487ad1182040c56c887515e603aa01ec08b12f629a43d688c10f822b644af87e1007a212c16e8a1110be216c16b82cf0a761524292850d1282059c2c6408b93161bc2043c24512f62b6413a8ae31cc20eb4043830f086a022c0438ae3048a0fac1f689cf01f1022e177869514b229cc07c88931122225435286d30b0e0af45ff84cd130a1f6c54b8a911cea3bac081808b082228e42058a8308360974064818b06560212064ccf9040e383c4b0820d1ab6321437b85950b420dfc4348b21100210fc52c8ac30e3203e474e8f0b1e663b6c1a886e51ac6287436d8e8116263a24745805110320dcc1bb81b70191022e4b0897b15b618e45028adb0c6a1d7456c8af90a3a275c4ec808a81930ac4241408b8a9217ec286408788be2b8c122808b0192132c08180870b6612d41f289850ed9032664286f70b2a117c38c8ad91a1a345458e87690b3e13440458edb0f82388c1a88ae3075a3984122876102663c2c5098cf914722e147078b1109a616ac2d8843f026a2b6404587c10ec2284c1228a8315c60eb44bd83eb07da0cf42c783b7019213fc06e85650f5e1aa209acf3305de03e444a8e9d0f1e0e5c2c78d85130a15645908eeb045619ec70b869f0b7d022e56c895f15c6091413a803d0206021c27e800b0ae6110c3358a59003a06a201ecad912be1f8417f87c112f61d8416e81351422216c42c803d0fc20b7442d8ad905fe0c5418b897b07da07b423b80d30116111428686930bd217bc38a403d8d2a2964539830b0da6152401e8a910a1a0b7c0b385a30bf504ce56c8637140a18d43e0897b0ec204cc56c87c1140a18d457183ad12f60fac1f6833d0b1e0edc06484ff01ba053c3b2413388862be44d582ba81bb2b644af89dd0266037222fcad915b60f54270424580d22b643e087e914e62b643f0824515b2257c3f082ff0f8225d452c80870ec2204432e8549007a0c9a122c983152215cc56c895f05fe1f0453982450206002c217866b0f69091656c82ff001225d452c82dd026a216c16f871501ba117c01e877304891fa6405876106d6040a3dac6eb1829163e2c7890e8ee32a5c3bd85408ec3257c192455f92be214a1efc2dd13ee21520d2c8f30a760694292887d021909d656f87fd0fd22b7c57183df061e2b643bb855f15be2b8c1ef82750ace2ee22afc1030abe1dc43fc43df95c61fa456f868914f6157c0438c0715b21d842ac83df020a16443da898a8fd32b7c3ff8adf15b21ddc4af880315be2b642a987c112be0b5453d8689020a0f7c3f4842f03521b144c284069007040c1c047ff95c61ff625e8ad88ff30eb419e898b073e164410742eb95be29ec17588028bd3298453285ca8b172b7c53d82eb0cf206a213ac30f085e1a242c583e104e9162e53b8a59080e26144bd88331485161e2c885870b1620cc2f48b988fe325ec20347e995be246c5dc80870ec11f2e70b869f1cd11e0e49c87a481d7254c3ee80ea8ef31a543e3477192ae1d823b2c9e113411d8656c858f041904ce56c813309561524286416589f617c40b2472995be356426d884e8e2b18344c382d68a3b147444f46eb940e103a372c0b9162234345c246c992ea1e543fe87f105b919ee7078e2309a22e0a337ca83133d19a670b869e8c67132c17c458d8ff2) (q (ReplayFast.packedGroup 6 0x21c1b886d9119a321425d889b1cd639f476d814c811b00ec25e8ad880df0c3c01d87ad01f62b642b9897514ae01bc049809915ba01a421a8447102a2a0c4ed8a2b0d3e181a037c03b14ae21e44ba830f12861eb407d8ad90ae611bc56e8435150620545468a2b0c0e0a8c10e80990cda2ed201dcd0d03c63a74730808d00760fac1f6804f00de03ec56e8b8b1b0a31c42008d4504062b6414e8709164219ec6a684d11c461a5c707837f0b6210fc38c8edb12f63c2c1a88eeb14e617ec4b680871cd2071c44d8e75075615ec1b1414d86a23bac54e8f030b7620a41bc82a70299071e2fd8c850ff635146388b670f6e33e42a9810b038d078e4f180fa811b0c3c037803b009e2b8c0c5833d15ba10d421b840b011a278c07d408d857a091421a846f1352087c04681e3095211da0f1c1850302088a037c03b12f603ec56c857315be1ddc53985530f82257c470810b08a62ecc4f885590bea045416b8a11141e17cc41d87a911fa01bc578410b93ba2632070c95f15be154c3e088e10eee1a844ce810b0c5e2b4c2c3403995be1a8422987770ae6257c5d985590dce153441d882d09fa1ea401c806f9402090a029c05315b900ee0278ae303160cf42378ad901f622bc01d847d00de01a456e406f95ba0b640708a13101628c42f58417011a087c113825704a608b4272806f06da0e8a070c95f0f8200244ba8a7d0ae610b4154876113ba13ec24981730a920c9c07888f90eb62a7a01dcae3115e29f407d8ad90ae62b7c3bb86a1133a18bc3738add00d2161c00486e30ece00ea049cae310f2078a031c5ef01c1016e0dd85ff04da024c02d804d00c5014e0dd8053035d030e05780c315490d3656c87fb190a31c46a6808b15b903ee0278ae1051e03ec571887915b22b74566852915bd03ee027893d0aee0a0c12f8ae1051e127422d88af12ea29f42418add159a2b7c1a682d715b22ecc493895f102220ec07d414d8b063b7c0a644b395b2255c335449d927a2b840728add07d201aa241cae1051e02b405887f508db18f456e8acd15bd0fee21a8adc87130fac1f6876f0da1031656d8a0509de03b45e883bb0c1a1ea4062838c85271ea408f880e844b14e424e404f95b6013c3b18a0509de2b644838637073a1ec20e3c00912ea1ddc2b98ab508ce221c2c4881a809f2b6c027859915c5053677583510e49013e56c87fb1c1e31c42008d450d2e080c67b828d0e1216ac6c38b2110022b8476d8adb190a035c70b880d118a089474e804f15ba021c2cc85d91cc239a40a680250df21cdc3eb85e91dd60394149835108ee39d459583ab1a1a11f41bc85d5038e39d473e83e5119a3bac1a883ab06f217543fd8d8718e214a47858a3709ea0fec2bd8e8900a2226c2a38b66838f356c2b18a8b113615ec78584f4829b3b6c1128e9d18e2361c56c87fb190a035c027808715b616647308e691cea39f456f8d0d032a226c2bd814d1dbe35146ac8e0f08021a5c1018cf7051a1c242d58b211002385c40688c50bb20eac1bc83e5119a120c2a585a115ba0e243d9895f09a23b6c67b8adb12ea14a417f8f0b1452160c44385e108da071a1c4ce0f18e210046a28697040633dc14687090b56361c59088010ff6321406b8e17101a231473a83ab06f239f41f288cd0a963bac1a88f0b09e906566a28cf71ab2158c56f8adb032a2d9a027cae115ba013c39b85e901ca1a12027cadd044a0c3c56c8adf009e2b8456e80e501ce1a12027c6d10aae258422c8adf0aa629dc176804f0ae212945198b4c809f2b7c4ba83811092013a1b1c3790baa13d2112cad915b628142778939044a2b742cc84b30e6e137c3d783870c960ce2112c93915b20cf42378adb140a13bc56f85990fba12cc409838906c61aa4112871689eb39f41f28b9b09e91ec629287718686187a112ca8f152a240c112476598e232142fd88708ebb2b7c0128d5b1a8a31c4642856316e620d238ac5730ec62bb2145c28b15c117a657082b70bd113fe4af889109fd1ab63568893147d14366388714845308a411a892286fb2b7c53b835306fa1432317c62f15bd1c5e2ba87868b272b7c3de83cd1466164c267471581ae220a1a6cb47069a097c5e544538ae6114a388c5f116511b7e5b5851088a71ddc289403995be15cc4f885f30aa617d4539895f0012114c5af811506a600e436f88fd138e0aa21b1cae30f5e0d8c1b48339070e2cd2372ca1306491b8e42c82d7092603860708a9e87470e8c1b246d1861e1122354c88b14ee073214ecc710802343405c42258aea089457840d79a8a33dc1468d4d15b6069414e80d68d4b1ddc38140d7943a201c6a28881143a035c295469f8546087227aca9d1e06053427a426b9a8a2d0c135469784060c021b1c7af013222ec1b146698bb214461d584e10b1a144436c461385462bb22ebcc7115b232142eb45fb98e221da135cbd510f609aa1ffca5707fd17262e48e688bc33b7c2f083511dfd17a657080e70849179676f84830a960b2412487d3055d139e124848309cd177e4ba89948b331eb45028a5284c31b6446682b50af6166473e882904c1175e3fd829484c33b84241835104c116fe76d84e08b7b23342d9c829096915ae41485b286e735141b9856b105116ce596835109b912d676f84830a96168425a45a38cf6021c734858c8b430d447814261854e) (ReplayFast.packedGroup 6 0xa5c73040c595b603143ca8635140a1fb43ec80c70abd0a5e29e8297168106de50c8adb19ee221c18f81b6876709544bd8ae1082e15dc4968eeb06a20c3c56c87fb190a3c2c74e803b14b23b6c6c38e0f18e2100456e8d0d0fae10d404583b30bf60a8c29f87691286252c4a4893f06ce0e8c24983011cc239d4269817306fe2c84400843f07ca356c6b183e915b633dc4b9831f0982385c36d86de882f095439b8adc87d3286456e43e594e62b6452c868f0aa6290c44a839f12c2145c3cb877f0eea13dc21c8b8f06a50f3e76d8e6b01f639f446684b5105227a40f143b38f021f5c21a82a307650956785897b1d3a3b6c6c38ae10076383c638840115be356426d868f06ee0dfc2c28e6104aa388c26885b1087e0f3c4968ad9190a3bac56e8d0d0ff6022c1a885fb0ed20d9c35e87291162168a1e7c03b15be1a3c52c8a7714862b641d0cadf0d1e2b74280855709fa099431f835284ab00ec56f868f12f6296453b8a43112a0c3c56c8553079e15dc1d08add150209544b085f109f6143a1e7c30f1126224421d896115ba2b6456f868f086a0d542ab840b04ca0e045a48405030a08721d0c30f0f022b7412ac4351506095432e413f8a6e17bc33c897f153d04b607d8e7d0b79024e3af8665021d00fe56e8c710802343405c85fb15b21fec64283671ac6053450e403b8076232c01f8093027e289c51a83a115a22b7401d809315b20f3c166895f08fe057c28587b3025a17c427d81ac8743024c01f803b15ba159c378833d061e2b445488a35152e289c3af84350742101c2238ad904460b341e4877302e624fc21c8a790f5e0baa1e7c7c10ebe2b644af836315ba040c2af8325048a1f844bd880a87930b3441c43a1886a14fa175c435102904fe09f8adf012600ec1758add02061562175cadf0076024c56e850b0f660e8209fc3c9012600ec56f8689007e1cbc2bc857d0e8204fc01d809315be1a2401f872f079e0cf41f08a770cf215dc56e850b06d61ecc3d284710b1504fe30a849b0f820bac56e88250f3e029c08187a10df60b741218151141e253c46d813f0c1d0f3e378803a8793024c01d83c9067a09c42b38ad902732b7c53d830f0d121d7c3bb8add020610d4107853f150204e21e4c6f1007504e65e88b3a812700ec465803f079200ec56e87370aee28d43eb8093144e04e456c411395b625c45028112879300fc51b8ad90a522b7a08ec127023a11821d1c5370b3d04b630c81730f5204b206dc0e701ca1a1201fc03b119600ec06d803f15ba0e8c0818ad112ea09163e0875f15b20b344af83630ec20b7450987e1048a14fc0b943a3874600ec1f0847f1656024a1d1c03b074600fc56e8adf02062b442ac43a3807600fc34a83a3095a2b621d1c03b15ba00fc2518a070f662b7c1d0c75f15b22d5c2b983630cf90db66388e691cd6398444d8599151633e42b1403f8076232c01d80db15ba2b8456c803f0fae0a8c39b857706c6039c072847714b225d41ea835b181e2ebc3c887ef0fda0db21c4cadb016202b43fa8a05074d0db624985c486c7216416b849314810d6e3e0895f056e0f7c3fb81590c4d04e619e82a3143211bc56d84ef110e18d44138c0c807f00ec56c833901b62b7456c8adf0aa6257c01d83d514ee1a3c299803f0f82095416b81390f3e0f6c345863f13b61aec360826509260cd454f433995be1a3c53a8b390e850cd62bb855682730bfc429860d09fa228201fcad915be154c4af842f0f6616d415580ab016619e409c8557007e15dc26587ea85572b644af82d70f4a090c5b287a90d86124c27d850f0aee140212bc76b137a14ac059811884ab17bc56f85370c22097c2ab8bb10509024e571853d012509160578ad9022a15cc3c087730ef625243f9893f0fda185a116cbfb15b5036e06d803b128621e429e88d511de29743d6884715b20c2c2758781067215dc341422781f6233206dcad915ba10d406d830f15c60cf401d8225122e089c3318a8312f60fac5d2876f0f220b3418c87810615089e56e8225086a0c3c570875f059a1a54203860304ce2a0c4bd84471046232c3c88c15092613ac3c08a5f127e1ebc30b42258aee15cc39b40db95c60c3c01d80db15c6089401d40db95b618d45028add086a245c203853f15b22b7c53d83eb15b613bc3b5830f067a2ab42a9876f0632155c1e787a70a6e18f421581730712258406d42258e020c3c19e8add086a01a448b840b0a7e0fac56c8add086a2b7c53d830f155a154c3b785570f4e18f41118355030a10141c08aa512c2255c024422384e2040c552421f8a620d6a10ec3c915b5078e2bf8334825711d41b440fb96a60f9206cce750755013e10f836517ca0d8201dc03b009e0f8456e836b07d210bc3f0831700d61bac168817701b221945718a570f5a250c5de812a81b300ec02780fb15ba0fa41f0836b062e0b4421786eb0fc2036456f83e10dd609543508a7d15b2114c2a9895f021a0414361895d0b521e9206ccae30f5a250c52b81e312ea03620f1cae311e60892095cae30f5a21e4095406f851e01ba0a6cd850fb627d2046c28f055501be0008642807701bc2688e231c1e31c42008d450d2e080c01d859919f20a3438485ab0b623534046885714de2f346ad8d6315be009402780fb15ba1c6456c87fb1e160e8474e8e7509b234342618b0d16aa))) (q (ReplayFast.packedGroup 6 0x1ce439686d115b2258403788a315be09942cb8805031e2d220c3c9010cfd03ae3e0897509de0aa45b786d513ae27641de86cd0716170433085450bb903767858e9d02aa206436c8edb09c1017e02f802d0ec62b642b980dd13761ddc1c5865b06a614a206ecc7108022b7468680b90ed20c04707805f1b0a0dfc56c87fb0bf632141b384d316422004016857304aa1c6401d818712ea3bac73a87631d3a08ac70b880d118a037412a8ad915be00b456e87630a6618dc1ce85250c3e196431581610f2618844a240dd810e1664299863700120dc47308f0b073a149473480eb0586196431586251cfa20a454889451d123a2c47d80dc827f04fc44882ee84ab00b43b184ef15b228142998637036106de350818f0a861f1a075ce61010e39a407d80d9119a0ad4075418780be2b64016825505262b642b985330c6e1d8c0c38adf036e1492149c6370a6629cc29281b701c109560168ad90a6618dc502876309de06c20dbcadd0ec619643158793128a06fc17241b1873a1ec20c3cad912be156453b87770aa6210c1c588df112618e209fc629013e110a02fc02d15b2017c31b8573140a13bc000895f0a660e7409f802d15b218dc299839d12be2b74502876309de0adc07f87c10a4a187c0b08343030e06cc37281b0827f2b7c256877714ee154c2048b9f08a60ccc0768293070a22541ae894b12d1017e56e802d000200dc571830f0892017c15b8ad90a660cac31b839d0d1a14940b0861e80bf258456c8573140a13bc56f86a10eee29dc2a98967081212b41998493112a0c64149404b975a2912016c02d12721f74393804b15b62814277813f005a222c56e8ad900be14a456f413f92ea29cc5bc860d071a1e0c1d382a308d9017e39b81b7072619fa016ce75027e017c0168adf004a361c6a2804b19ee356c56c87fb18e232142b18a8b11360a346a68d63143a383c20082030e122c8456d85991cc21b6c0438e6901f6385c406869706fe200446280d91d3a233415a803b1e160f3a09fc03b00be00b456f80251b0e3514638804b19ee0a346a68d5b1ac6287420082030e122c847078e17101a1a5c1bf8801118a2b6c2cc8e610db6036474e8ad90ff61d7473480fb15ba2b8439b8f0b0c363b6c12a40eb86a204fa062c3cf09a215ba016c03b14ee3a746c38e0f18e2100402f8d450d2e0dfc101804b19ee0a343848b2110022b6c56c8c8514fe143470b880d118a16644af8e6115ba1b6c06c8f0b1cea25d407580871cd203ec73e88cd056a031402f804b1b0e33dc6388c850a1a383c2008d4504060a343848b2115b6166473086db01d6021c73480fb1c2e203434b837f1002231406c8e9d119a0ad401d8ad90ff639d47858add1a1a3a746c3802d079d0316775810b018a15ac1b985051ab208941d940eb8076017c638804b190a2b643fd8d8719ee143456d85991cc2343473a897506a23c2c2008d4504060a343848b211c1e385c406869706fe200446286db01b229dc74e8edb01d62b8456e86d715b2257c2a98a770c3606dc18d40eb9dd6042c28884e116d61b640758b66863714042ab84fd0b2500b644d8195005a1f5a025cae100960a3c142859d04be15dc1c3839107262b6456e877d143225d456f829704c729d456382630557281c32a4297925a0daa131c9390fba1c9c289810b0e95012e02f8ae1051e361c7078c710802351434b837f040600ec74e83510096388c56e84d1143216c41428adf1ab2097c56c834d0ff6134c6b18b2114de2f342ce85770a26257c299892702ca3c2c68684fd1db61d941bd87e311a61b9c70b80871cc214142ec8e6907ca14d44968eea8097012c50c8adc8097017c6a28ae1069a35646b1828f15b22b7c2a98d871c1e31c4200869706fe080c2698b2110021fec142825f0b3a15dc187803b1d3a2b7468684350eca2a0c76d87e31c2e20344628f0b0c363bac0618e610db6012c2898927107e0aaa061c975128621e452b87ad05d619cc0618bb482fb078c25a406181f60182025c4270e3a2a2c025858c827f2cb426e40ed95be22445e38352818b0d44250407f8aea2b6202fc05f127200ec52c8ae115ba1f74393807f00be00ec5708add00f62b7c14787d480ff2b6c3b58635140a01fc15b831b01da1f6203fc07b15bd00b656e89ff15c206dc016407b94b21cea02fc05f12ea232c09f8ad907aa031452c8ae115ba0adc4ff82850aee0a8c1d1807b15ba031436b407b8a660d8c1ad87e10fbe1e7c54c880b15462d6c3f6878080c3233425a405f827e03145708add056e27fc142802d81ce2b7436b82b7131e10bc172840f005a05f403f807b00be1084211806082fb10bc0c2817d082610c4131413f92ea00ec56f8a77052e13446c38e0f09b631c42008d5906ee0dfc56e8d0d01721da435e8b211002388c5378bcd0d1e031474e8a591db616145218e611e1619ec56c8c850bf61fec4af83671162021c73483a10aee04fc1d9878d11960f9628285351dd606a433f43b38e222b6214bcadd018a1b5a12aceeb06a213820dbcae1125a1cda062c8cb00760ecc29984d11c46095456c87fb190a3c2c4bd8e9d14b23b6c6c38ae11c1e31c42008add1a1a1f5c39b8225011617ec151892d0ed20d9c1d183631dd60c0426981b706a229cc3e0837f164216c45378bcd018a13446c38ae112e6021c40b858d1cd2) (q (ReplayFast.packedGroup 6 0x290c526809d086a2b6454186d70aea24e43ee87270c36240430287530dce12cc361409d84c6042c3e0825f0eea1e0c05b80f5068e0ed44248191026e0272024ce0f1b0e31c42008d4504062b7468680b90e122c840248e2314de1a5c1bf880109a22f340168ae103be3a740e88d591a9a358c0ec8f0b15b232142fd87fb10e21f8c04383710182036456c895f005a2b840e88adf03b607742f58f0b03be388c74e8b371b0e383c33f8edb125a24041bc860500461d4455b8a8b1cea0312060ceeb06a2234c7308e691db61632024cadd005a2b840ef81d115be29dc0ec86d712f60124571887914ae290a024cc710802351434b8e0f1b0e0dfc1018add1a1a02e43848b21100200b457081d11ab235346b18ad90ff617ec64288710fc6385c40688c515be154c0ee81db03be3b6c21a8f0b03d23a740ec895f00922b7456c895f005a2b840e88adf0aa6077436b8b3703b2186c480860502ea099437387510c7e0df2024ceeb06a2234c3e082d51cc20af436d858d1cd22dc40ca8a8b0822062c1398269055a0f1c4ea804907662ada019cad9052e1f2433f89010c0a064c5f68032817b10d420586d715b22b7c14b89010da21814464896104ca0e040c4840480d33bac1a88068807717c43cb402d805a00ec4f140699e163a742df406394a228043004061854e3c2c1648edb1dbe139a02fc51507fd00ee016803b04e1016e33a8a7712ea042c5b782a90c7e0ef43cf836f1565015e43c80930a31014e539897514ae21e4225403b805a00ec56c895f00ae15642298553021a13f4030806312ea017c56d8add085e014c56c802d00ae1564265803b0d4229dc2a98777018206bc0dd84fd03f6119c2f984530bea257c02d87e10f8200241e681a9064e1cf400e813b14a2172a031cae301be0ffa030ca770ad21fd202dcad90aa61ddc23385f30bea156427e810d08a629dc350853308162a0c0c2818100b6296433a8bfd104618640b78a970d9e18b4094811480b708a4377892280af2b7c56e805309a2388c7078c710802017c67c828d0ed20c0456d87191a1a130c58884d30b5616c405e8a6f179a39d456c87fb190a356c1c7808706e20eac74e802d00763c2c76d8379079e226c2608d85000227d2029c02d007625d4034805f19f22b6c016805712ea3a7456c810f1c1e31c402f8cf91a1a2b6c56e871915b21fec01680570ebe351464280271c2e1004146876909862c44269826b101a0c042d58801118a00ec1878435150639d474e8edb00c61a8453b87770aa603040298f0b00c22b643bb8a770d421d7c1518add061e25d421a871f000204b4557805a80c336145b38b710a3603641bc80c31cc239a4030410f80c61ddc5d988490ab101a65718a5710f229cc225405b8da212b4436862f12c2259c10784050812124c002805a80c339f403088290ab2055c35c40639db6383c6388d0d15ba1c6456c87fb005a1d7c6a28c85004e385c200828d0ed2130c58884d304d6203418085ab100223141518e7500762b7c6ad864507de053401284bb0d72175c5b8851b0b720de478583ce80af2b7402f8adb005a043c03486a114e60c3c4ba843515062b643bb882f0aa60e2c54b8a91000201bc36880630c5e2fd44b08967144610241de805680d3383c638840100be33e4146876906022b6c56e87191a1a130c58884d30b5602f44008d5b15be01a41a88eeb007639d474e802d15b232143fd838f1c2e2034462806f1b0a13045b88f0b04c101a602f8adb15ba0c3c0878435005a2b640348ad915ba0c3c4ba8435150600043688961025a2b7c3508a77105e154c3bb8967081212b454b8a910bea229c2ad87550be6124c51189eb00ad01a61c5825f0eee2b7c20c815f05ca0be40de805900d2102c1d8841b058a0af41fb89a9049d04b656e843501fe1f0c0c287c8821f383c638840100be33e4146876906022b6c56e87191a1a130c58884d30b5600ec016818f1b0a2c84400830f12ea10d45418e9d15b232143fd86cb1c2e2034462822b0d4229dc140877704ce3c2c548810f1db6398436d81c715ba2b6c56c803b005a1a8476d8c7119f2321438c8d851a1a1fec3658401051a1da42618b1109a62c847078e17101a0c042d58801118a0a040878e610db603641bc87770aa629dc54180c100a605944af84530ab209540c18be3107e2d9409681af037e1e9212acadb00a62b7456c803b005a1a8476d8c7119f2321438c8d851a1a1fec3658401051a1da42618b1109a62c847078e17101a0c042d58801118a0a040878e610db603641bc87770aa62a0c0b2895f08a615640c18be3107e04b40d781bf0d85071e77583510b1e13140e3816512be114c24c8bea845733e41158ada837f2dac0df852716cd04b676d8e750a823c2c0878e611cd204b2115cadd1b0a25d421a8a8304560952130cedb0cd109566388c8515ba1c646c28d0d15b21fec3658401051a1da42618b1109a62c847078e17101a0c042d58801118a356c56f84c10a36036476d837916e239d401d895f0cd617e478583cf182a3514012870a845731c46428add0e32343456c87fb0d961004146876909862c442698b211c1e385c40683010b5620044628d5b15be130428d80d916e2191421a8e75005a00ec12f872b0e42055436986b914b2295c6a28e61004a39a42eb8f0b04c1063e4ba80010e8a) (ReplayFast.packedGroup 6 0x2b8401681df006500d656c895f0bde2142019c033007200b40ec8975090100ce570802d03a200cc56d8cf71b0e2b6456f8e751e16154c53b80351d3a00fc7308c710802321456c87fb15be2b74045876912ca2c8433d80391a1a17ec1b388b1010e39a407d84d11c46383c6ac84db06ee0dfc2d8843f01b2233415a863514b200b40ec80c500d22bf4028872304ad00ce73a8f0b15be2b7401c802d03b2017c0198e9d1d123a2c02881b50bfe2ae401f8e611b0e31c42008c8515b21fec56f8add01161da44b28b210cf600e468685fb06ce22c40438e6901f613447118e0f1ab2136c1bb837f0b6210fc06c88cd056a385c537802d1db60314334804b1dd628144ba833915f220640fb81fd13be05ea034c8cd007218d452c876b007e32146388ad90ff62b7c56e808b1a1a17ec1b388b1010e39a46ac802d03b23b6c14c85b30afe25d419c8887113604644de8afc806b2b6c50280390ed613bc56f802d03b224e43ee8575095e14ec01a40339e1600fc7308d8718e210046428ad90ff62b7c56e808b0ed22594590867b007234342fd83671162021c73480fb09a2388c7078d5909b60ddc1bf85b1087e036401681d900be3a74034802d03b200e401f8ad900be3a744668f0b15ba257c5708edb053216cc2bf889b009607e40ed81dd0bd600ca034ceeb06a23b6c270405f94b229dc4ba82da80972b6c56e87191a1a33e46c38a19160100fe01f8039045a012c034802d17c2075c22e805e809700fc01c806910ce00b40ec804b04e2024a034cae100d200fc01681eb03b2234a034c06915be00fc01c802d03b225d42c24069807e2b8456e8435005a07cc0f8830d1286036c342840b0ea62cf201fc06915c22b8c01f82710e020cf401c802d15b2075c09c4069807e077c016406192ea233a01fc03f0072296401681d912ea29cc16d403f95ba00fc034803f086a00b401c81f91d3a0c3c57181d918e22b846c381d103ba2b6464287fb0116018438c89751e1602f4775853f005a076401c8a5914ea290c44a8ad906720d4476d8e611c1e07dc6b78c71080235641bb837f0ed225945908801087e07fc1008ae30aa6224468685fb162222c470b86db0b1a39a45b88afd19f218d43b5879502321ebc53c8361094a1d5c360868a80d310d4016808480c339846c38e0f005a00e40fb8d6f18e2100457081d11ab20ddc1bf8c8515b21fec045876912ca2c84400843f086a0c3c541803f14b2076456d8cf709de18d43b581351a1a22c470b86db01b21b5c4bd8bbb00c200e456d876b0c6a10d4570830f15062b6401681d1007e07e452c8ae303b2186c36b86d10c0a25ec4b086e717761d4408c406180d2044c07d81191cd226f4039403f807200b456f81d115c236146ad8435061e31c42008061007e00e40168adf03a22b8421a830f03a6075452c827112ea2a0c4548ad90e9e0b344af825f0bf2197201fc3510a7e343446580b903c22c8473a8e61005a00e40fb8d6f18e210041bb8e0f03a236141bf8801087e3bac5708435044600fc12f86db07560372030cadb140a04fa02ccc7115b232143fd8562809325b438c80d6807301244f1802d00b2075c030804915b225d401c406195ba00b402c864d07c20daa02fcadd04e22b7c53d802d03b22b642298559021a04140b98849166225ec4ac40598092030c56e80750e3213447118c710802351434b8e0f018236141bf85b10406343405c8709164229bc5e68d4d0a660164031802d03b22b6464285fb0ff615cc3bb855312be25b42ac8e17010e13f42ec805f1cc239a4030889b092233e42778763140a1c0c13386590c720d4c2fe83d907760ff43d48ab50dce08d431980ea80eb012403a8ad88187012402c802d15ba10d4042ca7703b22b642b987770aa6257c187855917c608ec418883f020a2d5c3d48a830485012e4a1887914ae1eb4324804b0af211ea02cc05915be00946ad80c11b0a35146428ad90ff6383c56e8c710802343405c8d4d1ac6287470b85fb10e22a2c5b5836d1136080c37a8b21101a146c34b837f1002231401681d911a6018607d80d91d3a233415a8e6103c60d4403040758a662b6c2778763140a18dc0d8405995be383c0608d85004a356c6a28add18e2100468680b91a9a358c50e8e1704061bd4590880d190a2b643fd85fb10e22a2c28d8b6b00921a5c1bf8801118a037c01681d900b2234c7304059805a2b7c0e981d503d22b7421a840b0bce240402c808500ea3a7476d8c710802351434b8e0f018236141bf82030dea2c8440080251ab6343405c8d4d1ac6287470b880d118a321456c87fb0bf621c4545851b00920f8c3a7825f01b20de47858b6b1cd203ec46680c30432348414a817c81bf014c73080d91cd203ec03440c395b215cc4af85f91d3a14142d98e751cf9030601681d90092074413b8add013b2b7c53b8ad90ae61ddc43684ad0ab204540b084cb13ee07ec217842c8097012c51f4049805a2b840ef81d103ba2cdc0ed81d915ba0124060802d03b22b840ef81d100922b740ee8b3703b60c3404e40c192721f74393895315be29dc4458ad90aea1c5c2f58a8f152a030456c85750fba10bc33f892d1506181437384b30f0503064ba87c11486098c08580b7149a1dd42e5818d05ed027657089530fba2b7c53b888b086a2b642ba8a15151e2a5436b8a8312f6)))) (q (q (ReplayFast.packedGroup 6 0x1d40058add05fa13c433183eb1749026601682fd15ba10d4205866312f6237435b8adf14f6154c0d381730f72049c470403781b61652005cadd00ea00dc01683bf15c609c417d8961001600b456e82fd15b210d41ca827115b618d40c2897b150608bc0c7400b80161d5201bcadd00ea00b417e80370c82040a01bc0370b02026448580aa813300dc2c0875f0cbe2b6201bc037005a0f2c56e403795b60264571803715b900e656d821d0cb200e204cc18d00ea0f844bd802d07520cf456d863515ba040c0d78099018e281414341af86062b6a0c6cadd030b00b417e8662818f2b644ab86930b0227744ed860d154a124c274877b035d002e00580aa813f2b6c3b58075005a0bf421a83bf08162a0c57083370c6a0fcc06d81d515b225ec0ef827d15be272c12f8a7b0d4e154c30687a709d2055c1a184a480732b6c01c809e81632b644ab802d0992031a01fc0af007d01d6016807507962b7203ac97500ea13b456c8a7314b2291c35986b10d6a1a644488adb030a17bc502865080eb00b403a83cb15b901d603a8ae1005a2b640e183a914b225d417e8adb0c6a2b745028ac313362eec3d7849300d20d0450681e880d31dac01683a914b225d4539806914862b7c0ec86990d6a20841128185042a085c0d2818d08c604441af407594e600b41778a5900ea224c56e8435072a28b2055c0b10155070e0168ae303860efc56e41c395c614f443c8a73005a0bf45708add086a070c53989750535070e56f81d1038628641128a830d621abc3598adb034a10f444f40d9960e0362108c14f0fca2df206cc9e715ea0362107c13515c200f456e4105820a25e4124420d960e06060c08af51609080644588950d8904d609a8adc83ff01e457741299cea279c09c80f5025107f62a98a770dc107d61a88112832b2e140ca409f813e07d209ac135122a2b7a0fbc7c10ec213f42924129919a0de4094413595b204d425e8ae2838710d43f88b92826b245409a83ad01aa2b7c56c855303ee257c3e082d5072e1f8417f81c283f3044419f41f781aa147c41986d712f607ca09acad915be154c4458a750bd9017e09a805e8387035456f8a750d1e00f449d82910c0a1e8c0ed81c3167617ac258406194b201820f9ca7700d107c643c88e883df03d40f7402995be057c1fb802883df0de45828227025107ae16a82be837f388c0bd8b0701f603d40df40c78206083201dcad9018e00ea0f4c9750ed60e8c0c741bf86f206fa0f0c2791505075606d83bf06ad01be0378a1882532a74235812881bf388c5ce80de838f06dc56d41bf8baa06fa0dec0eb1cfa1b641bc88291756117c0de41bf821a23340df82488253044c0948560837b0d4415381bc837f06d415741bd821a044c29041b7805a107432a41b5953a044a0d2c4e9034906c6483869a835f194c2e241a9805a0c1420a8428834b17c42e34195934625cc42e87e2832721e440f86e081af39d406b41398db203ec26c813881af035c07d8e7d056502ae0558c08813b31c404e888281bf134406f413f9c462c1c09f41918daa2eca0c7c02d0f2a1824185418d94e6055c19685ef0a7a055c167846303090626539887902ae1c4a0c2c76b07aa129448e816e83070c1c47f418191ea08420bec575058d037626c80dc82f7388c2e4416595be07ac15b8bdc82af1dac576414d88fe2cac25c807307cd04fe26889e68277134458241399cc22c1208dc057023504de28188e281eb39d407a413591ee092a013c02709223864120413187720a841eb40cf801a033a05cc40101722b72096cadd0dee04c2094cf030575044e7818be6821f3864406410d9e160b22082cf0b098d03d62db83aa81d710fc1d540df979a16e206ec5b70b7503660f7882a81af2c6c7354085810a2b72062c49915b1001e4dc8006818712fc56c40a9801e09ba053c0a9014d028e2298ad8813f028c04f409d80ae343426a8367013a2b72060c2a50a3902f630e851c813b2d0c3cc81a4812729345368a4a8117058446c408595be074415b815f0109021e299870e810b00145388a73088a0bd203ac89112fa112a039c0e5046d01266a28add18e2100468680b91a9a32142fd804880d31a3c5c9405f849623e418f405b912a222c15f405781162b72028c3b302e500fe274842a80731dac2778939043d00ce53d810a805b00b44658038805b00cc01c8add00b6040c4ba8051005a07540e985eb15b200fc3e0803900661d7c2b983630abe1d84155805680b72b744ba842f00a200cc01f8039005a07540e98ad90bd615cc29f82450016045202bc03914b200cc2b983d50f3e18b455481290fda0f22028c0390de200e456f805100662b4401f89e3005a115c56e806300ae097402d8051005a2b74326845880b7040c02d864d1015015e3e0827b03e607c42f584490cfe101c081832880a301440198adf0afa15e401c85330ef220943a0849a80a3383c01f8e2318e2100456e8d0d01721da44b2803900a233e42618adb0e322c443948a6f00be361445880871c2e17640198adf14ee015c7308e6901f6134426d8d5906ee16ac2d88bcd01b2278c74e88cd056a3c2c76d85e503c6226c57e405f805a07640198add04ee0272028cadf007200cc01685330c6a014456e81d904ee0272028c1b700a21d04052882480a300cc01c85330cea2b6431c86a48067) (q (ReplayFast.packedGroup 6 0xb401b81df00ba2b8c04687c110f22b643f0828b074a027c01b81df00ba2b8c43c8a7315b21f040b48c0f0aee029c52b897514321f5c56d861307a5029e2fb8ade813f0d5c1cb852f15bd023656c805d15c6023425e8ade811b11a456c805d15c600dc0ef87e108f2119411e83eb07da1dbc56e808986ae023402c8ada80bb00b401b805d07d60fb43b785951222247c56e891912ea29cc56c87c1005a16541f081df0fc214a42f686ed090e2b7c22287e70c860d5c04682b703ca0a8c56d8477007e008c3068247071a29c431d89b080bb2b6401b8add03520cf401683a9121a077c457897508de06643f0808900ba241c04f803703be22bc2a4833d005a0ea448687c108de29cc0bc87dd0266014204fc4a500ea02fc292405d8c1a13ec3ee8595073e00042bb828b0b2e01745a3828515b60a8c57684b703490146470818300a1026622c8adc8113202c22c82a881070ab4463403f815a00fa03eca7710c501a603480df053100f601e800a80f725d45574079915a2b82034c5af0db2233454e85db021a0924157838302250196148800d0f3a022422280f680c32b8c1d681ec807b04d401e8ae080bb01f404181fe806f00b401b8add060a116201bc03715b900e656f81d70c1a05cc5a7803880770f4c52b403795c22b6401b802d060a21e401d805990f21f04539816912ea1c543e8860d1412193c154404b817626ba01bc02d060a2b84571833d0752015c56c800b12ea29cc5708ae3006e11bc19e802d07520c1456f81d700961a8c51c81310dba113c509843304720aa4216896b02c2277408a849304be06b40d985ff05d204aa025c00b1a8a0a746ad86911b0a2b7c0128a1d18e2100410187091642398467b80591516043c1088adb1a1a18742d6802d060a3b6c571833d07523bac0258ae315c21d8c56c803701762a6c16189070a49012e74e8061086a0cdc227896b15be075c5708ae3006e00b421a8bff057a012c222805d04b2094c245840a80c3002c6a2805915162b643fd8c851cc20d446388e2302f62c1c07d80f5053223342ea8a9d0226041477f870d03c615b42e189bd16a6157202bcad90eee2b8c01b896b0ab200ac27e83db120e1492028c9051079012e53983c105da224c51b8a3d04fd00de01685770b021652005c6f1001615dc01687c115b215cc4af8ae100b61cd456f81d10e6e2b72005c05100162b640258adc8017015c005803700c22b8401683050f82053456c8adf125e0ae202bc05100ae0184570800b14d21f040ef8a7315b224bc4ba887902d207c445988ef09e615340c4825f05062b6a02bcad900962b72028cadd15b2257c0058a690f8229cc43c852d02d201440058a730f8201845708ad910f205a44ba804b14d200b41828a190bd20d5c56d80e502ae0f4c23b8a9880a32b7c19c80508097002c4698a730f8221e40b4868f15be25d4030802d060a286456d81570bc618340f08a9880172b74025800b15c601845708ad914b225d401683050dfe19fc1fa8adb125a2eec56182e300b6124c3d780688097002c016830508b22b72005cadd00c201e452c8037005a0c144ba8a7306a23b6c638840115c6321456c87fb00ae1da4180800b12be3bac1d48e611b0e3a743e08e23009601e45708037005a0c144ba8ae315b2257c03987c1159a28642f482b703a2084c10a821704122b6c03d834106760b1416a81f3088a0944032814280f700b457183a906c21ebc3ca404b95be356435e833909b61a3c2a983b31a1a2c8416a85fb01820e7c08d81f9143a0da45ce85af037e1ebc0258a870ed618d408c407995c2077c145803715c611bc0ef833d005a0c14039859501ce11dc232897507520e7c0cc8a99093e101c56d82e30f5e0da403c807d0e350186030805300f602640308ad907aa01ec571875f005a00dc18282ef112a224415f863900020e2c5f7825f15ba10bc014840681332b6c016830509122b7203dc07b15b600b420e806115b2002c004895f14e60c143e0898315222b7408181b700ea1a4c08b884d13ba12ac21c407b95b2002c4af802d15ba040c364406180c21bc203acad912be02aa030cadd005a0c14320800b005a0c1456c87c1020601840db876080c3040c0168adb00160c1419e83a912d61b2201bc0370de100ee56d8947147100de01d803715ba01d401b8add120e02ec0d8807b051e01840ef8b470fae097c56c8adf04ca0f54178407b81f22b8203ac0f915c20a3c566807b15bd018601b808d15be02c201bc037007715d456c4037806e02ec44587c100c225d4053869a806f00dc0168935060a14f456d876b0196262401d88750f8223cc071835880772b6c31a87c10c1a29cc4ba89cb022d00e64e88889134d00de01d802d006e2b7426480f9159a085401c802d03be2b3410482b70992254c445897507821114128824d02c20cdc509823880772b7c4a987c111161cc456c403994f611bc4a987c1005a2b641d985530a522a14447897510fe00cc088403780722b82005c02d15ba0f2c56e802d00ea002c2bb807f0b2a027c571400b95ba027c016807500162b8456e8ae3006e2b6c3b58ad907462b644ab8add086a01d4005802d15b6281431a876b05fa198c278840b12f60fac04c86c70cae183401d8ba515bd026656e802d05fa198c4bd8ad912ae2b6c502876b034a18342b28099005a) (ReplayFast.packedGroup 6 0x16c02c8adb003e26f4306804d0f8229cc123827903f6132c01080bb063e25d44a987c1124a24b44298ad9024a153c01c862b0aa9016e47588fd00bd007e02687c100b22b6c016802115ba25d46908d1f0d0e26f42e1830514e6007c53987c100b22b6c56e8723137a00b402d825f056e2b7c56c85530a26257c074819303d62b8a02dc05b0a922b6202dc02100ba02cc53987c100b6091c13c81fb099601d200fc52b063e183400f8117048e09e450487d115c601940168ae30f82097c15b8adf15b2154c01d895f05aa0afc49683db0799019602e81fb099601942228ad90aa601a2032c02d060a1f040328adb125a2b644aa895f0a1e285c443406995be074453840658b3607aa026c021005a016456d8add12ea26f468f8337009a10bc0d18a7305522cc430680650a922b62032c05b00bb1d1c074842480b7016456d89bd0c1a347c69086810d0e1c8c0108ad912be124c335815300b603c41da81411171016e4af87c1064d016638c8adc8043008456e40559a42019468f40218e322b6c4de8d211a3e086402c8ae30042035448a8adf00aa016c0ed81dd0bd608042948ad880b7245456f8a7701aa0a4449d82890d42097c56c895f0aa62674080863706f90156011891515be2b8c06a80550402224c4488317062a01e431c835d15b101264ba8a8680430164571805d068200f46a28d0d047e31c405c87090b86008435c802d1cc2008c18281990752222c02d8e751d3a01cc02b818300022b646c387fb1db62c8402480bd0b5e1b6403481871dd501760118c13149a294456c897514e61c6456d89bd1a42347c10c85c312be1f0400a86670a5204bc18f805d00bd01964a8896306110176042895480b3008c246405795c6348468f81c9039e230c15e8aef06ea07142a388a480ab29dc51f807d0f09005653987c10dda257c56c400d801a0054066405193ce3bac1a881ee809b284c19b404b94e61f044458975136e10b44e981090c1a05f4078889c808b03fc3eb40418aa607341cc88e48047010456c84fb015e02b44af80230522035456c85a50c0a1252020cadd00822b8c011829101aa01dc56c404180462b6406a829115ba181448a8adf0f3615cc025851300a21ebc0208023026a245456f8ad90f3615cc06a82910c0a144c18a806d03be2dd41d6894d08de0cf42d385eb14c60194222804d00860114136800502e618f4220404195b60104502817312ea24ca028c023075a0cf40f68bc28097008c56c80d50f3615cc4c5832f0046035419e878b12c2077c14887dd0ba208044954041816602d43f0830507f1008e56e80228073048c4ed8a130cdd008e01c802d12ea008c02088910382218457187af07520d12020c02301ca05dc00a8013001a00e456c804115be079c5c58adb0c72012c05084e30355012e0118177002a0034072804115be079c0098b8b15b6190c56c8349005a25d4182816f146618ac02587330ee61dec4da8ae308de0ea40f2807300b60d1441e8445135e113404987af11f62944323404b82ee005400681e70c720a8c0168233046e116402c8ae28083008c0728177002a004c0068a7303be2b642a985570082008c07281df15b2155c01d404186f605bc31f84cf03ce2e2c34e403b95b213f4493402380822b8c43c8ad90046154c53981df0f82257c475803b059e1d4419a83b2807729cc01689750075010656c802300aa015c56c804b004601443df804100461b5c56c855303be00b41f583ed08ee1dbc0ba805b0aae1afa028c05111161cc202bc057111614a202bcad912be1f0401683a9067a154c1828039030611dc405809916de2ac42b44055805a15dc03f859480a300b41d4833d03061a12025c16b00590106011802d03be2b641128041067a0ea44328ad90aa629cc0168975060a1f044af80330766064c02b85e908ee202c0c8404183be2b641128a73005a25d457188790f82257c0b483b303fa00ee264810a804700ec5098adf056e29cc0ef802d060a2b643e081b712be202c56d845916f611541f58447089e11dc3b78ba5078a008c321805915c60ea402d805511be08144cb403b807600b449787c115be0adc539897500722b64028803b005a24bc3e081df15b22b7c11282b714e625d4037804115b62b8c26f846f10ca012c11c85df02c2000c2f884e90ba60ba452f40518eb2241c55883f10c6614944ca82a902f2222c43c860d15c6152423783a900a1012e01680db00b501060ea802c80772b644ba833d08a22b8c56f82b714e6077c3e0874d088a129c0b2823880732b74025803b069601745718037005a1f8456c80830e0e039c01180390081020e56c804b00760174571803703be1f84539897508a21f0425e880b04721d345978ade80730d3c4bd81df0f82257c25e886f15be0adc112835715da18344aa8083007209d408382cb02b627f450182f30ee60f72041c7e11426207454182c080ef190c567404181ce2b6c14780a90082135c0d0849680971f8422c8adc807701dc025809b012e02440478ad900ba2b8c01b81df005a1f8456e82ad0e362dec19b8a83147225ec1f58adb0ede154413e871510d600ea03bc02d0fc2100c56e404b95ba2b6402e8ae3006e1f8402583e107d60fb43b78089097a2b7a025c05d15c6295c046803703be00b43f08907013e000402583c3072e01dc1d78082813f))) (q (q (ReplayFast.packedGroup 6 0x22c24480588117006456f8add09be0222003cadb17021074098843714722a2c08b843302f6275c0038e751db60052044c4ef140a1dc4042c5330c6e1492041c01915be36145708a97152200b41828add01022b6c26f8a050a6618dc02081cb0a49020600c8adf004a01cc50e8e6115c62b7401186f517aa25d40168131079610dc2448a390b5e284c21982a913ae001c73a86d8802b00540de4051802a014203fc0150251014e00a805280fb00543564079802a1c1203bc015089501d600a848c807700544cc4035802a234a019c0150e9100ae00a82da803300ac57087770aa6257c00c802d00762b741e6842f072a1a72015c55312be006403b800515c61f0416a802d060a0afc496867f15b9006603b800515c6257c2a987c105aa00640028ae3005a01dc4af85530f820b541d4807906d20b9c2948893006600ac3bb8ae1057e1dbc0bc879e803300b400c82be8067257c294807d005a0014571807712be154c3e082d5075201e41b482e70a5225d4019830514e60e7c15f80190ede0ecc0bc8353007613f401a825f0fd6183403a811f06560b7203ecae10ae61ddc015c02b00760f6c1a940798f82257c2a9832712ea00cc03b800515c60b540168111057e00641d94077911614a203ac7c112ea29cc154808b139901ce642800b1a8a0272037c0dd0071007e6a28adf1ab6009400f406d9b0e00046c2406b913608c200dc45f0a9607d400d40619a1a04b456d8cf900c101a664287b7170a1d8c67c406595b225bc2ac406195ba343438c819480bf2b6c0a4819a80bb3b6c466829900b33bac76d835100b10126711813f160e04e201cce611cea03aa017cadf1ab61f3a00fc691003d004e0e98012803f28745aa8d85001a2c32009c41f091d0016002801f09d202bc056801311a607640298ad909f617c40178577154a25fc0cf402f803e2b6427d801300a6234c0ec850115b9007e00f895f15b1007e00f82cf0f8207c200fc975000a18c44ee89cb003e19543e482a8803f0c1401640058026234c0ec805315c221e453987c1005a2b6c147859d050615dc12f8ad912be05a42fc800508da1bfc3fa40058026014c46981d900162b6c141825f0b3a15dc56c895f0bf221e43e08a7302d22b84147802d083a295c2a68049000a1eac01c8adf003e00ba02dc29f03762c8a02cc5d5036a006e00d8015021900a60148adc808b07440224057830205ea02ac0d9027d0136106817a80932b642a98a770f82257c1d981928037006c1244043912a14a456c40379a1a2b7401e8d45047d00c6107800a8047002c6a28c710802080a00dc2af002900662c880e915c1005600d8ad9002a2b7c00c87770d4229dc011855312be156445384fd146e03b4283401b95a200660118ae0802b2b644af8ad90062008c00c8ae115a200544eb890710f2006a018c02315c2005400c8adb120e295c4ba86e90c6e18ac292401b95c22b640048adb0082199c305840d05e50066021803115b2005400d8879006e006453987c112be202c19284fb0bbd00c656c801500260c5401885eb01a629cc3e0874d088a0342021c16702b22b72018c31700360b4416c8adc803700540188012803300540098031061e0fec203401580922b6c0098ae3067a0eb44ba8add007a2d840eb846f012a018414f8ad9009e0d9400c87af0006006c0dd8043002a148c5148a1f140e05744ee81110f821182024cad900262b8c1d6833d180e01843d78023012a11bc1b28ae115a214cc02480410c15012600487c112ea281431b85250c560b4c4cf8a2914a2275c51d88e8801f003c0088317076d010632c865b0a4900de56e8037062a10bc1f08406806f004c01b86f915c6075c21783e10c46052c3758975064500de069806b00261be4571887903ae0d240408ad9088a257c1e0402195b61d8c2e7401f829622da00ac5ff053e067414f8485032d004e0118036801b2b7400a8021001a076439f88aa801b008c00a80d5002600344bd82910c862b7c53b801f10f2004a00fca571485004e56c8049003e005448a8ae3075a035438c8adb052218140208015061e0c5418b801300f1010656f8a77002a1e3c4c0889512c21cd402086f302420c7a024c01501aa008439f8784803f005448a8adf14ee035438c8adb052226f46908d1f04320084494891b12422b643028332801b003436b8ad90027005448a8adf14ee0382006c013001e0032009c015001a005c456400d801a005468f80d50bd610940d18406801b0054009800c802b2b64016801f05fa2b7401080151242225443c8ae303320ea402b401580b22b6c00a831f14e6008408e804d027a0122026c05915b6005418f87b914e6118447e88f71a3e34843408687137a00842e1805515e21cc40a880850bbd00e65718a570a590056539805915b6152401c805915b61524539801510f204da00ac02d003e152453982fd15ba00840cc83a9009a05fc0e2802d07520ba44828369112a0052026c8e31242225402b403995c621e409b401f8f82016456d8add1a3e348434086870e46008400f89530072097c15b8adf15b2030c2ba85530bea222c5478a95064202da01cc01f0042013400f803916f101362128a9a8073016456d89bd0c1a0c7c00f8953009a1f0401c87e114e6222c123878907bd00e602c8adb063e007c4a987c1004229cc4458a8f152a) (ReplayFast.packedGroup 6 0x4c0008011001e001c00b89151b0a000c6ad831d041616b4730814f00720de45ce8e7519f22e143db817b0092001473e88cd00be011c4df801a803b001c00a80110a6618dc1ce80410a4a0f443e089c50ec21e4c3194019802a2b6c31b8a050a661494020862b0041000e00a8ad90eee028c0014005801a001c00b8b0702f60014466806b00350056000801115c207444e08adc80270094008400f80623512006c0071c45002e00b8055160e03d4007805c800f2b740088001000e2454570800d15b5001e008800715c6014c50c400792ea00040058011061e0eb418880cf086a00f450c840714e6001c03b889517fe062c15e80531506300423981b9086e0ac4266832b05c1001e00083ad14b6001c162816d00e21422007c0fb00a63984026400d95b2281429986370082149431580208007009c570800315b626ec0064003801600040148ae3075a009c5708003061e007c53b86a112ea003c2c884090c1a2b642a98517002625c400a87a902e603cc0b14015861e25d41758adc802700440008043061e0eb452d8a590a12086c3d7815d028e0fec6088144801f2b8c00780230a522b62007c00b00022b841d68a770d4225d401d839a8007009c570800d004e361464280311a8a2b844dd80610052398437b8203040e1c2459085af017a2b640158003004e2b8400c80290c7e2b640048ae30d4229dc03d8a910e82003c000800b004e2b8400c86a114ee00a4571807b0e822a4452d80fd15b200244ba83ad003a25c416b89ad136603143fb87e1003d003e1ed87f5163213ec33840038016000400b80110062009c57089bb15b600a4571821b02923b6c01c829f0c7e2b7404a8e610d4229dc0078003085e057c1ca84f90e7a39d412d801504421ae411a8bd68007000400b801115c600c404a83ad1cc21fd402e800301f6013c00984f88057225429440198002004400b80311a8a3b6c0148e6115c6009c5708d8515ba00dc0158a13005a26ec0528adb040e052c14f8395017a1c24114805b1642055433d8c8500c213e400c402d804e0034570402b804e2b84016800100221f0456e803100522b8c0138ae1085e057c01580331376029456d814b053e08a45e981fa80672b84006402d96de18fc006c00d15b100ae4af8ad8805321e40138ae10d4229dc01940278022000448a8adc802f3a74005c0010022002c570891515b900460088adf0a522b62008c01110f22b8a008c001002e009c06a88951116003c0088001002e1bf406a829115be29dc1aa80e115b1009e445800101aa20ca011c001175220ca00fc96100860e7a00cce750d72005200bc01915b100460008011002e0c543b6401995c22b7c3508b5f001b257c2a984ff079a13f4032400b80f21f1405d839c800f000403380ee8003000456c40058276043c10880fa800300144ba8a73001a01f40168305000e01d457187170a66009c00280070e2e3a740068063001200b4182800b1a8a008c16f80190dea01cc56f802517aa0a9428e80751cc22b740368001143a16bc01c8029000a25d4539800d00fa15cc00f402995b61224040805c804f0afc01d86ab010e071c0fb401f8626021a006c00b1a8a008c16f80190dea01cc56f802517aa0a94003851d000a01d47308d0d15ba00b46388ae11b0e2b3400681d1143a0a3c11287370b5e33dc18280290072130c3db817b01f601743c38e9c800f001403a8e6115ba006456f802d05fa0cc40038ae103a21cdc0148edb003e3a7444589570fba2852003c53315ba00b41e58adb00322b7c26f8637073a0222002c00714ce002c6a28019171a2b840068c711a1a2b740ec8adf0fae0a3c67b84c30f6e00940398a1d00461bd45ea810f005604fc01380051cc2015c07d82df054a16b403787371ab61fec0168305005232142b68edb0532016426880d68057009c005802300321bd40398adf004a2f540038a67143a35145c68ae1001a31c46868add03b21f5c1478cf709861edc0878adb05be0a942d682a30e6e0894512897514e600b417e80291db600ac74e84ef110e22641c4849280573bac016833106a201fa013c00714ce002c6a28019171a2b840068c711a1a2b740ec8adf0fae0a3c67b80251ab61fec013400795ba006456f8007008a0a8c1478adb01122b74041802d06620bf400c8adf000e01141478adb0546074411280351cc225d4539873700523b6c00f8e9d12262a54015803f009622645078a16803f002c01180190dea01cc56f802517aa31c468680b915ba01141478cf70986007c6a2800d1b0e1edc08782df054a16b46ad87fb00a2009e0138c84810700b418280350016351401182df00321bd40398adf004a2f541528c711a1a02e40038add008a0a3c67b84c3003e16b473085af007200340418d870f6e05ec07d8edb0532388c58381d10e6e356c3fd802900b232142b684d101ad00a600c8adf15ba0adc014867e8107006456f800715ba01141478adb05460222003c0351cc22b8c56e800b1a8a008c16f80190dea01cc56f802517aa0a946ad8a73005a31c45708d85060a2a6c5488a97143a3a742d68083119a001c570802d15ba0f2c56d808500322b7c56e802d07962b6c26f8ae10cb218ac0b840078b5e1f040038add1d3a00d40058d4500460b7c00c86f500e62b7c0128bd5054a28742d68e610b5e00e42e6802d060a)) (q (ReplayFast.packedGroup 2 0xc0038b210009001e01b86f4800b00042688d0d00320a7c38c8edb000a004c0088001002e00340078015003214cc4ba87191a1a24546c280031ab60c7410585ad1cc2053c01c8b9d001239d431b84ef140a0104292839d0c56189400e805d00161b640348e891d16141433b806311f60322002cc85001a) (ReplayFast.packedGroup 1 0x100a60052000cadd001e00040088003122a3614002802f1a1a04b4642400595b2004400089151b0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804a00080a000000040002000000004000810084000000020040040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804a00080a000000040002000000004000810084000000020040040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804a00080a000000040002000000004000810084000000020040040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 53, 86, 91, 100, 107, 122, 157, 174, 205, 207, 215, 229, 231, 234, 243] 0x804a00080a000000040002000000004000810084000000020040040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

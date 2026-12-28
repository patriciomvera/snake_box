import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1762ac4d83b)) (.fork (leaf 0xba1542681d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x17627c4d88b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de33c6384f)) (.fork (leaf 0x1021f43a86d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x103145) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca35462845)) (.fork (leaf 0xfa1b43584d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844e899) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14224446889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xee1bc33827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e6394718c3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ae354698c3)) (.fork (leaf 0x13623c45883) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x2023c460881)) (.fork (leaf 0x1622bc56831) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63cc69873)) (.fork (leaf 0x15229c52889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xba15426845)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842f851) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0x20220430841) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3384f) (leaf 0x122814))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13a2644a893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2cc53897) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x19631461883)) (.fork (leaf 0x1d21a433849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e636c698c3)) (.fork (leaf 0x19a2b44680d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459893) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc39837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762b45588b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b634c6585b)) (.fork (leaf 0x1b22e44c889) (leaf 0x134838))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc217c2d81f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ba2844e89b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x2022043f841) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17e2c45782f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21bc35867) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23bc678af)) (.fork (leaf 0x14e29451883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3646b897)) (.fork (leaf 0x13625449883) (leaf 0x130830))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722dc59897) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ca38c628a5)) (.fork (leaf 0x17e2844f897) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1e635469893)) (.fork (leaf 0x19a2744688b) (leaf 0x12c828))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5d03a)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a23344684d)) (.fork (leaf 0xf21d42a835) (leaf 0x12589a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1d22c454889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63746d89b)) (.fork (leaf 0x1422644b889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b899) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe61ac31843) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17a2844e81d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233c48851)) (.fork (leaf 0x15224444809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b63346588b)) (.fork (leaf 0x1e61dc39863) (leaf 0x123816))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c23646b899)) (.fork (leaf 0x1aa2d44c895) (leaf 0x106605262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x720dc1a833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa334628c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23a472869)) (.fork (leaf 0x1822844f89d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3646a895)) (.fork (leaf 0x19e27c4788b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x18620c21803)) (.fork (leaf 0x1762dc59833) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de37c688cf)) (.fork (leaf 0x106a0b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622b45288d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c23746d89d)) (.fork (leaf 0x1b62744d893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfa1742681d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021fc3b83f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x112a23)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1da3946686d)) (.fork (leaf 0x1c22844e891) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1a228448889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2d44a835) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d2394718c5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b6354698c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x7)) (.fork (leaf 0x1822c457891) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba344668c5)) (.fork (leaf 0xf21d439835) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1622a452889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619c31823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422744a81d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c234467891)) (.fork (leaf 0x14624c41803) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2fc5782f) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e334658c3)) (.fork (leaf 0x108a0f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c632c61883)) (.fork (leaf 0xde1b43582b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x15e27c4888f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62d459893) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1a233c6584f)) (.fork (leaf 0xfe1dc33837) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15e2ac4582b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x17627c4e89b) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62f45d83b) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x2022043c861) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x104147) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2bc558a7) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3382f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c4778d1)) (.fork (leaf 0x16629c51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1a625c49883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21c434867) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b635c69853)) (.fork (leaf 0x19a2b44888d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x73066)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21dc39867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762bc568ab) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1722644a889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722d454839) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822fc5789f)) (.fork (leaf 0xd219c31827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023846e8a1)) (.fork (leaf 0x17a2744a81d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c234466891)) (.fork (leaf 0x1922a444809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023f470881)) (.fork (leaf 0x1622bc568a9) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1121cb)) (.fork (leaf 0x1e61cc29833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f23646b899)) (.fork (leaf 0x16e2644b893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ca334648c5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239464869)) (.fork (leaf 0x1c22844f899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x12223c46889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19e32c6388f)) (.fork (leaf 0x1021e434859) (leaf 0x12781e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1762744d81b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x17a2d4568a5)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfa1742a81d) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021f43683d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x107145) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1111c5)) (.fork (leaf 0xda1ac2682d) (leaf 0x120810))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1422744c821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c698c7)) (.fork (leaf 0x1a224446889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xea1541a815)) (.fork (leaf 0x17a2e45a835) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xee19c23827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1e639471863)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae35469893)) (.fork (leaf 0x19626c45883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3346584d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e638c698b3)) (.fork (leaf 0x1722a453889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23646a899)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe61ac33863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be36c6789f)) (.fork (leaf 0x17a2844e895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e2344678c9)) (.fork (leaf 0x14622c41803) (leaf 0x129822))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d236464889)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2cc53837) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19631c61883)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e634c49853)) (.fork (leaf 0x15e2444788b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1762d459833) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de344678cb)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12681c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13e2744d893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62f45d89b) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xbe16c2781f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ba3344e85d)) (.fork (leaf 0x17a2744d895) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x2022043e861) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2c45782f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1a232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c629451883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee35c63897)) (.fork (leaf 0x1a625449883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1722dc59837) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023045e8a1)) (.fork (leaf 0xe21a433849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17e2844f81f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x15a2744888d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x6a054)) (.fork (leaf 0x1e22c456891) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba3344684d)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1b22644b889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xee1a433863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13a2544681d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e2344668c9)) (.fork (leaf 0x15226444809) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61cc31853) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2b452825) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x107607262))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1cc1a833)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ca354628c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4e821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1aa3144a855)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1322240c809)) (.fork (leaf 0x1e62dc59893) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de3446784f)) (.fork (leaf 0x1021e43a869) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2c45688d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1b62744d88b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x10615d) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba3546685d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17e2c45788f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae33c638c3)) (.fork (leaf 0x10316d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844e821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x340580a012223846010) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da394718c5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b635469893)) (.fork (leaf 0x19a2444688b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x4f01e)) (.fork (leaf 0x1622bc48831) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1cc2a835) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d22a452889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xde1ac33863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe619c31843) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be35c6785f)) (.fork (leaf 0x1422744681d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e234467891)) (.fork (leaf 0x18628c41803) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e3346588b)) (.fork (leaf 0x1021c436869) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b235c6a859)) (.fork (leaf 0x16a2744c895) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1622b41882d)) (.fork (leaf 0x16e29c4b837) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19a324628c3)) (.fork (leaf 0xde1ac3182b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4e899) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3646a855)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc59893) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c6388f)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1da2b45588d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13e2744d81b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1c237c6789f)) (.fork (leaf 0x13a26c4681d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e2344678cd)) (.fork (leaf 0x20220438861) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b232462889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023c4688b1)) (.fork (leaf 0x1662ac51883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1a626c49883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2dc59897) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a433829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e635c69893)) (.fork (leaf 0x15a2744680d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x79072)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21dc33837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e2b45582b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1722844c889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1da3345688d)) (.fork (leaf 0x1722d44c839) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee1a433847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ba2744681d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a233448851)) (.fork (leaf 0x13623445883) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e460881)) (.fork (leaf 0x1622bc56891) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da334658c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63cc718b3)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b235c4c859)) (.fork (leaf 0x16e27c4c897) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21b43584d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1822844f891) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x16224447889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe214426811) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2d459835) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1de33c6584f)) (.fork (leaf 0x102a03) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x17627c4d893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x17e2dc578a7)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1ba1742a84d) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021f43685d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x105145) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xfa1b43582d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844e899) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x16224446889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5783f)) (.fork (leaf 0xde19c23827) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e6394718a3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19623c45883) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x20238460881)) (.fork (leaf 0x1822c4578a9) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba3346584d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622a453889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1b235464859)) (.fork (leaf 0x16e27c4b893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xde19c27847)) (.fork (leaf 0x1722dc5a899) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422744a88d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c2344678c9)) (.fork (leaf 0x12622c41803) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d234464889)) (.fork (leaf 0xde19c2782f) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x16a2644a893) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1a631461883)) (.fork (leaf 0x1d21a433829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e636c69893)) (.fork (leaf 0x13e2444788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee1cc33837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762bc558a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f636c6985b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3746689d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2022043e871) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622bc4782f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3584f) (leaf 0x121812))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16629451883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae34c63897)) (.fork (leaf 0x16625449883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1b635c698c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x6604c)) (.fork (leaf 0x1822c456891) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1d42a835) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d22e454889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63746d85b)) (.fork (leaf 0x1722644b889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc4c839) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac31823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c2344668c9)) (.fork (leaf 0x19224444809) (leaf 0x12a824))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c23646b859)) (.fork (leaf 0x1aa2d44e895) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca334628c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3646a855)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12222408809)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be3446788f)) (.fork (leaf 0x1021e43b869) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2c45682d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1762744d88b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021fc3785f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1622bc5382f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1da3945686d)) (.fork (leaf 0x14227448821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be3646b897)) (.fork (leaf 0x1a22c448889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2944a835) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d2394718a5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x15a2444688b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x87)) (.fork (leaf 0x1e22c457891) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a23346284d)) (.fork (leaf 0xfa1d439835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722a452889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x133836))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b899) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1c61ac33863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c234467851)) (.fork (leaf 0x18624c41803) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b633c668cb)) (.fork (leaf 0x1021c437851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1aa2d44a893) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1ac3182b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3646a895)) (.fork (leaf 0x19e27c4888f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11620c05803)) (.fork (leaf 0x1762dc598a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de344678c7)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2ec5983b) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ba2744d88d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c2344678cd)) (.fork (leaf 0x2022043c841) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a232462889)) (.fork (leaf 0x1de1bc35867) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c629c51883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x16626c49883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc53837) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x202304588a1)) (.fork (leaf 0xf21a433849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d2394628a5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x7506a)) (.fork (leaf 0x16e2d459893) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21dc39837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15e2b45588b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c6585b)) (.fork (leaf 0x1b22644a889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f22e45a899) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xee1bc34867) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e234466891)) (.fork (leaf 0x11e23445883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023e470881)) (.fork (leaf 0x1822c4578ad) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba334658c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23646b859)) (.fork (leaf 0x1ae2644b893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1722d41c835)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239454869)) (.fork (leaf 0x14227c4c821) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x14224447889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62ec59893) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1be33c6584f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12789e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b62744d81b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1da394568a5)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1c23746689d)) (.fork (leaf 0x17627c4d81b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622bc5388f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19e324638c3)) (.fork (leaf 0x1da1b43584d) (leaf 0x120890))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1822844e891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c69897)) (.fork (leaf 0x16228448889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722d452835) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae35469853)) (.fork (leaf 0x1962ac45883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x85)) (.fork (leaf 0x1622bc54831) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19a32c4684d)) (.fork (leaf 0xf21d439855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e638c59873)) (.fork (leaf 0x1d22a453889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b23544c859)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc5a839) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822f45689d)) (.fork (leaf 0xd619c31843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ba2844e895) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233c64851)) (.fork (leaf 0x18622c41803) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10416f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16a2744a893) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ee2dc59837) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c631c61883)) (.fork (leaf 0x104169) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x19e2444788b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762bc5582b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f636c6585b)) (.fork (leaf 0x13e2744d88b) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ba2744d895) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2022043e841) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023c4778e9)) (.fork (leaf 0x15629c51883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16625c49883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x101153) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21a433829) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1be2844f81f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b635c69893)) (.fork (leaf 0x19a2744888d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x72064)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x108175) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c6985b)) (.fork (leaf 0x1422644a889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a899) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd219c31847) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ba2f44e895) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233464851)) (.fork (leaf 0x19226444809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023fc60881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0x1e61cc31833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x13e2644b893) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23a472869)) (.fork (leaf 0x1822844f899) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x15222414809)) (.fork (leaf 0x1e62dc59833) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de33c658c7)) (.fork (leaf 0x1021e43a859) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13583a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762cc5583b) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1422744d895) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128820))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1de2fc588af) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae31c61847)) (.fork (leaf 0x10616d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844e821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c63897)) (.fork (leaf 0x12e25449883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722dc598a7) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea394718a5)) (.fork (leaf 0x14227c4d897) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e6354698c3)) (.fork (leaf 0x15a2744688b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x1822c4568a9) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da3446684d)) (.fork (leaf 0x1ea1d439835) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1722c454889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x13225c4a889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc54839) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe619c31823) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e234467851)) (.fork (leaf 0x13224444809) (leaf 0xeadce252))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61d439853) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1aa2744c895) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2dc53837) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca324628c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14227c4e891) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235462895)) (.fork (leaf 0x15e27c4788b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c6384f)) (.fork (leaf 0x104177) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1762744d893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842f859) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x17a2744d81d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c66891)) (.fork (leaf 0x20220438841) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c62cc51883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x15a29416825)) (.fork (leaf 0x17e2dc59837) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x18e31461883)) (.fork (leaf 0x1d21e434867) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea394628a5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e635c69853)) (.fork (leaf 0x19a2744680d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d4598a3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762b4558a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1b22844c889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1bc33847) (leaf 0x11b806))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x19623445883) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c470881)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63cc71873)) (.fork (leaf 0x16e2bc53827) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c23646a899)) (.fork (leaf 0x1ae27c4c897) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x20230440841)) (.fork (leaf 0x1822e45b8b5) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca33462845)) (.fork (leaf 0xe21b43582d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c22844f891) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1a224447889) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2cc52895) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1be33c6384f)) (.fork (leaf 0x104a07) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x102145) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1b627c4d893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1622bc568ab)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f603a807d00e506562aa87008327248c4948074831f2d5c034806114c906362f3854f0a91062e04c80a1049d06162f285e700e106061bf892116a505fe5ab8a67182629a202ac72b00aa1cba0bdc38106ee01ca0bcc259169d05de5ad849708f1015e0ba8b5680a7014c02b872c82eb2b8c2678b5c82e72d34331804102e319bc03a416f83ca079c037416d886610c4037416b95be059a0b4cb5512fa304c4bf4041969a198c020865e82cf25e45aa416594c62d5a0b0c26100e501b656989a100da26bc5b4415f937a26dc03a415d8212236a0adcd971b5905666f082651bc5055e4c08b54809b00ec026807082ab11bc5ad40839f42020c7d14153959a303456940a18142172c5a6414f9d9a3b8a0a6cf3701023ce20a4cfc30291052e43e8b56827f2f24260413d8c2a189409f813c825f04bc7e64149825e3f2a0a3c5eb0c89050e2618bb509750506332813f97be199a09ec6150c4a199209dc87f16ad04e62f2859e826f133425f4135952a11ba099c91517c6244a098cb5311b2305c46b412f9f8e02147e4412982522d32093cb4d0aea049a096c77b0ef201c2087c73f0e720474087807482572d4c48e8a8111b504a632f8bf10cc1049e5a6883f0bd2197a091c81f0bd2190a090c91b123a2da208fc6f917fe1bda08ecaf715fa2da208dc06b00e904664868c171215045e43e8adf14c504565fd811481f703ec5aa411596a61aa403888a910e62362089c6b516ad02860508b4e822301d4084888b1225043e4cb805f1339043603d87670d4e1a82085cb5d0ece2b945654109923e246403a4107884a041627184ba8203269c0804103871e0e4403740fb81f625f4080c9ab00e903fe5dd878c81fb2d3c12c8ba304a903ee5aa897900c625f207ccfe71fed02be0578e4481ef02bc72140f5815e3902079c0af1c7d03c60578e3c811b02346ae40ef811a356a075c08d1ab103a60468d5681cf02346aa409b8136353a072c09b1a99038e04d8d4a81c3026c6a440df8136351a051c0a31a6103760518d2e81b7028c69640d9814634aa067c0a31a5103360058d208197029466540c9814a3322062c0a5198d030e0528cc4818300ac654409d813a326205fc09d192d027e04f8c8a8153027c644409198f602a40488c6c817702a463440b7968a053a024cb45009102d64408b5681671cd45f18732816319f433f8b68815f38e40008e3a802b2d4c1a5801506a502b637f8bd90df9029e6508ca3012f16d404b8b548147349403d8d268137350c6a28099969e059c5ac40939a662e7c69a408f9abe1b746b0408d9aa201fc6a9408b9a22343c5cc8ce4805b33e40778cfa8017002c6858cf919f602240058095014a342c0168cbb1996337400580a50056342c0168d0d19e233cc6728cd9199202b465c4089972e3342016ccfb19f232c45c48cb2801702bc01680a5199a025465f80a3195e027464f808d0116023c04980990112002c7fa8ff3185d002e0058c3c81130224625409981323152049c09318c5023e0478c728117022c641408d81363242016c0a5012a00ac04e809f19c2338c6688ccb197632f46588cb31956326464580a7012202346358c6d18ce316c0168c58814f31ec63a8c7701f2029a057c0a5012a00ac67a8cf719ca02ac66e8ccb197a02b66548ca11706328a055cce517223342054c0a918ae01dc62c40a9811a316a053c65916990296660807d1985025601580a3195900ae05280a7012a02440468c7d18fe31dc6358c6d18ce316c0158c58814f027c64640a5813a326a051c0a3013e026c64740a3813a327204fcc850006321a04ecc9300f2325204dc08b012a3202045c08f011631c2047c093011e3182049c0990126314a04cc09901363fcc7f88c2c8137002c61d40998112312204ac08b012231ba045c08f0116317a047c093011e3142049c093012a3fc47f78c2a812b002c61c40938112311a048c08b011a3172045c08f0116313a047c08f01223fbc7f68c288123002c61b408f81123112046c08b189a02340478feb1fd23092047c00b186502360448c408117022c0468fed1fd6309a046c00b1869022e6218089969230fa005cb45186100260048bd70015021e0048bd5001502160048bd30015020e0048bd1001502060048bcb0015001e0048bbf001500160028b79000d01fe0028b77000d01f60028b75000d000e0028b73000d00060008b71000501ee0008b6f000501e60008b6d000501de0008b6b000501d65a58b4716c901ce5a48b4516c501c65a38b4b16c101be5a28b4916bd01b6587800a80d7229400340699146001a033c8a1000d019644f800680c7227400340619136001a02fc897000d017644a800680b7224c00340598d9a001a02bc6c9000d0156361800680a71b0400340518d3e000a027c69b000501363498002808f176c00340458bae001a021c5d5000d01062e88006807f173c003403d8b2e000a01dc593000500e62c78002806f162400340358b0e001a019c581000d00c62bf8006805f15ec003402d8a7a000a015c53b000500a600385390009009e00385370009009600385350009008e00385330009008600385310009007e003852f00090076001852d0001006e18e8004803302ac00240178146001200ac06b0009004e002801f000d0046002801b000d003e0028019000d003600080170005) (ReplayFast.packedGroup 6 0x1c1148eb0800f00140d18e9a800b001405f80e1000e393a002c0051d0d02fe0d480bf044e38520d4c1a7044a37fa0d3c1a5044637a20d2c1390442374a09cc139043a36f2087c73b0e7a043a09cc0e7043636ba073c0df01ce366206fc08f01be3612047c0cf011e35ca03ec381124e24c41bb807c80f325742d380790ed2171409c415189e20542048c091047902a60488cff015206a468b40cf8122033c0d28d008107020c0d342338466069a11cc083047109c6119823884df3db47bf426d9eda3df2133cf4d1eb9096e7a68f5a84b33c6c07b42579df23c3212acef71e19094e77c8f0a84a33bdc785424f9d9a3b92126cea51d75092e7538eba84933a9c75e424781d63a42057ce09015d091670580ae8487377c6fa42419b6a371a005c00b1b4908fe0058da2847b33fc0674091847a024466b423d99a633aa065cfd1019503be7e780ca81cb3f447ea40dd9f9e3f52044c0891b1902ee0448d8a801702240058d8e813b02ec6ba4089847a037407780e50112027469f423d817635e211dc0bb1aed032e7e980ca825f3f1409741a79f6a069a11ccfb3034d06ce7d881b2846f3ebc0d940839f16020a119cf89010506b67c381ac83573e140d641a19f06068207bcf2901ed03d679380f4829b3c940a681ab1e6105360a68f3c84633ba4117ced5045b3b0c115cead04533a5c0d1c0051d0503ae72a80ea81d3394c07440e39ca2038a078ce4d01c1001600380f1000a392c0d18e5a800b001473440f19ce639d2057ce1b015d036670c80d88187385c06140ed9c2602fa003c22701e2001c70880ed1c41001e0038e2e844f37ec112cde50447373c110cdb9043b36ac10dcd9501cf360406fc08f1add033e68a80a8811f06a404780e701be34dc68980ce811f023c6b141a999fa06966698ce6814f319c05340f998ca029a065c0f9019606947ee40cb81963f9207cc0f9035206947ed41a981963f8a041c0831f3e06a47ca408381063ea20d6c1ad1f3a06a47c941ad81063e9a0d0c1a11f3606a47c841a181063e9207bc0f703563cd207bc14d1e8103d607a81ab1e6503d60a68f3e81e703cc0d58f2e81e7053479d40eb81d603cc0d18e6281e7001473840eb9ce639f2074c0e901d6068c73040eb800a39ba074ce731cf5038e07180e90346397a074c0051cd9038e7398e7881c3038407181a31cb9038e0028e6a81c339cc73b40af815e03840768e2881c3001c71b40d981ee03640768e2681b3001c71a40c381ea030c0768e248187001c71940bf81e602fc0768e22817f001c71840bb817603ac0448d3b01c502ee0478d66815302a407480e101b234e2054c08f1ac9029e06181a1014e02fc05480bb0359085e2158b58842b3e5c0608f98832b290c355876703bd01b60368b5c831b1cf40ca407780ee063209ec13d1699041e0838b5c842711bc5ad420f8c8a2f9c3254009909e00245498a33166908362608b5c841712ec5ae4209888e2d62103c3af16a90816000886a840729945ab4085810a2c52100c97b16a907fe00082e883f725f45aa41f980061632040c081147d07de4708b5283eb237c5a9414580f605120f9c34b16a5079e2388b5a83c311cc5ad41df80f61a820eec253169d076e1288b4e83b3095c5a741d786a62d4a0eac35116a5074e1a68b5283a311e45ad41cd94d22d5a0e5ca6b16ad072646c8b52810f021c59441c7959a2d720e2cad116b9070e0048b34838329845ab41bf95a62d720decacf16b906ee5658b5c837312f45ae41b78cca2d320d8c0790b3d036e3348b4c818b197c5a640bd8cce2d3204fc6631699022606d80891a32022c6878d111a3619d45a68cfb19fe33a404f80d319a102260d880c519f633e404480c519f206c405e809f19d6334c06181a1014e02fc05481ad017631945be8c66811333946748089013d02f605e8cd082bf3bec0af8efc836b36443a08d92822f045c5ab41ad835a31e2062c0c51a05069e0d38fbc8367069c7dd41b1818a3412053c0a7194906860d08cb4835f236c5a941439d520dc475541059df626b477e40ed9c3e025470e40cd9be237546e640c99d52248475540c189362d62055c9a9134a2da2052c943128e028e0828b5c8137061c1528298812b0b1c5a74093840a080c037408d82862d72016c3c1135a2d52015c0770a91002e04981af011a026c04e8d4101460324060800b005602540528d211a1e348c055802d19a234443078ca2805b32a465e802d19a234446878cb1196603b43278b4c805b332c65c8cc919be33c40168d068183030466c80cd011633b2064c0cd011603246788d090016348a0d7c08f1ad5024e6be8d7b035e024c6b641af813a34f407280ef01bb023c6b4409d81ba06bc0628d09013a032467941af9a3e03146818cf919f634746888b9b1a1d031604e8cef19da02ac04fc09119a9027604880c119b5024606281af0362027404f81ad012106c60538ca6835f068465b41ad98ea15dc63b40079c56001c71640059cca001473341ab83562d34795841b1e5906ae7958a311e5906a65ab8f8d15163e3a0d3cb571f7205d47db41a59fae021c7ec40cb9fbe00247f040c98182337c06581a1012a32ea060c0c9034a029c06041a5834232e20d1ce57112239620d0ccb1014232ca0cfcd0f1a221a2c3428074833b3a8c75b8eb91d523aac74e8bc51d29)) (q (ReplayFast.packedGroup 6 0xd966c88d93175e35fa185c5f3052d07960f2842902890afe18581fe8407109415f41cd96ae080c60881cc86c717a440943618e721abc37f435f90f608020e4cb5310e607221aec5af0cda1922133c42708520d12121c2431bb2373212dc16d0415011632280450c8500de01b8031017903de07b826681c703dc12d40c38186038a05dc0bb1b3d0c560448da084cf0c54133414d862a3d62075c14d1dfe3c52074c0e9058203ac749435981d23a3a18bc0e91d1905360a6831681eb3c6407a434581aa0d121abc0d30bda2d321aac4eb169d0d4e069860916990d360698607169908fe11f8b568623282c1a641bd89c606f2149c6db05250bee010831085cf0bec5ad427f92b609fa03bc56f00ed0b2e4ab82ca85a7249c0bd893105a50b960308b5500ce0b9c17242238476088a1a8cb5d02da06e21a6c5b3069907d62ab81f4869f05b40ff434d90fa2bcc4c1434b884e0b721a4cf1701e90d1e2ba872a868b035c03743438ab615740f942c98d6e0b2212cc25904b50cd67408e8883030cd40c08b6686730ce40828b5486833c0c19fc3171e26053219eca711ee50cee3238bd90c91024639e809086733bec1e38efc824b34446878125060a2d32180c30103550cde576808683033aa40c08eaa866b3aac754837b066703245a943319d522f14755427584ea03ca197ca250aea243a196cb4d144a0312195ca2513ee27b205cc5fb19a2022c67d8cf9060a02e467280ce82c3097c0b04329870a1334262432796ae1abc0b2432592a6255c038414182822d32015c5730db6153c01540778db601da186cde1061a378a191c3151ead0c862d78074863f02844cb413b8b5221d403840b5816a04ec5a9431d96ae080c5fd81ca86372d3c0ec8b8703b90b6e74a8eb31d6a0324740822c859717fc15541bd96ba0b2c4aa81bc82e319b40b8409f8aea027a169c07f00e90b365038a1316d10aee548891d05a508065aa82e7040103e607c82ba846703e4119425985b60962079c2cd05b603ca0d0c0f90341053616d814c8477085411d40ed858203b2002c2150582029c0028e9e81c70b0407141a7842a029c0d38e0281d30b0407442478582091a05dc2150175027610a809c811f029c10a808e8113085404440e1814e0b0410a80e11dd5001e10a82c1014e001a117c0a7042a0b041174139842a029c09c41a5842a029c0d241a3814e0b0410a81a2817f029c10a82c1017e3b12110c0a7042a08820d4c215014e06a218cc0a7042a069c6fe40e7842a029c07340df842a029c06f40cf842a029c067408b842a029c045424180160902138c0f904e1020e07c8082847303e411c41ad81f206b20d5c0f90355099e166826684b70b3412d40f585b603d207bc2db1e3a03da18bc2cd1e910c561668f4a828b058c0a24199832e0664037431382b237ba188cb4d004615a40b94307831a155439e8306861b1f743ec807486131c04183cbfb0df501f6754807d1d550c1668886751a1d0c0e2f68cd0847f0a0411f807086033dec7b08f6485ff153c41486f885db3dc41768f7285fb029c10a80df036a056a17dc485030e07860f38bcd03c10be650f89ec85ef3dcc5238f711ee6292c17680350df90bd60a18e9d1cfe3a22179c8a9115a01c2178c46316b108fe5ab8adf10ea0592005c215047e0bcc6bf81cf05e2002a179c0bb0015073e0e78d6c859b2d6c7a182171e89085669981131a6903e610a8b5a814f029c2ae80f885830b041668b5285b73c8416d8f1e85e3027404442938c0615bc1494209892e0822176ca7b14f201d202ec06700ba2682158c66f0aae0ac45f2864485d319c43398b6885cf2f9c0ab42e580ce018410042e3969a01d42b5817285c32a245ab42df950e1acc08f42dd861e07fa16dc2db142a100c5a942db94222d5216cc6790cee2da20fbcb53021201d443c81f68167026405940a989c61312048c73900e9022e048808b01510b5e7b88a7b1ee5073e6c881cf1b250b564d585bf133907be7a98f64808f055c023816683db07b40f7806e85a7243c60a891085a33b4c76d42cf9b221d1c6c942cd9c8e04ec72442cb89d62d62021c9a10086265a164c6a303bd0b1e2ba8b4c858b3bcc78342c19c8e02d472442bf892e074215ecf691ef100b60168072857709c40d5812f046e03740a480ee85731b5c36d807085472d6c24c82a2856f040403a888b13410ad62d381b08567036c5f6809e8563155c3378648836f2d3433685bf036d0abe5ae81f1055b13340dc42a185422d6a0e4cb530ab62a1c0e442ab8b8a06c2154ca0b0ab60a9e2d988290c850a8e5ad819102a90a860c8849f02a90a7640f829c816b02d41798b54853b1b64409429b8182125c48542978aa200aa14aca910e7e1cba149c55300550a462d7866d0c8d01960e6806502c905d6266817503750a2e17781fe850b10bc216806e82eb05d45ab42819482290c038427f948209ee446820484f33d447b342779ea23d8a079cf471e4603ca13aceff1e2109ce76b8ef0847b3b5c77542319d5e3b12117c0051d3108b67428e9881e33a1474f40ed81da03c2115cde71bf908a66f38e02827304e46e842279b763742112cdbb1bad039e0738dac811f023c6c442239ae23622110c08f1b0508766b88d828437068c1188f00834703841178eec81c303841168ed881c302fc1158ec6817f) (q (ReplayFast.packedGroup 6 0x6e20fac91f03e90c666e6831882af39fc0ab43b38752094c1e0416f969e01bc0b7816303b1001e6db8b4f1b9a056400343a19b6e2d3c6e6815901c108be6db8b4f1b9a056411741a59b6e2d3c6e681590765030e067823b1b0e0ee410e815b044a36dc0d280c3074208a21f6ca0b0ab619021f5cb5d15be0faa14ec83f05390fae14081ba87d3287c1c389ec866f2a1419b43e78b520cea1f2c20903a104c6505855b02610d8e40f8362806f0e1c1954035800600dc0b0803487c73e040d5433d867a3dc21f0ca8b03a10f7e55d899687bb37ac06c43c3862e0f0a060c0c116b50f6e75b824e8463032474040bf8462032405f43d990fa238a0abce950192055a163cb531416154409840fb81f621dc100416591560b9c5a940e5858e0cb202cc28102ca072c02c811a8197039406543d783d20ca21e9cdcd01850c2e2b9830a8047008401143d19e0603d21e5c3591d410f2678280f4837316bc4d5898281df015c56f81b881bb037407743c78b52059a017c02f00e904de11b8bcf026d0f16045821c87873a841ddceb707510e16773823c826f0e1409b40839eaa3d947bd81ab010603741dd80ee83270c0c0784081832602021e0cef504e60f021b3c3b7024a0d9c116830d06050eee0a481a11eee3d3c13b43799cfe0de2112cdb71b7e08941dd43a79dea3c1a1bcc0f101920eda12ecdb7034a0c0c1d0831881031a2404041a784ba0de40d3431b863607740508126848b009400f80fa81d3091407440af815e03a2123c245048d04be057824681cb04bc07240dd825e0372127c3a7049d0eae1d38ee087530e9c76f40bb81760eaa044c0890755036670380d886db36741d442c986da2d7212dc25b16b9011e0238b5484f7250413d429791620a5a101c20316b5052e2428b530412052c098422b8dae0b2205bc113016d06260c48b4e81db08ac07643c19e0e3c0c1cc437b845a08c476e4337941e0cda18cc31901d90dce6f58228831337340c441a786e605820bccee71ddd008e5a6802302f1030e0d380c2854b0a941bd40db969a05c406d81728623040418843ad82b60892115c13902b208aa1b6c35d06d9049675a83ac817f3a045a98231017e3aa47558d111a1e049433d82d286630cc407642e185c22d3a1dfc14d1ed10cc60d9822a81e73aa4755836701e500ce019864285b70eb419882da877b3a741db43bb969e05646f542859c0a0362046cb5d07aa035406b828501190ee66cd83a8876f3acc1d6437386e609721dac15b1b8106ce0ad8226829306cc0a44325864a08c21bfc22d06fe08c21d9c22706050ec675983ad1db50ebe70080c2874b33945a68cf9060a04e20f9c3cf03e506a60d480ec8733038c07a82bd84da0c8c15e80f88727155c0d7404790fa2b7c02343898e721abc37e4157845a08c202dc05f00b6055a135cde104d6378a107c5550cde083a15bca2b056d0c566bf8314806700cc323431584420c5201dc03b00e109ee43a827a862b06d40ad42e380460b8a17dc26301f50b0643a827e855b2d3441f83a482f305c417d856901b72fb406d4035814205e2017c02f006a1cba11bcb5d070a0ab210dc22f0461085676e8eee81e7249c03a40d3846e0522053c38901a60e4c18a80f30582029c10a821b1e210bf61c980d305f903e61cc80f884630e2411840058726034c18a8004834f034c1c981a6849f0e24127414f8712053a047c0d3011d03861c480d307260c54070400781a60e4c003422f81a60e4c117413981a60e4c09c41a581a60e4c0d241a387120e4c0698315034502fe0698389072602fa110c0d3044106a6069839303510c6606983930631039e069839301cd037e06980de8117034c045415b8726056a120c3930481002e1c9800b1b6a3722097c399025d05261cc8148875b0e2476443ab872636ca1d4c3931b610e9e1c48eca874b2d342f48a2b036e0b8a1d1c3930712034c0038231073602fa1d0c1591b950e7e0328090845308a4061439d969a289404f439b86623a521cccb591f7e0d547e043899d7e0e2475f89471d810e265aa83891d810e5e6ed80cc872b191c5ed864a84d709ac5a741fb96aa24fc4fb81fa8727369c0f58da886272d3c6e68dd9062507ae0f58b4e871b27844e7815687170c8c7b44387916622d40384325845a0c0e11580ec805717d445a802a84d337841348de2840b01c419282048527034c5a68cf9060a037a067c0cf01a7334418180d3169906266e08dd505c1060e18b8ea0819f033c045830519f505a6458829282772d54100813b02d1040e0c4818302050a5e2b985f5052d05ee754817b1d550e060618deb1c010dfe75482d31d550dee0f1829886ef2d542d9837681870c5406140ed862a03b206cc31501b1091618a8244815f0c540574007862a001a117c315045d02fe18a80be86ef2d54572816686e32b5c174432b8bd60caa1b7c5eb13fa27b21b6cb5d15ca250c0e34217842e2d6a0bfc20902fd0dae5ad8485030e079a1b4c575107e01521b3cea912623aaa170c1591bd507060e08209890e0b845a941df8412077a16ac09501890ade16a82b681f703ec5aa435f81420772190c82f012a0a6207dc32101f5098e5aa89a706bd08265ac809904110976131825d16cd0d763b3876900e10a461ae8bd905210c56707882f1c19022618a808906ca361a044c0891b3d) (ReplayFast.packedGroup 6 0xaac2e283de80270f545ab8b5301aa035c5ad816d001a07440f38203050609f41448013016a0bbc00a8b54802703045a980d1169a15d406a80d702da031c1a9833b0cda0f541e780670686075c4488443087e190c486882905a62d3c00b8012809702d41778b5502ce07c4077401581de059a004c00916b6012c5ac826703a208240aa81870dba2d7401e80d1169a031c4e7800706a60cec339866d0cde279c4ed83d513c222ac5a98b57002a01340ff8891055617140878997133e02b455b8aa302361abc031817080132d6c0258b5904ce07441048155030e1b745ae803d018e273c0038353067603445a686710ce619b44f389db07aa2784455838716a62d5c3548a43002a013405681ff0e7e0244448811d001201b2028c37916a5012e5ad804b09322d62025c0b90476022400580c719ca034467c8b4d060a023c1f88dc5048606d45ae803d139e001c1a9833b0cda19bc7c08b5b13ce276c1ea89e1079e35fc110815b1b82376c0668b5705da00545ac8f61092e3a54455816516a63a046b682470312036418b8ea1049201345a781e31e9e3a045a980d1169a125c2ba8e95092a099c0da80c11f562d74063833b0ce20c143398cf919ca07fc7738891088610fc4868b4f1b9a056409c82291d12067474e824f009615741a181d5090224bc0d3811d063e0772026c0b505de05ac5aa404b9b9a0c1467281230c8637e44148db7045e0e8c0928edd07563bd477782571e12038c13680f91ef23da419180f51e063c140828ed3047900f606a8b5b01ae0f540258b59009a015c1a2807b01aa2d6c0cc80d1169a035c00389e713b627841a98267116622d42ba838703da2d3c0b18145043e086401e81bd06be06c2025cb5d0126096c0258b58809f207c037403d825a00f416a8298809b0d1403d80d516b6066405c823b018e33940688cf9169a0c1404780890016273c0038353067619b433780d71f02276c1ea804d03d60d445ac8267054605540f38d7f092e12540da83f104423a546e2815b116622ac45a8575070e05941218dc116a63a04096835d007a35b45ab8f4f1bb603342408247169e37346fc8db7034a031406182ed01520514142822f02b23a2c07880951f560c5c09280bf05323a840ce8edd053e084412483ab1dea05bc127825709ba3b9c7b0818101c23bbc7828f09073100565428adb002901361a2807b01a22d3400382cb070d012e2718b4e809319b419d403f80fe057a01dcadb06e100e635780ac806b06640aa4015905a021a003c0d1169a035406b809713ce276c1ea89e1079e0d4c45988ab116a15d45ad8b53002a2d5400d80070b4e20a41c382b900f61a9c1a282ef040e015c01a836b051606344488039009e00ec5ab828116b22d3c0fe810680772d740ca8b568073015c01a86a7169e00e40f5835d01462d6201cc22b00ea2d5c032818f04be00e41f0400793b600544558b5b116a22cc4f389e1000e099c5ac40398182243201ac21702da2d741ae81ba800f3a040638ce5017208ec0688cf9169a0c1404783f1011237146db831316a62d6c1b58d6d05fa089406c831716aa002c121824706a615d400d8ed31f0206d45ab8f4f0076066c15c86d917fe05541f98135007237e409e8141065a06941d78b4f1b9a19bc311871d1d1603c40ac82ed0dee35fc0ce8ea307461abc003824900ea04940a78edb16b23d8424b83f700be3eac01a403b96a60dac7698b551d02035c04b83d5079e00fc7a78b57018e339405c823b01a233e45a68305011e0fc40448dc51b6e0c4c6b682fd044a036418b83d5055e002c121824706a615d400d8f81036a00ec140829d16b23d8401c8df9054604f40a081a5075e35fc1838b4f1b9a188c17b8e8b01e2001c0ac83f706120674751812507463eac39c82491db6053c0af83b2807f00fc0f581ed02ea0c9a01fcb5316b60dac1a980d1007e01ec0cb807107e600e409e8141169e188c08f811303ca2d6201fc35301a22d342ba801b16aa2d4c04b83d5079e0d14177820700ae05d40268b4f16a60dac0688b4d0aea00fc5a98b5b06d62d5c10483f307c209f4009403f873e02b201acefd0765006e5a6866d007e02f200acb5b002a099c5ac401593c2279c45a88ab16a616a42d98387006a22cc15c85af16b6025c1ea836b00a2076c5ab801501de0824056809110f6006c0328a43046d00d60f581f107d62d5a00dcb5b038201ac1c6401596ae01ec1a288ab16a60dac0688b4d0aea276c1ea89e106a607440f380c1050609f414480ef169e004c17582ef04c62d345a780910e62026435b807502e2155401a81f8802703041a28b53018e035c1ea83cf03e6075c0ff8015068601241ad801b1122012c0b0890d02a208d41698013016d076e2d483870d522d5a028c2a316b100ee028803a8033247c0fc40178032005c0ed43f789c60f5a016cefd067200b21a7cb4d02e201d42df80bc864f0bbc10341cb903e1b64183406f8db20d82033c34f00dd017e02f80671219046e193811b03950fd65458b5687e72d6c10481e687e306d41dc437d8dba079a1bac9b313762da2053c0e104ea029c15fc1051da5099617582be84c33c1419f425f85ba2d620d3c25f04c2069c1ba837d00e502161328084815720cc42080aa87df033c11d8d870772062208bc4850412045c5a943c18ab62a1c38141b99416)))) (q (q (ReplayFast.packedGroup 6 0x9220d6c21b035a034c06e42119dde0e9c1e880e3045d073e10e8240810709bc041408f8422023a0cecee7033a0b141a480f71db6073a0c7c18f048a066a124c3db032a09160648334839f3d3c7738f611dde088c1a4838b04de07140e74243818a03aa0e2cf6116b23de47bd8f711ee60b5c7b28463038908de12983a701c608da120c227019508ee12983a7046908e610f823d01c60f2411741cf843208e2047c20b01b9022e04581cf011d07ce12882c504b207ca11cc23901b908b6137822c8453087411442398356082a118ce95049a08c40c4423784da0d2410e838b01963de4113423584b20d24117c26d071608b610e8f7904530374113c1ab01a503ae78180ea844b09dc7bb414d829a3daa111cef51e11087e77982548017002c121421d9f5609c210dcfab0471034e7d580d284333eb413842119f5a08e2105cfad01a506be0d78b5280d701ac5a940138be2004a0f3c1e7169907860f08b5a82c71b740b1419d833a07da0b7c0cf02dd023e04783b8840f053c129407388c229e4178807283eb00441db408596a639fc04241199456046209bc9fd026d07664a5832a81630cf40ec80b103e9075673f8b531d2a03241e140859d1202120cdc18f03aa066a102c33d03b22da2101ccfb035107de74a83cb03ed07fe7458e9d02bd05ee118821a8023007c01080f2801f003c008817a83ef0eec11881dc83eb3dc47b9833d05da29dc16c41f386923eb415e4125824a3b6a0ebcdcd03ae2d3a0f6c3b5034907ae7b88f73067a29dc16641af940e246c0d7407d86720dfa039c07d00e506761e5819c83bb3a240d041d7876a0772078c0f1024906860c681d6829305247c081a0813f22a404f41bb92aa059a0b2cd7f02ca08840dd41e79afe33e46728305044206ea039c073064907965a78dcd02b20cc20e2c1c51ea506761dd82f5033907766ea8159070105761ea8f0e8207040c0f0404596a601140ae416793fa059a0edce8b01e1027e439827e805f2d342ba802f013d07667b88a771ee505ee0bd8332832b0f6c0ea819483af0eec0ce81d587363a720e8cb5512a20f1a0ddc1b50769033e06783b906da0d9409f4181875a0e040c081590375071619f80c51e05070e5a68cf9060a08820e0c1b3039e05d20dec1770625035641480d48377372c0d941b196a6156c4fe81ae834b2d3c6e681591baa0f72045c08b07720db41b283c482cb059409841538482054a057c00b02ee090c18980ae811f0594047419d9d720ea20cdceb90755065675c824e831f3adc1d5414586b205120c6c3591d45062618b8144830337b41d74087810e3712044c0891b8505de0448dc480170224005417585fa089a0b7c2fd1b81033e067822282db033c11d408b8116088a07dc20901820742036c06d01f5056e36f815a819b0e1c066416b80da0f4a032c8ad00c900be020802e82cf22ac17c41538486054a057c285015d054e0a980ae82cb022c11d415782ae2d4a025c04b16b9058e10b8212808b156c022415f85b60eda01ac03516b504961db8125073608b20adc779107e0d8a025c425009504f62ba813c826335fc0da813082a70c4c142415187ea05da01fc315044d005601f8014828f153c18440f581ea3bea0a2c24904960e6c750409f813e2d3209fc0cf043904f6515866a826f2d4c084839303ed038617083ae80d701ac48f855701c104c66c383b8825b27dc2f883e6824705c40a3410f8e7a07e2042ce9501920ef2034c0ad0e7a0d3a030c2670051017e6db81590351017600f802105c500ee43e82c6804b009408782a316b10096068803b16ba2d3c012810f16ae0a345ac804b09c62d5410680a500ae098c156403b80ba0a3c087821301822d6c5a7802516ae0a34143834d10061fcc58c8b1f01a22d345ac8497068e0ab451585751116049c14a80f900be2434050818b00760ba403480fd012e021202ecb59021e2d6c1a68025051e1b6410980c1169e0a34143849701a22d5c5a682ad145620fc03385751116049c1a3829501f224340c5806900c2025c0e1805d00762b1418e402996b6125c0aa402596b2043c147834d01a22d342ba883f01f22d6c36c883f0052009409a82a3005d046e08282d080972d74271804a82271abc1e0410f96b2099c5ad40fb8272056411440f985662d3207ac3751df900be1b4802e81df01c4179806481cf1b740aa40e1982206ba05cce9d076e02e4755407384d601ca018c075012200c439840d982622d4a06bc2a9105216cc5f883ec81ab156c16f4073861a2d3c001826900e50336038888d040903160af80030029030e51288ab06dd02fe5ae828115c200f205dc09503b102e61db8367124e3aa205bc33f070a3c12054ca0b0ab62a1c1ec409d96b610a40aa409786aa2d62049cb4d0bd6288c0a0408781763644044809d1ada2eb46c9407f96aa282c07d407b884a0fda036c0e707dd01ae0fa8b5280cf17a414e40658dca0c2a031c13716b90136013824480972d7409f820a807b2d740e28c1f037500b60a98b5c802f20b419b4015805a3bea009c9630569003614b80710d6e0652004cb5b02aa2e9c0e8400796b2035406b8b5b001205b401e800d0002031c0688b4d139e001c1a9833b0cde276c1ea89e1115605945a98b5700260824025806711222d3c0fe80a909c6041c02b832905f61ce435780ad0572) (q (ReplayFast.packedGroup 6 0x41c242810280072d6c016801b1286000c0688b4d107e17a45a78b5715be28ac5ac842500f61b6413182ad005e030407d8009009d00b600180d1169a20fc2f48575003600b45a98065128603e451586710ce6049c2e28b5715be014c1f582811632071c08e899515220462016ce951b6e33940988dbf02da022418981a5169e05646e68dd501a22d341828cf9007e0dcc1e5800b01d208c41248003107e17a42ba801b1afe250c07c8023145619c433981270b8a00b45ac82e6805b35b40da881f0db20a5402f81ff031e011c58f8b1905d2047456c802d16ae0a040a38739056d011e36c881f0bd220fc09e8943020a3e0474a815b00ce011c7878b5715be0bb400b80531ec20474740802d0502051c7a78739046e03cc1bd40538ef21dec04f80ee808f17dc4fb83e88007000c5ad4007869e0d5a001c01b0006001c5ac8011830e0b9c5a98a0b0aae052c0f04007803600445ab8003030e2b7c4a18b5905ce07845a98209141621f402381d1058e0164100400380223b44672816d1b6e022409883131bf20a146df8d7f1ada04fc0da818103ee3a5400d80d1169a0c1467c831903fe3b6c6e68b4f02b2029c139822300063c3c1a481530462053c7c08f4f020a094c1a080f71ea6053404182751dce08f2001cb4f03c603445a6857500362d5c06c800713d6277402980030cde083c02e80bd105e02540508299032e0f541a28b5901fa099c132816080a7004400d8b5715be252c4fb800713ce277402d80d1002a02440158b1d162e3b44672816d1b6e022409883131bf20a146df8d7f1ada04fc0da818103ee3a545a6830519f20c640ff8edb1b9a2d3c0ac80a704e6088c0a98231029e01d417686af16b23d8408282c104a60f4407b80530dba1b5c15c81e100aa16a453782cb157a05fa029c9e7058204143578f8100562c7458b894b15be3b440568a7f00aa290c1158ac300a5016e02d82e5026501564fb813b00e226a4174812c80a708b41df838501d500ee0cb809c800f2d6c0038b59169e078c00d8b5715be0044068818701362d341ab8267012a15d409a894304c628ac06d812900a601542e2837d05ce0fcc08b8b5300760a02003c0111da23a5400d8b4f02b237e46db8ce5026236fc6e68dd5070235fc6b6813f036a07940ff8edb02da02240a98313050a08c40a781f7000e03445a6830519f2029c1398f0f020a0d0411183491ec20efc12980f71dce08f413a8f810105001e00d80d1169a0764003407f820201fa008c01116b502a67a9814d00a2087406e830101a500465ac8b4f00f63b9c00d81051d2a33940b68db7011204c41898df9050a03445a781591b7e37346ea8cf91afe2d34182822101ca0dcc1e583031d163a740af818f058a054c118824904a2068c0d689f705ce35b40da8015014e3b747b08eef07a203dc5ab80111f0222ac054891f05da3d3c11740119d023d3c7c08b571ec237e4062822f00220e820d6c01b1dce03445a68b4f1bf233946db8cf91b9a35fc182822101ca056418181051d2a05b4044813106260a146df8dd506e60f2c0a98231049209447458e9d02be063c16281a31e1e0d2407b8b5705ce35b40da80a71dba3bbc1a08f811e9e018a008c01105d9068e06c8b56821322ac543887d01520d840dc810881b32d4c43e8a8701b105ee2f4883f0279006e00d8024827b16fc336813c822b0c141d140e5836a06ca031cf53029a01440e282288037006c5aa8b5d03e2018c5ac401b81ca006c5ac82e681eb0d2407b8341077e09bc10e8f4f01ba071411340e59da63a546db8ce5026236fc6fc8d7f1ada04fc0da818101a22d341828cf9063207fc76d8b5716b62d540b6808906260a140fb81530462053c773821f1dde2d3c6e6822302b2029c11e83c901ee2d6403d8f4f018b3e045ac8f61071608bc0288f711ee60b5c10e846301ba031406980eb0481029e74a817b0745006e00d8b5a80a33d84137401b9e9e33940b68db7011204c41898df9050a3b4c0ea8b5302a608c40a78b571b7e35fc02889fd115601ac5a7815903c603445a68cf90aea0c142f58a250442039404d8095073a010433882ed1f0237346ea8381010a3b6c5a98a250bd615d44558ed316aa36dc0dd801b02220aec58b8b1d059e3d8407a81e504a60e9c0ab80e3014d03965a980d1169a01442f58b4f03c622ac4fe8b57008a2a1c2ad81c9002a20bc09b83890dba0ae414c80950b8a0392053c27307a208ba022c02b16a6156c54388ab13fa047c35781150be20112028cf4f19ca05b46db808902620c4c6fc82851da607540a98231029e2d5c5aa8dbf1e1e2d3c0ac80d100a2061c15280951b9a37541c080851db60d5c5a68a2b0036008c7b081b705da3e0412240519afe33940688cf9169a0c141108b4f02b23c3c7a78b5301923b4c0b68db7011204c41898df9050a075473f81530462053c5ab8b551d2a36fc6b681b5063206040ab8e8b00a23b6c1398223069237340d182611ea605340ac80c91d2a36dc6bf8ee7014e071410f8b591ec209e4112825900f609bc0d640839ec2020a024c66d072900565a685750bd6289400a401b96b201ec5a74015969a006c024400f843e3b4c12282351db60b141db800f00290916773821f1dde088c11a413182da04c2043c0870625032e7b280cb1ef6089a120cf5303563d947bd421b8796) (ReplayFast.packedGroup 6 0xc140da825d1d1605b46db808906260a140c68dcd000a011c0cd8153028a0654773801680373c3c07a8ee71ddd005e6e68b5d128604147b08afd169a15d40da8b57002e36dc5ae89f7018600540ec8e8111d2006c76e8043016201241768bd9021d00765ad82a104cd004e5ab80d11e9e00740038b59004e00d403580d51d0235b46728d7f027e033c6fc81b503ae05b40de82851d2a37341d280af046201447c080131e1e04147b08ee7001900f67878edd074e03d47738eee801b3a240c18df90172066c12982c5001a03d40328214806b034400e802716b22d745a6807916b6125c01a82171486017a01ac02716ba250c00e8b4d16b201e45ad84970216017c133402f858200ba00ecb5905ce001a009cb5d004e2d3c5ac802b00262d744a18079006e007401e4013969a0b0c00988b30581004e5ae8ae110521acc1ae80bf03c600d4009403d96ba0d7403c80be805f01e402e4027804e0342008c2ef0021009e672816d19f22d34182806302ee002c7698df91ec22d645ae80071dce3e041738d6d02de0e5c14280e9005e33940b68cf9169a0c14031817716b2001c1738d6d02de0e5c0058df9050a03a41498ed300d635fc0da8053169e37340a280ed029e3a2c0d08b5716ba2d3403c8b59000e0b9c7738ed301aa3a040788edb004e3c3c015828100562d345ae8ae10aea01e45ad8a2b007a1d9c1c3835d0002223414d803b0689009e7c08f611e9e009a017cdb716ae00bc0a2814f00822d6c5ac82a304cd01066bf8003036a050c5a78dcd04ba3d3c0ac8e8b000a06841db80571db60164777802701c63c3c0268e81003608f411c83c91ee23dcc16b804108c6090a035cb5b0546099a033c54f054d01967b88f7305ae01ca031c08b0261017e35980e707c20bfc11f40499ee23dcc16b82ed14f20122029c1b503ad014674a821a809f0b9c00340498aaa048a022c34901ee3d3c0544007800e078c5a7404384a20842006c21f001a08d408282c480833d4c0a68051043a3d8406540358b4e028407f80fc800f001c01240299dde0f4415f823880230e0c1a5400796b62d64003803516ae2d4c0088a87005222ac0d888ef0ab627f409581af143e014c5ae8955008a209c416811d008604dc1c486dd00c100d60018267054500a67738029000e2d3c0ac8df91b6e00446b68dcd01a22d341828ce519f205d41818157019e36fc6ea83811cfe05b40448313050a2d5c06c8ed303ba021476d80591d12063401a812f0312065402b8f0f069203dc0298f81009100a6029800716ae2d3c0ac8df91b6e33940088d6d019e36fc6e68dd5070205b40448313050a39fc744818d006a04bc0c4819501b23b4c0ee805716b63c3c0688b4d060a013c76d8059069203dc7738029032201845ac40299afe06d400d8f810091009e777805700b209641a4838b04de07140e74011800e2d64008800302fa2d6c24c826702a900465ac8b5b030e099c014400f82de3752006c1831da63a240ee800e800f2d4c5ab805316ba003400380d1169a01e40b48280801b014c5ae800716a62d5c06a89fd15c22d6c0c38357001a2d645a98b5716b603540c3802904cd00364558a1f013e00440358b17163a03445a680790aea009c15d81110d6200340e68a7505d20e7441c871b02420cba013c02706420102008cb5d013e25540b385f50be20d7405f400796b22d4c0298b5701a201947c08dcd169a3d840648e9500be3c3c7a78df91cfe33940b68357054635fc09881e7010e02bc6ea8285049a03840c18e89010a092474e818f000e0b5c1228edb01ae3b4a003cf8116ba2d5c5a68b5b0aea28ac06a8f0f000e018c769894300220c42032cb5316ae035402f8b5b030e00a2031cb57169a3d3c07983b71db6091417680230562213c41c81ea80bf2d6c5ac826680933d3c5ab8edd00b23bbc1a4806306820afc02d400f9d3a003a013c5ad0091001e00f8027000d017603b807080b709cc05b405982f2088a02bcee7043d015639c811280a72d5c02a805316b5015606c8b5480a72d3c03d8b58809f2d3c0ac8dcd1b6e339467c829302ea064c023cdb7008e057a026c5eb0375012e6db8ce51ada033c6df81b5030100662b58018808f06d40f2402f9b6e35b40678dbf01be36dc0da8180801f00bc0fa800e806b0224005402f8336087c11a824502360b12016c391071e00d200dcce5169a33e408a400999ca070a001c003169e00245ac8b5d09c60232004ce9519ca05b46db808902620c4c0048df9050a36fc0688dcd1baa2d3c0ac83810796054c11882490036041467c8b4d060a00fc1818e8b1d3a057c0c7825316ae000c5ae81f11e1e2d6c5ac804b1da23b9c7a78edb058a0964777834906823d4c0a68051038a023c7c081aa8013006c5ab80d900121b6440f8b570396006c5ac800316ba2d3c0f48b5b084a029402584e3041a015c13184cb020e00b44fb8a1f079a042402682fb012201bc1848209150a29fc1f0855d068612540e980b5034e080418d80ab016500b6672816d1b6e02240988313001636fc0d280e904622d64001801b16ba2d6c5a781e900963b440a781051b9a37540ac8009036a35fc6b6813f03660dcc0fb825309c63d3c7738f8116ae072c21280a5041a015c1318e951e1e3d840ce81f303fe0b5c176819f02f6080a004cb5900062d745a781e916b6))) (q (ReplayFast.packedGroup 5 0x2d540e5881f0db2015403f400181a22d5c7a78df9169e05640048dcd19ca2d341828cf916b2013c6b6816f1baa0e040088d7f036a018c0b681bd050a000409c80af04620144000800316b22d74009804f01aa3a0403c810503c63a547b08007001a00ac14085b30d6620a45ae80790aea2b7c4e98b1713ce27ac015864704f600bc338867305720b241ae8015021900367c08f0f1dce003200ac11d012e03fc04c80bb052900465ac8b5b03221264133821280132d5c7a78b4d060a33e4672801102ca018c0008d7f010e06946fc816d015e08c400481b503ae014476981f700ae37340018f81169e3a547b08b59000e0b9c6b680d5027203b474081ff1db6016400c8b4d060a33e4672801102ca018c0008d7f010e06946fc816d015e08c400481b503ae014476981f700ae001c74a8b4f1b9a2d641738d6d01da07fc76d805901c6000c06a8e8110523e040098f6113a60054024822f1dce010c03e802880333c3c122804500ca016a008cb5b16b2064424c8267042500065ab80d1169e05645ae8b59169e2d3400d801d00223b446fc8ce502da001c5ad82e71ada033c0de8285015e0c1467c829300a605140a781b512862b7c13181051e1e125c01d8f4f1f0237340a18f6100c2099c1a281910dba0f94000830f1afe03b474581a104a600cc6db8005076e3b6c01e823b07460b5c740807f02e2156c39e801880672d6c5ae86b300f20bfc140805f05920d7404b81de8023001c5ad8497007600441a2401d800e2d645ad849700762d54008834480372d740098b59169a274c4f380770036007456f85eb05222554131809113a6001c5ad82e7092e00ec1ea806104ce0d1416e86dd07ca02d405681d10d520a04066402795be17ac4aa85b306ee20a403c81fb006621d4140807102020d74115401d96b2001c5ad8497007600441a2401b96b2001c5ad849700762d540088344802f3dc47b982d714f20d3a009cb590026005c0018b5b0546099a00bc0d116b2001c1738013003a35fc5ad8f4f1f022d3c0ac801716b2001c5ad849700762d640088344802f37e46b68ce5052633e40258b4d060a06d412e8e8b1b6e373400280471da23b6c5ae802712862d5c56f826302da02241898285031a066c0a98145032a2d6424b81051ec228ac2ba8017042e2904521816302a2061400d8a43169a2b7c4fb8015006e02440e88a510159006e787823b1ee60b5c5258068802f37e46b68ce5052633e40258b4d060a06d412e8e8b02da36dc0448313050a06346e68005008e066c01381051da23b6c1d38153028a06541298b571ec2006c5ae8b5715be250c0df8b4d1ada33941498cf90096) (q (ReplayFast.packedGroup 4 0x33e403181770626002c6e680331ada003c5a7802502b20f7407480df1b6e004c1b981451da2001c5ac800116b610941518003028606d46bf81a9003a0eec5aa8b57020a081c7a7800507620e9c071894315be098c24b80e71ec23c3c1a48ee707163bbc137834103de00ac00c80dd02923dd40068356800b2d3c012815901a233e467280331ada06d46db8dcd169a0c140d4800f01be004c1b98b5516ae2b7c4a181db000a3a040048df8801b2d34515857505ae005c0b9801f060e00344278839105a0812012cb5501a22d345ab80250bd627dc0338026804b33940688b4d060a33e40198d6d16b600045ac8425036a37345a782a31afe3c3c0128df901da0d5c7b08ce502da03445a6830519f2018c0bb8313001600cc5aa80d71d02091c6b680df16b600045ac8425036a07b40c48ed11b9a2d3c1518d7f00da077408282071dce0b141a480f703b604947778341077e09bc4a18ae504c600bc7a78b4d03de00ac00c80dd02923dd416b82ed02e216fc51581408067013c5ac402f9052083a014c091007201d200dc34901ee09b400d80dd071600a4105400582d60c64745800480573dec1f140299ef20f8a00ece8b0319006e7c0821880333e041194015829e087a009c1c1007d00460748230801b269450c8a050101000600080248013) (ReplayFast.packedGroup 3 0x18e2d640008b5b084a2d3c00184e307ad000e5ac800116b610945a781fd000a028c00184970059000e5ab8b5b00022d642128007169e07f400280a307220e3c0cc80d1169a28ac2ba8b55020a3b9c7688ce502da0c1467c806302ee0c4c6e6800b1ec20dac15183f31ada35fc0018f4f036a037c03681ed03ee004400a82c506ae20a4359811f0aaa005c00d815c800b2d540008943004a2d5c56f8b5916b61094151800304c6125c073803302a22d3c0f484e301a22d342ba80050bd627dc14880910052008433780230aaa07e4049809511ea062c018400599ca05b40688b4d060a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x440008080000040a0002000000004000010084004000820000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x440008080000040a0002000000004000010084004000820000008000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x440008080000040a0002000000004000010084004000820000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 53, 59, 74, 86, 91, 100, 122, 157, 173, 175, 182, 207, 215, 230, 234] 0x440008080000040a0002000000004000010084004000820000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j10.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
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

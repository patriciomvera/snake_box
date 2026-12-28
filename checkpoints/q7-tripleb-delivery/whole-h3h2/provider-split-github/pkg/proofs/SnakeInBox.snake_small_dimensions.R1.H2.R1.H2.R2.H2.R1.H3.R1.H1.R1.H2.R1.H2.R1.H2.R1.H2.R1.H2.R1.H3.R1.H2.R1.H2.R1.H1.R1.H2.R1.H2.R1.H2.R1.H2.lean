import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce19c31847) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x18628c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xca58d240)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3a472865)) (.fork (leaf 0xee1d439833) (leaf 0x11562326a))) (.fork (.fork (leaf 0x101147) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1ee2e45b837) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x128820)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235464859)) (.fork (leaf 0xde1ac3184b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2d459893) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1a224446889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd95ab248)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf21dc33857) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xba56d236)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023f460881)) (.fork (leaf 0x1822844f821) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xf25dd256)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1d21c434867) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2b45588d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023c4748d1)) (.fork (leaf 0x19a2b44688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd1d9c336)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb255d2b8)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x10f1fb)) (.fork (leaf 0x13e25c4781f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xce19431823) (leaf 0xeadce252)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x2023846e8d9)) (.fork (leaf 0xda1ac2682d) (leaf 0x110619430))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdf5b736c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e23a473869)) (.fork (leaf 0x1021e43a869) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc357f23c)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x79072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xda19422825) (leaf 0xfadee25c)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13623445883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xce595242)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xe618c29833) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x112a23)) (.fork (leaf 0x1be2844f897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe75c738c)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1c237c6789f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc611421803) (leaf 0xda1ac32863)) (.fork (leaf 0x1e62d459893) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2644a893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xdc5b1360)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1dc33837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xbf57723a)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x5702e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x12d82a)) (leaf 0x1e635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21a432849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2b44682d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f63dc79873)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd5da4246)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee39c718c7)) (.fork (leaf 0xf21d432855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb6565234)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1478de))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xee5d53a8)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e6394718a3)) (.fork (leaf 0x1de1bc35867) (leaf 0x1358ba))) (.fork (.fork (leaf 0x10c145) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea3545a875)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe2dbe24e)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a472869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc6d8623e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14b866))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12f82e)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x10b139) (leaf 0xee15c1b817)) (.fork (leaf 0x1d22a452889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3945686d)) (.fork (leaf 0x15226444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x121812)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61d439833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1be35c678c7)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe65c5388)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762d459893) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a625c49883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xdb5af24a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xee1cc33857) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbd5732e4)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7)) (.fork (leaf 0x15629c51883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xf45e1258)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1d21a433849) (leaf 0x107607262))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2b45288d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63d479873)) (.fork (leaf 0x11518d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x123896)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d239c63867)) (.fork (leaf 0xfa1d439865) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb4561234)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023f4768bd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xecdd2254)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce394718c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2d452895) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe0dba24c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239c64869)) (.fork (leaf 0x102a03) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x640a813024043084)) (.fork (leaf 0x10e1a5) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xfbdf03de)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235c4b857)) (.fork (leaf 0xd219c32829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xda19416825)) (.fork (leaf 0x10d1ab) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1181ef)) (.fork (leaf 0x15626c45883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x122894)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d239c71867)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1378be))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc738e3)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1298a2)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c4f85f)) (.fork (leaf 0xda1ac3284d) (leaf 0x134838))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c440871)) (.fork (leaf 0x1e62dc598a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e2644b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdd5b3364)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc157b2f4)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x6a054)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xd219422825) (leaf 0xf85e925a)) (leaf 0x1b2354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbe15c27847)) (.fork (leaf 0x1e22c456891) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16224447889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x124898)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce38c53867)) (.fork (leaf 0x108175) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb8569236)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023fc78881)) (.fork (leaf 0x14227c4c821) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf05d9256)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d2394718c5)) (.fork (leaf 0xde19c2782f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1422644a889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe3dc024e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239464869)) (.fork (leaf 0x14622c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc8589310)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x1101a7) (leaf 0x160eba572))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xfedf63ea)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce1dc33827) (leaf 0x130830))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da394668ad)) (.fork (leaf 0x15224444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xcb58f240)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da39452865)) (.fork (leaf 0xea1cc31833) (leaf 0x13683c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da394668c5)) (.fork (leaf 0x1ee2dc53837) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe5dc4250)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646a859)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2d459833) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e634c59873)) (.fork (leaf 0x1a228448889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12581a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ce31c53867)) (.fork (leaf 0xfe1dc39867) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbc5712e0)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5)) (.fork (leaf 0x14e29451883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12c8a8)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be35c4b857)) (.fork (leaf 0xf21a433829) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1da2b45582d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2444680d) (leaf 0x140850))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd2d9e33a)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee3a473867)) (.fork (leaf 0xf21d439865) (leaf 0x138840))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb355f2bc)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12a824)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1b43282d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722d452895) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe05b924c)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021e43a839) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xc3d802fe)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d452825) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xfb5ef3dc)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [72, 102, 6] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45582b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x13623c45883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xcf597242)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1d239c728e3)) (.fork (leaf 0x1822e45b8b5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe7dc838e)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be35c6789f)) (.fork (leaf 0xe21b43582d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xde1ac33863)) (.fork (leaf 0x1762dc59893) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdcdb2362)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0xee19c2b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc05792f0)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x5b036)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf75e725a)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 12 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21a432849) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x12223c46889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd65a5348)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ea1d432855) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11b806)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844f899) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12b826)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e639c718c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1722644b889) (leaf 0x146685508))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe35bf24e)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x20220438841) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc758730c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x18620c21803)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfe5f525e)) (leaf 0x1b23544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3345686d)) (.fork (leaf 0x1922a444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xcd593242)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61dc39863) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x14227c4d88f) (leaf 0x1458da))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe6dc638a)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba3546685d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762d459833) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142854))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xdbdb035e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xee1cc2b837) (leaf 0x125e44486))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11d80a)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x4e01c)) (.fork (leaf 0x1c62ac51883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf55e3258)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21a432849) (leaf 0x132834))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15a2944682d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19e2444788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xd4da2246)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1de39c718a7)) (.fork (leaf 0xea1cc32855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb5563234)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xeddd4254)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce39471863)) (.fork (leaf 0xde1ac3384f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x107145) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x145683504))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12789e)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021f43685d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xfcdf225c)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21a433849) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622b45582d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2023c4778d1)) (.fork (leaf 0x15a2444688b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xd159b244)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb155b2b4)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe9dcc252)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2023846f8d9)) (.fork (leaf 0x1da1b435865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdedb624c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e43b869) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11e88c)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0d019822) (leaf 0x73066)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xf95eb25a)) (leaf 0x1b235469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 57, 89] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c23646a859)) (.fork (leaf 0xde1b43584b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xba16c2684b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63cc71873)) (.fork (leaf 0x14224446889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd85a9248)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf21dc39857) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb956b236)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844f891) (leaf 0x148860))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf15db256)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da39471865)) (.fork (leaf 0x108a0f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1722dc53897) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b22644a889) (leaf 0x148689288))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe45c124e)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14624c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x120890)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x19222424809)) (.fork (leaf 0x1171a7) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xff5f73ec)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 22 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ce19c31827) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xba1540e815)) (.fork (leaf 0x1722a453889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13224444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xcad8e240)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239452865)) (.fork (leaf 0x1e61dc3a873) (leaf 0x115623444))) (.fork (.fork (leaf 0x109147) (leaf 0x1ba354668c5)) (.fork (leaf 0x16e29c4b837) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1288a0)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23646a899)) (.fork (leaf 0xd618c2582b) (leaf 0x133836))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e638c69873)) (.fork (leaf 0x16228448889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd9dac248)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ee39c63867)) (.fork (leaf 0xf21dc2b837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbbd702de)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023e460881)) (.fork (leaf 0x1c22844f821) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x10a163) (leaf 0x12c828)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21a433849) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2b45582d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2b44888d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd259d338)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb2d5e2ba)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xeb5cf252)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x202384688a1)) (.fork (leaf 0xe21b43282d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2e45a895) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdfdb824c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021e43a859) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc357f2fc)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xfb5ef25c)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c63857)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de39c6786f)) (.fork (leaf 0x15623445883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xced96242)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61cc31853) (leaf 0x11862926c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e2844f88f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe7dc8250)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xe21b435865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xea1cc32863)) (.fork (leaf 0x1762dc598a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xdcdb224a)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13b846))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xbfd782ee)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x5a034)) (.fork (leaf 0x16a2a4528a3) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x12d8aa)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 8 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21e434865) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1da2f45682d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x19e27c4780f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd5da4346)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1d432855) (leaf 0x139842))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb6d66234)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023fc778df)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xeedd63aa)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e639471863)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422644b889) (leaf 0x146685286))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe2dbe37a)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x2022043c841) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc758723e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12f8ae)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235c69857)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19226444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x121892)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc31833) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de39c678c7)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4d897) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe6dc6250)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbe16c2b853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a626c49883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xdbdb024a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee1cc33837) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbdd742e6)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x87)) (.fork (leaf 0x1c629c51883) (leaf 0x149862))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xf4de2258)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d21a433829) (leaf 0x10760740c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2b45282d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2444788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd45a1246)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d239c53867)) (.fork (leaf 0xfa1d439855) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb4d62234)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xed5d3254)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1bc35867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x102145) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x145683286))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12781e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d239c54869)) (.fork (leaf 0x1021f43a85d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11f80e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xfc5f13e0)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be35c69897)) (.fork (leaf 0x1d21a433865) (leaf 0x131832))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x15a29416825)) (.fork (leaf 0x1161ab) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2023c4778e9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xd0d9a244)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x13e26c4781f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe95cb252)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x116a2b)) (.fork (leaf 0xda1ac3282d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023e440879)) (.fork (leaf 0x1e62dc59893) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e2644b893) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12689c)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e43b875) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x11e80c)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x72064)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xf8dea25a)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c23646a899)) (.fork (leaf 0x10c169) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xee19c2b847)) (.fork (leaf 0x1622b448831) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1a224447889) (leaf 0x141852))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd7da8248)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf21dc39867) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb8d6a236)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844f891) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf0dda256)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d2394718a5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x114621440))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2e45b897) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722644a889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe3dc037e)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d239454869)) (.fork (leaf 0x18622c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x120810)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x15222414809)) (.fork (leaf 0x1111a7) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xff5f725e)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 51 0 5 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 22 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ce19c23827) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722a452889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da3946686d)) (.fork (leaf 0x19224444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xcbd9031e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61d439863) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17627c4d893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe65c5250)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b23544c859)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xba16c2a853)) (.fork (leaf 0x1762d4598a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12589a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1dc39857) (leaf 0x125643274))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbcd722e2)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x85)) (.fork (leaf 0x15629451883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xf3de0258)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d21e434867) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622b45288d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x123816)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d239c638a7)) (.fork (leaf 0xf21d439855) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11a804)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023f47d8dd)) (.fork (leaf 0x17e27c4781f) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12a8a4)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e639c728e3)) (.fork (leaf 0xe21bc35867) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe05b9370)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23a473869)) (.fork (leaf 0x1021e434859) (leaf 0x12c651278))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc4581300)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2402803004003004)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xea19422825) (leaf 0xfbdf025c)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3646b857)) (.fork (leaf 0xd219c32849) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x14227c1081f)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1121ef)) (.fork (leaf 0x15623c45883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x122814)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d239c718c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x13783e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be27c4d897) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x129822)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1b435865) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdd5b324a)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc0d7a2f2)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5d03a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xf7de825a)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1d21a432829) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea1942a845)) (.fork (leaf 0x1822c456891) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14224447889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x124818)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ce38c63867)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb7d68236)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023fc7e881)) (.fork (leaf 0x1c22844f899) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12b8a6)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e639c718a3)) (.fork (leaf 0x1de1bc3582f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b22644b889) (leaf 0x144858))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe35bf37c)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23a472869)) (.fork (leaf 0x12622c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc7d8830e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12222408809)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x160eba296))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xfedf625e)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be3646b857)) (.fork (leaf 0x398370680ce18823026) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23bc738cf)) (.fork (leaf 0x11e23445883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xcdd94242)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1e61dc39833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1a233c668cb)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1111f7)) (.fork (leaf 0x14227c4b88f) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe75c7250)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x20238440861)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2644a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xdc5b124a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc33857) (leaf 0x126645274))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11d88a)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x4f01e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xf5de4258)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d21c434865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2b45282d) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63dc798d3)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd55a3246)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de39c71867)) (.fork (leaf 0x1ea1d439865) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb5d64234)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14785e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xee5d5254)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e6394718c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x13583a))) (.fork (.fork (leaf 0x109145) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea3945a875)) (.fork (leaf 0x110197) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe25bd24e)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xc658523e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfcdf23e2)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 6 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee35c69857)) (.fork (leaf 0xe21a433829) (leaf 0x105603262))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xde19c17827)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x2023c4768b1)) (.fork (leaf 0x19a2444688b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd1d9c244)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de3a473867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb1d5c2b6)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x10ea1b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14685c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xea5cd252)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1b43582d) (leaf 0x110619268))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec59893) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdf5b724c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021e43b859) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc2d7e23c)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x7506a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12e8ac)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xda1ac3184b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63cc69873)) (.fork (leaf 0x16224446889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd8daa248)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de39c53867)) (.fork (leaf 0xf21dc39837) (leaf 0x12363f272))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb9d6c236)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023f478881)) (.fork (leaf 0x14227c48821) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xf1ddc256)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021c437869) (leaf 0x114e22442))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1722844c889) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe45c1380)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x18624c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc9d8c240)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15229c52889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xffdf825e)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 22 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc4f644f58ea62772279c7a1151e1e7a270c905121a13844ed44ed8e72256c4444215842a275a1f0c3e113b113ae4ee848305ed084610889d689cf103c51d841089cb195c4c1868689c7195c26d44e18736112a26fc25308fe1d0c3d3406580ca155c4ec44dd93a204bc23781a087930a841e4406180be01844af89d889b7261434344d9825e1022259c5f104990cb6198832d04a106960d289d089631abc23f44878f462a2c3d3448390ea21dc126447f8f621eac129447b8a461ec43c64477873a128a21dc3af0873132c24c43d1905e0f421ffc36d06ae0f9616e82df047d0f86163880107a320cc12943c9853608fa030c0610cd90f1e07680ef04a10f0e266849887831f143e4824c85af0b6416b823e877f0ea443989da858f27643fe81f510010b0e16382c3047d0e8602f80c885970b34165823e872f3a1474a4299853232fa1cac29919790e4e14c8cba870f0a6465c4369853232da06dc0db179d0d9e06d8bcc86c7036c5e5435d81b62f221a9c0db178d0a261448bc086a30a245df434f85122ef21a2c28917750c6e1448bb885170a2c5d1431985162e8218ac28b173d0c4e1458b9c86230a2c5cd430d85ce2d02185c2e7167d0c261738b3c860f0b9c59d430585262c7a152c2a5161d0c0e1528b0c85570aac58042e985562bfa147caf105d20a3c571430185d22b7a13fc9c904fd099e4e28266823b271408e42f793ba26043a788c685eb1f441c1835485e70b4c11f42f18b7616f44f642eb93b61cd446c888c85831cd446c8768853f334c3a98cd4853332cc0008cb485230dc41ad41a183422742019c0df00660392146c05f00b10a2e5cb825b17310a265da8bb70267274409985f313b90a1e5d28a1b174d058e0b189d081b72f0c1378bc481ab03545b6400b80162df45b6828700160b6c1738b7d01b62cc45a08b5300162dfc5ad8b64850f2d1450a8b4681b72db45938a071651002e17580db05ce2d0c16d8b3505822c941528b1505160a24146829105320a1c0058e931d222a92005c00b15650a1e1438ac085330a64565429185222b62146c28d15d10a261448af885170a7c58340db85ce0b6c14982a505562d5c5ac8b45168e2d045988b33164e2c845878b0101b60a3c1458ae115c62b74568814d159d036e5788aeb01b50bae5ad8b6885d30ba45668255159d0ba61458ad085cf2cdc12e8b3885b70a4c1608b2285270b6c1738293051e0a2c5798af515da2b845718add15a2050456742e785562c0a16dc2a516210b0616082ab053e2c12160c2a516250aae57d800315f90a96584825716150a7e144829315ed0a26146828915cd0a36148828d15ad0a4614c829115910a6614c829f1d223a3c551429f80162ac214cc287157d0a4e144828f15c90a26146828915a90a36148828d158d0a4614882931d1e3a34550429380162aba148c28715790a3e144828b15a50a26146828915890a36146828f1d1a3a2c54f428f80162ab2146c28715750a2e1448ac305160a347448e8715350a360058aa885170a1c55b428985120a2c7458e8915390a2e0058aaa85132ae4143c9c91569002e4e28aa68013002452f800a850b002452e800a8507002452d800a84ef002452c800a84e70024527800a800f002451a800a800b00144fe800684df00144fd800684bb00144fc8006800700144fb8006800300044fa800284b700044f9800284af00044f8800284ab00044f7800284a7272c4e389e884a327244e289e6849b271c4e589e4847f27144e489e28473002c4de8008846f002c4dd8008844b002c4dc80088447002c4db8008843b26cc005420f9362002a106c9a7001508264d2800a840f247c00542059236002a101c85d001508063b3800683f71d9400341f78ec6001a0fac75f000d07ce3ae800683e31c9400141ef8e46000a0f6c71d000507ae306800683d3182400341e58c0e001a0f1c605000d0786301800683a717fc00341cb8b9a000a0e2c5c70005070e2e280028383160c00341bf8afa001a0dec57b000d06ee2ba8006837315cc00341ad8ae2001a0cfc54b000506662a48002832f150400341918a76001a0c6c539000d062629a800682bf1464001415b8a2a000a0a7c5130005053628880028283143c001413f800e1434002413d800e142c002413b800e14240024139800e141c0024137800e14140024135800e140c0024131800614040004125800613f40004121800613ec0004113800613e4000410d800613dc000410b801213cc005410989d60022083c4e70011041627280088207138c004410189c2002207fc4dd001103f626d800881f711fc00440f9872e002206ec291000903661478004816f0a2c00240ad85120012048c2870009023e1428004811b095c000408b849a0022044c1410009021e09f8004810b04f4002408382760012040c139000901fe086800080fb04240004057820a000202ac08f0009014e046800480a30224002404f810e0012026c0850009012e0408004808f01fc002404580aa0002021c051000101060268000807f012c000403780860012019c0410009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x96c08742f985f2276217dc2fb13b10bfe17f89d8873309cc1cc42fd85fa2762307c26f0c1d1c2e12b8058818f031c4e640d181a22732064c0c91399032e06589cc819f033c4e6402584aa00920d3c1a713a10fd61fa89da87e70fcc4ed43f187e2276a205c40b13b9104e20989dc882310444ee440f881e27720a1c26f0285068e0d189d08093000c024444d889a277a223c44713bd112e22589de889311244ef45cf84b6173a127c007049d113e22789de8e0b22344ed4703911e276a377c89113b51bb614289aa8dd3252c4f046e5929e278236dc94713c11b5e37689d68cdb19b44e946d5910e276a366c95113c11ade4a689e08d6725244f0449b89362782278c21713ad086610c89d68847095c2a6441d8dde275a18ac6e513ad0c2600484f08557107421189ea81370c5404d8b8b17062e044e680f481370c244e68b5b16be0aac5a2809b168d1abe4f089830cae16e2143c9dd09aa277409782868d5b02bc055823e8d530dc41ac46a393a2057409481a089db13b44ed4693874e08fa342c00909e11a0e4e6809901e6032a340c83b108627b233ec44d13bd185630a8aee895f12bc72c4679895e395a184c30916ed180e3018b1a8bf317e4595466b93b21ce442687fc8cc3274c2aa865f93a61a64338465993b20dc439c88048c9b316434e8c5a8c7735dc41a8d788c731e3c01789cc8c6f00cc12846359932092464b463398ce316462d8a308c6334943d98d268c5720f44f6462586aa283c1af4471922611c44ee4623825e104230ec3e50945186e237832a8c33155442685eb88fe17ac12946178162086a0d4c1a913a116ce12489d108f200ec0d0451b82562742222c95912aa27b221cc2b906b50cbe1ad8a3d06a90cae2268a3f08890c2e418882d13d90c163e387cb05cf10e44f042db8ad2136a149c47502961142124c24913a10a2e4eb82210afd0a260ed81d9047d0a1e23c85b281d3095428d40db93a619d4539867081ab17bc34b868a81a7038c50280e881730cbc19589ea80170a1c30b80db05120a945d9828b06160c14005829305b60b9c5c98b81172a2d145ad80d3168a2e0458b80b91399034e58f8b3301aa2d145c08b2701a503565a08b2f167e2d545b280d516f10c161828b4f16b62d8a185cb5b06162d945bd800b1729185e0ac8bdc850f2fbc5f68617050e2f7a30bc2a5175e0d441b3831982b22f6a152c3190c2e0c245bd82a506162d9a30bcb9106122dd45b68b8f1706285c5c04309854a2d6c5b142ab851e2d2a152c28f060a2d42147c3090c2e186415282ab0c2a0a3a30cc6031639185e2fc8b2c8c2b2bac01e8aec8c1b32940038ca68c1733840028ce28c1333bc3b78cf08c0f36c41c88dae8a0b14144ed8e2b120e38a2282ce2908ba38aa257c4af1caa105c72944af93b6141472a84af1ca5141628289e08c0b39d41428e76861b39f40048e7e86170c145aa830d0bf20b6c59843058616181430183048c0b17e45974603962e274c58c8065139905665e88bd302b2277a14fccd5053e277413e8cd28c03274c4ae85ff8bc619b22fec127035e06a22fdc9d1036600c40d245f9964e01ec59445f79a3e34cc69a8d251a4e34645218d108beb097412845f393c22574321894e8bd71ccc3c845e9909621244f645e78d321a5c23f45df8a5e094a2e8c67313a510be703842f1c1117364ec8555108e171a2e5c9d312be19ba2e4ce07084238222e3c9d90b822a4440145c593b62234543888e8b8716f435884f68b831fec4ec45bf8cd6274a2dec6b30d6e11fa2ddcd771af2152c42289d88b7327844a38a91129d0bce16782f2895f12bc20b89da893b12744f04091863e024419145b384f610220b1c1630c2a275a20bc96f13a500f601e89d08143105c20c8250813b0274050823e8b630ef41dd823e8b5f115422f89ea8b5b1f043e182528427084c10d8a330de116ae3fe89d88b5312b41d184a28b4f22244ed45a19c0e2374704459f9082211c129445d88ba277a2cdc9dd04ea105c206c413143e10321dfc3bf088d166631c863713d914167298e550a0a25844ec459793ae1c1c32b86ea8b2b28740d3459391be238c4f6458f981630822c6c55d0d1915e64ee85f10af1162e4ef83af08da15ba28bc80513b10e761ce85168b07277c1d7858188de15ba271c97709c515fe10989d68afb27744c185ef0d0e1a3c2b181eb0af115ee4e881ab143e06922bcc9dd1306120c2bbc8cb1516233a2bac6110ae717642e7457193be111452884488adf11144ef456d9c7a09dc71f456b945a084a2abc3a30941152e6bb83331af115267038e0911d223ac1294545848203a22a1c2530e6620122a0c97712fe13da29fc94b1502254229ec359148e0d5229dcd491abd14e66de82731b7d14a672f85288a6f1ce44ed453585a20d52299ca49093d14062808e688a531404733450b8a162762293c8d711aa27b228cc97b12e627b228bc4ad0941145646689dc8a1f274420183fb034d098e131850e8a271a5c3484511933625ec38589b48a1f1cf44ed450d93ba232454c88cc8a170bec51b82fc8a13274423a81a48a0f381c20d8e088a0b394c25a8e548a071e2454787868a03398c1418e6489f31f5427c44ff8dd22a0437744fd8f5e24043c544e392fe27b20f3c13303ce138a27dca4b06ad13e63e9824c835706ac4e844f78f5a) (ReplayFast.packedGroup 6 0x15de2bb89dc911b184c308824c91171484074488982561c32443c9db12da1ce439148798c2215ca289c5ef0a2521ce129847f0e8a1ea2436c9db0dde1c0c39a88658bc2094a431c5e708fe21862f0866e90bf21a4435824c90bb1cbc392445988b220da42dc55d0d3221663488a750d19210e05284b49077236446d8252907315642a6459587520e6c1d789db12ba1aca0d2c9d10b2a069241bc4471452113a349c3a50d2508c6118824313d520d601380a30292009212cc27904b10e761ce89e0906304640c2482d8de21c1a414c9e1099a1264413c1d703aa08fa12fc25f04b1208e0d781b306592086110822b0dd52076094870c876f0ee41db823e82fb05f4510817e902f061c40ac1af0366094225ac2350442051c10d440d881a277220bc417096a276a408c867077e11644ed402980520594012480d8b0e108a1bbc377109a2762402c2ad055e08fa401c86f10e2093234fc4f70d3e11fa400c86f0e931d2439247739b0a361c2a587719ad635346ab4769939a034450180ca8ecf37846fb43939ba236941c947659afa36421a7c34f1ad91d8e6a98d6c8ec3354c6b3475f9a5635023aecd011a2918366808d1a8c131834304475b98be31d237fcc5f18f519761a98c488c6b30cc624460b9866313a18dc31b184105660ac8bfc8c0b2f8c5fe457982b22fda2bacbe317ed15b61b487731afd0da61a787711ad10d3e1a787691aa90d3e18387671a850c1e14f86351a590a7e14f860b1a2d0a7e14f8307069e0da4664429f853e340a183c505060e1d94646450589d21d8c63b44e989c21d8463044e186a61d7c625435386a61d7461a435386361d6c611431b85960d4c60642cb82b20c6c5fc428d84ae004c165828c82b30c440ac8be488fb13844ef4301824a044c2bc428584b621c432e857483cf01ec12481e684971bfc142884b121625ac4d541df8496077a136c47d04d909ae274826a823f13a408f428f851e2dc4180860517110c4614783110ada2dca257c505095d1dee282877a8eef1ddc3bd47ff9c0a38623fece031c311fee7028e168ff3380c70b47f59bb237ba3f7cdd91bd91f7e6cd85f88fbb35d46c547d19ae6362a3e1cd751b111f066b98d888f7b35246b047bb9a4234da3dbcd231a6d1ed66908d388f43348c69c479b870e343214ccc8105311e5664182988f27315c635478798aa31aa3c2cc5718d91e0e6148c3e8017002c60c47818016305a147c781051e2d323c0cb4916c10c36736830c86cf39ac18643519cda39c218cce6b1ce1026e04d8c008607026c5ff400b8136002c60142a586062f9a04dc78106320d9c1a8809b054a2ec23c0c30317d51df61818be8861b39bc18645019cc21402257ce51095d1dee72784ae8cf3393433c47799c9619e2282ce270a091dde71285048c2b388c30a46079c421852301ce1d0c0517e66d685f8872b36ac1ca45399b5214e43038db68a7314e46e247739aca1dc66a887699a7e1d9e69486359a26182e14f8cfe870f33441c34363999e0d8a1aecccb06b91826663834e853f0da4304860b198a0a7c66b460b8c163392304c60919e50a6664a8298868b324c1a24313991e0c4a306cc8b060d0da63b283690c1a322431a8c9a8c1b1834654476598e61d8e62e8761988e1d7e618875d983e1d6e604835397ea0c6e0ac8be086232e1c18041598c0a05641a9831b17522e14188415982b22f52302cb6f0adb2d245ae42e995ba0ba21cbcadb05d10c361cb830d0c0a39ea186c30d1d050e5e1cb856d0c0a39e22b6c30d1d0114162b68e3b0a0a38c22b6c56d1c89185630a8e390a0a38ba30ac56d1c85180e3018e370a0a38b2301c56d1c8117e62fc86071b7517e629c8dc8872b0e543038db8872b14e46e343938726181c6da43938a72370a1c3c38707260a7c66f43938c1633b21c3c60919f50d8e1b18387053e33721c3c60b19d50d8e3048cf886bb0d741b1829f19b50d8e3058ce886bb182467b434f869e0d7414f8cd886bb182c673434f8c1233d214cc299069e18d4651434f8c1a32c21a2c395068a18d465043458c1a32ba189c393062618d464f43138c1a32b2183c387060e18d464e43078c1a32aa181c30306c6026c5d6834e860705645ec430186020d741a2831317550c060ac8bd685d30c1c2fc860306060ba418086148bcb17944e943b5805e27321d4c3b513ba0ea443689da8eb338cc2388e348eaf21c42ed864f0b9d043e12d815d0252043a315cd771af216ec315465986d619622a8c36b13b2256c32c454d84ae15442a6475585aa0e0c197438b86b60e2a02cc257012601cc02c455793c212b42ab457384b615ca288c25700ee016215fc25700be0afc02c400980121442160c00505811d4e4f0895d10de252221dc43b13c10cae19589de8ea30c8c51d83248ceb0c9c5028320842f275c2bf8a27042d19ce4e9867514ca19ca24fc49f13c1128625089e089ff13fc4eb473d893e278224cc49913c11c9e25089e0881310244ee46718ce2274a337c66f13a51c6600387188e4b0004393427784ee248a391c88b13b51c8646489dc8e3f23444ee471d8506265a38dc0050ed11c5e46389dc8e2b233c4ee44ef850a13ba066c0cd13991bae37589d68dcf1b9c4eb458584ba1612389c80313b11c463ff89d884b3000412c470f900227622a3c0030a8d0fbe1f789da8e1b))) (q (ReplayFast.packedGroup 6 0x46c2f289da949f291c019809104a1246e3188d2e85930dac164891a94931e440cb81f704a5291e076806f01c9013e064804f019527264eb80a51391291603c831e810705fc041818093e703c407989ea935f037412842bf80ee0afa0a9c15302fd0c4618889e892df162430985311115248613782528eb324843ac89ae9243276c3ac8e010ffe286c49049278eb225bc4f98d351a8e34bc49342a592e62fcc4e88bdf133e0a945fd8c0e92eb1d644ba47f58eb224823efc96f0fbd0e4e4f9896f0725180e3ac86028a7325bc29c477d92e61df2304c9690c110d764b4835c89d325cc17484e918f50d8e4b483628f3725a43cd430392e60c0a3f7c97305490566174897302b1026e4b9809a853f25cc4b482e9053d19764b982e90cb913864b982e909c10da6174896912e60da2183c2e912e625a41838d408af30ba44b985788a0b25cc1748504863725cc174831a859725cc17482ca862325cc1748310851f25cc174828e86a725cc1748353189d1e0e0058782869f25cc4b482e9069d1dde3ac8776895f1d64257477b8eb21dea30ac7590c29181e3ac86068e7727cc3fa46b993e61fba1cac96f072917e64b78d9d0bf113464f98dd484c727cc6eb42458e76098c4ec416b89a211ac1c48245061104b6096870c82d305a40b5823e8d6b1ae435a82529483274c31e869901b528fe4ee825310761d1428a4913844205540bf44f5922615ba13ec27d09e9033e06789ff019928f63a5898c8e1f1c44541870e94731f343e7824c946f11bc09581a0946b260c4dcc95b137128ce04c80e4945b068c51481aa944f277c23a81650add019603289d29447278432b89850db510e61b58438943f27646a7854b134d287641d88670aed286e7098e150b4237cc6fd4a179c0e228c7044a1585d225cc5f9831a941b04bc0d44a098a021de429489f0940f1a2453c8686940b0e441c5835f013e20124fec76b0eda0932322c64513a527ee4e682cf149622ac35449f991ba10ac4ee49f7853a27d61b684fb89f60d623c0c6f513a5002e4b987810016267c5f8400b8606002a4f9c9df1b960ea46e64973974a25cc5d2811b174d25ce4ed85e5174d1d663ac89de85d30ba44e6496992d225cc4ec496f92de27324f8ce73061925e64eb8097047625e24f7c0a5125923ee4ec8555108e17021cec9e109920e72451c8fb11f2094a0d6c9d30d32197c0d6868c906306bc41847419146276a394c7290e821c924f4cb8301ea2e024e7c9cf0e29279e4ed87350f2207ec36a49e5804e009248bc55d122d278e237845090c3274c34b886093ab274c34b85e10ba1241e483845d88ba276a0f2c66d03ca19c22ccc5990a8d016e035805a939f07cc38b49cb897a16de25284a28b6b16dc2da89ec9393275c11081550429271e4ef81551387116c22349c1854e26fe1bf8624937b274411d492b88fe24ac12949bb8812104413a808904a1258623f8960924f35146ae8d6f124d26e643386e8936f260c450495992b21e42486c7b1121926d626584a280d301a402d49b388a627aa4d8c25b049926be70087ff124226b67098e150a0e37c46fd441993ba049c20c84e68d4f31643538c5a93572fcc2ba49a993a61a642aa89a48dfb274c37e86950ce5269e6ab8d6b1b0126964e9866f14de19c22c6c47f0bce16324d1c47f0f510a3e5ad828e87b70f6c2084397805e0322174c397005e0ba24d0ce0711f638224cfcc05036e301a1a1cd77068635e24cec251102a265e015889484d3276439d89c504d1265618c8366932730bc61b46ab98b21aac62d459f9aee167c6bc49918d1a0784343498f8a2e06fc2d5498d8e5a1c924bbc9df13ae02944e8816112ed0a8e15482a3047d261e0e681cf047d25f63d18a890f4925ee29787a2921b148c486878a92f3275c1108147042914360f081eb0a1925de4eb823b044208524bac9dd1be6141c3fc8dff1c2624824b9ccc104c6330a4b8c3c7019d25be6cf83771b4125a6660873b1985259639c8892924f1f743b987df1b2e1fbc1ca892692931a544a4496184a617ac399895994c21e3a4aac5e111b61b52450c6971141205e0a3881692a3154c126494f80ca03224a6c5cf0499252e0f485d092931a6c4f6405b80b61c2a4a3cd851b2d23064ef82a7118108464eb823b02c208424a0c039106903ee07d89ea927311fc12987430f5124b61b5835692571cd43c649298ace1a1a493c7f91bae24846f489259bfe384a491c3850c4924863bb86070a021de418c852906cd247e0178502923b1a64129491b86b629041ab4837906e277a3c5c78b15061e3248cc5530845231e4ef846f118d245e34c868c922b074c33948ff8d32158434648df814a0dac1ad48d38b4e07a437744f193ae084451184f091a3147c07448cf83d6078c34745438e72065e3c481970f210f864ec83e107a215542a148cd88b60a4a465c9d90e7225b42d548c19182277a464c5650845231e4ef81610add23060b084750add105e4b8841713b106f633681bd0ba122ee4ed883b10d922c64ec896d0cd522ae04f80a3047d1bc637a888d0de1229e23884750f3d0fa61e583e90e4d22960eb81d51009228e2f088fb0da922862f7868e913707444214895830228640c346a58296160234fc47f0d4a1a7a448c31514ee1baa39fc151047d1cae395873f0e49223e1c1809906c1) (q (ReplayFast.packedGroup 6 0x1e9258bc11b0e450b2e5878b6d13d20b2a58ac90708912c4e4ef83a308b12c461888b0f968a029c5a34b0d872a3472585c5e90f212c261b58b0781320d6a582c23f14a701dc18f464994a61272323c6470c920932581c9d906b20d5442682d50a2d2c062b4882a95ff11842244a6993ba0edc13d8a68951b1454546871495fb05740b283e495f7055c0a883e482a7009c0a94921867a21044904a7f805e00b43c74a4589aa291232fc31318c631e2043c08704a1079632f81e4868b04541f7431395960c4a14ccacb0f0a314c14c8c670f3631f43dd83450a760e543e08d1d147634cc3fc8d4714fe1fd2304cacb0c112be656583448f2b2b2c3ca4af795960a6214fcacb053d0c1e565830695eb27644af85aa95e704cc205492192420942328c065084619444e94af186460c841c8827d0f512bbe6f889dd070e37fc3ac87ff1bca1fd46ee85a11c2502be057803500492bb625384ab15792bae25584ee8897277c1cd845b08952ba6097841495cf0c9c026831e95cb132426b86e495c727844af87c70dd12b861538adf88ea15c24f8cd571ae21f7451d87f90eee14044f885290ef2181c7098dff15422aa456ecd850ee618ec6b1499398ce16a4326899292ff274c2f386728fe3278432b899b12fe1ada3f6c47f0bd6148c3c541bf837e1fc43f68a4895b710a44fc825087530ea44ef47bf9a4a1efc6934ad99bb63792543c9f9150d1fce3f987f10da92b5e4ee8717152a1c823b0cacb1be227743058c6318f20c4c6828d191a5e35146ab8d6b1b0213441c38dff0ffe18d43ad86090eba1d7c3b0865b1bce37ec70a8607095e14044ca85290cf2180c3b3ce0f1c2216846ee876695ab381c70488eb11d12b4e08d83ee95a3274c2a986510cd92a1e2148a86810302042094a9b93ba04bc54d464f8c9e194412645ad9a4a16b46934acf8be2173a36dc2d50db52b3603c8383063d2b2e643822b1909026e04d8bf317f52b2669e82d51a7523a670388e91c112536401894c958f0b144964ac593b6178c561c73915831b5454a85a6950b0d841b7836513d50e864e6823f11560e8226cc9dd09961362049c09305191c0e4ed8723150a1c0a55fc5870b12093255ec1b5036227aa55dc161043500ce1c18032954f0a241d5870c94ff356c7098d6f1bfe36145548aa08ad72f7c3028c0f1822267c5f88574842b275c052822113ae15ac10a41e583ca094a518c4d1142336046c1863b1ac61d822bfc0a513ed08664eb857f142208623c9c70706291e163c9878518b2316c6288a311885218e4ed895d0b4d1f7e4e9895d03791b364f086b314fe1b3239dc0a5014e1b9a31bc2f30706024431b46b990c6274a109c2130dcd098e3ef82628bf317e4131435d8bf21ae2189c31306b90c0e1818c128137026c60a426384c61cea1c3c2631bd50d8e1b18969070e343a526c3631a150e561b18d08816b36641ca40b3816602d2115c22b139926ee4dd89dc947b04dc5534a1d943a277251bc7c7149928d63b58a3c9373057451b480d93722782400ca3513c11a9635289de8fa71f4c400439f8c92154c4064029854200a212fc39f04f2097a22cc9df053a1162311c9dd0996188a146c00d051912de20b84b693cb00d44f24aa59c0e38242e48aa491d310dc474488987662222387c70f13b128b651689d0912322444eb4ab98c8e175c30885ce938b19242ac854f1019099612289c504c918163be860480db01b40724ab781620d6a55ac95f0d6d2ace4c286b695630ec41d9823e955f192c3594aad93c216c424d48078e7225b44034aab93c21f1c4c089b89553365c1ca4aa7954e276a05ac0b5047d2a9e41d85e10e4529e62ed85ce949b257c501c64314050eae1d583ad047d16fe4e985bf0cd9290e1c28360814f029c4e640e781ca28040734a3b8fbe1ae24f2c0950292279250dc2cb0636163c4cf8bf084cf091413345399b0213462688d950a7123c64788e08936711bc4ee494793b6376c6f28e010ffe1ddc28089f10a521de450d86068ecb251c1ca473d8a0e15244ee46ab9a4a290c693465b8eca0e4a2fec9e10936293439e4417882e274a067c0cf139916fe53c85be8b67310c3268c4d18c5103e4ee846f081e28ec53d4311939a2d6c18844118bfa2742056c409015a104226dc5670cb6136a28dc51b0b6518ce07880f305560f1a22bc457136516a66348633188631321fcc2bd099a16a21fbc3f707f20c7a12cc3b104b11a9e35386ab04a52a9621389ea8d6b316435a8c5a839308840c041c7838e07244f54a6180ea1c2a049c093012a08fa474c41b086a277412888e914c12a8e6c28e131b2e37fc1ca8aa184c637a254fc9030dd92a761c8832695372774237840894f727742378410885310a446e89dc9417037c50580e09113057444445e593b6179436a4a03930a254a08bc115022e1c8a17fc9d905fe280c17c412184e627b2086c121021a29ec4eb4a8f8e0e1a1a545c0790645019603289cc950f228c001825094f71bd444686e694ef192c4af895294b7296c4e84a718cae260c4a94a6f908e20ec536c003067a0942534c12b0811299e4af866c94c3000c129474d8e9a1c9252fc95d12a529764e881a7140206a2300c60113a5296e018824103412966375824903551be64e686f90056032a52ac11b0305294637a86f90301180632586008237) (ReplayFast.packedGroup 6 0x1e4e0a28b2681f7276c07880f301f60f1a219cabf0f2510be4e98e071c1210bc4758433086a10dc4f98bb701ce08ac4ff806f11d2205434c8a550ce5158e2b1839e8e671ccc3d5878e97cb216c450825297c7262c4c18bd097c318c45ca4bd193c20b4432445f59a3236146978aa917a115267038e090a9210dc21a85f497bb22540c3811b0b4d2f6e4ee874503e61c7a5eccc5918b61a725ebc5f90ad92f564ee88d90e8a1c7a2dec1450b79219643285c497a7090406f4a3f80f209045054139827e04e409e8a3e97a317e43b08b4d179f269c2684bcd80820322583c383160d2dee0d88b7a975735bc26887dd0ee6379451d8aa91bf61fe45d54a798c7e29e2564cd251a4e1efc56440fb823203ea5dacbdf13a22fcc4cf8bb49237246c5a6428b93ae02941454bcb9a322ee25d7c383175d2f2657b879b17292f1e6bb8d7906730ce45c9c34113d502e615c80b90ea107ee6888631172507ce0fd81f2978b1ab40804bc3845a27aa5e0cd851aae2aa46b585f90a721d625dfcc7d15f12ef612b8b7695b7381c56d8e089777303c5a44b0585e62c124b4cddb1ac635bc3ee8a3b13b6355c3b98d6b1552376c4b48aa11c0e38244d08947085629b429c42d985b22eba529c2d914a52ee66978b4c93eb0a544fa455b8ab615325dbc99d078e02525dac5750b1d2ece16889be805b00bc01687889763019446547718ee236020e3cd771af22d5c1a08339038d2ebe03a831e970f2e1c704432f87061ab41974bad95522e766c08b9c97572a847078dff0c062ea670986071329183e2f788db0bc21a5c3074ba78d5a29825d2c7dd1b0a28ec5d1caa917112e862c78c3884ff024418f827d04fd2e7e2fc8b9d89a21d825cdc58f0c6924866bb8d79068624825ccc6790a5124864238920972f18d43ad4b5192b62d423b2cd6f0eca15b25cacd6318a2264c63e8af9072a313463187b71a3a31e46998313168e34143de8b939a32249a5c8cc391677310c2d98c4d16752e3e6ab8de51ad614e2573cc79062526be1938ae7135d261e55487f9154237fc70986098c0e261a083c4bd020e0c9a059c0b3043514162828608971b02ac03a80de97170d7405a8b898ff22a84492c9250fe92e1e21a843704a12a261e8893904a611fc54487330e352e1639c895b131d2e0e7038b3f1c112e0604c89f6943735646b58a11143636025bfc4a512ea2df655e8b7b844e06025bcc6f30dee29444f68283157929e62f88a78812b01bc0734029806a02540144b77957e093429880e895b319c4337822b15b12dd6379867081c708cc07145bd83aa2c9a258c5bd09612dce03c8a0a96e325ac4b389ec96df222c1264b6b849a15962b2839e96d30dbc4f54b678eba1d7a5b2c72d0e992abe419870e8cb727844af8aae8bff274c4b685fe86d3316434e8c5a85d30ba41b48d630c76196a5b1c2d106da223a5b0c0b1020108464eb80b104210f0e16883c296bf1ce42e04b5d80f624622dfc9d312da178c2df4b598a5a094a5aaca7516a91d2614484988e631cc43a4452790ae21442934995895e19e44ca4b578686094419ecd77067a35e25aac139027a2caa536cd771af20d0c536859e96a704dc09d8b2a96a31ce42d54b4593b61cdc39f47258e621d2c39241f383e62b2a595c9dd10761c7c2bb87450bde094a2dbcb4504a512fe25f85b6964b35dc19c8d78961f064c0c24aef91c2239c4f64ad982360612565c7a514c61ea2564c7b904a5286e2a58d4c8b27164c38d49958a0214a44ca49f191c20fca3b3c9dd1be237ec3b347798ef214a24bac4a5095227aa4b9c2d113810c46587831092d32cac4f8476196562bba3accb2b070e1d644ba8ad88adb2cac564876087272c945878a1a85d32b245878b2515960e4c4b482e912e615b46c8429995922cac14c49479656251a5a7cb2b0eb1249e5648b2b124d28565928b0f14291fd659587f48ebf2b243af44e9961e2c9427447bd95921ef229dcac90a75056658781588cbb2c3c592865c89c32c3c59284e086d32b245928b0f15960da22bccb0f0af114165878b250a090c6e5878b2506350a3e587828e8b1f2c942c74353964a2c3c1a94783964a1e0a005cb25001630a4620434f95922c945878acb069d140659585008a532cac2944b4d959235125a5cb25184d2d265928c24968f2b246a34b458e8a21cc53187a496872154297893896832154298879e9413036c5044a2f93c2129425e87268b871d3c38f44b18b8612c427b4a1393c21c9c517849a86bf0d5c509835e923b1a5c48e4ad3822a1c32504c6710ce6105c5694307823619b2080c3830a6903ee1f980fb07de04041f940ff93b62784252872701fe0fd214fcb2515922c3c14f875f0d560c1a4c3cb2b0ef62822421c98710852cfe56d825d11452cf600389ea9677319461786349673135454d4b378bb6218a59acb25161e15e44cf858e8a5714ac4684b338c6a2cc637f8312965f27844ae8aae8113105c1ef87390ddd02160448085030d048e09181110e192cb6264865713c11aae3558d1096572cac4ee8e5b13163972595ce5b09ae3972594cc530b51252e0f5894a964f045440e4b259836191460e4b2393be118441b4b21814a0db41ab4b1f93c20b44266864993c2192424c4b1d8d26111a58dcaa11bfd1cfe4ed88d90ddd055e0ab873e8eb71d6c3044b198e8a)))) (q (q (ReplayFast.packedGroup 6 0x1ce4238863d0ac61c1c42d8a71136e286412d89d30ac6358c23a86311a2233f4616899f17be1fbc5f98bfb177630dc2d9864d188618d45988d051a322ee404d8c3b18a2319c57c83951a3a34cc5a48d6f0ee6002c3c3879b0f761ef43ee8aa90bf211bc4ee876f0e4a10f44b6847308d2052c238811118de076411080a51576064c0e48185005e04545bb8b3d0dc229c4724411193ba1c944e9856304b60934383863d10b6358c3188cfd0b6619346168c430c6a2cc46828d1917722f7c3f7809b187631446338af9072a34746998b491ade1dcc00587870f361eec3de87dd155217e44b6875b0ada1d746bb8d7906860cf43af8341102a286c26887611c92260c53889b7165616344cc899b14da147c3c5811111fa061411483d694332cac2c689991336307c1c188ab10a20d6c50c829106ca0dbc32c81bf0f1e18e447e851f16f2252461847a39aae39246b58b3d0ec211942688c331b01080e3028b6d05962eec1c18ac90b1e25d442686590cd62e444c7855318223924433898314e22d4c5958999133611fc524878f11fa147c0c4824d0f4626e42ed82030d822fba501c6250705235604c810090ff274c31e89dd16ca2dfc2f885ef0e9e18ec4b68d4d18562e2c23f8e490dfe25f43d488671406170c2968189109e214c4cc88d5049a1e2c4a4855310fe172a61ac76b0eda304a619cd771af20d0c19e8339044e20c44ce428b93ae0a241454c31849a176c2e84c2b92da2aba614cb310c990bb62a982ec959b09f43a78acc902709f44098326984f0e0c5454c2580ca19aa5d6cbad15912abe2aa8aae9493263c5248516984709f41924c2183b607644024ba7855a2e9c4024c1f88fe21cc2978486812f025c0a34c1d91fa23543774c1b853a2c8a5ebcaa917ad290e04c8a42842b275c0aa82149833293468e405983ae0162575c22915d50b5e1de85b105ae2982535ca6b0d21305e483846108b61bbc2d381e91491305600389ec96cb21a45b24b8994762e225cfc53b16062e7a545c4cd1515304e126885f0bb6169a608c9e917be1fbc04d800b18761e146288c670f361eec57c83951a3a34cc3de83930c6a2cc46828d1917722d246b787dd0ee62aa42fc876109a2286c3af875d17e61412607c2890442086a606c63d123a19ca605ca1b138930263058be89807075421d4c0183ae10ea5d5c63d123a19da5aacaa90bf22e2a2e1c9dd1302170a1b3cb4914362eaa18cc31906cd04e64ee8b5502712ffe51d87731711294e2668a5294af16cc5734a5594ae126a0a3c221028e29525fec28f0ae92fe668e8bf79a662c0a35ac2d10d692f9e1f282e69783347469987bd0f822f0230bc2890c2d2bbe6b8876315dd1ad62648498873f2ee41cf87bf0eba1ad43ad4bc19a322c0c5dc8d6f17812e5e4e98c2d0c9a2e5a5c2cb491add28c63b18a3081a30344065876900ca22c207dc0fb13b52dfe4ee89890e9e2b5a5a8cd711b092d2e4be81890f152d1e13e840c94cb01e407349478c1a18c45dc471394ca1c4a304c387128e37fc2838e130ffe1822553c37f0a6929a6009800f14d11e5600b8013154d024e009801501250d8e3ca836295ef2bdc1b1479b8f2a1e6a280caf70f350d4628083508633140418c47bd968e1ef25a4cb471ab92c0e5a38d5a86070c0c5a5409b81362d2a57ccc7f15f1262e6088b4889af135c4ee898a895312a45bf453d8a7a2c0a219c43313ad23a647489d695b3269456c482d8c8a20b259ccbe713b12b865a889d88e4b21a439247c5970a2762398c7c50e6129e659c89dc8113241c044453788c2241c22d85370a0528f657089de8b7b04ec51e41dd8c8a07721d6c3ad0b7926e64358a7889cf139c4ee496f8eda25ba43cc9b913a10aee329886b0be221e212fc2bb04bd047608d811c9437286c50f4049805603bc0d9803100912eb61b588b09717355c6b88d850ec62eb24bac2c516110fc65a08b6a81c727cc07189ea81f703c407989f301f625d421883f095df36146c08b8a922b17c454641e183c224524c3cd6f130d2a3e5778e08951b15a454745ed93ba236c2f68a8c97eb08ac11086e6865f0b441974bf18ace24625c3cb871c0d23864708e08930f28ec6c28986969b31bc57343ab85be0f941d585bc95930b44583473798c62cc237fc3d110761cdc1294313959234cc5a38d5b1ade361455485f90ec213446c08d6b1aae2d346978d191a0a0c4c37f8c5918b61a72274c4e906252fbe4a486728c7f17c431f868a974736145d14bed8ac220aa5cecd57155235ac2fc8b9c973f1f046b78a3b1b0a2e265548b3d9be227744ed8ddb0b422e22492c7f912492c962c7860a95e3355c6b887631b0a27fe6c089c595522e7a4cace0f0c0e180c4ca4747954237946ff8dfb1c26383c294c6070a511cde3a387370e35177e1138233049d0f5e5928b3d0c550f3e1e783d7030706144ff8182854b0a945a4456b8ad62d221cfcd3116990bb61cf89c500f611fc5658af104fa0bb418f870f072221042ef87a297d70f1c0734be98c9a318a5c9c0f917250a7e4e88bf3133e0a7a5d8c2750ce92866458835a8cf301dc5d8870a8a5312bc30185010cf20d44294830c87e3276c1fa8a1907e12f9e2aa88470e1d2ece5da8634964f0a8c5d944ef97be2d6c1c9446588ca12a42774a558476086a277c36f045213ba474c63d0865) (q (ReplayFast.packedGroup 6 0x265c32b846f13ba260c514880d13b6116c5888605177630dc2d98af9072a347469987bd1bba363470d8e47062618ec1c189b113c2195c4e989dd1306257c37483a9038e21dc43a874f07e20e0c40689db0d6e1b1c37186d3139a02c43308bf1136e088423f848310622edc3d2800516b126c66378ae71a0a34645dc8b490f8628ec4e68099087235345c58829176a0c32189c9e1132e195c40889d108de277423a8983101a2c446ee8d8d1c36391c6b189b118de27444cf8997102211d423789dd13c2260c4e9895f0cae28a440689db08b61adc6c6864d18862f7c3f7809b185a30ec6288c6700161e1c67e879b1a2218c43dd8e1b1c8e1b1c3698661136e2c441c18605177630dc2d98af9072a347469987bd139a08840528831133a10e45ab8d4d0f822ed431a83129363267c4d8442f88b6363411080a511be20c44ce835b1a9a2d5c1b78b030f8235bc51d8d8515522a846ff87ff0fea384c704842f112e2b2a4d8cd6313a619346218bdf0fde026c6168c3b18a2319c005878719fa1e6c68886310f762efc1ca8d1d1a661ef43028bbb186e16cc5738d0513622722408c9df13a627844af89970cae27442378a2913ba260c14e88110dd20b544e6836d160d11c623889de943327345ad82ca9427376c6b18d6f0fba2ffa501caa90c7636124cec01b13390a2e157828a933b006400e899c939f34cc3de49c999fa251c4148b49143635bc26887dd0ee6379451d8aa915422d3a4e2c9d30cba19343ad49b1976a0c320fdccfd0c62341469987bd03f5265e4ef899713a2275c11d4997939227324cacd6319fa26544a38b850fa1265667e894710522d2450d8d6f0ee627124bccd11188633f45f04789920e1184278c7390f110e9634383a50d1d02a64eb81db015213c2414cd110c622d9a101cd110c621eec68e8d330f7a1f0451d8202874b06ec1d2480786da0d7a3b2c29d16c51c961b2837b06b51a462aa85c08cf320145b046598b3e360230ecc370b6517b65c6823e8abb0bcc53044a98cae1ba21ffcaa11bca37fc6fd89ad13290fce15c836b07df0e0c04c835a874b1c544e788cf04a50d464fb829d013e028c58e4341855a0e94223430d98862e5a11ac8030d9907f62ae869083930d4418640fb939a04444ed845b0746274441b80fb075a07f40e482af07c907264e8811113b60e8c22d89d301f6072441b847308d218f405d40fb93a225e44e884750222276c1d1845b13a611bc4ee823513121d3c41b876f08e2093c07d42ed8512025a07dc099070603ea127c63d0ad21c1c56585e70d1908d616889d105da07f4176811113b60e8c22d89d30392274441b847308d218f405d41fd93ae08d44e440bb899a0eb40a5845b07460ab41578465100a229430e88ab0a2212fc03280bb06ca030c25440bb86b60de411889eb157a12a41138ad9017607f412742ed93a204444ed83a308b620dc70d814685170ab414540fb93b6119423984690296116c1d180fb01ce01d4402811507de0fcc1e781950326034a0a3c2ad055e0bb463780a50512051a176cd8d13b6116c0a5846908e611946198d6308ea18c46888bdf0fde026c1d18c2d1876267c5f98bfb177630dc62985a913a616cc57c829d19fa0e5468e8d3315ce341468c8bb9169235bc6c28aa91bba002c3c283630f761ef43e08a3b055a1934621846f07062c445da856d1a9a12b421c83ef022a22aa15fc7f91aae1fd46b88aa2842b2e1c5d141c9882e257c50941c78ede111a08bcb57038e265a088c9df0392277c4e881170221080e5818764839311041de83bb178900a601483fe822f11bc23a847113a6045c4e689dd0e9e25b40e4821513ba1d3c42a856509e614bc298885f146a093412d85ed04061dbc15688a5100a24e445582bf1855080e41b890708b60d020e4c24115920e0c5b98659007a203c2794117939a0b4460d8a0308d211cc4e9896d03920b4410a863d099a11bc4ee847508e20ab415788a51052128c433811706ee2b2208bc76f0e4a0abc15689d312da1ce408b81370f620e0c1768acb0f1e09f428f89b11609045e33c810f022e046c41d85550406201a33cc2ad100a22ac15f8678940718941c148d58bc21b5243fc7b112fa1e8e0c4878e868325b439c8c3506810f5e1688c2686831c946094203838219ba08bc117021d072616884cd048201e4564838314660c8c1b7865901e22e4a088c9cd13be27442378c1b1c3611d44cf814b022223543188d1119fa310c5ef87ef0136002c4e9864d0f0e30b461d8c5118ce1e6c3dd847117e62fec5dd8c370b662be41ca8d1d1a661ef44ee8b7f0be21d3c31d8d8d0ede0ab41578b6505160fc45ad89e916da13a42828d05128e1d745a4875f0f8635646b88d85155217e443f836b159104461688a031ac6274c326896d185a310c4ef89d108de306c67e8e1b08ea18c44ee8d11133e052c6c6873908e22f7c3b782ad055e1c94145863d16b62c4410189df13a2306c70d811106d62b22088cd6308ea18c46888cfd13a630b44cf8bdf0fde2fcc5fd8bbb186e16cc3268c4308de052c15682af05162c445da86351662341468c8bb9013630ec6288c6715f20e5468e8d33169235bc3b9800b0f0e1e6c3dd87bd0fba363455485f9087a11cc2348d4d0f4611bc4ee898310ce353423a876f0e4a0ab421e82d113a625b4239814b1b1a) (ReplayFast.packedGroup 6 0x140a58ec9e10c96257c468423593c2256c11a4aff85a6245256cc12b05e517664ed89050bb221c42764ab393c2195c5594ab593ba04bc53d495782c21142376c84b0dd91086213842113d509ae4f0864b156909a613582688897052c22546ed9332255c3764a7d8482137253ac71d13d91c4e1f083d10e250f061e08b6a922b059448a4a6982660682527c99f1775265e01d8241132d28ce38086d6873303cc1cc468b824e29ea344c6890d1629f2478c8f11c0d248e153892284d709ac1404a29898e27aa4ffc14b15fd27c64b68c1293931bd432386e68527118414949ab8c0a26ac4c549b193ba13245344997871a2dca4c3c475144e24542b747479ac6286c3b984d1016a1d1a470c8e11c0d24560ae823e86c30dfc1b048fd985a30dc60489d291bf21d451a48d18d6e2a64359489781da01b23dfc099048201e41c18a4e8f6b278443386ae8d4f34443dd87b51a4a349c3df8d1d0f720e5435387e998c62be23ecc7d90fd235e46a687c11606261a28ac71f14ea1452418ce090a92225c3d88aca903f04e44ef4811931224523afc39517f1177e55e85de8ebb34741f84535823619da217c23b17190fc66b181fa86cf01ec42c42cb9b1a310c61686351662341468c8bb916921f0c51d87f90fea384c6ff8aa1155236146b88d571ab235343af88df05961d721a7c30114710c4e6378b94849f0d941bc835a82730c4c07d8139087a273417086250705051e5be89ea8273051c724899713a20c4c07d8139139a274423a8a2906260e8c0e384471c3618c40a38e4913a619346218bdf0fde026c6168c3b18a2319c005878708e2265c07d82e11a2211bc4ee847308d2267c5898341055e33f45ad879b16221eec3028bbb186e16cc57c83951a3a34cc3de8d8d069e093c1b38c6f15ce34144ca8bb5061904e64e689d313b625b439c846f13ba16846ed8e1b08ea18c43268c4317be1fbc04d8c2d18763144633800b0f0e18f41708d111be2267c2388d8d085e0ea422083bb077a04e42de862511560e441ab836d19fa2d6c3cd8b110f7618145dd8c370b662be41ca8d1d0a6a1c1c42d82530a5e13cc3a78d6307e207ea29ac9e5069d10be23789dd0b42386c23a863113a619346218bdf0fde026c6168c3b18a2319c00587871a2237c4514899f08e2111c0e38c1b055a0abc67e8b5b0f362c441a787bb0c0a093c5dd8d63186e16cc57c83951a3a07ec1f8cbb316610d3e3188d1113a619346218bdf0fde026c6168c3b18a2319c005878719fa1e6c3dd899f162218145dd8c370b662be41ca8d1d1a661ef45b689e905da0e4c637830d15ce341c4148947132a2d246ac863b0f8635c45f98d85069e27fa127c81f0e9e093a1b3c3f107050b2e637830c828f0c4c07d82e1028e10f44e686250705051e18980fb13a20d9c4e8847514520c4c1d181c713a619346218bdf0fde026c6168c3b18a2319c0058787133e11c44cb80fb0f8e2c443028bbb186e16cc57c83631a2218c43dd8d631b1a11cc234846f1c360d04589844719fa0abc1ca8d1d1a661ef40a389cd16b6119461987c10596274c3268c4317be1fbc04d8c2d18763144633800b0f0e267c3028bbb186e16cc57c83631a2218c43dd8cfd072a347469987bd0f8e358c3e08943126e2d4c39c81391b1a18f417089dd0e0e216c60f8be50706215c42883f118de2b9c6828d1917722d246b78d85155217e45da856d1a9a1fac3f1819711fa240c442842e85970b2c56482ed0b1e0dac6378d4d09dd051e4e88a2906260e8c2238e1b139a0c4c07d89d10f8e051a1b3c9cd1c3611bc23a89db13ba16846ed89d317be30b44cf8b110c0a2eec61b85b31be2172c67e8383013214d415682af05da274c3268c4317be1fbc04d8c2d18763144633800b0f0e2be41b18d110c621eec1ca8d1d1a661ef43e38d631b1a31bc5738bb51a0a0c344a3882906cd172e60d89f707760ef445544ef960635bc6c28bd6885f25242e543f188ca0e8c052828904420d6c4e5821b06ca2f0a189c9df102227442378475062620c418989d108de11c44cb83f113c21f3c4ee898313a6257c32b88670d5e1b8436386e31372198451c89fd09de2caa1f8c9db139a265c4f0865713a6257c4e8846f13ba204418982d50f8e358c6ee842f0d5e1b1c33086d30dc61b843268c4317be30b44cf8a2908b62c443028bbb186e16cc70d84751be2391c05283f111a21dbc17a48d18cae27744db847f1332266c16a898308e20e0c60f85b706aa2144295844114720c042f88acf0d1e046c4f889489063274c3268c4317be1fbc04d8c2d18763144633800b0f0e33f43cd8d110c621eec6378bbf072a347469987bd13c21f1c6c68e1b1c8e267c5888605177630dc2d98ae71a0a26545da830c901b30dc4bc44ef8a5a2342217c9cd13a619346218bdf0fde026c6168c3b18a2319c005878719fa1e6c23a8d110c621eec4cf89e11452195c23789dd13062c443028bbb186e16cc57c83951a3a34cc3de8e1b1be211cc723847107e21c1c4db89d308b60ea40e3858d070610ba1f8c221133a02946888cfd17be1fbc04d8c3b18a2319c57c83951a3a363400587870f3618c43dd8b6d070608ec4f48a4709de2e1c31a8b3103f50c4e4e9864d18862f7c3f7809b185a30ec6288c6700161e1c4088cfd0f36274423a8d110c621eec4cf89e108e2))) (q (q (ReplayFast.packedGroup 6 0xf342208b7d12260d3c01783d901d1054e33e881f07da060c489819315760a24400866d12fe1f8431c41398442277c0a5845b068220dc2b883cd0796054c4218138835b02944ef845b02960d4439c83c5014a277c0a5845b0b2227741a0876f055e210c4c182210e72274c0d689d508fe1e2c3c8802f109a0c1c48943c5906e13ec1e6884d123e244a0dfc9df08b627440a5835119fa0d0401383951ac606fc4e8899f17be1fbc5f98bfb177623f45888bb4837f16444ee88670e7228f43188d111b1a386c5ef87ef0136002c4cf8bf317f62eec61e878515ce2bdc68287bb0bee34643de899517722d246b787dd0ee62aa42fc876109a213843b782af037e27440d781b316ae36046b58d571a9a0dac15c8b06837f060c08d8119022a0fb41e689d30ce60bcc33e881f09622c442388bb5037e1dbc4ee886711020f1426b87bf15962b321e2cd630aee0f140f08d4d14da269a0dfc1bf112513864ef814b08b60d0441b83cd074e060c5b181af036635345ab89a687b300f411d81a0860f253c18343c5861a19b43f586e9114a0fe2178c47f13a612c42aa8670837f1ce444188db13a619cc33684b1037e1e446bc87f70ee10b2e4ef814b08b616444ee8867147a1f1c4c0874f16fa2de433e81c708e219842e1888110761ec43c581890f49085615c8b06814727444ef814b147a18c422d85911be22774688834116d6363470d8a81133626645ef87ef0136002c4cf8bf317f62eec61e87850596358c4e6835119fa138401383951a3a34cc28287bb0f7a08547038e0911c223ac473843714da1f0451d869f026a1ec429782f115aa0f143d8800313be0d041b582b9065a251c1c184390146027c349867d08e201bc6118aca878b35345818d6f1b0a2aa43b084d11b0235ac6ab8bb91a32341439e83c507b220dc33e813916220abc4218aee8e7b116c4e8814b133e2f7c3f78bf317f62eec0c181b70a8e00bc4898b1115dd1a7e39e854917661a7a10ac9d113be052c51e86311a22267c5ef87ef17e62fec5dd809b187a002c3c289cd08b60b2c1a88cfd0682009c28287bb072a347469985911be2363470d83f113be116c16589d1029627346b185911be2363470d87bd042a0d0c3e08a3b0ff21fd47098dff15422aa46c28d6f160635341b582b9160d08564e682cb1ac627444ef814b08b616446f88d8d1c3608545818d4d06d60ae4583421593a2267c5ef87ef17e62fec5dd8d6f0fba28ec10a87f903061fd408c8e131bfe2c445508bb5155223f46c28ae716ae31bc110899c89c333f46b18d111b1a2f7c3f7809b001627444cf8bf317f62eec61e878516da0e0c4f48099051e10e45da8d4d1872314c2d4879b0f7614ec04a84e9072a34746998b031ade1f7451d821503062ecc5ad8ad507e2274c61688fd09c12bbe6378a8f976a23f457349478ede071c1d389f48d3f06cc0c1450586c6264c6298c2d186d009e4e8814b17be1fbc04d899f17e62fec5dd8c3d13a630b461b8c530b522efc57c8c6f0b66210c006800f004e02ba270c4e1185108560d781b316ae0852274c8fd15f102560768094861f2a3c70342cb96d62a0433089df08b627440a58a8116d61f1c2c889dd13022df433e8471106e28f40e38b7919fa1d3c31d86311be2344470d899b13322f7c3f7809b0016267c5f98bfb177630f43c289cd16b62c445da8c3918a616a43cd87bb17262db404c89e9061e046c08a867313a630b447e880509622be43d4897d072a0e44427803d1a3a34cc3de8ba31886207c4a4864d09d214144708d051052251c1658d5905c62bba187c9cd13a226644cd8a8113be052c5b5845b147a16443e389dd13022df433e8471172602640e38183036e06540c98b9701ea0e0c06f869f101e0c3a34fc07b0e9e26043e387a910561ebc185869e976f21542af882a9767046c0de4ba380e62f4a187c09900f210e4187881f0522091428b4b978326065404c80d297271f1c4ee898116fa071c3a788551682268c241856513a52e161c8847113ba26043e386e905ee170c07d897503c6091428b887f07a12df61d483a30dd1268e4ee874f13021ba417b85c30746078c0e389a296f3277c14e8b13077e1ba25b5c95f13a52bbe6a68aee86f70e241bd8abc815f08fc40280ae8e33098440a46a196da27a42bc469f8e021c64350869e8b23277c1cd846f089915361c8807b0b22026407a80e6837306e42a64b6799fa20a23bdc77b0ef20c625b2c3af13bd0dc61b889cc90bb1d2c42e4aef96061f0c57745a380f6168c06f4b6391560dac15c835694eb274c4ae866e888b111453a4ab987060d6a304cdf30c122772278cab913b510c648284f0885b10b421889f2959f120c5674b598bba2eaa30bc23b0c2d29a61248a6885770aec4ee4ac586da0f945214a27848e0c2237dc1eb14d6233a376c6fb0dd927d64558356937f154c2ff46a393120f445f686fe82cb15545d5408d8e020c2a01cc2410d4500964e68025137e289c4fa8039147a0e9c0b282f2807327844ed895b0072274a012c9bf144e023415389dd07360ecc4ed87390049289e4df82a708ea289c2b7815d05e526fe4e682a7137d2ae64b6803893eb0b444e089cc88fb177460643b58be22ae2045c12b10f2022c0d3403993b62414562402588ea22ac4df89f509f60b4c1798371122a00e4012847d076a) (ReplayFast.packedGroup 6 0xdf4072475d89ba06a401b89ba878b0f1457347478dea1d72345c7f90e8d19b6032866c8143277412880a10d151d9e3258a5e8ebb299c4e9473d93a22054128812714b91a7e2f188628d2b27340d78815078e19c603180ce8cd7053c3c7462993b6116c1a245a98a86094a1a2c34513b5169e02f80ce879727740d781b3102a09d41e5409380ea024a29ac11b0bc60612294c02d17b914164eb86f30e021baa1cbc707140d0dce6f88de71bf61d9c70a8528813b08ac37a8397013a275a07bc1bd1296094a063c9d312da2b444014051939a018c1b980f7018d011e02880470645012e029804b064513863be89d117e62fec5274497986e314c4c944418456191410586e688570bcc52243d9823608ac017862902fd0f2e4d7840c878b2c443be8bfb177630e41a98be913a50e4e1d983b111550d462ed8abe869b277413c83b114f10d265ef8b5b07250d0648384ec85ef0b5404c836d15710bc6303877a85af277c0a5845b0681063e1b58a42828f02b440a40d187ca125c44440a393be063c157829d0ede273405189db0e722dac4e8814b1502051c1d4886712762774237867d120e274c16b813b06720bc40b880d085e3274452e8ad9160d0b5e1d489d113be052c4ed886713ba11bc33e8907053a0abc3b7873905ae27544ed42d788fe0ce43c6802f01a3117c4e889dd08de052c04c8b0705e604ac52e840f035e06cc0b780d1009e18cc26789ba835b13dc5854147828e2c445da414793a627440a3893f1c8e1f1c16a89df031e0a9c14e82ad055e1dbc4e680a316d6363470d8a8113362664178884318de0b5c6a686311a2233f45ef87ef013627444cf8bf317f62eec61e8c3918a616a45df800b0f0a1e6c3dd88fd15ce06b2178c9df031e0a9c6888631053a33f45ef87ef0136002c4e8899f17e62fec5dd8c3d0f0a30e462985a90f361eec0a3893f1c8e1f1c16a876f139a028c5b58d8d1c362a044cd899917222be4178864d13a2267c5ef87ef17e62fec5dd8b9118862cc4616863485e306b46a6836b160d0b5e1b58b06835b376c3188d1119fa0e5468e8d331a0a34645dc8b490f7a358c6b787dd14761dcc5548aa1169e37942688a1313b61ce40a581ad1aae30746b58d811aee35e41a1833d0c561f6c3eb8847182e205434a85350305051e4ef818f054e18c414e8cfd1a220ab44e680a31bb6276c5b58d8d1c362a045ef87ef0136002c4e8899f17e62fec5dd8c3d0f0a051c72386e905ae353417889df031e0a9c6888631053a33f45ef87ef0136002c4e8899f17e62fec5dd8c3d0f0a273415682af108631bc28087bb15022dac051814705ae35343748e471bb6276c6c68e1b130626144ee802716222a3c0d642f19886260c4c28c5113ba264c3cd87bb004e06b45888bb51722274c3268b31185a18d20d6cdf319fa34141ca8d111ac606b45e08e071c1226842158a6c85af0dac15c8b06828f277c0c7829d0ede273405189db0e722dac4cd89991262051c48385a70dde07a419c8ac8828f1dbc4ef82a7053a0bc416882af13b61ce44e8814b060e277460e8ac9109a0dac1b28a0f0692154433587c500ca0bdc23f8a7f0f1e0b5c0a5847108d211cc5ea82cb04a606243d28813097a051a16bc67d092a0b5a19cc84d06d62922183c9df08de0ebc33e42f793b604dc46d80bb14390bc61b78ac8831f273417b89cd031e0dac15c835e831f27340c7884d09f602620c7c0a313a2063c41b890713b61ce45b586a513ba219c37785a703d22c8c4e683830c4a0b5451a85ab14921db417889d285ef0b443128382859720f419c88451829063e5408b6b0146276c4e6873913a2277c0a5899b13320ea40c780a31502273416582d50c4a0e0a165c9db1001063e4ee846f031e0ecc4ff844916c622ac48384fb0b4e1bbc42681e90a6e13ec426873905ee13ec42687390f9e274c2ed8a3913fa147c3c8861905950bde2d58a490eda1dac4e982f18bb62542165c4b10ce109a64fe873083c3169c37781e90bd506fe35289dc835b3444526875c831f277c1d886a482a70e0c402834d00ea039a09cc2d515720d7c15686ac8177074c39140a3939a27445b580a31c8e04e46ee893f13be116c0a583a30cfa03ec5898cfd106e0d042c88a3d1c362a0405d89df08b6052c1d1867d08e220dc1578a3d038e24fc589893d0b222a0433082f7134604cc1c88b850132054a05dc0bb035a310c013839513a2267c5ef87ef17e62fec5dd809b187a002c3c2850508e611a40a5846508b630cc1688d63055e363408a8183031e1e544e98c2d162231bc3268c37176a080c6a6836b160d06b61c182d113be052c22d834111560e8c41b8805048a28f449f8b130b2210e414885ab00ca2e9c2478043012209a413f415385220f9424b8ad281770b444ef845b02960e8c33e847308d2116c05d844682732a044cd8999139a24fc4ef845b02960e8c33e80fb048a11c45898931127a16441688139109a2c1a09ccbd513ba237c22d814b0746071c09c888111b60bc43c841398aee054c44281e105e21e3c56881bd04a6147c09c41538f22224c0e982f082730c0412640a3939a27444ef814b08b616444ee80a31bba1ce41a08b6b1502266c4cc82cb06a206fc63786e30dc2088436980a5035a221444081390ede0abc421815313ba219c4c1857702661dbc22d89d10296)) (q (ReplayFast.packedGroup 6 0xdc43b789050e7211ec4ac88930f5603da510c7cf0f9a223437a864b05aa21c4401893b139a1cec4fb89fd0a4210c44268b06941b148421849398aaa1612415c561106620aa479c85b114216342db45158a2a277241fc1d10c3b274c616861c8fb3277c1de829d106d1c764b6869b107e23cc38e4087810e049c128474d8dde241c3a646e5920e11c422644238846278236cc803165d1b162d7844c8d6723fc23f459b93a630b4621864d166500ce03a80328847200c4ae86e4814323fc49c404f86d6108a021c04f0086277422d81550b21024e4ee839b08de10642cd80a1078e01f601880d2809f024c3ec89d913b6010c4ee846f0db21b1405386e302aa28344f0895b0b021acc35b876f0752135c195844d120e273439c82af012e0e0c4e989d50cc20ce423f835b0f1a0bcc0a6802f00fa031c056804e94270bb44f2c2af13c9283602189dd02aa273404b81d903b620142c1467f853a2c82049c9cd0fb2276433f82e1008627741d789db0db21b140538155012e274c0ec81db12da024c4ea86610e7220144bd835713fe11fc1b8879082b7056c080467f8db21f644ec86e313c228342dc89db0d8a029c36f89cd142615fc39c87cd12b6067c17a876f13aa198433f847f049a05343c74a13939a0b541b88b06941b1f644ec82d5033e276c02189dd08de05541d488030cfa05344e6853706e22c1a4ffc76f0b0525ee48383068d3f241434f467f93a625742ed867f0ead24260ad89e0812711841e480928cff19fc2e847d9939a029c21c83828db7116c2c846d188d211cc4f546958f62121a2f9c559089a11c438b44db877a0f920d5c2a7154d056e1d782ad055e0a2435a4043939a010c05381011842025a021c6d90d8a029c36886e302aa27847238d8d0be6276c6ee845b0db60ea41df887710ea1dbc15682af054e0a7470d8591089a2afc6888cfd139a37c4318809710862c4411d8c430efa274c616864d013626dc3c187871876138424b8c370f3616cc3dd8af9072a347469987bd0fb227844db887710ea2afc23889cd054e1dbc54c83a913b6116c05388ff0e9e11fc4be87a9007a056c1c880df090613e402184db121209ac4028133082e27641a281ab06d6098434a47d99ac60e0c21c8a4713b22c7454886611346213451c847f15aa05343ec878e8db71b644f086e313061b6c357897a931b08fc3498ad292f727644e6836b160d17ce4f088670dc6260c2f989d292c70b5415c880113b1215e3d8897a8a3b1c4403280c881d3147429680e88feb27f44c6477b9bb635c43ee877b17111e566ab8d710fba28ec3fc87950fe9100e20181a08d3f1a7c4ed47b997720e7c3dc8d248ce3152c6c046138c26222a24ec9e114aa12722e3c96311ae1c0a2acc9df08de0ebc226454f93be0ecc2b7400992220022249c24f1399110e14e8296884727341e3867104a1002642b8008869f27442378a0c85030e04184427f897a28a208cc119035e060a08fc9e11472196a08ec54f0ab2108a049c14b13c500fe4ec813502760f443e38710801b0ef41dd88ab02020ef4402803f077622ac1d189db12b612542498b07001a024c612403f877a0eec45583a3075e277424a848d09261f1c4e0811f04aa16c4006803f13a613c409c8383023a2f1208fc3bd077622ac1a7880505e9047613f8443087e030c0628281010605fc08f811c840729b4101434f8f8e124c24a83bd077622ac02d83a3147217644ed8739075e277424682f5088610fc1c1835b08720ddc1a78ba700ca030c01f80c50b8e020c537832285630e4415884f286070c0c602809b0fde2f7c5158c0683c3065c0f0433986da0ce214ac29515891c4e38989d88b97172c4ef49879826276a1e2c113159d02be48a80ae86370c6c1e2408b811627422aec98713bd0036006855c939330344e949bf93c20b1424c47818ede0d52300c7810c010d0622d8340934f29f44e8485d90d221721bec86906f9268e16a8ab88df7078c37d444b88de112a01cc03913a10a5e4ff89de85270a5c149437586ea2baa4cac7c917e1255660089e092a330744ed494b92aa276a4a3cc0313c1250655789d88d6b1ad44f04931985627623edcc1b13bd0ee61dc81d5025914ce4f0853309311b964f086e515261aca29fc53f13c10b3616687da921729ac34745a38492168a376c90b0dd90aa6154894091bf1f3446f45658f9215921c5c3710715205e4ee8b650c45013e4e6811b0bc6088402788168817024440a432993ba09d420580dd0651130e26984c315791d1e2eb87468e2b154c07d824515e9113e4ef856f144a113a05dc9dd13b6236c05d87148bab175438148d193b6219c4ae88ba8b0327844ef88d10d6627741d48580923f24542c149139392275a043c1a9006e021a484c8d113c1239e3b7840891c3091428148cd900a2b1a442c3a31199220e1c8809906b5211e325895d0dc921164e8823b0bf50156095823e809b015402681f8806f06a401b81a083ff0f1c0ff89f2834728840d1481393be055c204433186620bea3fbc9e115662a5c51147df93a6192c4e985e30dea1f7a3edc05f00b112a64f089830951180603286008faf252431e88588f2b384c6ff8aa115521dee2a58d848ee326fc4e9474d8296112222ec90908b9102648384468103020420442bb87460ebc15d89da86fb1cbc3a640f381e6) (ReplayFast.packedGroup 6 0xe0c15c88230ea1019e3d489bd04fa1d2c3a788c513ae093401c80670706276432a82b910460c9207cc47f090e14b40a088730dca24aa055c8bd11861ea2020c29d0e06276c4e8847f0ede0b4c05580030312019c4ec804100460cb2055c70313b6274412982eb120e2acc4f0895d13a5019e44389d28083105c033804113a601ae4ae849c80cf0bec17c8371048a1e3a02ec7350e36210419989d880a7276c3b782a713a211bc23f8487007a0ab4157811b14e6014c13e879d0e961d3c46188c5183e0e0c0cc88050d5a0bcc5d78075171a039c3a883fd099e130411980f90641014e4ed8a7302361dbc15389d108de11fc55c8aaf090e00f415687a9117e22f402e852d00a6019c12b89db13a21dbc0a581ed049a176c4e94067900a245412d8889007221e40f68645049224a412640538a5e000c45e88bf13a211bc01e838300ce02ac1698075171a039c3a88233048e03e4029814b0e7a024419d83fd0d89019e1c1818902362744237803d053a0ab4157876f100a2ac448a812b111200e443c86e5034e1914124878b0d0e276403d82b910461d4202ec2a70ede11fc4ed8a7313a211bc55c8aaf090e00f41578253000a1cd438d873f120e052c22683b308020ff42878ab1102a0df4129800513b61cd4539876f054e11fc55c89d10296121c01e846f0e7e241c226850f102a0abc55883fd08020ecc19982c300d61bfc15789d108de0a743b782a71572276c39a873f120e052c2268ab1000a121c01e850f102a01741d982c307f62acc4f082ad0fa6019c12b89db028209342ed89d280cf1e3c1b882fd04ce09c40ef89a70d5a08ec03381dd0e150df64ec86ff10820bcc03543218b5e052c22641998ede0a9c1c1847f090e21cc29689d108de2ae401e825b111200e443c824d0c8a09244de868713ae01ec0cc853f05a2132418f41ed93b60df40f687d30dde25ec4f0406b80d60c82539ca7313a52ae645b88af0f512ace4ef814b0ab12abe454889f0f51175646d85d4954f376c6f28b4e9533052c56f4a9793b6256c4a84451853a1142011c14b0046007c00d846f0e79097e156825e9527276c2ed8886951f0e0c072483d8706026404a449b9aee20f46bc426b93c21f1c13542e185c21f1c24d41a3834606821dfc9d901f609142d541bf82960ea41df845b13b6219c0df4a8187060b3c1aa4325864a19d403d84d70d0d29be24b8bbe94cf276c041817f14de2c5a28ac51513b911ae4198bb688cf090411d8a66856700f415984f285cf209c173408d92161c24046441588ce11ac4f5427988de2ac413c841494fb26bc2094a6b966e276a3b3c8670ecd1ede1b589f48f431e843db86ab1a3915d661684968543277c588856b14fa27344e98c2d186e29ac04c880502010a6e5888574816f0a6c15080b694fb003c00b80b694eb0ab415780b6894312844ec48d993b61cd446c8860864f201431240b7851229d45a6408f811e02dc1934a75904e187241fcbbf15f220fc637486190c2276a535c1db03ae299e2d98b4c8a3b276428b884d0a3926ee02f870a835300dc4dd81a894bf107c0734a5585a22b32522cac113b51be61ad872516d1045e5e38227022d19b637c866d019d28ae4f08827078526c64ee8479136123d66288c668943278426482bd0941183647788f513d917fe688863117950e7e6828c4313a630b418686350c1a17fc1cf439d93c20af41ce4845908a1cf2201ccfd072a100a3dcca2b13a1100e6ed8d110c6234743dd87b887f70fec201451590761452521cb2d15c905f608d817c945704ac0d4816d0e192076094881d02da06a2514c3c313c11a562978694944706443d44a2193ba219c5ea446d93be11b4510458b93be0a9c2c54a21854e15ba4c8c7070ad226424d5c5ef16fd1c7e372871e91fb2784265853291bb2f9c4f048618dde29cc38247e1920e22ea3dccd33173d1dc6238844c83d712b40f5475d895a0af426684a28d7302944e6464f942a30b431a8b11135623f44e98b3106d118ce48286d48c13274c37a8770884b2aa426885f90c11107e319841f084a27ca324c2d512462732310c8dd0e050cc64ec80630661182e3d38487168d17fe3558bb88ae734645dc87b91a4d13ee616860b08ef2c445da42f793a22774097846f069a01c448a875c842f0e441ad41eb899211da0ddc68f03761a1a0b4c4d71302192204ec09d13bd03de05882f4813b2734482809d10ce25742f18739112605a41b887cd06da0dac07b85c10a061484291864f1076070453a416985aa273458340f78e7224142aa87e11076148c281409d81ee275c04e857f139902764e686430e72241407b89d7014a027400a82ad09f60dc4281852113a203dc4eb816103d5027607b89d70e7224142f1809d02d227440f585210eda140c3c587e10bce29d20f5c9dd08de28e412d85d9100a15c204ec739120a257404e85210eda140c3c587e113521ae204ec01305aa03dc4eb80a50e7224144ee87cf12ba28e440185d9073607ac17b884d0fc20d5c110876f08f6274410b89a90bfe010404e892a85ef277451c85d9073603dc4eb82f7118e274217bc95d13ba03dc51c87cf100617641cd81eb120a1dbc3f689a883d71ce448285e31126275c0f181eb13a215cc46385d110c21dbc31087e1086103de16a85e312ba192c37a8a21139a026458382f705ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1f34030821913ae02644ef89f70576176422d8383020a166c4e984b70bae1bd43f3897f12b108664ef85d9001a271c0aa822104b6201414581db016609244e986f100862742030c945127e1f3c3e682d5147209542d780610b5e28e42e1821913bd01861ab876f139a029411080610cfe277a030c52113be0554156824f001a0a2c144888d0436084c1178061134604144ee836f0a6e10c426481dd089a276c252841486af16bc51c87cf05aa27340528b2106ae0dc44fe852113be10c400689c713b50866115825502aa2d8410c82ad0511170e37a89d28b5f27443e68945127e1f3c4eb888d08660e0c4e6809914720b5441e86250eaa2c1c3b783710a42277c21889db0b5e1bd44e945af8dce1b5c101824913ba132404941ab93be272c0d545a79a22346448d40cd939a0ddc06644eb88e211bc275459d83c6170a277c3950f4214ec3e08d1d1a6613ba1acc36d053a0d622cdc76f0c4a2bec223458988e20b844e84587872225d2231c7010fad115e16889c0876b0b4456388a501550e7e3ab89d28407080c4ef4309848e131c1844373957a038c2318182868b276c08a8145068a1c640c14349822a060a188c37106b50b1e08c83c684072734030c06113b2029c0cf41ab8da2115c226419f870610e20ccc473061104164268ac91399018605389d300c2095c2a9819f020227341c182af08722b244e885b111620dc44ed819900c20e0c05389cd087235340d58101053a18c46888cfd020a195c0cf831109c218742c38b6d13d227445ad8bf3166a166c6828d191772355c4e9855312be2b241b882c7116237744ed80951b1a193437a89a903ca2b542918373076a080c6f2419983320b82101c829146101864e9864d12be041432b80a71b1a06ac08082d1070634443b7829d06b633f41b8863100c227342c4814d13a227a421c8b6d012a2d6c6a6828f09c21874101843109e226a46ee8ad517e62cd41b9859b1bca34142688d191772355c1da88290b1d080e4e98383014e040414e8061139a10e46a681ab0c62344467e8c2d0b122db4147877d013630ec5ad89e909c2125c082861d15f20e5468e8d331606310c32687830f0e1e6c3dd853b05a20d6c1b8876f029a1ccc4e88d8d17be0d2429b8043133e166c31a8c6f0eb60e7c4148d570ec635c46c38a110fba2aa426885f9070e2fcc09482e91bce386c55982028b1f1d8c50843b5966a0c340218c6e86e718c46888c2d051e1df404d8c3b13d2138424b861d15f20e5468e8d331606310c3c187870f361eec29d8b350b36341468c8bb91aae35c43ee8a3b1c3614dc0218ab318de37c418687f91bf620a470787630c06361c5548aa11c022ea2101ce010ffe0dca094c6c30145018605389d30202237c1c182d11306120c126825b0be2201409487c7040601842ed8495091e27441a082d90296055a101c983020a029c4e981ab02020a7409487c71ac633f4621864d185a1e0c3c388df049a120c1da8bdf0fde026c61d8c5118ce1e6c1c18d8d0cae276c6ee845b139a10e45888d4d0ad630dc30e8af9072a163c36f86c913a22ed470d8ab318de22840a581190405163e4e680a70202096c40285f109060ed432b89830b9e046c2e989d1014e0b441c1835b06de1c9422d83a300ea04040a581190ee2060c0d981b1036a09fc16c809104fa094438b825d107a167401c415784fa17ca094c8df049a274c24183b514ee1b0c051410593a601e426680a702020b441c182ad114a0d6c1b888df020a133452a8983074604a443b85f108b627440a585f28253029c08088a511be0b441c1835b157e27344e88a65017a0eb45d3410593b6018455f89cd0a8a1c94006836f0946041405e80e713a104165308ba702ae163c12689d1029a090453281290a6e07e4078867d020a1b422c7c553033e2b82030c9d30cae096c4dc85db100a2e9c4e686bf00c116160ab898c8a8b0dac10a453f8da21b12287c0310a89130646f824c89730b443df44b78e8e274a1fec96d16bd0fee4f087c7130a14fa1becd63143d0b8622d814b0cf909b63a489e084cb353c4ec87630ce107be4e688ab0b4d05465ef8a190b1d0426434873103de28d207ec1510236015c08a89d307f6241c278867d07fa054408d811506fa0fec4838057053a1ce43b882a70ede274c4b68017001e004c25b82ef109a0d2c132887f04da12e426082e10f8e042407e44c1939a0f841b785bd10ce03f455644b7959227321fec0fb103e1f1c1e140fd896e03f424c43fb93a625b439c8a4486fb046c08a89d312da005c009873910262912196ca230f3d0c962aa8699106616120d0c79f0f5200f42f381a10492242a190c63d0e0e216a17ec8d314910be63d88b4a85d72784168872684e3135c26486e884cf274455e814b14b907b64f08643013a20020efc017001e004c4f085b1145507761d784a283331c544ec40f993c21f543fb40b3802a004c05940ab855a2014455805f0a21019e4c48b0080a70dc450289cc80831b94377403993a2052c01c89d108b6164201cc76f054e0a7423f80ab13a211bc55c8aaf090e00f415682af13b6014c01c876f054e11fc2438aaf1572014c0204039900a2ac448a825b025621e40d3824901f2019c01e887904922744237812b034e096c4ed88bf0dca171438289d90e5e26f412689d700721954343807b0ace) (q (ReplayFast.packedGroup 6 0x14043dd8495133e0e0c6c68d6304aa054461c8b29107e0e542fb87bd169235bc3ee8773155217e402d851f139a026421c8a470c4a0c9c6a688a5006601d44e98c2d1886248431b864d004615b202dc631054233f46828d1917722db4147856b17be1fbc04d8c3d133e1db40a88c39165220fc1ca85f71692002c3c285010f761ef46b18d6f0fba386c082814b070614dc2238ab3089a054c4528471103e023c17789cd058e03da00bca3900b6001c4ef81390f8e011c030894305aa005c4e6405b8a6e111c559880513ba2ebc2f88156802f052c1c18099148e189419389e5005e054c03a80c10c6e06bc041818702360d02009c0a918de277c02387c7000e0e0c0cc806f0296267c3248d1100c22f7c3f7809b00162db4147856b187a1e1449b8943128a24fc6c68d6315221f3c16a814504b6005c1de8a39017633f4318810513fa14040a887bb18722ca45df83951a3a34cc3de8149139a2d6c04c824f13d210e41f78a4706de35345818d6f0fba386c0708013029e00bc5fa8bf30636341468c8bb90ee62aa42fc811308b610f44ed8ddb103a016c3dc8adb188637c404f868a8027386c3188cfd17be1fbc04d8b6d051e15ac61e8c3916522efc1ca8d1d1a663534581800b0f0a14043dd87bd1ac635bc3ee8099020a0ef400b800f0026052c1c185371566113423880f7022a26344e5819d06e5052631289cc828b001c4ef813905aa05140a98ba7017a27320a2c2d5070618944e641139c362f7c3f7809b16da0a3c2b58c3d18722ca45df800b0f0a14041de814b1ac62acc2268b7b010611a44e98c2d178e1efc3268c4309dd03de6f889dd1a9a30e43188cfd1ac6276c6ed87390b422d4c51d878f0ff21ec423f859f1b0a2aa45508dff1c26181c25781c91732180c7078dfb1bca13446c08d6b1aae2ee468c8d0515ce274c59d88fb07ad0386101814d13ba14dc55940bb88c21f62054c9df01ee0ab415782ed139901be4eb80a90422076433c405b870617ec0188145029217b2025c06f00960382023c9df00b6275c1248943128a24fc0238315040602ec49f805b128a092402382d507060c5405383110226116c29b89db029a28e40e1839e822724fc02d89450492011c4eb83150406277455989d081770d044ee8ab313a1027e4e28828808f016c124800700c2250c4a2893f05aa27440a58047092a041404f811b038a28e40af814f0dd614dc1158b0f0899027e24a814b1402275c1a08ab3089a111c4ee819b0326080c52c89d3045629444e68185160e015c089404793a2052c4a1809f0682011c1dd82ad088d011e49f89450492016c4eb89d11286027c1a08ab313ba080c375822b1be2001c3248d1100c22f7c3f7809b16da0a3c2b58c3d176a30e4594824117222be46378ae7149a3474005878506c61e8470d8d8d0f8e358c16a80bb19fa18c46828d331a321ef45dc8b491ade1f743b98aa90bf205540078047061a04545b389db1bb616843454155800e274416a8139178a054c5d380bd1399044e05f815281771f64197409f80b627441248061128a24fc3e382d50236071451c825502be053c375822b008e041429b404782960e0c0c28193089a112424683bd0b622e9c03a80470815016e11d89d0800f001c4a1805b13ba27444ef83af08de2acc170834113b6176c4e9405b800e27744ef821900c224dc4a18945127e2a443e787cd1472016c0a789d1156614dc082405b93be27f412a8abf16ee14ac4e689d3005e2fd4219815503761af44e889df02aa02944ee83af08de226c55986a505c2245c1a08907055a276c08d886d0512061c451821b0316139a003c9d3139a0264548893f04320b543e687cf0f8e25144a1893700c2027c51c89d113be06b44e685cb00b6276c11781130012052c4fe873912a202ec4ed8007044e2dec0d8802f0a6a171c27685e9120613dc3c740bb956600343b880bb089a11a42398447055a14c412a824f13460dc41b782bb13d60a2414188e9042619aa15dc9eb050609fc10984a302062b2c243827d15390a2e55e8182845f1bdc4258a9e842711fc27b84b10aaa2dd202dc9d3185a0b543e78a910f8e24fc4a2894300c2086404f8a3913a206b44e689df029604640068447055a080c3838821133a084c26688a5075a2014455805b00ee094404883828427193410c870705aa1f3c54887c7127e25144a1893700c2027c51c89d113be06b44e685cb19fa2f7c3f7809b00162c442b58c3d0f0a125c3cd8c3702960034226847308d211946198ab3022627f43b88bdb0c62344470d8d8d1ac6310c2d9881f136e0c845f2858d15f2091460f851f0f1e1f8c1c58bb51a9a029463784ee835b277c230890708b627f410989db0e721bbc46b89510012274c37b86f30359084e4e68a25040606ec0a78537020906ee5fa873b105a084a089c9df08ae273204fc2d50f8e25144a1893700c2086411789cd0e0e17c4272807b13be096c08989d1013e0d0422d81c513b61d5c4e9409f93be00340a5845703761564223844d038e1dc42f983a50afa2014234881f183e0e0c13e87b1013e09141c58217063e093c53f836f16f609fa117c9df04b6086410189371286251449f87c70e0e17c44e689d10296226c18a81c5001a0d042f9844704fa201452983828433277c4eb8b6113ae055414589cc80c3273449f89450f9e) (ReplayFast.packedGroup 6 0x160a057c9df100a271a03ec0ef00f901be15c82cf05a60b5416889e113be0a9c4e9864313b203744ee806f122a11d40aa81bf0a9e0b5416882b913b227844ed895b0e720b3c35682a3071a277c29e89fb029602bc3a687c5162a080428188d30a4a094a06ec9df054e20040c589da81b3037406c41ef83de262c5f9829a8347068c4e842ed93a6197c326417d845605f2173c29d13bd0b8646d883b07a215540ae42d9933e2eea155c99f173507de4e98c2d0c9a20320fac90512c906ee4ad800714e1068640a8bb1102a0cd419d8abc82bb27644b68710825b2974043833f10290136413804c8207355c0fc407b93be219c0fa807b1212275a03dc9df03ea0ab4157886713c204b403d83a902ba132417582d113a211bc1c181af01221d44081814b1566117c043415d93be07d414e82a70ede04b443389e1115e2a541d489d108de15844e9814b033a25ec0fb89df13a2219c4f0814b058a219c4f089df03ea05744e98645025a27440dd8561054e22dc3b788af08de22e445983a9139a02641b5888303421e7c01c8405007a228439385a30492129c255837b0af507de4ec873912da0be44a58a8882bb04b44e881bb13be07d415388b70ede22bc43389e108de0ab403d88b9075207dc24c840502ba07dc4e889df0296277c0fa829d0e72219c4f0849d082e04b42b082a70ede22bc54a897b060e0be41ef8a891296274a0aec9d913a618f4155815d122a1ab44dd89cc855706841c88975139907de4e889df03ea219c4f082af07520b141f289d901fa22220ddc9df03ea0ab4157886713c20ea426588a5037626fc24f88dd11122bf44ec841702360fac4bd8ac283eb0ea435289d082b707d40fb878c81b30aac06c8398825b219c4f0812d020202644e6412d93be219c4f082e707520ab415782d9089a241c0ad84cb104e04b446e415b90ce27841d482e705b21134483815b13ae22dc45c88b3115e0b8445c815b13ae22cc34489df10ce27844e986990d2e00e41c8897513990b864ec873913a61a244ef829d055e0ab43b78a070d321a5c2f382ed00721e441f286ad07150b664ef814b13a1056e4ef886702b504b647e812d093e276408d83dd082e2b0a0adc0b102b627820fccddb0ec6361c50882e0809b090452d804c812304ac20382d9047d021e4e88a5d04ce0cd419b8814809b13244e8812f00f22a2c0fc8091009a021a176c24913a2277c43c815d0a3600f42f387a485c32aa417042e793be11bc4e842e19542134455340e386ca038a134c9d70406195c18a4237989a1fa2112c2690499088e4cd8237044a088c11c85190ecd01160228bcc83b7076c4c58bf317f90b1e16389de813f1e0c04f42c7813227da054c21904361e1403080a8857719b44e9415981060562159cd3516050ac669a8b48851f34d43de42839a662d2213cca4d0f41096e5268d1e845f0e543d0400b8606002a04dc09b1875086e04d8c3c8433026c0054213942a18d2108ca15187107be588860483d72c443be41db851e18120e4c81d13a10496482812481570ae40554015802a09e20e2c07705ed021e04389d0838700540f741bb85ce2782098c1310fe906be1c78308835b0ff44ec419d85c2277a059c1db0165066e43585d483172a644ef4187878627820c2c84713c1060615e81ea82bf0b444b141578d3e276a0aac44313bd029e053849282a3171c4ed414d8ac20c920a4c4710565008e01189d0828b11c415841398ed62172037c44b13bd011e3208994806731bc588877d013613840238af7177e00cc03741258bc620ec39c896d112500a614e80288227219c254403397e627445b689e91669004e6378bf30606310c0098b1115ee138401940f797e60c0c152804718de2bdc5df847700dd03861c18a3e817728e4254409f8f0a027a054cbbf15ed027e5378af6806700cc5df4083851e1df2037cc3d18722ca2030cc430c9a23d202dc63d024a18442eb83c4808f002c61e8784806730f46288992802f2db44f481588027310c00587870f0a19346178c3a800f27441c182d50066001c3e389df05aa018400984c7097a1234266804700de24fc548894314861f6c5b6828f0ad62f7c3f7809b187a310c6288993091e19246888937002e2732019c6251399005e15782ad0ede386c3188bdf0fde026c0058b6d051e15ac61e878519fa1e6c3dd814b070636346b18099049e0bb421c83ef06de31bc6a68abd177e14ec1ca8d1d1a662c0c6b787dd002e0dbc0a5845b0356060c078811502a5005e00b82270a7d005e4ed8739020a005c4838528802f27a4082828f0ad62f7c3b8818116b600bc50a80f68027004c24a87db000e1f1c4ef810500261254054814b0c9234440238061126e250c49f8a9105aa005c70d806117be1fbc04d800b000e2db4147856b187a1e140548c6f19fa14043e389df020a19243188013008e0e0c0cc806f0296267c6888943128a24fc6c68d6315220b5412d805703aa28e44e98c2d188603840a889cd0c9a30dc24b809908720fbc52384e906de35340198d4d13a614144e68057020a1254637814b0706053c017851f08821b9c18a8113030e1bdc3848341120e116c1e5866911a2276c1fe873912a21a02019c5371566060c277833d1029005e09c80171c3618c41508cfd1a0a34645dc8bdf0fde026c0058b6d051e15ac61e878518de))) (q (q (ReplayFast.packedGroup 6 0x5de4e6817712e6344402f89dd0c7a057c6c68d630c62050439c896d1be22d6c0f5899f029606dc6a6828b139a017c0a08177036e052c4b986310c7a310c4ee83210a621c1c5f983150746116c5f18589038e23ca18ac1eb133e2fec5dd821b13ba20ec4e689731a22363410c864d0f0e16846f88ddb09e213a45ef8e1b0b960a6c67e8ba1051a39245e4809718dd0a2e5b6801713d202643b283831592041404b8725177633f43c0836f18de086c05480610f760c5429d8b0d17ee35bc3ee82cf0746116c5f189cb0b120b84145860913520494506885e85172f442fe84c705150cd63c0878e8613217c09242e193ba001c433898f16550a2e1f5828a859f33f46888c430b42376c2788a3b17be1fe41088a571a0a34645dc8add15522a846ff8e130576383c6fd8de509a20c245b38bf313890a3600383370a5209320dbc9dd0c7a057c1b583ee831b0e8c2c441778282017c4ee8b5b03d6273401e810917e62fec0db8d4d03ba2db435082d9093e05dc0c8818d180e0a34154849309b6248a146c63116b607ac5f98bfb05b2086c5948219188619343c389cd062a0d8c68887bb0a7602644f4863b13ba16846f8814b0a4a025c6378a5718322fdc3e1828d0746116c4ee874f0e7216240e38b7f0f5204cc1c88ad306b20bcc029887e851b36346218b5b139a376c2788a3b17be1fe44e28d070b4e355c6b88d8515522a846ff8e130576383c6fd8de509a20b3c132417796b6273402f8bf313ba050408481dd0d422db40db81771a9a18c46888b5b03d62fcc5fd82d90436273424f8b290432310c3268787062a0d8c3dd853b0c76267c04b8c6f14ae30645fb87c305c20e8c0068e4905190b8631d8d4d0c6234445ad81eb17e62fec16c821b139a127c5948219188619343c3831506c61eec29d809718de295c60c8bf70f86052c4cf8d8d0132079c724828d0b122dfc0998ad3005233f46168d0517361d6c2b98b671aae1d8c6b88d87155217e470d8b8a859f27dc5b342bb8c2a12bc2098318851b36344e689e91a9a2fcc4ee863b18862d6c6ed84f114762f7c4e28d070b4e355c6b88d851552386c59e41e793ba1d3c39c896d000e219c1708931008214520eec63d10220aca0dbc36b042905de0a589890c7a00f423a879902ee05d437f417789c2183c12481b7081505d631e85610d320b3a0a0c9cd13b20dac10a40d7939a02641b583bd0b62070c06b828c821f27341b5856f0cfa0ab40b7816d02e2043c1d04123920e1562035cb5b139a27a4621864e80bf01ac39c89df08de05545598907075e113c3b7819d00be25b44e686b5000e14a4067880305fa0412067c141020a1e22048c1910669017e02f812280d727640ba805f807a0b14035863d13be2acc4e6852508de0ebc22782ad019e052c264805f070602440d3417593b2048e4ef89cd058a2acc22f814b08de0ebc01e817503ba14cc04c84770e4a079a067c9cd06d605b40b8816f02ed017e4ef82c503ba129c23783af089e0ab4559845f08aa052c4e6836b013211dc4f980cf00c6017c1b9812b0e1a048c056811b057609420bbc889074105d64ef846f075e113c1568ab308be11540a589cd06d612ec262809913e6033c02f837302561c340ba81770ed114d62a98267105e2eaa133c5530f921c3a0c7c2a7031d079e2538aed04ce15ec09581e7051a2332294c9d90aa62eb2186c14b0619149615788348a3704dc09f8b588a332aa45508759124a13444d086588a1f277c0a584428a1327844c08ae289df277c0a58a3c8893112c22444eb8b62201441a44e993b621ac5494361807a04cc0d342ed86d622ac153836083d32c9417641d383d2074c39044e5875a201421e44e19312228225ec23b02960b144f789e5055a303a25bc949121512c601e8133145912ae0ce858913ba120c2ce84ea894b11c423a87a8894311c4595449f933e2e8207ec0fd021d127615388848933241c22d848d0212276a0e5c1cb0be217ca249c2a70731123e3bf838b0f5102de5868c19016e33f2246c9db0e7227c223bc4c50712289a12dcd0504b50ace29883c084b7096c159445793be21e455888050d491146452875c85e31fe4178444b8f9e2c72224c4830d5d111e4ec8d4f0f29110e4ef83af0c3511064718252887b277c1d189c28863278426483af0e4d10564f088670309104e5cc8e1b0c05102e0a58508880f1c243808b70880b274c31e869d0ce505f64ee84c9076e104a00ec9d312da036c4d2817d0cdd006e00e801b078e026428741bb90ce06ec3da43fd8b72001c4a943dd9ade0bc655182f08797131425d89ea878b0e0c5b943c388b604621d2c6d913c10e7e13f86748733277c23a844e872b18cc4ed40cd80ca03321c7c41712da2574250438d8dee1bcc2a0437b87062faa1b9c805123d0db6032897086af241c2c8400f801e209c087433b8c8a0a2441389d70e0e26da19bc33711be27640cf89cc866f02644e6433583121e32020c58900810cbe14e836d13e909962c78264864b0ea4433832b1366277a035c41700d50c7e2378ae886370a74403431593d2056416c8bbf107e025c63743119c0e23dc704430d88c21142184cd6314350a3e4e78307051d0ace5fb82b3060f1aac68c43039476249c4928d6314062a8217bc2a708ea255a177c4cd05a20c8a167c68d14d21a2206ec9df100a) (ReplayFast.packedGroup 6 0xc8438389df0c8a10f41d185890ede06744798c1f09ae27541f486f5103d02262b1824c808b277c0a58029011215a4531870713be017c3228583008a0c842898038808b34442218cfd13be07ac0148bf317f6293c02f858314ea341468c864d036602dc3188bb90562086c2ba821918861e1c1b18279051e01144ec8d8d058a27341b58df3011211bc1d7852f0e0e386c32284c902161c1c322848905b60cc40998361015a2052085ce49073a376c0cd8446808b017c32280290e0e14bc4ef846f0b06066c044863b08861ce46f982ad055e0a2463781eb0c9a2fcc5fd8a4f0366086c2ba821918861e1c1b18a7504f2156468880b70ede0ebc6c68e1b007a13240858e4905d601141ef8dda808b344467e8d051a3218c45dc82b1051e1f0c616864d139a0c0c0bb8d711a9a35641b58b670eb62fcc4cf804517362f7c14d408993be052c2648d6313be0ebc32681eb00522fcc5fd8a4f0436017c2ba821918861e1c0d9836314c614bc6888d8d1c36160c2218559055e0ab453a80b719fa341413c8631051e34645dc82b11ade1f743b98aa90bf20494190807b107600e419d82eb011206da092cd11088633f44ef81eb00522fcc5fd8a4f00be160c53a8d051a3219340d980b70c622ee4158821b0aea0864621878706c609e41478d631ade1f743b98d8d155217e415682af051231bc3b7855908de14bc3838e1b0c8a37cc0928df3099211bc1d7852f0e0e1ce40858e4905d60f7c6ed819b03ed04961be84d1070e37fc3ff845b1bb637946fd8e150c0e12bc18c8b990c06066c707410b899211bc1d785310a5e1c1c085825d028e0542085c96d120e001c2b1880308b629ac4698141049901562b78b150ae20ea446c404582e605ec0bc81a7008a0152067c64d18862e846268737185a2e6a014c9cd005200f4070407f9c36277c7248557080500a64ef805f139a00a423a8923054e12440c84029939a02640d1803d139a277c292899f00fe27742d0805f005218c45ad81eb002e0b6410d806104321e1441f836319fa08bc6888b0d139e02646c6864d188619140fc863b17e61a8424f81fd1a0a34645dc82b1019e277408489890e9e277c0a584950406011c085852d049a12640e589b882172774433800703ce161c09240cf9c92042c6a684bd12ea2b1c63783910ede076461680cf1ab107e64ef89cd0e7225b401e8525133e01fc6f889dd00be00a43188b5b03d62db400b82d90436018410c8785107e0d8c67e822f1a222c344e780991b1a27a46b1819f15920b441c18101020a35341b78781055a2fdc1448d6f18de1f7405982cf074616240ce846908e6038c517898305c1068e0cf89d883232bf42b7410b8c62344467e8b0d139e341468c8bb905621f0c4cf8df11c36355c0bb8d711bb6361416b8aa9051217e46168c6f1716033e5cd81a2816706443d1407f939a02641058d11139a017c0148cfd13be2d6c0f5801705b20ebc3528a751a0a346410d8061107e2c343188bb9056211bc0ce8ddb1566052c4ff8123016631bc23b82190f0a0d8c11789cf013236346218e1b021618ec3e18a3b033e273439c809112da30b432689e916da2d6c6a68d571ae207e439c896d000e033c082807e83f339240fc8b670eb6084c5ef86f50bc604144f389c882171ce44b68ddb08aa117c04c8d8d007a358c0cf8ac90706033c0828d6f1a9a038c3ee87731aae042c51d8aa91ad62f1c5508d8109a22a9c724800700fd082e0cf89d880ff14a440182fc805302644ef8029053a01fc59141d99c92386c0ec877a83fb267c6218c4d0c9a1cdc6168b9a83b30af44ef814b13ba26243a783a308b6155c2268771063a0c5c2528b7f141617bc12486b28167277c0ec820b02c208ec05980dc838313842d180d480c7276455e8aed102a018c1a382fa836f39244ec837d09a20e1c3b0839d154d06ce10d8575107d06964b689a1142e0f4434841a38eb62d9a0cdcb83142e06cc1b0815082ef14ec12d87c314760afa0b4cdf31aae2b746b585188143264405041478266051c1b041518d3207f20a0c72b04a504963a78989105620ec59585770f2e17bc351401d8aaa0072088c0691029043e23780d7875e0c3202fc9df007a05dc02f852f01c2273202fc1770282017c4e6803d12e6043c02f89dd139a05040bb89730e9e00f42928111007a2734292805f13ba05040bb80d6822305441d183ab08ca05a425f858915ae04cc12080990962068c39281b10da1043e6b180e10a622fcc4e680e113ba049416889cd021e0eec1de80ab0f6d043e1fc84f1139a14940a58187000e044408781a4824b066c1d18b1f000e219c09287df036d049609281b6833735340f5821917f6267c5dd821b0f0a273444d8c6f02960b446c6873912da27742788bdf05362e845948bbf06c6066c1d483bb077a00342de832f1c92167c70d840283371ce44b681870c7a001c1018867066e2a5c11181890aaa20e43e2870f049a212c0e086810bb6066a0dbc1110339066e3798676831316f441d847f1176010447385b682a327744e6803d01c204243a7873912da14c42b282b310be261c2ed819b09d22544481815107a220ec2aa855f0b821dd43bf8acb122216d42f486b11271035e4e6897501320b3406b80fd119905de0a0873900be27744e6863d02ee06440c4810502be02643b283830669)) (q (ReplayFast.packedGroup 6 0x11e44d881af076e05f41518081020e26bc15a807d056e08cc54241258cc61a3208ec2d105aa1b32089c7cf0ac5042e1c6866082071bcc519408f811e205207cc90513ba07d4276841b07362ad206cc2f301320e0c0cf831b064e0d5414889d904ae1dbc50688028117017c0a589de80bf00f402f89cd01c2000429785310116036407c89d90a8903e64f08a390bb627844ee886712ba00a44c185f1143a274c32986990be2174436085ce81b300f402f89df134d022e00089e112ba022c01e805f13be269a045c9dd011502de3188bf68123277c4ae864b0ac61ce4401815704e20e6c2c883d3081e1034099827d050a04c4126405f80be00044f0864b139a024402f837f139a0aa423c89df054e124c2a7839305e60d52048c9dd02be27044ef405f939a017c4ec836b0429022e08989e080bf022c70d89df1b1a07ac02f8bf317f6293c10d80610a6214bc688899f0e0e0864621864d0f0e00044f0864b1c8e273405b87c7125e24ec04e8a391ac6245c5ef8a1705362e8462687e906c6024467e80a30d4e2c3436386c118de26e452b89dd1be607ec0228dda816f277c4e687390116386c6c681eb00be2fcc5fd8a4f04360184298852f1a22267c3838219188619343c3800113c225743258e471002158c4ee8df3100611bc02280b307f6066c6ed8cfd0c62055c3cd8bdf01460a6c3638ba1062502460aa80b30941022e4ef8d8d03d6017c5f98bfb149e086c03085310a5e1c1c621800113c2192c4e6802913ba11bc059819b01160dac15c8b06811707ac10c864d0f0e33f43cd8d110c621eec01489dd008a376c23780911ac637cc70d8bf317f6293c10d899f1c8e3534045853b17be0a6c5d08c4d172a1fa46378b0d17ee35bc3ee8a3b124a2a845548d8506860cf442240b388c20a744fb839313c5017e02f89cd00de248c4ef405f939a02640cf805e8123278432580f90845022e4ec81ed13ba11bc39c89e1013a178c37a895d0c9616042ca83a5055a0abc33e82570aa608fc0ae8bab0256080420783d30729017e6c68d11000227844ae864b1c8e00f44ec8d4d13be1ce402f8aab0c7626141fd89dd1be60ea40df832508de1dbc67e867d02ea18c44838091142e042a02fc9d9139a00044ef87391c3635346c6899f013234445ad81eb002e293c10d806113d22db410c8c430c9a1e1c4f0895d0c96391c6b1838313ee33f4318879b0f7614ec05b811d016e35345ad81eb0432310c3268787139a005c527821b00c200044ec89df013227dc67e879b1a2218c43dd853b0706358c39c8e1b1b1a267c4f48b6d13c225743258e47008a376c02f8867095207b42de815f05ea2f7c148876f042202cc5f980a3189a167c32e86c70fd21f0439b8c6f1476341412d89c50ae635bc414810280bf00044ec86311ac635346888e47008a376c5ad81eb0432310c3268787139a005c527821b00c2277c04c89f719fa1e6c3dd853b0706025439c803d0a4a386c6c6899f17e61a845d08c4d0fd22c345fb8d6f0fba28ec02f89df08de0e0c29282d305e62ac422b854f0256022c22682470696069c207845f01b2205202fc62505221dbc059805f02d104764ee8867095207b40af82f517be0a443b7821101662fcc0518c4d0cba1aec36387e90e6e26dc6378d0504b6167c4e285731ade1f044148add16a9042e5ad81eb0432310c3268787139a005c527821b00c21e6c3dd853b008a376c4ef85251c36267c5f986a1174231343f48b0d17ee1f0c51d892515422aa46c28d711aae0e0c02f40b7939a00044ec89df013227dc3188cfd007a35346c68d111c8e00a44ee8df3008a2d6c0f58219188619343c389cd002e293c10d80610f361eec29d838313be149470d899f17e61a845d08c4d0fd22c345fb896900bf2ee468c8d0508ce2e3422b404593be11bc1cd819c805327844c184148003273402f804503ae075459389df029600f402f8029008a14bc2988bf300ba00044ef88a513b20b144e6836b111d00060f58c2d013607446378bfb149e027c24b883f1a2207540eb89df139a18c43dd800113be27341e48b2309220eec197400199fa2c342758d1119fa19144ee80890542341468c863117720ac44e7873912da16846f88e1b13be00040eb84e513bd00066ed80b70276167c3e188a50a4a10244138a450002176c12683c1157e04746b180071ade36347248302816f1ce44b685a11c36277c41d84e90312219c4348e4907823634085408992da1bd42f18609037a0c2203fc2a10786045c68285f480bb277c0a5804500be07540eb80dc808b277c4e6897313be052c014804513ba19340f58bf317f6293c10d805f0432310c3c381b314c614c429789cd00fe017408481dc80bb276416289cd06d6191438389dd13122f942b4885909c220443a783211076163439a82c100ba202c09c8abf049a232403286650cce0bec28586d5090a239c0a3407f93ba0c84297883b0aea0d8c5318d8d0e0e386c4ef86451ac60b4403f82d113ba0c84297883b0b4237c453185311a22363470d80b713ba001c19b8301011102de72485cb19fa08bc58680b7021501fe4ec8d4f0a96049472485cb00fe100c26b848b090222845f2858d0e8a01740a041478dca307a0a0c2ff07c619f40e384a4824b277424a895d10ce260c595877108b61f82085cddb09e20a841f840b792da) (ReplayFast.packedGroup 6 0x5c527821b1792127c5f986a080bb273400883830c4a1dbc04c829113ba012c02d81b31a9a31bc3268c4316da020c10c878719fa14044ec84ef0c6234443dd853b0c9603746c68df11ac62fcc5fd82d9043601845df8b0d17ee35bc3e88b5b0d42127c52b8d050bfe013c55485f90ff2017450d8b670eb630b409e405d89a20e1c6ff8e130576383c6fd8de51bba2834146404b802227340d984ef13ba192c06e8d8d18de37c402582d505a2391c5b6808317be076c10d899f13b2386c3268c4304321e1c67e8501100237744bc8a191741012e6b189cd03663534637864d18862db404182190f0e33f428084ef0c6234443dd853b17be076c10d8061177e2c345fb8d6f0fa2267c70d8d8d13d201744e68011160e0dbc04c838313be093c6b181b31a9a31bc3268c4316da020c10c878719fa14044ec84ef0c6234443dd853b17be076c10d8061177e2c345fb8d6f0fa2052c1e1845b13ba192c06e8d8d13d237c41d1819d08d211cc40f81171b0a2d6c55482110bf2295c3fc8d050bfe355c6b58d8109a20e1c6ff8e130576383c6fd8de51bba0fb40c18193009501767238b5b0422295c682813916ce2fcc4e240158c96260c4af83fd10ea1bd410180071122043448984830aa624642ad851b0cf61fb430f86768023017c055818713b20e744ed85e313be278415e8431082e01744a384c9139a0ed445589db025e00441a6801500f618820c3c05f13be01744f080ab05a2251c4aa818713be2784055805d05a225544a38431025e13240628373002200541ea8258830f13c41a6837280bb0174055850f13c101764f082d1139a01744ec81b280bb31bc4f080ab0992277c1d78c2d0862105c31e805f0dea39244e68025027e198402e8045015501764ed8ddb09e2178c39c805d1be6174437e839516b61a6c0c381af0ede1a920d7c739120a11fc3f6847b04a6228c0f988ed0c1608742f441879a2233f40f5809b00c22efc5868739120a193462187830f0e14042d687bb1ac6005c0828a4f0a0630dc2918e1b1b1a295c50b81fa815702ac4f085cb139904f635082aa8273358c2ff804f181503761c18099012a381c7048b8715aa10d421b807d0d3204e412483668157273405581b313b102ae4ef814b13ba017c37a89e1139a13c408283a308b6071c56482d108ca0d9451780ab0c5e1134202846908e61b444f985de815704fc31e86f50fda04d409e85550d322724504862d11c1017e4ef89e100be11bc06b89e100be277c0a580ab05a2077c4aa80dc818b27844528b1e815733f44ef89e100be0ebc5ef87ef043231bc621864d0f0e14040628d110c621eec0c38ddb1b1a1ad461682a10136341403085ff177e2c344e7804f00420d7455481b7030e376c67e89e113be017c1d786b50542341406285ff1a2231bc5ef87ef185a026c0308bbf161a013c6b1801f1ade18c410c8c430c9a1e1c28087bb139e00841ae81af0296048c4ff89cd1c3636346ed89db1c9227846b181050132150c0cf80ab1a9a05a20dbce1b036d06f60248146835f27340d789d9036702640cf41af818a18c46378cfd17be1fbc10c8c430c9a1e1c2808d110f762db40ed821b00c22efc58689cf13c2017c4ef814b030e276c0918ddb13fe0ebc72489cd1ac61ce408285430f221ecc02489210f82363456486b514760dac1508d4d1a0a17fc0278d57155235ac5508d8109a2386c553418780be277c0a586da818b277c4f08973139902ae4ed832100f6023a03fc03d09b901de3d987b100922cfa02fc05f13b227342a2406988be0dd202fc9e100be172c4e6405f80fe276c4ee89df029627844e682d1035e017c034876f0c4a0e0a034c9e105a206cc0ef89e112e60b4445282ad100a02ac0c388ab00ee01a41d4843f0a2203141b8835b0705031603289db0e7225b42de81ad018a11fc47d83d6818b276c39c8639090e0b441c8821705de031453341b38c4a0e0a0d7cc6f19fa2f7c3f782190c9a310c3c3850113ba27344ef89e112e6363403f89db0b42376c6f88e491c3607bc10d81f6822b2d6c108405593b61ce44b68b1500aa252c2d440c38c7a1c1c410407f80fe277c4f083a308b101fe4ef89e1029601fc58f88a5087901fe4ef89e1093a34443188c6f19fa2f7c3f782190c9a310c3c385010f760e8c1688a2f139a11940a583c308b639246b180990706386c33e883708d211cc6168117013601845df8b0d139e1f046c683ef08721c9437c8d4d157a2dec5fb8183018635bc08a807f174d069e0278b9c82ab277451d81550c622ee20ccc4d30331068e13b8948811f276c4b68b4510762192025c1b1032a09fc025808e809f358c027419b86fe0aa4582419187ce060a027c773003e35ba010cd630fa21f046b7854b1a9a096a00fc283060e0ac200cc021003e00644e68099009d02064ee84c905a20aa404041899a22341468c822f161a14ec6ed8d630c62249a05bc0b702f9051e6ed814713b505f66f989dd12d218c45dc41479706051a0b9c47f1632094a0aacdf11ac6355c3b98d6b15522a843b0892509a2381c7048d8111d610dc536415187062ada09fc6f5026e04fc23e414792420bc205bcd11183202da0a0cd11161a353c6b180b71a0a35bc68c8d85084a287c3188bb882770b4416a8b1c827302641bd4107879a0f6a040c9dd04f62ebc04c803b06fe)))) (q (q (ReplayFast.packedGroup 6 0xc36b816306ae04fc4d485ea805700ac4ec89cd036500ae4ef89cd001200ac1d98081005a391c0a586db014e31bc3268c4317be1fbc10c878719fa14046ed8e1b1b1a02ac6f989e507062ac4179807507ee381c0f7821b03ed020615482f3138100ae637864d18862f7c3f782190f0e277c4e68009002202040538cfd0a02124c3188d110f761a94157876f029611bc2268907005a391c36d8ddb13b6386c6c68999133602ac6f9864b1ac606cc1c180991a9a14ec0f7821b00c22efc5868bf71ade1f4451d808506e20a44179812b09ce00ac0fb8e0901b610a44fc836c805700ac01781470f621e2a016c00913be052c00886db139a029c01687070c9625ec2c1876f022d036e42488f1062225242f486f301b500b6637864d18862f7c3f782190f0e277c4e68009014e33f4280814b0db6376c70d8d8d015637cc4cf8b6d036627941c181db13b2086c0168e4702160ecc55882f300ea27041fb8e0712f228645d0410b939a06cc6a68c6f0c9a310c5ef87ef04321e1c4ef8009014e33f42808b6d03b6086c0308bbf045e14ec4ec802d1c8e02641c180950c6227a40a586db1bb6276c70d8d8d015637cc6b184931a222c345fb8d6f0fa228ec5ad821114ae25e46828adb0bfe000c0b4408193be00244e68081014f052c0594081939a02044ec81b2810331bc3268c4317be1fbc10c878719fa14040558df313be052c4cf8009002227344af8e1b0db60a9410d8061177e08bc08c8e470102353429d8bf305362e8452b8d0504b6029c1d4811d1b1a270408640a7810235346378bdf0fde0a9410d8061177e33f44cf800913be052c36d811917e60a6c5d08a5704b634143268c4304321e1c280822f0a76391c70d80ab1be6124c2ff8d8d12d1020608c8e4717be1fbc008864b01020a9410d800913be052c36d89db0e72376c70d895f18de193462182190f0e33f428080ab1be627341b582b902160ea41c983b3076216541fe84390f6e0bb43e687e30fd636341c0876f055e10fc05387ab0f620e342cb83511755029e31c8b7b074207dc11480a68217052c36d89db08de113435289070ede049c4ed873912be192c09287e312661e4408581e0824f044c4af864b030a1adc0f8887110061f8c219814f0a6d0496089864b0cb61d4c11a887108662afc0a78597071a1e2a08cc00913be052c36d808100221c1c32589cd12f6160c3b78117800e276c39c895f020a06cc46582fd1492145c49a85e1119e1fca040c02d1c8e277c004863118de19346218bdf0fde08643c38cfd0a022734008864b0156257c0408d110f762db40ed821b00c22efc58689cf02961b6c70d899f1b1a06cc6a68bf702fa34646828a5714322e82042c9db0e72150c3c887b3037900b61c189cd013202544ef800902961b6c4ed8739002202ac237800d09920b444bd89ff020a150c3c8802d0f66012408a826f024e17ac2738555010a08ac520411584a209d453e40818132052c153808105ea1602053c64b11e22a9413980a70b2e141437b84e2821b17fc4b440ab93be052c00489cd0166273405589d9036502ae008898313be052c004864b139a257c36d89db10ce06ec39c899b133216f454b804b021a057c48b8113138211fc46f80aa821b004400489df02961b6c4ed81bb10ce1ce454b8d8d1332266c70d8cfd17be1fbc4e68c6f1ac62db44f481db043601845df805d127e0b540d98e47138235346888631161a2fdc6b780a31bb6358c3268c430fde08643c38cfd0a02076c10d8061177e08bc29d87d114761bcc3158b5b1b0a08445548a571542341455385ff179d012e35d80a28013273400889dd0096002406e89d90365037602d811312de1302004c9cd13be2e0400489d9139a06ca004c9df0022192c4ee804b0e0e26dc4c189cd0226037400889dd0096277c0a58c6f133e192c38389b7139a116c08c8a6d09de04344ee804b064200443258707136e277c4e6814b09de260c2c6845b000e00342c4844d038e23cc60f8acb01f60914004800712be1c1c4c1864b036604142d280a3024a16aa004c8510a5e080c4c187070c9626dc2c680090226257c1fe82690b2e120c45a86f7029e0e5c34789490f1615341038546821b391c3268c4317be1fbc10c878719fa14044ee83210c961c1c4db85ad1a221eec70d8d8d1ac606cc6a6853b0f822fcc152829b04362e840308a57177e306468285ff034d03764ed886703761ce40af899b13322a5c4e088df0b1a02ae02f89b9049a27f455f85310a56121c27f8be510a21bcc38e89ec80bf1b04051404b939a277c5c089dd139a012c02f84f10366276202fc9cd00be06cc4ec405f96da020c5ef81db0436277402589db0b42376c637864d188608643c38cfd139a27a46f880110c96277c0dd8d8d1c36057c4e08d110c62017449f8e47022a2f2202ec9cd0022276c1c1864b02be18943b78b0706de277c4e081bb01320a44127886712ba1ce42de8a97036626644cd814b100215443e2808b05fa003460b847f0dca19f431c87a508d211cc5bd827d05960e7a025ccfd0c9a310c5b6808304321e1c4e6801113ba37c43258c6f1b1a386c06e84ef1a2218c4025815f05a23774723805e809727744e6801103662764025805d03da377472384ef0c62344432580dd1c36363467e864d18862db404182190f0e37c4637805f96b6) (q (ReplayFast.packedGroup 6 0xb4422d816d0e820ee423f8a4911560e2c3d3401d829627fc1688123036a06c41b5801d00d202e41c883790f4e018c210847f0e722352027c16b029611bc55a867d08be107a01ac34d09aa09ec14383b3033500ce4ed8045002500b61cd814b025e209c4da858502220f3a015c14b04622af41a7401f803e277c00989cd02961b6c27889d90365007e4e6801f13b20ae41b583ee803f00ac008802d0146277c4e680110c96000c009801f006611bc4cc87390296219c4ae86f30d82022c02783b30102237c01a872310c213a43a689070ede20141ec8bbc809f052c237867d0926241c43080359152227c29384f28067052c433812f09aa11bc070824100f205ac04c8383006a225c01983830766100421540338cfa00cc03c824101322a3c1c1816b02961354237867d08be115452f81ff04ea0c7a019c34108be046c52f815f0f7e06840a1402d803e00440dd402b808a004a00fc013008a276a00ec25f06d60ae41cd8451030207544fa4013939a0b1c00989d9139a1512009c0110026277406e89cd003a27640d9401d98de33f45ef87ef0432004400f802b0e722774016803303de086c3c285011a9a00744338a971c3626644cd8d8d133e358c5f980a305361bcc5d0862b16522efc2018e47000e0172019c9cd036500b64ef89cd138201ba00ec9cd005a004400f812913be004400f89cd002600ac00e402d93b206ca00ec9dd0296237c22d88670c96260c025811300be26e420e824d13fa2ddc115852b005e05fc1e6858914422cac48e801c8057273402b8011003e04a40168d4d0022277c0a5801f13b628f46378cfd17be1fbc10c89cd185a026c3c2850108b60f0c6ee8e1b1332266c6c6899f0026192c025805f083a08ac379899d16ae07bc61b8497177e00ac0f48bf3053500ae68886310f7614ec6b187c119fa34140198df11bf6344467e8d051a3217fc51d89dd1ac62c34004804f1ade2aa40aa8aa11c8e37fc00687ff135a071c15d802b1c1d015e4ec81b28043344467e8d051a3218c43dd853b1ac600240108d6f02a900ce2ff8b8e805b27340d9402b861e15244288694803f007c4ec82b9139a0dac1f7401f93ba007c00881ba803f273400f89d905720dac1f7401f98de33f45ef87ef0432004400982a504361e142808631005634443dd80571a9a14ec4ee89db005a112c0198bf310ee27f446f8abf13be0ea42c48e1b1c8e27340a583c31bba36344cf8df11ac6030c4ce829b16ae20c45d0801e80af277409d89cd06d60fba019c9dd13b61abc016c9dd0276277c22d814b000600444e684cd000e00341d68465087a067416b88a508e603ec45589cb0946093c55e81908057277409d89df1382273200dc07901de00c404c838301d5004e4e689df170200444e6809913be0e0c21c89d9000601e41208a8f01e6004c4ee84f1002a006c6ee81ec8037000c4e6801300f2006c070803d0482026454780f513be0e0c21c89d900221bb4015899b005a03cc4ee84f1002a391c3188cfd1a9a36346f88c6f1ac619345ad8079003602641c18095170e386c5b680830432265c688801705b2086c14c8c2d186d00b62dd849b1242148c3d8859880572db404189cd000601e41208099151e277c1c1843913b2277409d83ef16b6005c16c821b1a9a265c3188d1100661eec29d80110c96004c37a88df01e613c400a844b111a1b5c1bb8e47003602545c38e1b0dda36344f48df118de358c22481030e1214843b68bf309fa15e4315849f003f1f045948a3b177e1fe400483dc802b02641c1843913b203c41208ac905a20404006819906de02f445282ad00b224540d54013939a277c5c0801113ba0054325815f13be2734008800313ba00540158e4718de2db4041821917be076c10d878519fa140470d8099070610e44ec87391a9a025403c8241151e3634433895d029627a44cb8d6307de004c1aa8291018202fc3b78b5b04222ca45df84031aee35e42e6801e805702641c1843913b21ce404a807904822a3c433895d0296001c56484cd09720f5c16881050f022ce42a880c1017e0f0c00fcc1714cd00564ef89db08b627340a5800301c2279400982d305e61a4c3c980570cfa06540c14013848201e404c80f3151e052c1e183ef0f7e0dbc06080bf09862252004ccfd1a2218c43af4003800627644e6836b05720fba001c0110006044c01589df12be002432580dd12de004c2f1809d120a200c04881f509da09c40b3841b0736103c206813304fa04c44a64013801201144ed40038056277c004846f0022273404c8383002a178c482804509da0ea400989df139a00445c0802b002a178c4828009000607b402284ed07521ce44af83950dea11bc3b782af08f6036409584e7114623e40b2401386aa2a0457f856e8007004400180150e7200ac49e801302ad0056004804513b5004e02280088007277c4e68b810056277c0128d1118de2db40418bf317f60b6410d8061177e33f45868013045e18c44e789cd0022002400a81bb1be6386c5ad86a1093e295c68285ff003e00b40158015120a178c1c189cd013200444af86f505a204143c08003141a150c27689e71006154c5d5402d9c8e36340d98d4d008a25a200ac009008a276a001c00913be0e6c1c189cd01320254015801112be1bd4237864b09920b440828781002a106404981150492) (ReplayFast.packedGroup 6 0x9668280238bfe05da009c1d501f90046153818a800f310c32682368007277c00180070022004c4e680a50736276c1d789e10752055c39c89d908720e0a009c9df0006001c008801313b20ebc4f080230d8e028a011c9df000e00441d7801313b20e6c4ed802917be1fbc0f7821b0c9a273400183b301021ce46a6857f1b1a267c72383b108de0ea40b08bf31c360a6c5d08b29004a210c6218022804b278412a82af023e2c5453540239a2218c43f7821903de086c3c28cfd0f361eec29d829b174231343f4800902fa34646828737185a2e6a009c9cd0365004600189df139a277400989d9004613c40088007001a0ea435786c70145008e00889dd0026276401280dd07060094008800713be273400989d9000600344ee83a900461abc12a876d0dc61a4c309803d085d009600889dd13be000c003801313b2273400683a90d5e1b1c051402392be016c05d401383662732008c9df0006001c4f083bb139a284a003c0110006273411089df004a11bc05280070026008c0b0836b0c0203240bd844c8023000c4ef8043000e004c48280230bc61bd400889d909da06fc045876f0c26031a012c9cd002600444ee84f113b206ca011c00313be008c48488c68047000c4e680130022277427889d9014a10e41c1401393be000c0b0802313ba11bc19589df004627740018013069a273442182af0d49004e01189dd0006001c01388c70ede0e3c15c89d90e7200cc16a89df02c211bc01a801105a6201409584e70e822924226845f0696292c5ef864b19fa310c32689cd0fde07bc10d8061004a1c1c05282210476004c20f80cb019a00bc0ae878b02b61ec42c6838d03c9009e4ef8003000e2304688863117be1fbc10c8c430c9a1e1c67e81ef043601843cd87bb0022376c01189dd0066192c4e680250e0e06cc6a6853b13b21ce4237802702c200d46c68df31ac6054408b83711c8e30b43c88197186e1ecc62680490fd2248400487c11ade28ec70d8146804b1fbc10c87870f362d6c0f780a5118236346f9899f16da286411d8383012e27a44f281b3004a2e8403e8095051235346268adb1c8e30b43f482130e6e386c0c44035920e1132019c02313ba000c4ef89090d49008e0118003000e27340528383087227640dd86c7014500961568a808047000c4f089df02c208ec5b080b1055e0ab460789cc8023277c001801113ba058436d40118006009436386e1000e008c4ec89cd0d72277c4dc801113ee028c0f6828d020a1db45064011939a0042012c007004627640dd89cd0021008e4e681b28043114c234844c803f147c3c64007939a000c4ed86b9000e12d40e781cd015d006e4ed8261085a0fd2003c00713b2000c35c89cd033d004e2678684800f000c4ed89df02c20084009801f13be000c4ed86b9139a27dc37686f50036257c32581611306016c46f800706ae231c3b7813f135211fc3f6878b06e2212429089a3049a1fc4374855315a222bc44c89a50c4e068a010c6db13b9005e30c894e800f004c00189db0d72363400d801f139a277c4fb80dd188619345b6808304321e1c0d98d4d19fa009472389c7185a026c030879b16b6005c16c8c37189a1fa4003873717e604f200fc9df0006276c22d82f70d7227344fb8cfd188619345ef87ef04321e1c4cf801b1c8e36346ee80451c360e0c21c8d4d03de086c030879b185a30dc62687e900421cdc5cd8bf30535006e16889df0006276c35c816100360ab41578289139a093c2328c0f047a08b40d5401b93b6271c001401393b62734008c9df00061ae44f082d1049e05845b083ef055a0abc1b7861704da0a2410f84c70355001e6ee89db053a386c0104003800627644e68544800700444af8007003e000c00984d513be006c1d4839b13b6178c07c401b93be052c00380110dea007c001801308de273400d80450025006e4ed85e30cfa00ac1a0896f018d001e4e6800713b206ca003c9df139a000c009814b08de135400d812f000e0ecc03c838313ca10ac179827507de0c8c1b7812c803b06c41138bdc800f27340038011036635344ef8003002611bc00f84d506d22f7c3f78c2d013600cc39c804512ba2ad40a5867d120e1d0422f8035016618c46888cfd1bb6006c70d8d8d1332266c10c834d1be631bc6b182a50146008c00e82d1029604bc237838313ca013200ecc370de629b4723829911e20c44090801c8057135412080790132013c547401b84860a02003c01113be192c00980070b2a0b544e68003029604bc26a846f003601c40b58383160e0c8c1b7833f010d006e00889df0c96004c003859505aa052c00f8003025e135423789cd048201e400d838306521cf200ece071c121724213802a800f000c12080030026135400f89df025e11bc318814b006e0a04208834f038a06a45ec8b5704ba001c00e40278ede113a00ec9cd13be052c00980b319fa391c0d880f70006007c01a8d110f760a946c6834d1be611bc6378d631c36011433e8ddb08be05bc0b88c2d004e30dc58684fb139e197c3e08d0507e2050468c8aa5016e01446a6400793be052c0098003139a007c01a807f08de13541408a9b04fa04bc0568ab5002200cc4ae801d13b2001c4ef89cd0066000c009801112ba007c01a84d5156a04bc23780ad153609f4140814b00fe00744ec873913fe035c091834d0ab2))) (q (q (ReplayFast.packedGroup 6 0x4c1f283830c49003e00086a513b900063ed800b003a1ce44f2814b12da090404c80030ede0a9c452800f000204243a78013002e20141f2825700e60164032801113ca000c153801d0016003c00983e50e9e00043b787db09e2007c2c48a0d00a613ca008c011006a1b9424788a7077e20242e04011804e13cc2c4894b091a004401f8a28804f0e4442a8883017a0392007c2a7055a002c452876f0fb6007439c89e5029625b404c800313ba11bc09784cb12f60c1426c8623015a09f42a289310116009c001876f003a1f6c0a589dd12f6002c31e86f50bc6003c290897f0f15009e013824100ee2a1c3d380ed072221540364027804e1d042f28a4908fe0ee43d383e500a5009e1d5802c803f000c0848647120a1ce43b7847b0111003e4b689dd08de205c265812f120a1ce43b788a5055e0ab423d8305003e0b141f28931001e228c08385e4803f178c4b689dd099610ec06380f8803b15144ec401793ca052c1b58241059a0b142d8818f0052220c3a7879f114e13d43b888a503922012008c76d09be11fc00f400b803a002c00882a9029611d41538003002e009404c83850076009c001800b003a052c15380170b060092013c9dd131205d401386a900aa0a9c3c084db0731009e1548293077a0a52005c003002e0074005802593c22614135400b8132007400b8003005e06ec0008e49029600e46f8804919fa002c6c68bf30b4218ec3b7843d158e386c6ed84f1054a0092005c00b106615540d981050359002e001801d005e000401c80170e72012467e800b000600bc4c4874f029600740008039004e0e8c43e88810e3d009e6ed804919fa386c48282a517e637c400b81bb1c92168431d8d8d03660092005cd8d0c9a310c5f9800b0f0e37c4318899f037639242d08d110c7625b40f58bfb1776086c030879b0f76009c3a7836b058a25d444181450f4e11fc019894a804f353429d802709e211ec1d1883b0b1226ac544402797be0a6c5d08007004e002468285ff0082355c6b88e1b174a06346ed404196fe0be42f78172804b18c4688864d1886002c3c38bdf0fde086c030879b0f76267c6a6829b1742001c013802480731ce40a5874f013225b403d846f075e043c4ff897b00861e7c1c182f912ea00e449888330aaa1f2c1c581ac80730674047402f800600740d9802f1066155408281ac805f2774001863d003a25b439c814b12f6022c01c86f7005e1eb437983af08de11fc2f08041033a1b52020c6fb0e121832017c22b0296277408789ff01321e2c3c8802f06ee1a0c065855901e2052c4ee89ff13ca11bc23b83af0132115422f841f0796182c53d838b02560f9201cc01d12da18f401c801d12da18f44ea40398cc200744ee8739021e052c4ff897b08fe04143c840298ede0d7a00ec1b313b1005e00180170c7a00e4555801d054e248c15482df05ba136c2ae401d802e18f40018039155602640808003002e00e431e8aab000206cc00e804916b6042439c8d4d0e9e25b404c89e9131236343b782af1c36013427088ff006e1bfc24387a510a6213c487804f041a0e2c01484db15fa22744568040809f1e443c782090a3e1f5c0148567096501363188d110c9a310c0018bf300161e1c67e81eb17f6293c10d80610f361eec29d81090c7a2aac000863b0d961aec36987070d9e26e46378b6d0d42011c1268bbf093e184c0048a57133e2f7c05187c31a0a271472485ff16ce2bc2024c0030c7a1d94555401d8006005c01c863d155600040d98d4d013227a46c68765003a2d6c0018cfd0c7a2aac03d8d11000218ec62186cb0d761b4c38386cf137231bc5f98b6d008e020c5fd82d9043602a40308bbf001227f4112822f0c2614ec4cf8bdf01461f0c035865d138a3924682857316ce355c3b182651ae2361c05a84d104c60e1c70d8045154d0076080863d131223fc27080370dfe1ce43b7801d12fa214c427890f117e00a4481884b032d010e44f8040807306cc4ec40379312138435940338746067200ec98909c223fc01c40178006277400b82a7003a27644b6803313ba005c0a5858a806727840df83fa803b0a9c237863d000600741d7814b08d900764f0898512ba052c2b7839307520b24374401793ba11bc31e80030066005c4f08985003a2b8c1d480370ede113a01bc08b10de0ea40018739133225744c2809908de18f40a58045089a00d40d980370bc21a5c36a88ef03c6233c04686cb00961b3c133888b129900de00187c7126221c443787391332266c4ae863d08fe29243c5897d109200bc01b8003121a147c1268129008d00de12983d10e861c6c28e820510f608ac4a48672803b06cc4ec4017806600dc39c896d13ba2acc22f845508de0ebc0ce814b13fe25ec4f284770132000c04581b3002e266c4cc893f127a055c431893111a6218417e804b023611fc19c884901a21e2c4be88830e4a00bc10287a7003a00a413e83cb08422bca00bc1b3006618c46888cfd13ba0ebc35282ad142631bc3268c4303d608643c385010f7600dc559846f033a376c70d814b13fe25ec6c680031c92010c0a589ff12f602640bd8179121a1bd409f80170b7d010e5ef81ef043601845df804314ae30b461b40438c76353439c8cfd1be634142ff8177020a150c0d2403783662762019c09913ed00a631e84b6804f295c150809718dd) (ReplayFast.packedGroup 6 0xf1200bc64b08fe094c3d2852d007a120c0948b5d01bd00264218c6f133e18ec1c88b5b0011005600089db000e0264120800f0722225c02080030e9e002c4f0898100261f1c00d8b870c962b8c1d4895f0c76277c14e82af055a1dbc70d86f5133e011442185891be231bc5ad80090022250400a85dd0a1a19ca00ac3a90b121d3c120847f0f4a00f41e2401185c60b9431482c2801334443188cfd16da020c4f48011043600d428087bb1b1a37745848d4d185a14ec24b8c37177e00243e18a3b0ff200cc18c80310c0e384c58d8aa916a2355c2ff8d0517e61a840f440138a8a2762007c00b13c2000c0208981001e192c57183a90e9e001c120800113b606740a483c4801f15144ec400b85a2002c00089db13be0264003872507060054532400b8002276c00389df01320062003c9df0002276c003814b1479001e001863d0082277c00089db0296116c16b8013000601044c4863d000e277c00089db10aa1d3c54688110e0e1dbc01b8695002e002c5f288ad0b1214c41d18509001d004e21e883707520e9c28488ab13b20ae4496400f8ede21543a7856913b627641b582b9002613e4033872906662afc007824c8027276c4f083a30b11003e328850a800f000c04c8007003a0094080800113b6001c001801d004a2c4c4ef83a309de01044c4863d0ede007c2c4819d103e091400787c712be06cc082887f07c2145c40c80d4801f00044ed801d09de001c0018025162618c46888cfd188619345b680830072277c156801f142631bc28087bb17be076c10d8061177e2c344e7899f0c7627a470d8d8d1bba2d6c0098a191a9a003c0048d050f8617fc51d8d57185a2d4414f8bf315521d8c174802f0a72379a00fc76f0002276c0038003003a009458980410e9e18f437a824b003e257c51b83370406011c3788483111a1c0438480e9004619841e8847f12c2094c54188490b25007e37a89df0002276c0038003003a00941d180990c7a01040a5801f072204ec011802d0cc2053420b80f505d60c74073401f8002277c001801d13b613bc0a58007004a2c4c12586f50ede01043a783a3131218f408280230092198447f882b12ce1f943808709009900760d989d8800f010400189890c7a277c00089db007e001c00e87c712be2df422d8836803b001c04c810113c1001e001803f0c76010400089db007628f43a78d11188619345b68083007227a44c4863d1c36277c6c68ddd0ede0a7467e8631003a2f7c4cf804503b637c410d80610f361eec01087c712be266c4cc804b16fa00dc2c487a9109e06cc6a68b5b17e6028c29d801f0cba009c36386f3000e1cdc637830f001234144e287c30bfe2d9c51d8d570ec61fe45a885390051008600089db13be007422d803b13c20e8c2328021033a11cc56482d106ca28bc4f98abd0692054a014caa907fd00764ef876f007e00044ed803b147a02640208003131218f437a81b3009e257c4cd899911be016c0218383005204dc2ee88a1003a14d4367803d16dd00a614e87c712be250431e898916fa016c46f876f08fe0144427880f104a00a412685210f1624043728949005625f44f684450a5a1102028c47f0ede1d3c2c487a8809f06cc37a89df053a1dbc01f80010076010400189890c7a2784028884f00a6000401d800300a2214c4ef86f5053a1dbc01f80990082262431e87cb10360e2c06a802d0cc223fc3f2896b12ce013a029c2d1020a2094011802d026a1a6433088ff029a1c4c31f86cf080e06e4396824d0a4213f2016c9df053a276c51e847f072227841d180210ede0264441838b06de1fb44ac845d0dca0914226897d01fe11cc01e802c80a3277c00089db13c20e8c37a829d0ede00fc0208003007628f43a789890c7a041401180490cc223fc41587e512d6259c107804f8e02013627b895880931fb44b086e50659010e36e8047111900fe0d989d88077052c4ef402f9bba276c01d89ad0c0e00bc18c84af0ffa00fc2838df0808300044ed804513b900fe55087fa80772a84700403984321e1a01ac2190f0900ce72387768063391c3bc402f9c921de2016ca0f01c500ae11c84628053099c4ec4027803e0d4a011c13f13a5007e0f78210803703bc01880d280330314080401393b6052c1e1845b0746119404c836b095a2b1c4ba8019068a004c1c488050036070a00ec9890381005e42b80a08027276c22d836b00320f1c1a281c31009000600089de802305645dd400f933e033a006c85509e5002e42a87a68003000c00e800113c2192c006801d0002000c4b6800b07520fea005c08b0006002c00e800113c2192c555800f13ba2154015400f801e09f4153801d0002000c4f0864b155627743b787a70f62002c237814b006a011409787c70e7225b42a2893109be1d04207400f8016000c000801d13c2192c5558a78801b06fc57189848003000c0058099048200744cf889b18de00044f284db075e022c2d882cd00e6016461689dd0b420e8c2788bdf002235340068e491be2009c491874f0c6213c45ef87ef013607bc24b8bbf013e30dc2d08ddb133e18ec68884f30f762fcc238829b1c360a5c0f48cfd1a0a003a008c7ef013607bc24b8bbf013e30dc6a6800d1c920e8c6ed83af1be218ec15382e719fa386c1178bf3053607a4682800f9b1a008a000c0030016003c00089e5003a)) (q (ReplayFast.packedGroup 3 0x277c0a5800113b6001c4f080c5087900264ec83f2800b001c4cb800b000601044f08981001200144ef864b037e2b8a004c9d907e500160018041001627844c0864b0e9e001c12080991c36277c00089db0ede0a7415682af001e0e4444b801315c609ac3e3895f0752006c5c38015008a052c2c48df10786094400280090022250400b81d30016278400089db002a011402080030e9e277c325898100262b8c1d485890132001c120876f053a003c1c8826b0f8e225c00d814b07860944002895f055e386c1568b871be200240088941002e14344cc884f10a619cc379801913021ebc18584f711ca111200cc7a5007a) (ReplayFast.packedGroup 1 0x274c4e689d112ee00044ed800313be010400280090aca011422d80070c9626043e3895f16fa13bc41b819d0ede11c43a78b41001a11ac2558b42800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400a000008040001000000004000000088000000010200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400a000008040001000000004000000088000000010200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400a000008040001000000004000000088000000010200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 87, 91, 122, 156, 174, 183, 205, 207, 218, 234] 0x4000400a000008040001000000004000000088000000010200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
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

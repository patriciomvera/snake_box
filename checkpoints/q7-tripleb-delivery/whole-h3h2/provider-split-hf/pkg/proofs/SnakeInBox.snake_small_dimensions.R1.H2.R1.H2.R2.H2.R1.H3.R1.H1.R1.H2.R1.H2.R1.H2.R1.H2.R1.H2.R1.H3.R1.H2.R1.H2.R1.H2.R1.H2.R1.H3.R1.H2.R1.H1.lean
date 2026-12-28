import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x154878)) (leaf 0x1f63dc79873)) (.fork (leaf 0x19a2b44888d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb7d68236)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2d452825) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x124818)) (.fork (leaf 0x1ae354698c3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x85)) (.fork (leaf 0x1b22644b889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xc7d8830e)) (.fork (leaf 0x17a2d45689d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da394568a5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xe35bf24e)) (.fork (leaf 0x1e639471863) (leaf 0x14c8e8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 59 0 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 2 2 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩,⟨(up h 105 [106, 107, 97] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 6 6 (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 14 5 (by decide))⟩,⟨(up h 113 [114, 121, 49] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2b3)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a626c49883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc0d7a2f2)) (.fork (leaf 0x17e2ec5589b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xde1ac2784b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x114621440))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xdd5b324a)) (.fork (leaf 0x1ae34c4b857) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x131832))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x122814)) (.fork (leaf 0x1ce35c648c7) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x1d239c728e3)) (.fork (leaf 0x16e2d459833) (leaf 0x125e44274))) (.fork (.fork (leaf 0x15224444809) (leaf 0xe95cb252)) (.fork (leaf 0x1f23a4738e5) (leaf 0x150870))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 1 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 4 6 (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 7 (by decide))⟩,⟨(up h 107 [105, 75, 43] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 9 0 (by decide))⟩,⟨(up h 99 [100, 107, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 16 3 (by decide))⟩,⟨(up h 116 [115, 114, 124] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1568fc)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16224447889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xbcd722e2)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc53827) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12589a)) (.fork (leaf 0x3d06e0d51a43104a054) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x72064)) (.fork (leaf 0x1762744d81b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcbd9031e)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1622bc56891) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0xe65c5388)) (.fork (leaf 0x3d0760e81ca38862064) (leaf 0x14e86c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 3 5 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 12 1 (by decide))⟩,⟨(low h 106 [105, 110, 98, 122, 74, 42] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 7 7 (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(prev h 15 4 (by decide))⟩,⟨(low h 114 [113, 116, 118, 122, 98, 50] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc4581300)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023e440879)) (.fork (leaf 0x1762bc5582b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xe05b924c)) (.fork (leaf 0x1fa3746689d) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x19222424809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x123816)) (.fork (leaf 0x1d236464889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x11a804)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x15623c45883) (leaf 0xed5d3254)) (.fork (leaf 0x1da394668ad) (leaf 0x152874))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 6 (by decide))⟩,⟨(up h 110 [102, 126, 78] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 10 0 (by decide))⟩,⟨(up h 100 [108, 116, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 17 4 (by decide))⟩,⟨(up h 118 [114, 102, 86] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15587a)) (leaf 0x1e634c59873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12c828))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb9d6c236)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xd8daa248)) (.fork (leaf 0x1e635469893) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x5702e)) (.fork (leaf 0x1b22844c889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc9d8c240)) (.fork (leaf 0x17e2ec5783f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x128820)) (.fork (leaf 0x3d0760e51c431052064) (leaf 0x165ec4586))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 2 6 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 5 (by decide))⟩,⟨(up h 105 [106, 121, 73] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 15 0 (by decide))⟩,⟨(low h 114 [113, 118, 122, 98, 82, 50] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2bb)) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2744a893) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc2d7e23c)) (.fork (leaf 0x1762ac4d83b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xea1cc32863)) (.fork (leaf 0x1762b45588b) (leaf 0x115623444))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xdf5b724c)) (.fork (leaf 0x1b235464859) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x18620c21803)) (.fork (leaf 0x1822844e891) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce19431843) (leaf 0xd1d9c244)) (.fork (leaf 0x1d232463889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1e62d4598a3) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1922a444809) (leaf 0xeb5cf252)) (.fork (leaf 0x1d239c64869) (leaf 0x151872))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(start h 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 5 3 (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 4 (by decide))⟩,⟨(up h 108 [106, 100, 44] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 9 5 (by decide))⟩,⟨(up h 100 [99, 116, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 16 7 (by decide))⟩,⟨(up h 116 [115, 100, 52] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1578fe)) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a228448889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11d88a)) (.fork (leaf 0x1722dc5a899) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xbe15c27847)) (.fork (leaf 0x1d22a452889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdc5b124a)) (.fork (leaf 0x3d06e0d81aa34862094) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcdd94242)) (.fork (leaf 0x1ca334648c5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1622b454831) (leaf 0x12363f272))) (.fork (.fork (leaf 0x18622c41803) (leaf 0xe7dc8250)) (.fork (leaf 0x3b8740e71c431853066) (leaf 0x14f86e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩,⟨(low h 106 [105, 108, 110, 98, 122, 74] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 4 (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 7 (by decide))⟩,⟨(low h 115 [116, 113, 119, 99, 83, 51] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc658523e)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1378be))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12789e)) (.fork (leaf 0x1ce394718a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2b4548a5) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd55a3246)) (.fork (leaf 0x3b06e0cd1943104604c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xb5d64234)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0xeedd63aa)) (.fork (leaf 0x1de39c5786f) (leaf 0x153876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 6 3 (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩,⟨(up h 113 [114, 115, 81] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 5 (by decide))⟩,⟨(low h 102 [101, 98, 110, 118, 70, 38] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 5 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 17 7 (by decide))⟩,⟨(up h 119 [115, 87, 55] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1816fb2a8)) (leaf 0x1f63cc71873)) (.fork (leaf 0x15a2744680d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb8d6a236)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xd7da8248)) (.fork (leaf 0x1ae35469893) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x87)) (.fork (leaf 0x1722644a889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x120810)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0xe3dc037e)) (.fork (leaf 0x1e639c718a3) (leaf 0x1656c3584))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 59 6 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 2 4 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 3 (by decide))⟩,⟨(up h 105 [106, 107, 73] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 14 6 (by decide))⟩,⟨(up h 113 [115, 121, 81] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2b7)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x11e80c)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x20238440861)) (.fork (leaf 0x15e2b45582b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12681c)) (.fork (leaf 0x1b235c6a899) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844e899) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xd0d9a244)) (.fork (leaf 0x19231c62889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1762d459893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x15226444809) (leaf 0xea5cd252)) (.fork (leaf 0x1d239c728a9) (leaf 0x1736df2a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(start h 3 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 5 0 (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 13 0 (by decide))⟩,⟨(up h 108 [107, 106, 76] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 9 3 (by decide))⟩,⟨(up h 100 [99, 98, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 16 5 (by decide))⟩,⟨(up h 116 [115, 114, 84] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x188f0a2ac)) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a224446889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xbdd742e6)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22a453889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdbdb024a)) (.fork (leaf 0x3d06e0d81aa3484a054) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x79072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x121892)) (.fork (leaf 0x1ca334628c3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da394668c5)) (.fork (leaf 0x1622bc54831) (leaf 0x12263d272))) (.fork (.fork (leaf 0x12622c41803) (leaf 0xe6dc638a)) (.fork (leaf 0x3d8770e81ce31853066) (leaf 0x16c6d129c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 61 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 3 7 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 12 4 (by decide))⟩,⟨(low h 106 [105, 108, 110, 122, 74, 42] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 8 1 (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 15 5 (by decide))⟩,⟨(low h 115 [116, 119, 123, 99, 83, 51] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2744a815) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11f80e)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023fc4087f)) (.fork (leaf 0x10f1ab) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xe0dba24c)) (.fork (leaf 0x1e639c728e3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd45a1246)) (.fork (leaf 0x1da3346284d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xb4d62234)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0xee5d5254)) (.fork (leaf 0x1da3945686d) (leaf 0x17a6ed2a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 6 0 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩,⟨(up h 113 [114, 115, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 3 (by decide))⟩,⟨(up h 102 [98, 118, 38] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 3 (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 17 6 (by decide))⟩,⟨(up h 118 [114, 86, 54] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1857032aa)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbbd702de)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xd9dac248)) (.fork (leaf 0x1e635c69893) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x6704e)) (.fork (leaf 0x1762744d893) (leaf 0x130830))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xcad8e240)) (.fork (leaf 0x1a632c61883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0xe5dc4250)) (.fork (leaf 0x3b0740e51c431052064) (leaf 0x168eca29a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 60 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 3 3 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 11 7 (by decide))⟩,⟨(up h 105 [107, 121, 73] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 7 5 (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 15 3 (by decide))⟩,⟨(low h 114 [113, 116, 118, 98, 82, 50] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2bf)) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2744c895) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc357f2fc)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xee1cc33863)) (.fork (leaf 0x1762bc558a3) (leaf 0x1368bc))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xdfdb824c)) (.fork (leaf 0x1ba3546689d) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1322240c809)) (.fork (leaf 0x14227448821) (leaf 0x132834))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd259d338)) (.fork (leaf 0x1b232462889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1762dc598a3) (leaf 0x12964b276))) (.fork (.fork (leaf 0x13623445883) (leaf 0x12a8a4)) (.fork (leaf 0x1e23b4728cd) (leaf 0x176ee62a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(start h 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 13 5 (by decide))⟩,⟨(up h 110 [106, 102, 78] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 6 (by decide))⟩,⟨(up h 100 [98, 108, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 17 1 (by decide))⟩,⟨(up h 118 [120, 114, 102] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x18c7112ae)) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a625449883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbfd782ee)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xba16c2684b)) (.fork (leaf 0x1d22c454889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdcdb224a)) (.fork (leaf 0x1b235c63857) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x640a813024043084)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xced96242)) (.fork (leaf 0x1aa33462845) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x16e2d459893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x129822)) (.fork (leaf 0x3d8770e81ce38863066) (leaf 0x16fed829e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 62 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 4 (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 6 (by decide))⟩,⟨(up h 107 [108, 99, 43] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 8 6 (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 16 0 (by decide))⟩,⟨(low h 115 [116, 113, 119, 123, 99, 51] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1422644b889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc758723e)) (.fork (leaf 0x17a2ec5689d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe2dbe24e)) (.fork (leaf 0x1e6394718c3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd5da4346)) (.fork (leaf 0x1a233464851) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb6d66234)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x12de54278))) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x12b8a6)) (.fork (leaf 0x1f63d479873) (leaf 0x17def42a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 6 5 (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 4 (by decide))⟩,⟨(up h 113 [114, 121, 97] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 10 6 (by decide))⟩,⟨(up h 104 [102, 100, 40] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 1 7 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 18 1 (by decide))⟩,⟨(up h 121 [122, 125, 57] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1548f8)) (leaf 0x1f63cc718d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb8569236)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xda19416825)) (.fork (leaf 0x16e2bc548a7) (leaf 0x10de14266))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x124898)) (.fork (leaf 0x1e635c6a8d3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x7)) (.fork (leaf 0x1422644a889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc8589310)) (.fork (leaf 0x17a2d44e83d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x138840))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xe3dc024e)) (.fork (leaf 0x1e639c718c3) (leaf 0x1656c3298))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 2 3 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩,⟨(up h 105 [106, 107, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 14 6 (by decide))⟩,⟨(up h 113 [115, 121, 97] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2b5)) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc157b2f4)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b23542c855)) (.fork (leaf 0x1762bc568ab) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xdd5b3364)) (.fork (leaf 0x1b235c6a8c9) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x11620c05803)) (.fork (leaf 0x1822844e899) (leaf 0x1318b2))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x122894)) (.fork (leaf 0x1ce35c638c3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x1762d4598a3) (leaf 0x126645274))) (.fork (.fork (leaf 0x19224444809) (leaf 0xe9dcc252)) (.fork (leaf 0x1d239c728c9) (leaf 0x1508f0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 2 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 4 7 (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 12 7 (by decide))⟩,⟨(up h 108 [107, 106, 100] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 9 1 (by decide))⟩,⟨(up h 99 [97, 107, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 16 4 (by decide))⟩,⟨(up h 116 [115, 114, 100] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1887092ac)) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224446889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbd5732e4)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ce2dc53827) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdb5af24a)) (.fork (leaf 0x3d06c0d51a43104a054) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x73066)) (.fork (leaf 0x1422744d895) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x121812)) (.fork (leaf 0x1aa334628c3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1622bc56831) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe6dc6250)) (.fork (leaf 0x3d8770e71c431853066) (leaf 0x14e8ec))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 61 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 6 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 12 3 (by decide))⟩,⟨(low h 106 [105, 108, 98, 122, 74, 42] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 8 0 (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 15 5 (by decide))⟩,⟨(low h 115 [113, 119, 123, 99, 83, 51] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc4d82302)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023f44087d)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xe05b9370)) (.fork (leaf 0x1ba3344e85d) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe619431843) (leaf 0x123896)) (.fork (leaf 0x1ba334658c5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xb4561234)) (.fork (leaf 0x1e62dc59893) (leaf 0x13c848))) (.fork (.fork (leaf 0x19623c45883) (leaf 0xeddd4254)) (.fork (leaf 0x1da3946686d) (leaf 0x1528f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 5 7 (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(prev h 13 6 (by decide))⟩,⟨(up h 110 [102, 78, 46] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 10 1 (by decide))⟩,⟨(up h 102 [101, 98, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 17 5 (by decide))⟩,⟨(up h 118 [114, 102, 54] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x184f022aa)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11018f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xba56d236)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x134838))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xd95ab248)) (.fork (leaf 0x1e635c698c3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x5d03a)) (.fork (leaf 0x1b22e44c889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xca58d240)) (.fork (leaf 0x1a631c61883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1288a0)) (.fork (leaf 0x3d0740e51c431052064) (leaf 0x14d8ea))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 60 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 2 7 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 11 6 (by decide))⟩,⟨(up h 105 [107, 97, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩,⟨(up h 97 [99, 105, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 15 1 (by decide))⟩,⟨(low h 114 [113, 116, 122, 98, 82, 50] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2bd)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc357f23c)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xde1ac33863)) (.fork (leaf 0x1762b45582b) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xdf5b736c)) (.fork (leaf 0x1b23544c859) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x12222408809)) (.fork (leaf 0x1c22844e891) (leaf 0x107607262))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd1d9c336)) (.fork (leaf 0x1a232462889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xb255d2b8)) (.fork (leaf 0x1e62d459893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x11e23445883) (leaf 0x12a824)) (.fork (leaf 0x1d239c54869) (leaf 0x1518f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 13 4 (by decide))⟩,⟨(up h 108 [106, 76, 44] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 9 5 (by decide))⟩,⟨(up h 100 [98, 104, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 17 0 (by decide))⟩,⟨(up h 116 [115, 84, 52] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x18bf102ae)) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a22c448889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbf57723a)) (.fork (leaf 0x1722dc5a839) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xee19c2b847)) (.fork (leaf 0x1722c454889) (leaf 0x13583a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdc5b1360)) (.fork (leaf 0x1b235c63897) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xce595242)) (.fork (leaf 0x1ca354668c5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13a844))) (.fork (.fork (leaf 0x14624c41803) (leaf 0xe7dc838e)) (.fork (leaf 0x3d8770e81ce38853066) (leaf 0x14f8ee))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 62 6 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 12 5 (by decide))⟩,⟨(up h 107 [108, 99, 75] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 8 5 (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 15 7 (by decide))⟩,⟨(low h 115 [116, 113, 119, 123, 83, 51] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x110a1f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc6d8623e)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe25bd24e)) (.fork (leaf 0x1ce39471863) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x133836))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xd5da4246)) (.fork (leaf 0x3b06e0d019a3284604c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xb6565234)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x12b826)) (.fork (leaf 0x1f63d4798e3) (leaf 0x1538f6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 6 4 (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩,⟨(up h 113 [114, 115, 49] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 10 6 (by decide))⟩,⟨(low h 102 [101, 104, 110, 118, 70, 38] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 1 6 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 18 0 (by decide))⟩,⟨(up h 121 [122, 125, 113] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x181efc2a8)) (leaf 0x1f63cc69873)) (.fork (leaf 0x19a2744680d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb956b236)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd85a9248)) (.fork (leaf 0x1e6354698c3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x5602c)) (.fork (leaf 0x1722844c889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x120890)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0xe45c124e)) (.fork (leaf 0x3d0760e81ca31052064) (leaf 0x165ec4298))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 59 7 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 2 5 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩,⟨(up h 105 [106, 97, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 7 1 (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 14 7 (by decide))⟩,⟨(low h 114 [116, 118, 122, 98, 82, 50] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2b9)) (leaf 0x1ea3945a875)) (.fork (leaf 0x16a2744a893) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11e88c)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xda1ac32863)) (.fork (leaf 0x1762b4558a3) (leaf 0x11562326a))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xdedb624c)) (.fork (leaf 0x1b235c6a859) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x14620c11803)) (.fork (leaf 0x1422744c821) (leaf 0x106605262))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd159b244)) (.fork (leaf 0x1b232463889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xb155b2b4)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x13b846))) (.fork (.fork (leaf 0x19226444809) (leaf 0xeadce252)) (.fork (leaf 0x1d239c72869) (leaf 0x173ee02a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(start h 4 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 5 1 (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 3 (by decide))⟩,⟨(up h 108 [107, 106, 44] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 9 4 (by decide))⟩,⟨(up h 100 [99, 108, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 6 (by decide))⟩,⟨(up h 116 [115, 114, 52] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15787e)) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16228448889) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11d80a)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x20230440841)) (.fork (leaf 0x1722a452889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdbdb035e)) (.fork (leaf 0x3d06e0d81aa34862054) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcd593242)) (.fork (leaf 0x1aa334648c5) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1622bc48831) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x14622c41803) (leaf 0xe75c738c)) (.fork (leaf 0x3d8740e71c431853066) (leaf 0x16ced229c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩,⟨(low h 106 [105, 108, 110, 98, 122, 42] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 3 (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 15 6 (by decide))⟩,⟨(low h 115 [116, 113, 123, 99, 83, 51] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ae2644b893) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11f88e)) (.fork (leaf 0x1822f45d89d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1da2b45588d) (leaf 0x13783e))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe0dba372)) (.fork (leaf 0x1ce394718c3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd4da2246)) (.fork (leaf 0x3b06e0d019a3104604c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb5563234)) (.fork (leaf 0x1722d452895) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19a2444688b) (leaf 0xee5d53a8)) (.fork (leaf 0x1da3345686d) (leaf 0x17aeee2a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 6 1 (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩,⟨(up h 113 [114, 115, 97] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 4 (by decide))⟩,⟨(low h 102 [104, 98, 110, 118, 70, 38] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 1 4 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 17 6 (by decide))⟩,⟨(up h 118 [102, 86, 54] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15687c)) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbc5712e0)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x110619268))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x12581a)) (.fork (leaf 0x3d06e0d81aa3104a054) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x6a054)) (.fork (leaf 0x1762744d88b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xcb58f240)) (.fork (leaf 0x1c634c61883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1622bc568a9) (leaf 0x139842))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0xe65c5250)) (.fork (leaf 0x3d0760e81ca38852064) (leaf 0x1696cb29a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 3 4 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 12 0 (by decide))⟩,⟨(low h 106 [108, 110, 98, 122, 74, 42] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 6 (by decide))⟩,⟨(up h 97 [105, 113, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 15 4 (by decide))⟩,⟨(low h 114 [113, 116, 118, 122, 82, 50] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x63e)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1aa2744c895) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc3d802fe)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc5588b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xdfdb836e)) (.fork (leaf 0x1ba3546685d) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x15222414809)) (.fork (leaf 0x15629451883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd2d9e33a)) (.fork (leaf 0x1d232462889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xb355f2bc)) (.fork (leaf 0x1762dc59893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x13623c45883) (leaf 0xecdd2254)) (.fork (leaf 0x1fa3b4728cd) (leaf 0x1776e72a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(finish h)⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 5 5 (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 13 5 (by decide))⟩,⟨(up h 110 [106, 102, 46] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 9 7 (by decide))⟩,⟨(up h 100 [98, 116, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 17 3 (by decide))⟩,⟨(up h 118 [114, 126, 102] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x18ff1862e)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a625c49883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc05792f0)) (.fork (leaf 0x17a2ec5583b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xdcdb2362)) (.fork (leaf 0x1ae34c63857) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xcf597242)) (.fork (leaf 0x1ca33462845) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x125643274))) (.fork (.fork (leaf 0x13224444809) (leaf 0x1298a2)) (.fork (leaf 0x1e23a4738e5) (leaf 0x1706d929e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 63 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 5 (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 12 6 (by decide))⟩,⟨(up h 107 [105, 99, 43] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 8 7 (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 16 1 (by decide))⟩,⟨(up h 116 [115, 114, 120] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x5)) (.fork (leaf 0x1722644b889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc758730c)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe2dbe37a)) (.fork (leaf 0x1e6394718a3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2b452825) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd65a5348)) (.fork (leaf 0x1a233448851) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11b806)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19a2744888d) (leaf 0xf05d9256)) (.fork (leaf 0x1f63dc798d3) (leaf 0x17e6f52a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 6 5 (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 4 (by decide))⟩,⟨(up h 113 [114, 121, 81] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 10 7 (by decide))⟩,⟨(up h 104 [102, 72, 40] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 18 3 (by decide))⟩,⟨(up h 121 [123, 125, 105] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x27060d28087032526fe22881a102da06024dec17f02fa22e24ddc37d06fe22fa4dcc391089d26de1e48450936b09a4135846093670f941f083df07c622fc131826508c126c63df83e70f8126be1d483ab117d26b61648448935706642508192935300b42264947928e064a425c449089a26140d689750232029c427884b117925c63f887f312e2108c22749a7867a0cba4d2c11b0899268e32886649343112c1518334933f05d40d38190933b0e5c2274965889225942438952933709d413849998322129c0ca48d58fc223543f1499786c60f4a4cac16b0379264e3b0813b0ec526463df87c107d20fac45f498f917e0d5c1cb498d881e134c20a498b8e861d42469c78f11a61e424c1c7fd130526260ba81b6930f05ac0dc4985889a06b408d496f92de201a4c1c96f100926061f083df08c125fe1ec845292f703b44bd497d862e0c4a4bdc35f08a125e622983d509c60f624bbc2e304e125ae218896a92eb11240d6895292e71efc0c487c092e31fc40e287f292df200446b880292db10b44b5c28f0611259e1c6896692d30cc4269833492cf0e2c45d4965816211224b1c891113622fa4b0c4470576132c15c495987e20fdc4ac845092bf0ecc0a5494f929e113a4aec0d10895229e45388ba92b70bc4216830892b3059c0cb4957885e0c224aac139026e22f24a9c0ab089125461e183c5117525361d1894c929f22cc1ca894d874a22fa4a5c1cd036d25261c083851175251e0b883c108a122ce227839111660e52486c1031219251640f882e9207240c36c494392061b5a4a0c9030da924fe48186d291df23bc30a493d91de184a49dc8ef0c2124e6477860e926f23bc30648df91be181a49ac8df0c0924ce46f86029263237c300492f91be17fa46ec8dd0bd124b646e85e6925723742f2492991ba178a493c8dd0bc1249647e85d8924723ac2c5492191d6162248fc8eb0b0d24764758584923723dc2b448f191e2156248cc8f10aad23ce479854a91cf23cc2a448678a76219c473852c922f219c2944915888a0822489c03702c60172488c0ff0335243e0af8142921b054c0a2490b889a069c07a811892130b3c13c82be920f1b9c374890581ee1132481c6cf118e1b42480c5eb04fe17b2434c0a70891238e2b082350ac523762ee88c50bbd237e2fd85fd11db0a44224807d0526114a474c5eb090a17b2472c6170c3223860458095088e0a9422448ef8c12233430548f584a2014c22548ff8b96172424085a491fb23f42dc85c691fb23f447f88eb0b1a23e42bf88f50ade23c42af88ef11c2239447488ed11be2374416882b09dd237646e84fc91bf237c28548ed91da1452474c8e90a452396472853291c323842a148ef91de154247fc8eb11f223dc47888f30b42168c2c785910b1615ec2be85710ad615642a588ff11ce238c295852d0a4e146c434851891ff14ec02d853491fb23ac47c88f70b6a16dc2d288fb0b3a162c2be85690ac211d42b148fb8b4a163c23e859090cf219c28b88c10a31219e471851a91d71604465858291f323dc47a856c91ef23dc47c88eb11ce238c29e853f0a6e14ac29685270a36219c28c48f991e6153247bc8f10ab523d647a88f311de153a47ac8f10ab923ce2a288c90a8d23c62a988c30aa923be47088eb0a81238647288e10a61239647488e50a4123a647688e90a2523b647688ef105620a427648ef91ba13ea476c8df0a1123ae47088e70a5d238647288e10a3d239647488e50a2123a647488eb1052209c27548eb91ba13e2474c8df0a0d239e47088e30a39238647288e10a1d239647288e7104e209427448e791ba13da472c8df0a09238e470850d11c62394411882109c9239646e84f291c7237c28048e191c2238c412882309cd238e46e84f491c3140c46fc44309fd237621f84f091b7002425a800a91b30024259800a91af0024258800a91ab0024257800a91a70024252800a91a3002424b800a919f00142388006919b00142378006919700142368006919300142358006918f00042348002918b00042338002918700042328002918300042318002917f1114220845c917b110c21f845a917711042228458917310fc2218456916f0dc400348b586de001a459c36d000d22c61b58006915f0da400348ad86ce001a455c365000d22a61a78002914f0d3400148a58696000a451c29f000d228614e8006913f0a6c003489d8532001a44dc297000d226614a8006912f09bc00148958496001a449c249000d22461238006911f0914003488d8486001a445c241000d222611f8006910f08f400348858442000a441c21f0005220610e800290ff086c003487d8432001a43dc217000d21e610a800690ef084c00348758422001a439c20f000d21c6106800690df07cc001486d83e2000a435c1ef000521a60f6800290cf07ac0014865800e07a40024863800e079c0024861800e0794002485f800e078c002485d800e0784002485b800e077c00248598006077400048578006076c00048558006076400048538006075c000485180060754000484f81f20012426c0e10001212e03f8004909301cc000484780e20002422c06f0001210e01e8004908300ec002483f8062000241ec02f000920ee0028017000d20e60008015000520de0008013000520d60008011000520ce000800f000520c6000800d0005) (q (ReplayFast.packedGroup 6 0x1c3438e493f927e2342540c68f0d3925c634786a0923719bc33e49c78cde1a02493c9270cc9277e3158644925f18ac31f4927926e249c3294937926e24bc3204937926e277c31649f18126112c041809913e2111a4fcc2d5017e27e24bbc2ad07722314145827712ed247e21d820a926b24d448f49d7926a16f44eb89c70ba124de49a8937123616fa46ac8d512e129fe3de87c894fb1eec3e34a7b8f421eba53cc7a10f5929de3bb890694eb1d7c3b74a738eba1dba538c75d0ed929be3a1875293cf1c9439b49178e4e1cda473c7270e71278e4f1871692071a9c48149198d52240a471c6890d2d24a63438696925b1a2434c49e993d2197a495c9e90cb9247e2de8936926b24d448f8596926b164c2d549459012251249ec809101924c6498864891e724c432349e9926227a43254939927218ba498c93111e624f449a892b125a17da498c9390c65278649c8630928b202c4a2496f8ffe25ba4b8c7ef12e128163f68a0491ab1f3c46a49338f9a24ca483c783120d27963c089e491a71dfc46989e10f11234e469879293c71b944f1493b8dc624ea4fbc6e113ed234636f88d092071ad448149438d66250a4a0c6b1128124fe357893e924f18f4497c9df0c5124de2e789d693bf271c4ef8937125e17bc2e6892693bf277c30d49c78b76246e2c985a6923b149c48e48e58a4a24724a2c94511ca246c40a48e591ca20724a2c945138e246c40949c791ca206a46ac8d50fbe271c3eb48d591aa1f9a499c9330fba271c3ea493391aa1f92483c90713c21e32483c8d30f2d27964f289e10f152796469879493c7278c4f289070de127964f286fc93c7278c384493b927624cc48386ee9267279437d493b93c61c1a4fbc9f71276241c376493b93ca1be24fbc9e30e09234646889f7120e1baa4fbc9e50ded23464f187029207240c46889f70d81234646886cc9287250c49d89f70d7d24ee46886ca9283250449d89f70d7924ee46886c8927f24fc49d89f70d7524ee46886c6927324e449d892b0be624ca49cc9df0c3d275e4eb8939126224a42f849d793be187248ec91d13ae238c48c88e7122e279a536c17b08a605c41dd845094d71f644f787da94d30efc13b82e9146126ce46182250445274e46389d2932b11540e08994933723144cd49b587be0f844da89b2921324242234a67825e126c0984a65826611dc096496992d2112a531c1b708a929860de845494bf061c2294a5d859a112252dc2c1088d2966463835094af0f2c2284a5587aa114a529c3dd08a529461eb845291af235c21a4a4f87a6114a526c3db08a5292e199844a94930cbc2254a478726113a522c8c701c5290e1ca844e948306042284a3f919a0a82460c8c1003128f605684489477060c2284a398152112251bc0a1088d28d604e84469467027c2234a31918a09c2517c3cd08a128b61e7845094570afc2234a298576111a513c3d108a1236646c843c944b04642264a23881e1152510c41308a9287e1e38450943b104422a4a1b881a115250cc1b908a9285e069844a942b230c11149eb866a112a478c32d0895236e46d81d2925724ac47885d311fe17542dc85bd0b5227ac2c788f50b2123c62dc88f09427112c19784cd0665284608581131171272622a842d05e22722507c04f009622e2506c33b0466096a505c449012201e44344a098c9a0b4c3274a0782de22e24f3c9e70a7123c647885c092e325c43fb4a0592e21fd2471c8e30ac9275e4eb8574940308c45004a0385961122500c319060127fe394811d0e5527f6345831b0d1927ee3b083a70ec527e616b80c1117e233c45e49f78d7223dc35b49f58d261a2c24a868c93e7050c23d814c93e30ce419749ef835e11324f6c17910cf06a44754925815e112247dc149093a050a475c199093e064247cc1ad0106067247bc8f701be0d2422448f781b2112a47ec0cb019222e24d6c449051e26b2490c8c103e9248e18284c30601237620f88df84ee0bf2477c06108ee019a474c72902421caa4f4c9e911d223bc46f892d0bf22374491892111fa23dc47c88eb0bb2176c47d89250b22172c1298562924b15a42be89250b1e172402c8570924b162c2bc85890b3e16c42dc85c2924324842cc892511fe16b2491c92511fe248c2d885c511fa176a474c9df0c4527a631b863513d21894474862693d324b42fa8935127a23ce4ef8620925b24b447988f10b8a27a449185b291e7175c47885b90b8123c64f485af0b5a23ec4f5c91f0b2927a648f89210b35247e48f89e913d623c447989e710cd27ae471856693d3275c2bb49e78a6a26a429b48d18d86234436249e58de6233c37a49e3889a1bfc088870093c31e1c0b28784938f271c22887d307e61f424e3c7d103461f4a4b8c9710fe6109c3f8497188a225c43f989c70fe125c64b884549237203c46c881091cb205c46d8818924724842cf892313ae23e42bd492192422394471891a91cb275c2bc49df8c2e277c30b88e508960aac30c49df888e023c30c49dd883e276e13e82fc93b30a3c1a2831092a7112405c802112a5275e2b880390ae527562e485cb04da099c45f49d381e2042c07149d1918e040407380e2939f08b418349cd88a20f3426b83ce93970e3c22749c988aa102c26e84129223069c48849c78386109c22849c5837611524e1c2bd088d238647082ab0895) (ReplayFast.packedGroup 6 0x2c8e5918a7a96ab2c8c3d5493b92761c52595c93b0e252cfe02a8b3e967b217459e4a1590ae2852508ca111172281c5954b0f961e1142450c8a108a52d1e1d68b469633024458c4aed95da115258bcb1708a92af60cf8abc951f041c5474a9782d203cc54b4aa582062a925a9c9ef03352d460b680e913a527460b480f313a1277e47289de969f108450e4b4d82ee05e445c4b4b85ce286a5a4c455137a28625a3c233168b0d6c2128398968705d42294b4188aa0e0c2158aec93bb08cc1a089dc93cb1dd44f24b3d967a114259fc05711712cf6550827b14ad2cee45788be96672ccc17e48d382c2053a48ec049009a22e2562c35b158929e6031847300c929de53b8a78926f24dc48e89a315d618e2592cb250ee6234a59cc1a908a52cde2e5806b0b912cd618784c506192b3616e823b159928564a48a149667133c17d4b3182221132597c67b13fa19fc3484b0b888e080c5854ad592662c8c56a495784760bcc4ab49f58d2a27d433d867e965b114c1da8aa114992cae0788a96953705dc54d4901920209fc2234b2996461ea249fc037127d2c9e0d68868950f06b4543483d920a299249fc12f093204b242ac85510a224fc2254aef95de11424d2c45314a6131c528484b8892212c2268449004a06b44d2883d12e9249e19d823304ad24fe19c8ab314912bbe52b84c1144d2496178842d082d2326464813d117928f62248a3d08e62492425c02b10952c0622888bb15162c0254ec07b153928ce223890114652106030884100b9240603a828108a12b461d9814c92e7193432780bf018222f24c3c4550382261a466c8cd117d29ae02888f513d5291e067825113d52bee227842115f52be62278af9148d2c365868a6b12e52c362288a6b0f7229fc5868ad0960b29ac58289010e6a1d043978aee95af29ac582890115ad27865358ad094ef2c1453b48d3960a234a472c8e513c12b8e571893e93ef2b8c4fb493b95c624ea4f1cae313c524e6472893892632394498491d91ca2474493493791ca247449b493591ca247449a48d594d62352499ca6b126529ee4808a7a94f3240453c49e5960a2792483cb050ef2241a592c9010f392c8e480879e9643093412788ba91b30ec446c497b86ba25ec2274b1f889e22ec58d835313712c760ad814292470b6c18c892296370e1c1c488ba963306a403d8868962f10b4576c41d15d92c560d6809703212c4e0ab8148962310b41478310961f0ed45508a2c961b1f0c3e289b10f661ed2585c34114512c2648e88e5126e268c4938a090c752c1e0d2808913d3064c255819496070694041819693ff1c6c22687330e6a27fc38f870b0e1d2b96397873113fe1c2c46848f3820605640a2492b91ca24ac479863915ca2c0c4f448f391e627a2572caeb0c4924063cc8a6d0f3523962f588e50bd617b44808075088d239622882810bd9247648e820711c92b8e5718ae5089d2c163be83b30ef52c0e49c893094bf114c07a81a714bd22be4578a4c96030d544db4aff81ea056c0994afd8976096257dc44f06ba08cc4dc4af9897a2672557c45110ba218413d8aaf11460c0a556c31715592bde1f98af692c3111c1f8827d12c12bde0d1845091630dec458837891370bf444d8300915f22bc5274af58342064a579c10d15e3056c4f94aef8e7e2b5e3a7875b15ad2bb61da8a2293af10b451b4a5b823e22f2484c447059e09e448484b914b525ce3dc8a7f15a21f0c3e289730f621ed247fc74b0eb21d9249ac93511fe275a575c64d017a193a52ec761027e1d8a450c449050a29344508a5c9457111c13c82d9145521d622489ad051e21d244fc4490506297444f8312911f11241418311113e29724d7c761135e1d8a44ac895111e290a574c10f021222e2573c64d05aa193a572c6db12f61b72571c6db06ba1b7243ac87514b92b5e53a8a8914ee1dd453c89e515ad2b862258047089a056c0868142946f0c5c51b4adf946222ea56ec89d06052b6e3ad876892bb112c06b809312b92b660d3819a95af29f43cf8ad115ab1ea4569c7b70f852b4646a893312de281449e898312892b3e18c88be942b08ac50a4acd844e285250bc44b12ba122c50b487f84020dec43f89c2924307dc490498f85060c5c188489991462264188494f889e253c4a68231131d2b2e0448ac9834226aa47cc1a111f12b1e227835b084a26e2562c20307e20de2561c3ad04062b06119834104ad21e60d68190952310a4548844e90fb21f443c8258957f11445508aae957b11440d2844704fa0fd45164a37850e0c4251ac447146a120c51b4abb855e0ab445d4ab9953e11241588192956f021c45c4ab582be01040a74ab385520a9c45d4ab183f624824cdc2a7133525f6143897c955f11445138a2d06b209ec45f48b5945a22d44db4aad84f60bfa555c3b7077222ea554c44f04620c0444a8a42954f024c0418447067223844f54aa5833e2a7a551c31309920c3a550c3e307ca22fa4d3c0930106111c47089a6953f064c247819a940f05b45034a9d885a114a54dc0f314892a6606380c511712a5e0748a4492ab02d405c8954952b02d405c88bc952707040df4a91884e07142284a8f8036025c4604a8d822a045c45c4a8b877a0efc45d4a898ed21dac4c987590e8a1d2a488c19f02ce2442543c19f01fe065a542c7490ead2a0e396873c91a3))) (q (ReplayFast.packedGroup 6 0x24f25e7cbcf14dd2ede5e7874e97a72f3c3a64a7b94f62f4a5e8c65717a129760e8843308a5258e17a8962978f23d45e34bf597ea112a5edcbdb089d22c60cf88b0967b218459e4a1590a22852563cac7089d2dee5bd8452961b03945864b19963211224cdc2ed07720a344cd496b85de08ec1a2896a926326d4550822f17652ef608280811779260619f833713012de634d8b3a95cb29c43ad8a770ed227943d8845308a21e8c4d88b28933b25345a349a39346271a5d3cacf0629285e50b844a955301a4477490793ca241a50bc0c3142d27de4fb8bd0926f27f4348488b91160e62459c8b3126e226c5544bd582a6052a582cac709462d1a56bc9ff179e11343aa8ad7160a2f545d3899d15c62b9256bc75515ad279e4f3898b0cf61a0c4fe86930f4a11443d884530eaa19c459786a516f22cac3908733179e1d343ad8a7514ee278434f87bf0f8224c41f5818b0e1e297438f87690e5e27945db487b90f621cc5014bb7976e2f5447f8b24970f057c5c3497391ea057c47d491593522452571cae312e6246c5404ae78b4a189c57389a3119e2eb243bc87704ad2bae3138447089218ec5758bee97f7283c5dc4bf98d462de25fbc15f00a223ea5fac2db0676292a466c13f11992fce32a8bd095cf1694313844713462e3457389d493f327e43274bf18e5e2f52489c0db12252fbe49789a297db224c1cc4beb82be283c47d4a3f850e0f9413d8317147d241e4838b25176d246e4d1891a97d3057c02888fa919b0eac466499d8e52047c3954bdb883a2f6a5eccaa112fd25ce326864f12e6232c5ec49e18eaa1a0c52d86a316f22cac33f8691122e1c8434f873312622f3c3878a6f0e3e2c1259dc69f126129160788a449143228459d4ad3809600d402e4b2994fa2ca456989e0951f009c01f8a8e915722b4455899c93b710944ed4be78d160c6c3464be588a60d845f24aa9955222fa55ac15915692f961f48a5497c701445dc4be1889601444ae4bdf84fa2cca4e1c44705a207f44e14bdd82522f2a43bc87704b5237611988dc91bf08cc21288de958f08cc56348c98ec204f43b14ae58e361134388871f15c929763b0876314ba23244d74bdb86b626e2587c45110ba218413d8b0e97b30b5416b88be97af22cc44a88be963f0eb458f493785d20bac58f4b55915a25fa5cec3e9117d260e43a88be940b28144c14bad975a2e725dbcbb716a92e365d68b8d126d240e39d8bb712052c1639d8bb716092c265d68b8d16112b5e5db8ad693c32edc4f04a838e762a0a537c73b14dd262e39d898a926b2e3449a49a3975a268a495cbad125619ac33c496f976e25ba4c1cbb713052f5639d873e97a72eb43344bd1975a199a5e7c73b0e812f361d6820704ad2b1e1d68ac697971154530849314312f2612b88f502852f1e0b08142978b051423f814c978722cc4b14bc182c201440a14bbf85c2030c5094acf862e2b3a5dec01d16e92eee50781429773057c0a14971923625c44984b4b88aa107c5a54bb7976e114c3fc84330ff52ede3fc81d10ff527d634289f4976b08b45d7cbaf1767096c25b825e976323d40b0814295bb228c56e496385ee283412b887712c52ebe17e896306012eb633082e10cc52eae0d28a9e975311540e08a18974f1ca41be872a970b11545c28a62974b281c0c94ba396521eda55bc08d156d2e86102801f088d2bbe22883e315dd2e7e098847902652e765c68a09088e25cc59b8936942f112c06a8051142d2e6e45688b713492e6657b8194972b11340b1802b17292e5e0b58aa4972b11340d680ff14492e4e22681ad021a28925c8c16f141d2e3e1d9814c97032e045c6c58f11ea16425c5c44f075a08cc4e54b8982ae2e1e0208148970b12a44e24b8385c60b9445d4b818b7224d25bfc16b15952df60d2819496f725fc26c8a4c919b04f41d488cc96af112c19d8a129287112c1738a12928324c4348869e94ff113c1198a7e926324c44a049039262238c34289030d26278c35189e71286262c5958a710e4229dc3998a7d0e822d5c4f04ae392622b8a5bcc93112852466498891896ef24c44814a7f889e10844dc48cd919a22f2586c0ef14892d563d8845316aa1edc5868a7f0f4e27843d289b10f852dd60278027118129a61448a68916b22d445188be96e7059c0d0819691632bdc0d088b10406111a5b8c3ad0406095a5b7c45508420e0c5114b6d821a06b44cc4b6b8e4627fa52dc9fd0d25227e44f84bf111d2d9e1518b671571293e2298a4f09c22952474c7290e5623a452d4ad995b212344cf4b6986860bf25b3c1a5088d26ce11b89b293771ca44dd872a96cb11340d8802b144928c61468a3092631ab41a186aa94f729ec4988b630c8524c6498865896c71934327863b092218e2480c2e7084208cc480833b05f9287e228827d06b6287c27089b696c30d14028844a96bf27bc0c84b5d93de069c5264ad982ea2b6252bc45114ae13545164b5b889a00ac0b08a2496b302ec05b845e96af1d343e1875b0f6e1da44f28b28925b056c49649f78c4e277c22386550cae2bac31c892e95d305845748142925b03f44964a858866072452749fb8eca1d9c4fd8755150924b60a9814c967f05dc0bc8b3e91c7238c496868b0d1a1a0c24a867a9647114420f89b6911b09644468256920f241c5914941928227da53dc9310cb5) (q (ReplayFast.packedGroup 6 0x2bdc0cd4ad7812e2b5a454c8ed058a21a250bc30b09a20c3252fc4530392297a5bec08316f92a0e4708190962b06b458a8ad703212eee0b08bba95af024445c49378cda19c449b4a1d943a138c50d4be388aa0ed44e4494590ba09ec4a24a03849e280a5b4c1ff04b128ce26d8b8a932b26540d6844c946b28d45198b68932b265416d844b089a12845f14995932a112456b83451506114c50b88a907122214457833b13d522a62238a171506112422983f915ae0d144ca88a908a226b422a816b089a12844f18acb11ea24f24d6c453135a25b45368951080621ac4788acb089922a62248a171506114c1fc8ad7068a26544548aab110a22bc19d89ea9557112450b8a8308a60fe456b8995089a1284224834508a621d41478af313c623d422988df1406109419d88bb155628044528bd89153114c1da896c932b112456b8a17055e0ab458d8455132a222c0be817f17d526562248ad7055e285c1568b1b08aa0ac45418447132a111c454869b08920abc1568b1b12920ac44bf888308a611241a2828f061210cc189870b08aa1fac3e587710c4e24e431c86430cf629ec49584470cda27f44be83190cea24a44dd8b77122e2e044978b6b13c21e8a4cac451034205ac4d5844c93c305ac56449178e1619ec313893914f624ac4fe892916ee19b433a845313621dc431c86430892111c38c8917170224ba48bc9fd0cf61a0c3498bf91656245c3908733179e1d543f587cb0f622f443388b2f13c22cec3d1870f132a1c7c3a28bf117a61d2c3ad875914ea2a244fd890692ff113425089e311ea0cec4bf48a988920abc1568b1b08aa114c1fc828f06520c7c4578abb1152229454288cb08aa06840b58b8513062ae2465c45112ff1124229828f068a1094500897e915f0d1414788c311060c242198be308aa063454680c914c525fe22482af08a60fe455d8aab114a057c4bf8aa110f611342508af3029a0ebc50648898212291256bc44d09422f8c2254b6b88a626c44fe867b0d061a4c5fc8b2b0cda1ec45e88671165e2cec3878b6b0e46239c5e7871b15ad25b6229842d08920a3c4b68b1110ea22244574ab582062ad2474c8e9119626ea4fdc9fb0eca219442f89ae919319c45974a83834e113250bc449088e285c541845308620a3c60189ef08aa23241a282f112b625ac4ec8b41111211440d089971202227a4cbc453055e2aec4a88996913f1124229828f086221d444f88af117e29b45f28a3a9193115416f8447089602242298b4108a210c44648a6d15921132541c1a708992c5e1788a229193115416f8b6e942f300c22a8a17088e232422982f1162e11440d08a8315c22404216844913b20d14147895b111227bc1d68b25115e29b41fd83c31476290447982b1031e223c0af88bf029a0d5c1f48129115625e2479c45308aa0bc42238b1708a2068447948af949a22bc44c88be964b11241a2828f03fe21ec43a8327063a0962479c45308aa0bc42168421144629b44d5844c942f111c4648c0308aa114c50b81a108a20b7c58b4a179806115416f88c91806111c225808908aa114c2168421144629b44d5844c95c323242298c0308aa111c57082f1162e11440d08a1711e61c2c22389ef180611544648ae108a60bc458b845103422a0c59282f108a610b422489d9068a0a3c4ad888901120cac43a88a114da26ac2264b258d36189c3b8845505e2114c216844913b20d14147895b11122c5c3e587e9127218e4321867b14f624ac336842113fa275c33a8a23125226ec5368b7713561c640af8b25125e2f4402089e716261d12479c8f30206010c0228ba4942f063c0af89f295071154178842d08422872571c11502da064a464c1a7089927ee3b289fb11922b8c5414a7f875a29fa445c10316cd300e2238c0308a205ac0d0844d094226ac4f189d3010e283a4c7c34505b6263a601cc03035a1132601cc03031a05fc0be8bfa9807300c223888b142e2bcc2264a17942e2ccc2248ac7075a114c0e6842505b62c141198b4706760bf4180844d02b62ec40a68b8712c62f7409488b7076a06fc4d28401177d2cce250844c9117069c2264b87920a0e740994c0398062b1c0ab8b86980711241ad89ef075a10945638233168e300c0d3844c9807114c1478c03068a0cec16d888b16660c046028c0717fa29842168b2c94c3109411982db06760c0459983ad14c21132603c4a10899301619d8453168e08cc56383ad166211340ad8a61179210b40ff8b2c94c3114c0ad8bc7029a258c09488ad14c210cc5274c0388962f8c250844c9307032c0648a8c91571124147834506220c2444489b9115608a455d888f130530061f683df144d2eae0818baa91a701044694bff92761c8244dc2330676226a4c7c283062e263a445c2310632222c1894adf95762b7a5aac45314da05ac59e8b5497fb11241a281ff10ea2ae45b38af706f126064c0893095af1c7c56b4bef845e0e941cc4b5596aa22fa572cbd315c92eb65cd88be926f271c49b494585b62b3c183496f92de2512467c28514a92a0622582db068a27aa48dc361149d2c962dc893491ff08a44dc498f862612fc4c74a03875a07e44934a6f895a286249ec33b13d5237e171833b11bd23460a98bc493f327e43264ae395c623424f1c15b02852f0e22782f51785246648c89e296ef2ddc4f1496f92de) (ReplayFast.packedGroup 6 0x252e4a5845491bb237422a4a4581f62912591cb2308a1233e46784529447288c22a49b3870a26ca42ac24f10a9214e1da8b1694f3111c19c8a78959b0e345664b858cf627f45c24a87950e114242bc2db10ae0a9c139885294b32bc452c4a019402113251cc44911ee23b451c4ac985460ac456484469193232422648f991f2286a5bcc86b0899244e015891296fb06a45be4aeb80a223d44b4492992521152453c1a101060662440c881114d2cf6228841f076a2dd445f84d51679235e0d488d6926f11345ad802b122603c450749f79696115258ac8c71629245e4e2845290f327c443c4ae58856288a537c41f14dd25d6015897494bf281c5644b4391da0a3c5a18a5e95fb2bf412e4b0782062c1a494c175125127360be8bba9373113c601897b137126160af81429487113c2108a42909f11345ad810d02c200ac4278984944b11340788a2494cb04c4532803914ba0c22512c10b14492cee224863914122cea45ac8b513992cbe06d80d7165d2c9e0418b2693ff1d1c38d893b11ce1c844c589ff0f46113c3a3899315c92a665368a5d036626324dbc9b71531239e473871b0e41246e22984311236245a54dc905153524d62dc893513ee24dc575862716f218e44978ae7008223f45dc4b79889a16e449a89f716f2111c0d68834919300ac0d68a24936f058c01b80f1136d20c65c0892e928b0cec1198425128920d644888fd822a045c47e4a2788a20d641f18a2696f321245bc883510622a345fd4b79970227dc0be88fc92bb26d44ae48fd91fa2de454c88c89677190c5f94a27944e1142597cb2f16f124de3368937167625c4061869a970b1a0c3494b8390a20cec5c1822704f60bf2465c23304c12a1619f843711b1241e0868bd894a729b44f7818514a526264c4845493f7252c22a4a759536298a4bec33b12f928a6514844696d7069c5b5499f821a267a5b5c10d0321248e19d8922922f22fc5678239062924a622a81cb14c528be05e82d9088d289e51384c3145d25f61168bb29273111c559897f87e209f4585487f90fe22fa444c0e911112f660ad8ad0916f111c15388b69453080c51449a793de2242500c407081221f408681610896210c0a1804b009e26f450081ad134e0642500c44910fa058408688430812101c5ab4a7984fa29e246bc167033129160738a44931307244c4499d80a2243a562ca0715492d2e5a5844b02be2fa4028814316622b125a5c2e713b92586223820312c1233e1f588ce9097212c22648c98cda23224c0c98108a92a2e5458b4a93572bdc4d549718cf627f44b84949929226724c0ca8b083e28824f9caf713e52c8e1f88b22924708b449149e3821a278a600c87d089926fe22880e9137d2d96226816301ea2d924e2c10d15b12c8e591845094df115453789c4953729740e48a4e94f3111c5598a2892db0d144d04a1b95e2111a434c17903212e361138bb291b7057446d490b95f2242a584cb09171a111a525ca131492292c22488f7005621a44708085088d28c62248447010a0aca5aac17516a92f0e17c8bc290a7214c518487f90fe111a4a2c86512892dce0d48b7294ff29fc2274a2188aa288426f8a1a931b263422a48c582062342448c191091a066a5bac451076a107c55f4aab82da2a9245cc16111712d660aa815116b12966041844691bb0b9c20f8a2095f304342264b5b889a04340d68b5a916f111c1398b0a907b0584015884090fb04345e04a399152122451c495d8676096412d81ff045a2a82511c2e7083e288a48ec91d12b924c6048817f11d52c5e22a842d162d22760b1805e921711340ad890a936f07340954bef95ee064a5e5ca91083e2f2a446c0890562112a45ec449152a22f403b8a3c964709f45914adf85ce22ec545827715bd2c0e0d48b02941711240d6802b1415296e338868514b52f7e1a08bde908723d40a148b99172283c014884094cf00cc533884300bd23c622382a31211234e0ab88d295472a8c086844c93e706a40ba819895472a8c0af89f295472a8c47a88f1021a1132478c15f02852a8e21b843909a6108455188f10892111c041888d17de11341d6845106b6111c2248083035a04345be8191032a29b457b8a23136e289c44e893110fa20f2498c10d06b624c445f8453116e074457c842f11b920f60ff837691bb2bfc0ad812502992fbe55184d308a22fbc0fc88dd16352fbe1d68926911b0eb4228835b087210dc42d822f111a11441ad84d3049a093c5458bef11ba2c6a5f7c8f5045e0eb45118bef07320eac449815f14ba20f412a8143025e081c5988115006a29645558b74911b2fb4446825b08060e1c1ff838903f2224413182671126099445d89cb118a057c4b6812714f2050c5078a9b08a630044c088d694f3057c5468141006a29e24b6c96d178a04545074aab918a2c82478c449088e020c22681ad021a20e40c8817d17752a8e223844901062db42264bed845e2fb412d4887910e2a8a5bac8b9151a2dd24acc1a912b121ae0868bb092db057c0a44a1f943e114249ec3b3178928c64a88a30915323dc4544839906e20e40bf8b149597020c54a80b2935b08c41834a0b81b6282a578c10d15e22f1c5614af1821a2bc2457c421129d2b161d68ac4943f109422883f1143d287622a82e7084228725a7c45505ce2d3a5b9c08316e5235e46b8460910b)))) (q (q (ReplayFast.packedGroup 6 0xed420f8bb310ae080c591827d07e20d5452b88d9136a2e3457e8ab316020dcc5584bb3888e11344e6c10d1399222650f844f11120434226488991121132446c4391119287e2298b65067610845018bcd143a287c52c844c943f114450f8853154625dc58d4bcd875a2d94210823308a610b419d8b7914022b0c5e68bb310ee2494223808316ca28041d6842104660b9c0b588a7034228d44dc8c03014602940758a9502be2cc2492c451076a24941ad8945168e2a8c5f68bac911322245ce8bba96cb1154226802b16c92a263aa8a89142e1d6a539c75514e629c43ad89930e8a2b5a50bca17176d2b9622a83b515c9214e429845495f3115421688dc944f06445cc899914da289a594c9e50fd62ca24d4c9a911ea2be44874b6f88aa10ac5b74a5994b22db250eca1d139126a622682db13520eb4439845315a62a9c57881ad021a2db42238bd117321144536842512462afa4b3c455076a259c5724b6982062342469c15b122526a6226886b1351244e08681429353113422789a908aa0b9c2298ad30676244c553810d035a241c4698b69110e273c5cc8b74922711344898a6b058624da443c2db0632221c4be49a39346286a514c8e1010628a24d4c9a916c927364378b9d1399273e4358aa716d92b3e56789ce95a70b6c56948df91be226c4a4486f821a2f424e7c9cf117d236619d843708362362457c44f070622ba47cc10d11f12b5e3878ad6911305cc4444b31806601ac02f4ad792762f4a569c2c711ee26a40af8ad315ae2cc44378083089a2e4c5f98b2717a203c442288b890df2b5c43789a9088e080c598815f11ee0cec56888811662057c5688447040623dc569833b1196057c42148cb9196113c0a18b89009e2f245038227153e2bdc45b88bb162a1132440c45114520c8c19082a71196113c5c48bc9044e22045b28a8a95af26a447b815f058e2b5c2268b93021a2c9c5e880f1108a2eea56bc9a911ee057c5698ad717560cec1918a2908a22db422648cb84060eb456188cb00822aa25b2c15f089a2e4c0868b9d01e22eea56bc15f091e289456b4bab858e23dc19d89a91756111c5b28b9708aa21044d48bab088e23dc0af8ad311de013c50388a7035a1132420c45110820144524886d122a113c58c8453085a2372420c447010626a447b815f058e21045f94b19809e1154041815f15a606a458c8b4d12a62a345078b0d117a299c5668980922b21b422a8451083e0cec11983ad10e6245448f82b51462225c17e48ef888e020c0af82c711ee26a44208bf2972f2e5c086844c972f0b1c5d58b97135223dc0af8ad316ca013c4de887908992e5e4d488f7058e2eac223808302be21045f94b65888e020c47b815f11ea21045f94bab975604342264bab975611545b28bab172e0b1c4d488ef13e22db42264b6588a22d94229842d11b923be22a820311ee057c569833b11ea0c84477895f177a113c5898a39107a2dcc54b8ad711ae25944ac88b1145621fa41ec45310ae2c844638ad710792ef6578844c975726a447b815f15a62ee4421804f137a21e42264b97935223dc0818b97088e2eac5de88d1089e0b1c22a833b15452ef64d488f702be2b4c0818b97088e2ef45818453175611545478b97088e23dc4d48bbd02be2b4c5038aa4951f114421688dc96072d345814b97820626a447b815f15a60b1c19d8be9172e2a3c42a8ab5089a242c5c98895035a292c22980f113e2212c45c8a9d108a23745434b97867611544628b97089e114411989da951f040c4d488f702be2b4c1928a8f158a1144460833b0466276a460c8d1089d2a3e081815f151e013c04b88c117aa051c5d0844f07662b0250ec38914392256081815f15a623d41268bd5089e272422988951696114244ac19f11ae274456b49c992a2272255ac10302be0cec462814d172e2ad42278973076611441198a01084221cc4938a4913e209f444a8307056e2ce445a484b93e2212a514ca29088d219e0ba8866945309f45144af582d62bd2439c87310e12eae0af8bbd15a626f45d5487190e2232a5b4c87316d1237622a83b511b929465288905172926b642e886110ca2cf244ac44f112a26b2492c3b5124a2f8a41bc8371066021c52f48af915e113a545ca8b08a92e3619d8b8c97a306b44484bf3889a04344254b9d821a20e2465c33b1195268602888f5134128e6133822d04a923c6223833911e122361a38bf4967329b41da8b3911d529be5488a6e91c3238404c8447111a11225edc3ad17b52cd61878b3514720c32467c44d021a2d925e7ca17179d2cee5c08b3b0c4d2f4e5e98a178e361c7a459c44f046610840ff81f9116523fe227838911fd22a618788a9142d28a622383f1145129a61568a6894ab114c52a88cf17392e065c08bf317a22d8c4184a1b93fa2502577c45106b22bba41ec44d089220f44254937941624da492c41d14022492498c1a9126129e622383f114f1239e56b804b028525861a0896094f307ec53c4bdf846610945ef4b1f963e113a519c44f06b610945198ac697a71cd45e94bb78e6a2eda5e7c735179d24ee49d872296572cac4734b8396561c8a53dca7b0ce9271e53d8676925729ec4954b099612271a4efcb090ce52e065c089de91cb2e044724a65973e29925e1c2f71785215642a844a964f2c9c224497592ea112242cc8591705) (q (ReplayFast.packedGroup 6 0x236c01581ad10de2db45cc895d115228fc59a8a53145a0bdc43b494d94fa111c5a6844c968b107c19d83ad070608cc5a2889b1299282e41b8a1091b7112446d80db010600dc0af810d141625d45e28a7312aa2d6407881c70269259e4bb8966931b115421583b5083a0e0c4c64a7d889a29f44328455166e234c151833d10d60d144b44b4d82c204340d38b4c94fb2cdc2248c0114fa11325a6c1431122012c0278b4c94fb112453e83f1166e21944678453116e114c4cd8449010604340d6885111da231c437819514e6026c4228a3c91db11240d68083067a11545908195013625d451e88f711da25a44ab8ab290a3112406d8083021a06b44ba809b032922de22a88b707162b92434c10d035229cc048886894fb29f422648b7916e21444b349a382b6050a504c5a514112cde226887d089528265048b3713452b1e2278b1b158d261e0ad810d02852196432898716120cec5f08a3711e222144d4898f13f60ff4269840515ba072c44d8a93089d2b762298285089a04344d38add16f527ee584898710ca28dc44289a913f6263a4d4cc0105b626a45d48b61089d22160b58864946f21944c38449146e11345b6886f021a06b44708447110a09e45854b6196c2286251bc16b10c928fe22482db086228fc51b8a2f11ee25d2432c45110ca261c5848be114de263c4308bcb135a0b6c4948405114526b622989ad13f529be228898704f62c242248a6f089a05f40bf810d14e529be53789ad07ca2864548885914ae0edc49c886f089929be2288b09067628a44c38be108a60b6c53789f316ae10145574861889a05fc0be810d14e5219622689871612300422488f110ca218442e8989021a05fc0be8bfa9313262459e891693130b6c60084491312252c531845314ba0c5c4ec48a985b60c6411c802b1151261e226810d130e2c245ed816b067628942248ac9068a2bac0ad8142915f113c4578233075a21da4c3cbdb130e23e45da844c91f32f6c4c3844f02d6112447c844c976b2c241a28bdb089e0b6c0b5833b15922ed456189eb16fe111a5dac10d178d26a6224833b068a11340b5810d178e2b244d4896890c72dfc5648a8097b72f6c226485b90b6218c5da4bdb96122f845ed84370802101421c8451021a2f1c4cf8453149a1144086833b145206b441c819102fa2eea526c44912c2244c0b0804b009e2e3c4de895d134e0a3c5264bdb889a2f6c4fd810d02fe05f45dd4bdb889a2c2416d8451067604344cf845317b610c40b08a65089225ac1a2828f149e050a5edcbe108a2267c2298b0910d6043416d833b1802241c22483451686221c5ed83fd087210142008437162227e454088e1165a07fc43b8afd05ee26d452b4bdb96122f6c435833b180211245a1834502b6043416d89a913c60534540804b009e23845a489bd02462d7c54d8a62949f114c0868a6b0096013c4708abb137a0d8c5af8a4e94cb043419d8a29035a2e740c8817d14e52a6e54d8a64933f27144cf88e112fd2f6e0868b090676113c5ed8843146608cc1d6842506b6111c60089cb138a26a42248bc708a62a045a18a0d10ee238444988bf1542289c45689ef16aa29d2451c45104f6295c4518add09760bfa584c44d08962f9e02889e29087113c5618843089928264d18a0917ce189c58449d785ce0d144eb48af889e0eb44574bdb889e08cc5ed4b619522226a529caa1117e294c5134b579312114a5f0cbe1089927e602889e2966f172c2e48b3704ce27e2421c8f513c52cb6228845316ea2cb44f78b9897832f044218b5697c32f840ad810d13c62f044218b6117e925864b0844697c304342248b9d17c221ac16d887902fa2fea4bfc97f088d2f6e5008bda97072e0c5e948db8356236a4a6c8771299244e0b08912944b113401581ad021a05845b68a2511cd2a2653d892a94fb04345f8c05114ef05840a14a7382c2283c0a1489d804601b444e494193a22faa4c2c98517d52cee4728b3a96132c244a04bff97fe1c3c539871f14ee2fc453e8a8917012ca65388adb14ee2ca25c0cb8113ca25bc56a8a78974729dc4f28a7d174623543e1896f12662812495c92b11c523563f488d4940b1fa45024b818fd6235253cc7eb140922ce25b88b2942b0b9450a48db839e236a4b6c96d08952f6e5ed844e90a3214453c4b0996122e044ef4a15849a2852469c05111a5261608a8984935301444f14c01980226a246dc0dd11b526a64d48af3089926a646789a902062d94468844e96cb2d944d48bcd08a610845558451076a040c0af843708720cec216814312e62f14027804b076628344da8abd14a22a7c14789bd13ee2a8a555c15f0206067c5558b90979b26a40818bcd11a2113a5e6ca0308a62d945e68a1c919b23345c549a99352114c5b282e706762de44cc845115f20ed420f8439086e287c42b8203164609f41f88aef06aa295c5878acf164226d45c68afd156622ec1b98920943f2d945bc89990fd2287c34d85a50676114451489fd0eaa16e438588e51256189c5c089c711c62ddc22387cb08a611444d8841f0f46113c4c987470f621dc4226871b16b6213c0d6810d11a600ac5e880f11732289c5078b0f13aa21144ef89f512062fe447489ff10762cbc5654999943e113c22681ad021a2d445dd809113312e460a18b91153d2de64d4845316ca2de4446888908a2) (ReplayFast.packedGroup 6 0x219c2278083088e24c45ef89d108a124f619d844f04660c0417e893d178527464e88bea97ef2fdc22a89ed08a62d1408188d1089e2a945be845102ce2d9c4848b4508a62df42288167020627044a04b7d91a228cc4f64aa588a62d142248aa508a211545fb82e711a2113c2298b45020611245be89dd088d23465a2810311a12a960b38aa497ef112c5fb8b449213111c1a0842107060eb4484894f13862d141ba8a7e93db114c5a289ed08a2244422649ed88a611544f688eb11f6112c1788345168a040c19d89e91696111a4f4c1a513d20ac40438a47130923ee5a2815f00a223ea475c44f16d22d124f6c4491802112c2248453168a27b422881a90126059c47549ed889611242298b450352024c4f688eb02ee247459f845308962d1458382e113ba1152583cb07088d2cfe22984490352112c049844f168a23ac59f890c968b11345a289cd088e2b0c08688f513452d165a28bb113c22f9c5bf88e181061124470833b150204345e34bb1976227345f38a03067608cc1d6886505c211444358877084a237a5a2c9cd17622f9c5a28a59021a11244488453131a24025a2c9cd176211545f3886505c211444358b44976321945d88b85126a278404689b6926b1c2c4328bb1139a2f9c0868bc7158624d4387896d0d3623946008b3b138e19b452d8bf9127624ac5bb8b2b179e08cc1d6833b10ee11241708a1315b21ec422987cb0ee211443d184251362226c42d8baf13762ffc5008401080a2e6c5a34bff8e362ffa5c2c70b10ca2ec44e68be7021a2f1c56189350e1e08cc1d6833b10ee2b643d8845302b605343e5877111ca300459d89c7125625b434d8b7708921d545c2834515022fe444388e1165624ec4c889e1179e11443d189ab128a26bc45f8b29144e2e0c4ca81270e892ec60868bb117ce11544c38bbb106e2c744e6833b075a249c53688b2963b04346008449139a0e241c38b1d157629b45074bbb930e273422a8be718021124501886505c211445dd845312ee2b1c58d8b4715da04ec52e893e930f273422a810d12da2f9c600844914060eb443282e1068a261c4d0889108a6275c5888bd711ea2c724c3c9cd08aa1084600844914060cec228898714d223fc47a8b1b1502214c5a388e108a604ec5b58a9915fd2f5e210833b046621dc5408bd7055a2c6a4b6cbe710ca03344c34be7889604344ce49cd939a111c5f3844b06762194170886b12da11242278b6d12c22e745364961939a11440868b6d12c211240d6897f088e2e74541817d14e527365f3844b06762db443589cd132605ac431499397ce2db42258993139a114443289c512d60314063845310d6043419d82e1068a10c4147816115d229cc5c78a4f02fa089c4d38bcb10ee2ab448d496b88a6043419d886505c225ac1a28431051e293c53b49cd96da273422449938f962f9c225833b0d362db43a3844f10ca0b8438588e50eaa30044c984491676271c4958b7702c61dc44f1810d138a2f6447a883f009e2f0422987b1137a282c4db89a708a21e8c5c289b1068a2d0c540896d17f2221c43a88e1126a2cac5f78ad713162dd459449ab836a26ac5ba4b6d96da2fc45148451021a115443282e108960cec435834512da111c0d0883715d52db62248a2908a2113c4328b6d108e29b25f8c10d17e12686225815b13422d44086883714e528a6514833b08aa2a14426844912c219b4086844f10d62d3422988d308aa2d3422983b510ca0b8420f8a2910d62a144268449021a2b942158a21087205845c7895d073e2692469c75502b6234c568894308722574544883714d92a2622789930e8e1c2c4728a8914f62cec52d891911a61a6c5fc8b2b131629c422a84490f96114c1da89b10f6219c44b086390ee2107c3d18a57174609f456d862715ae20c42dc8a08969b21342248b4d12c128a60868bf1089521364268c01067628a40d6810d10ca2e645e881ad109a0cec514810d032205dc4344bd188a62f4445b484d821a2fc42254bd182c204345e8884d109229ca426cbd1109a2322432c865089921d60ff887510f60c9c57e486590ca115459b894d06761144086816115e20d144d081a1106e2bae0b0814314e62bac1588ae293430d1408682e70676111c4d0814295e311244328b37129a0cec578844f08a2244c5b6804b009e02445084a0f806e08cc21083ad02c20cec47a804b009e283c5758a0d10ee281c4e980f111ee25ec5cf889d119929b60868b5114e52406229845508a224040d08a0304660eb4173833b07062dbc2158a6d078a0f0c4a8894716a62c844618a15136621dc55b88af137e04a45e248af915e290c57d82850736295451d4aa3888e2b0c47a891295e311542248c0115e20e0c2178aa3169d22460d38167112123fe227841d075a0d6c47f8c010466280c2248a69163d2eee0d3810d112205dc0bc8bba929b219422a8b37129a29f422983b5085a300457c8a23089210e42268453051e0d14216833b076a2a14178810d11a621ac4838a8112ba0abc15889a516ba289c4528adf044e220c43b8ba694fb113453e8b4d088d2a1620c83ef1509253659b886508aa0bc44a6845311ba0d14226810d178e21f419d8967055e27aa46ec865166e2534229898d089e11541da82f1085e29f4223841f11ba2b9421c843707420e7c226833b0892020c0868907178e))) (q (ReplayFast.packedGroup 3 0xe0c2108b6f078a0f0c590893c90cf112c5f4cbe9168929165228867180221f2433c44d10ce113c41b8aa290fb113443e844a906f20dc2264867889e219c22a8451083a23141da8449089a2d1407f8b17089a2d1407f899c962f112c1788345162e0e241c3890f15760cec5354837968a20dc5f54a4596d22d125f5cbeb02da2912433c867180224c2433c449168a040c433897306762f7c5dc804f009626f44458a8097bf2fa45a24867968a2fa42254931968a2fa422548c5968a23145a2893117d2112a498c93110ce0cec2248b4517be2fdc2298b45089205d44454bdf92e62a02498cbe91689219e2298b4517ee) (q (ReplayFast.packedGroup 1 0x24b45198a44925b24b45a24bc7968a03fc5e3844710ce113c119834116e1219e4968b44918b23145228455168a03fc43382e716de2da45a24b6f889e) (ReplayFast.packedGroup 0 0x2f1c579844c978f11345e38b45118a2fa422580ff125a11444708af4925b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400600000a000006000000004000800088400000010000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400600000a000006000000004000800088400000010000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400600000a000006000000004000800088400000010000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 82, 87, 91, 107, 122, 157, 158, 181, 183, 205, 206, 218, 234] 0x4000400600000a000006000000004000800088400000010000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j14.mp hpred)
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

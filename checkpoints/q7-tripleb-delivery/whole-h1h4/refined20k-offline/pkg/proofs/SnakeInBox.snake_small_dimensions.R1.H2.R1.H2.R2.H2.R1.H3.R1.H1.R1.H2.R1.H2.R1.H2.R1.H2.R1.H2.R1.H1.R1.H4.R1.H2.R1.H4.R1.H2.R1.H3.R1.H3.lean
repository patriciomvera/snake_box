import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1386694d0)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xc214427811) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1558fa)) (leaf 0x2402803004003004)) (.fork (leaf 0x1ba2844e895) (leaf 0x103e003fe)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1478de)) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1e62dc59893) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x144e82286)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xc217c2d81f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ca2b452825) (leaf 0x10fe18268)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x165ec4298)) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a625449883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc2d7e23c)) (.fork (leaf 0x1822fc5d89f) (leaf 0x13c8c8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 38 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 60 1 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 42 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 51 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 5 3 (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x13de744e6)) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xc21642a819) (leaf 0xd8daa248))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2bb)) (leaf 0x7a0d40e815)) (.fork (leaf 0x1822844f891) (leaf 0x10a60d418)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x15b6af292)) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13623445883) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb9d6c236)) (.fork (leaf 0x1762cc5589b) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x149e8c288)) (leaf 0x1ba3344e85d)) (.fork (leaf 0xe21bc3582f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x114e22442)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x173ee02a0)) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b22844c889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc9d8c240)) (.fork (leaf 0x1ce35c638c3) (leaf 0x13365f4bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 40 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(start h 5 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 48 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 2 6 (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 43 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 55 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 7 3 (by decide))⟩,⟨(up h 99 [97, 107, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13b66f280)) (leaf 0x1be33c6384f)) (.fork (leaf 0x1a61cc2d853) (leaf 0xd55a3246))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1578fe)) (leaf 0x12222408809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x107607262)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x156ea6290)) (leaf 0x1de39c53867)) (.fork (leaf 0x14624c41803) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb5d64234)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x144858)) (leaf 0x1b235c64859)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x20238440861)) (.fork (leaf 0x1622a452889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x16ced229c)) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc658523e)) (.fork (leaf 0x1ca334628c3) (leaf 0x12f65727a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 39 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(inc h 47 5 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 1 5 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 53 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 6 3 (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x141e7c284)) (leaf 0x1ae35469853)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf616c1d81b)) (.fork (leaf 0x14e29451883) (leaf 0x10d613266)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x14b866)) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19a2744680d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11d88a)) (.fork (leaf 0x1822f45d89d) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x14d693524)) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de39c678c7)) (.fork (leaf 0x1e22c456831) (leaf 0x117e2826c)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x153876)) (leaf 0x5702e)) (.fork (leaf 0x1762744d81b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcdd94242)) (.fork (leaf 0x1b6334658c3) (leaf 0x13666527e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 41 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 44 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 58 0 (by decide))⟩,(filled h 22 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 4 (by decide))⟩,⟨(up h 101 [102, 97, 109] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x13a66d280)) (leaf 0x1a233c4784f)) (.fork (leaf 0xb615429843) (leaf 0x123816))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1568fc)) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4d897) (leaf 0x105e04262)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1546a128e)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1f61ec3585b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x11a804)) (.fork (leaf 0x1722dc53837) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x145e84286)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2dc53827) (leaf 0x110e1a432)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1696cb29a)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc4581300)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x12d653278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 39 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 46 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 42 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 52 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 5 6 (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1428d4)) (leaf 0x1a233c66891)) (.fork (leaf 0xf21642a819) (leaf 0x12589a))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x13e25c0f817)) (.fork (leaf 0x1422744c821) (leaf 0x1338b6)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x15e6b5294)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19a2744688b) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbcd722e2)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x14c69128a)) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac2782f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822c456891) (leaf 0x1368bc)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x152874)) (leaf 0x7)) (.fork (leaf 0x13e2744d81b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xcbd9031e)) (.fork (leaf 0x19e334658c3) (leaf 0x1346614c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 49 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 3 5 (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 44 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 7 7 (by decide))⟩,⟨(up h 101 [102, 103, 97] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x141852)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x124818))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x2b3)) (leaf 0x13a2340e80d)) (.fork (leaf 0x14227c4e891) (leaf 0x10960b414)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1498e2)) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19224444809) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb7d68236)) (.fork (leaf 0x1722dc54839) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x148e8a288)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762b45582b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1706d929e)) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc7d8830e)) (.fork (leaf 0x1ae33c648c7) (leaf 0x13165b27a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(start h 1 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 43 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 54 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 6 6 (by decide))⟩,⟨(up h 99 [100, 103, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x142e7e284)) (leaf 0x1e635c69893)) (.fork (leaf 0xba16c2a81d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x15a29416825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x10e615266)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1626bd578)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc0d7a2f2)) (.fork (leaf 0x1822f45689d) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14fe9828c)) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1d42a835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239c728e3)) (.fork (leaf 0x1762dc59893) (leaf 0x1378be)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x154878)) (leaf 0x7506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x122814)) (.fork (leaf 0x1a23344684d) (leaf 0x1376674cc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 41 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 50 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 4 6 (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 45 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 59 0 (by decide))⟩,(filled h 52 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 9 0 (by decide))⟩,⟨(up h 102 [104, 70, 38] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1408d0)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xc214426811) (leaf 0xd259d338))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1857032aa)) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1318b2)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x15369f28e)) (leaf 0x1d2394628a5)) (.fork (leaf 0xf61cc3585b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1e62ec59893) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x145683286)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfe17c2d81f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x110619430)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x14d8ea)) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a2644a893) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc357f2fc)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x12c651278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 39 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 60 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 46 5 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 42 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 5 4 (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x13ee76282)) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21642a849) (leaf 0xd9dac248))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2bf)) (leaf 0xea1541a815)) (.fork (leaf 0x1822844e899) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x15deb4294)) (leaf 0x1d239c728a9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbbd702de)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1458da)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xde1ac3382f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da394568a5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x115623444)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x176ee62a2)) (leaf 0x5)) (.fork (leaf 0x13e2744d88b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcad8e240)) (.fork (leaf 0x1ae33c63847) (leaf 0x133e604be))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 40 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(start h 7 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(inc h 49 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 3 3 (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(pinD h 44 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 56 6 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 7 5 (by decide))⟩,⟨(up h 99 [103, 107, 35] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13be70280)) (leaf 0x1de37c6784f)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd5da4346))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x18c7112ae)) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x108e0a264)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x157ea8290)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x18628c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb6d66234)) (.fork (leaf 0x1722dc5a839) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x148689288)) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61b43582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023e440879)) (.fork (leaf 0x1762b4558a3) (leaf 0x11361f26a)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x14f8ee)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc758723e)) (.fork (leaf 0x1ca354668c5) (leaf 0x13065927a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 39 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 47 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 1 7 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 43 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 6 5 (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x14267d284)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xba16c2a84d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x14227c1081f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x10de14266)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x161ebc576)) (leaf 0x1de39c6786f)) (.fork (leaf 0x19e27c4788b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbfd782ee)) (.fork (leaf 0x17a2ec5689d) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1468dc)) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ea1d439835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x17def42a6)) (leaf 0x5d03a)) (.fork (leaf 0x17627c4d88b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xced96242)) (.fork (leaf 0x1a23346284d) (leaf 0x136e664ca))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 41 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 50 6 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 4 4 (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 58 6 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 8 6 (by decide))⟩,⟨(up h 102 [104, 98, 38] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x13ae6e280)) (leaf 0x1de33c6588f)) (.fork (leaf 0xb615429813) (leaf 0xd45a1246))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x188f0a2ac)) (leaf 0x14620c11803)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x106605262)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1488e0)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14622c41803) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb4d62234)) (.fork (leaf 0x17e2dc4b837) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x146685286)) (leaf 0x1c23646b8c9)) (.fork (leaf 0xd619c31823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622a453889) (leaf 0x11161b434)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x14e8ec)) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae2644b893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11f80e)) (.fork (leaf 0x1a632c61883) (leaf 0x13d84a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 39 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 1 3 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 42 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 6 0 (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14167b284)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1b21642a819) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844e891) (leaf 0x10ce12266)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x15eeb6294)) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2744888d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xbdd742e6)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x14ce92522)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x108a0f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1e22c456891) (leaf 0x11762726c)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x17a6ed2a4)) (leaf 0x4f01e)) (.fork (leaf 0x1762744d88b) (leaf 0x130830))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x121892)) (.fork (leaf 0x19e3346588b) (leaf 0x134e624c2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 41 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 49 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 3 7 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 44 6 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 57 6 (by decide))⟩,(filled h 14 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 8 1 (by decide))⟩,⟨(up h 101 [102, 103, 69] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x13d673282)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd7da8248))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2b7)) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c22844f89d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x15a6ad292)) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19226444809) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb8d6a236)) (.fork (leaf 0x17e2ec598ab) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x14968b288)) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1b43582d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x114621440)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1508f0)) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b22644b889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x120810)) (.fork (leaf 0x1ce35c648c7) (leaf 0x132e5e27c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 40 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(start h 3 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 48 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 4 (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 43 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 7 0 (by decide))⟩,⟨(up h 99 [100, 107, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x143856)) (leaf 0x1b235c69897)) (.fork (leaf 0xba1542681d) (leaf 0x12681c))) (.fork (.fork (leaf 0x1620c417811) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x134838)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x14c8e8)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x340580a012223846010) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11e80c)) (.fork (leaf 0x17a2b44e83d) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x150e9a28c)) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x129822))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1762dc59833) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1816fb2a8)) (leaf 0x2102202402803004)) (.fork (leaf 0x1ba2744d895) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd0d9a244)) (.fork (leaf 0x3b06e0cd1943104604c) (leaf 0x137e684ce))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 5 0 (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 45 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 59 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 9 3 (by decide))⟩,⟨(low h 102 [101, 98, 110, 118, 70, 38] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x140850)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe214427811) (leaf 0xd1d9c336))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x184f022aa)) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2844e81d) (leaf 0x131832)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x152e9e28e)) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xb255d2b8)) (.fork (leaf 0x1e62ec598a3) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x144e82502)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xbe16c2781f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x110619268)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x165ec4586)) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc357f23c)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x12be50278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 39 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 60 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 46 4 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 42 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 51 7 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 5 4 (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x13e675282)) (leaf 0x1a233c668c9)) (.fork (leaf 0x1b21842c855) (leaf 0xd95ab248))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2bd)) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844f891) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x14a864)) (leaf 0x1d239c728c9)) (.fork (leaf 0x15623c45883) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xba56d236)) (.fork (leaf 0x1f62ec5589b) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x149e8c516)) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xde1ac3384f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x11562326a)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x151872)) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b22e44c889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xca58d240)) (.fork (leaf 0x1ce35c678c7) (leaf 0x133e6027c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 40 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(start h 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 2 7 (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(prev h 43 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 7 4 (by decide))⟩,⟨(up h 99 [103, 107, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x13b66f4dc)) (leaf 0x19e31c4784f)) (.fork (leaf 0xea1642a853) (leaf 0xd5da4246))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x18bf102ae)) (leaf 0x1322240c809)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1328b4)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1576a7290)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x18624c41803) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb6565234)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1448d8)) (leaf 0x1f23646b859)) (.fork (leaf 0x1ce19c23827) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c440871)) (.fork (leaf 0x1722a452889) (leaf 0x13583a)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x14f86e)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc6d8623e)) (.fork (leaf 0x1ca334648c5) (leaf 0x12fe5827a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 39 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 42 [41, 44, 58] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(inc h 47 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 1 6 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 6 4 (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x141e7c4f6)) (leaf 0x1b635c698c3)) (.fork (leaf 0xc21742d855) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1422741081d)) (.fork (leaf 0x15629c51883) (leaf 0x10d613424)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x161ebc296)) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19e27c4888f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbf57723a)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x14685c)) (leaf 0x1ce394718c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1a233c668cb)) (.fork (leaf 0x16e2d459893) (leaf 0x11862926c)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1538f6)) (leaf 0x5b036)) (.fork (leaf 0x17627c4d893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xce595242)) (.fork (leaf 0x1b633c6588b) (leaf 0x136e6627e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 41 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 50 6 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 4 3 (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 58 1 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 5 (by decide))⟩,⟨(up h 101 [103, 109, 69] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13a66d4d8)) (leaf 0x1be33c6584f)) (.fork (leaf 0xe616c2a853) (leaf 0x123896))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1887092ac)) (leaf 0x12620c09803)) (.fork (leaf 0x13e26c4b88f) (leaf 0x105e04406)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x148860)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12622c41803) (leaf 0x12a824))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb4561234)) (.fork (leaf 0x17e2dc53837) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x145e84506)) (leaf 0x1b235c6a859)) (.fork (leaf 0xd619c31843) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x20230440841)) (.fork (leaf 0x15229c52889) (leaf 0x11161b268)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x14e86c)) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2744a815) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc4d82302)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x12de54278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 39 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 42 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 5 7 (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x140e7a284)) (leaf 0x1a233c66851)) (.fork (leaf 0x1b21e42c855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822844e891) (leaf 0x10c611266)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x15e6b5568)) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbd5732e4)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x14ce9228a)) (leaf 0x1be35c6785f)) (.fork (leaf 0xde19c2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1822c456831) (leaf 0x116e2626c)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1528f4)) (leaf 0x87)) (.fork (leaf 0x1762744d893) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x121812)) (.fork (leaf 0x1b633c668cb) (leaf 0x134e6227c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 41 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 49 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 3 6 (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 44 6 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 57 1 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 8 0 (by decide))⟩,⟨(up h 101 [102, 103, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1418d2)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x124898))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2b5)) (leaf 0xda1341680d)) (.fork (leaf 0x1822844f89d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x159eac292)) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15226444809) (leaf 0x12b826))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb8569236)) (.fork (leaf 0x1722dc4c839) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x148e8a512)) (leaf 0x1c23746689d)) (.fork (leaf 0xe21b43582d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622b45582d) (leaf 0x11462126a)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x150870)) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1422644b889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc8589310)) (.fork (leaf 0x1ce33c648c7) (leaf 0x13e84c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(start h 2 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 48 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 43 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 6 7 (by decide))⟩,⟨(up h 99 [100, 103, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x142e7e4fa)) (leaf 0x1e635c69853)) (.fork (leaf 0xba16c2681d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x10e615428)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x14c868)) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc157b2f4)) (.fork (leaf 0x17a2d45689d) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x15069928c)) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc33837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1548f8)) (leaf 0x79072)) (.fork (leaf 0x1422744d895) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x122894)) (.fork (leaf 0x3b06e0d019a3104604c) (leaf 0x137e6827e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 41 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 4 7 (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 45 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 59 1 (by decide))⟩,(filled h 56 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 9 1 (by decide))⟩,⟨(low h 102 [104, 98, 110, 118, 70, 38] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x139e6c280)) (leaf 0x1de3446788f)) (.fork (leaf 0xe214426811) (leaf 0xd2d9e33a))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x15687c)) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x105603262)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x153ea028e)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf61ac2d83b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb355f2bc)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x145683504)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1be17c2d81f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1722d41c835)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x110e1a268)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x168eca29a)) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2744a893) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc3d802fe)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x12ce52278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 39 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 61 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 46 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 0 7 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 42 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 52 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 5 5 (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x13f677282)) (leaf 0x1e2344678cd)) (.fork (leaf 0x1b21642a849) (leaf 0x12581a))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x63e)) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844e899) (leaf 0x133836)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x15deb4566)) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2744688b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xbc5712e0)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x14be9028a)) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1bc3582f) (leaf 0x128820))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1622b454831) (leaf 0x13683c)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1776e72a2)) (leaf 0x85)) (.fork (leaf 0x17627c4e89b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xcb58f240)) (.fork (leaf 0x3a06c0d019231862048) (leaf 0x13466127c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 40 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(finish h)⟩,(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(prev h 49 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 3 4 (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 44 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 56 7 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 7 6 (by decide))⟩,⟨(low h 100 [99, 98, 104, 108, 116, 36] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x13be704de)) (leaf 0x1de33c4784f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd65a5348))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x18ff1862e)) (leaf 0x19222424809)) (.fork (leaf 0x14227c4e899) (leaf 0x10960b264)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x149862)) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15224444809) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x11b806)) (.fork (leaf 0x1822e45b839) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x148689510)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61ac3182b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023f44087d)) (.fork (leaf 0x1762b45588b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x16fed829e)) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ae27c4b817) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc758730c)) (.fork (leaf 0x1ca33462845) (leaf 0x130e5a27a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 39 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 43 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 54 6 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 6 5 (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x14267d4f8)) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1742d855) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x7a0d416825)) (.fork (leaf 0x15a2a4528a3) (leaf 0x10de14426)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1626bd296)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e27c4780f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc05792f0)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x14f69728c)) (leaf 0x1ce39471863)) (.fork (leaf 0xf21d42a835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1762dc598a3) (leaf 0x13783e)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17e6f52a6)) (leaf 0x6a054)) (.fork (leaf 0x17627c4d81b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcf597242)) (.fork (leaf 0x1da3446684d) (leaf 0x13766727e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 41 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 50 7 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 4 5 (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 45 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 58 7 (by decide))⟩,(filled h 41 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 8 7 (by decide))⟩,⟨(up h 102 [104, 118, 38] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x13ae6e4da)) (leaf 0x19e32c4784f)) (.fork (leaf 0x1a616c2a853) (leaf 0xd4da2246))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x15787e)) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x106e06262)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1566a5290)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x18622c41803) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb5563234)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x146685508)) (leaf 0x1c23646b859)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722a453889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x16c6d129c)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11f88e)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x13d8ca))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 39 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 41 [42, 45, 105] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(inc h 47 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 1 4 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 42 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 53 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 6 1 (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x14167b4f4)) (leaf 0x1ae35469893)) (.fork (leaf 0xf616c2981b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227448821) (leaf 0x10ce12422)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x15eeb656a)) (leaf 0x1da3946686d)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11d80a)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x14d69328a)) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da394668c5)) (.fork (leaf 0x1622b448831) (leaf 0x11762744c)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x17aeee2a4)) (leaf 0x5602c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xcd593242)) (.fork (leaf 0x19e3346584b) (leaf 0x13f84e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 41 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 49 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 44 7 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 57 7 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,⟨(up h 101 [102, 103, 37] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x13de74282)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xc21642a849) (leaf 0xd85a9248))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2b9)) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4e821) (leaf 0x10a60d264)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x15aeae292)) (leaf 0x1e23a4738e5)) (.fork (leaf 0x11e23445883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb956b236)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x14968b514)) (leaf 0x1fa3746689d)) (.fork (leaf 0xda1ac2682d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x114e2226a)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1736df2a0)) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722844c889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x120890)) (.fork (leaf 0x1ae33c638c3) (leaf 0x13365f27c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 40 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(start h 4 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(inc h 48 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 2 5 (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 43 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 55 6 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 7 1 (by decide))⟩,⟨(up h 99 [97, 103, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x144681286)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xc217c2d84f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1348b8)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1656c3298)) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x12e25449883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11e88c)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x14785e)) (leaf 0x1e639c718a3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb155b2b4)) (.fork (leaf 0x1e62dc598a3) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x181efc2a8)) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2744d81d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd159b244)) (.fork (leaf 0x3b06e0d019a3284604c) (leaf 0x13866927e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 42 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 51 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 5 1 (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 59 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 9 4 (by decide))⟩,⟨(low h 102 [101, 104, 110, 118, 70, 38] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13d41e1837b07552a9e1da83a6954b115422889bc954714ec0904aa194e212da54fc6f30e112a7639e817f0e7d29a6279834514d12a6e2ae8312933702bc27649999332266a54cc4970ae2126a4d3c9a9134d2a5e1aa8a9586760cd2549c8db13a62372548c4dd09c529f61f184cf14f92a3e05884ec951b13b429380ac951712ec2b684c094c7298c16b84ec9513209c41c4a87911627444464a8591ea2a124d6c9ad11fd2a164d688fc9507103420383fe9503137426683c509c526c6277836113620d7a53fc2fd06020c424d5c9ab09dd29f6538843e93370b144cd89bd07b2111253dc4f104d2295a53cc3fd0ae60fea4d6c8f913aa23ea4d5c9ab135a0d7253bc385070626e2538c43914e129d61d4856d075d29ce1c0837f1371269e4d3835e94e310dc4dc49b3824a13c24d0c9a1136626f2537c425084e141a536c4450aee1102535c41b0ae61062534c4d10721299e1bd84fa94cb275413f4a6380c20b642794a61831e13d252fc1d1039626da52ec4f101ae09945004a4b83b6292a52dc4f309a60e4252cc3471371295e08f84f094ab10742b8841e94a711f423f89b894a310a421189bc949f083c105843f149b133c27d4a4b83aa26da524c0b3016a26ea523c547070d291627981750a7a05c2521c20d041226da520c1f303f226ea51fc917124d280e501879e947b280c3ce4a3b94061e6a51cca030f3128de501879693bf277c35a4a3593be1aca519c9df0d6128c64ef86ae945f277c35649db93b61a9a516c9db0d4928ae4ed86a29453276c3504a2793b61a7a4f0c9e10d1128964f08686944727843424a2193c21a0a50fc9e10d0128764ff8678943727a43114a1993d2188250bc9e90c3d28564f4861c942727d430049ef93de17c2508c9ef0bdd27c64f885e293cb27c42f049f98ba627e44f285c4941f27e42e04a0d89d2018a505c4e90079282619083230a0d281e1e984a307cd281605684ec94071e4c4e287949403046c27849918bf217ec165805909ed278633e89c30cfd276e34d869d13bb13c406c834909e527ae34585390d19279e35b86b913c7041427849df8d52272c35549ed85e2022c27a49fd8cd2199c299863c931f194404d865293ff27fc33186510ca627cc4ff89f713d2198c4c786130c4618d44ff89e913ea198c4c786650c92192c31e86310c4227f430849f38c4e14bc314498f8ca6194430485290c1527fe4ff898f13d218944fb861713e6181c4f785f713da277c4f189e713d627744ed89251246161a4edc9db0b2927764ee85a293d727ac2d649e793ce16ea4f1c9e30b95277e4ef85da93db27b42f4498f93d227dc4fa89ef13e218e431d86270c52188c30986150c12182c30185f10bc6263c4f289e10b8617142df85b3132216c24c7c5d30b9a173c050898e93ff27a44fb89f50c9a193c31e89fb0c6a188c30a89fd8c0217e429185fa93f718f4313852d0c5127e64fc85af137e16c24fcc9e10b65263e18584ec93d318644e4861a93ef27d44f9860493eb27d44fb89e913ca27842ea85d70b9e170c2e285bf0b66263c2d849f793e217924fac9ef0be527ce4f989f113da179a4f9c9ef0be927c62ee89c70bbd27be2f589c10bd927b64ef89e90bb1277e4f189df0b91278e4f389e30b71279e4f589e70b5527ae4f589ed124624842c249ed93b6164a4f5c9dd0b4127a64ef89e50b8d277e4f189df0b6d278e4f389e30b51279e4f389e91242247c2c149e993b616424f3c9dd0b3d27964ef89e10b69277e4f189df0b4d278e4f189e5123e24742c049e593b6163a4f1c9dd0b3927864ef85a513c2278c48d89190af9278e4ed858a93c327742cc49df93be278448e891b0afd27864ed858c93bf166c4eec4e90b2d276e272858893b300242ac800a93af00242ab800a93ab00242aa800a93a700242a9800a93a300242a8800a939f00242a5800a939b001428b80069397001428a8006939300142898006938f00142888006938b00042878002938700042868002938300042858002937f00042848002937b13ac2738502937713a427285009373139c27584fe936f139427484fc936b0f3400149b386a6001a4d8c351000d26be1a78006935b0d3400349ab8696001a4d4c3330005269e1988002934b0b8c00349a385c2001a4d0c2df000d267e16e8006933b0b6c003499b8582000a4ccc2bf0005265e15d8006932b0ae400349938546000a4c8c2a10005263e14f8002931b001c14e80049317001c14d80049313001c14c8004930f001c14b8004930b000c14a80009307000c14980009303000c148800092ff000c147800092fb000c146800092f7000c145800092f307240024977838e00124bac1c5000925ce0e1800492e30704002496f836200024b6c0ed000925ae075800492d303a4002496781ce00124b2c0e50009258e071800492c30384002495f81be00124aec0dd0009256e06d800492b301d4002495780e600124aac0710009254e037800492a301b4002494f80d600124a6c0690009252e03380049293012c0024947809200124a2c0470009250e02280049283010c002493f8082001249ec021000124ee002801f000d24e6002801d000d24de002801b000d24d60028019000d24ce0028017000d24c60028015000d24be0008013000524b60008011000524ae000800f000524a6000800d0005) (ReplayFast.packedGroup 6 0x2dce51886d295db28c43684a3f920628fa4d6c8f713592ba64738ae8960323945804a9391922a4a507c8c7141d279643e89e4942321ec5084a8790f22a1c5768884950f2a1c4484b71907e2dbe4158b6d903a2dae40389e98fe22b9657787dc94431ebc5104a298f5a28a2515c7ab14552bc63d38a3295df28dc5778af10f4a2b943da4af195e21f0a577caef0fa1280e3ba8a02947b1dcc51e4a3b8ee228ea579c76d147128de5b48a3715e61dac4f4877a95e72bcc3c44b698eaa2d9e3a08b658e562a4638a8ab78e0e2bd63788a1f8dba289e57386c8945f19b456f4ae795d62b9c5178a270d1e19ac50f4ae795ce1aea575c655142718ac31f4a158b7e28524f3c5bd142928fe51f89e7142624324f3c9e7122928fe51f8aeb1426242a575c9e712252a4e54988d915d62342549ca9311c1283e50788d715d6233a507ca9311bd27964f28aed11112796543889494232844576888694232a1c449499193222bb44414991950e223a510ca2113222b943de499195e21f2a510caef0fb128a65148a2115ca1eea510caf10f9128a657787d6945728ac5148ae50f7128a657887c694572bbc3ea4a33946628ac57287b694572bc43e24a3395de1f4a501ca03146627a43c14a3395e61e4251eca3d146627a43c04a3395e61e3a51dca3b146627a43bf4a3395e61e3251cca39146627a43be4a3395e61e2a518ca311466288c3498a2a94632b9c35f4adf95be28c45148a210d212b7e57386bc942b285456f8991142227945078af49587234c25a88d49383270402f8ac2959b05e40638acd15912a564e18a94959f2b3c27d4ab9893e128455c8ab693b327645484a7f94fe13b2540c9d91501281e4e68a06933713bc08885370225269e4d384ee951b2a344cd4a7594ea13d25b1c9c900ed2d861c984f2939f273c1e54b5f86c613ba5aec21509ed2d6e4e283ce93ab275426c4b59875613d25abc3a709e928365318a0c96ab27140d94b53938e0af25a8c9c301812d3e10b84f6969b086c27b49d193a209225a5c21909ed2d264e0804c968f26fc0114b45824213c25a1c9cb01dd274e4e9826e968304742784b3f822e13ba59ec11109dd2cee08a84ee9673096427c4b3793860cd259ac16f09e52cce0b684f29663273c0d74b2f82e613ca596c35f09dd275e4eb84e0965712ec27d4b29897e13ea593c4b709f52c961d684f49647130427d4b21897a13ea58fc4b909f52c7605584ec963702a42764b19862213b258bc9c105852c5618984ec96270c3427649f3861e13b24f7c3a909e92be61d284f495ff12b456a84869447288c57f867113fa199c3348673063e13b432986570c822be431389ed0c512bfe57f89ef0ca619444f989ef0ca22bfc5898af90c8618ac50a8adf132228444f28af5141e16f428c85be93e718f432089f315f12c4e313807d0c512c464288aa510a52c3e27a83b515552c3608784ee9617077c0f289b69613021c04289b6960f13c408080d114012c1627880cb025226ca581c4f90a9a096257acaf50ba127be4f7865a95d32ba44774b0195d223b257fc9ef0cb926464c885fc95bf2b7c3064afd900607ec4024afb8e7a0e5439f49f990a2112c4294a1d8e7a0e5c39f498f948608e411849fb939a26ea4f4c77914361dda4fbc74b0e9a1cf439f87310a921ca24fac803085620124ffc39109e52afe55f82b709d9286609184f094b713cc16a8a5a9437286c50c81ad09e128661e384ec943713d40d281a709e60f2427649e185aa0c324edc227089613da4efc9bf054927ae064834109dd2bde57b89eb13be276c512869913c2286c50c89ff13ea27dc4f486790cce19ec31389fb131e18a433482fb0bf5263e3008615131e18a431386690cce18243058097061213b24c7c6230c22188431b8649131e197a50cca190c6228744fe8644943728744fe8a1b0c9219844ff867a93d72b9c3614af78dae1b5457b86c513d61b1a57bca250d2a28b451a89f195ce1b02512ca2513e227bc3308af71436192a4f8c67713de196c32886530cea19a429a866693df2bdc323864513f62be650b862c95ef285c50c8632942f285c57b8af913de27c457a89f895f326442ff4af795be183a57acaf509da173415b85ce95eb173455f85ce95e71e144e7878695e31efc4e687c095df1f341f787ce95db2bb4276887f048e2202576c87f08da2202575c8cd095e232a574c8eb15aa23a2509c90713ae24224f3c90f13b2244250dca190c6e286c56f89f70c25286650c89e71322284a4f3cadf0c212b9e35b8ae70d6e279c27a83590d712b9e27786b901fe13e2572c7b107ca1eca571c16b09e52b86278812d005e295a56fc60914c6182a56ec6670cd20cbc19489bc92bb13c408d895d023d2b6e27d84b70aea12fa56cc17509e52b5e1b084ee93c7278c1ac84f495ab132c13a84fa933b13b4187899d15a70c644de4ad18282050c4db4acf898e11c42604acd8a4a0562565c4ef01ee13bc063812902292b260bc80c702b52b1e04a83b5005a13ba562c27702fa055a561c14300992b0603d84ec957f00ec2784abd84b60974282499d89da0c3c4ce830c957705ec4dd4ab986560cb42834ab7894a128424f84a3137a0c941938506956b22ec25388bc95670554290815895630db41b48506955f0dac1b88506955b25744dd4aab89ea0d541c183a69553)) (q (ReplayFast.packedGroup 6 0x2bb45b34c6f899e2c8a636c4d3164131ae125824d136d31a6156840298cf131c27d4c6589f610b42678bf297eb092c5fa4c6390d628424a7c42d09f530066008b8e97f701e407a8bfa98bf317c4fc84f69297252c4a78156950f2164615cc2b10d22a1a4abc6ed155e1bba4aac95512b2055a4a9c95312ae055a630c37906ee26e262fc851045a214a62ec6690cce02e460d84ec93df27bc2b58b5698b7200c2a7880495d32ba46014c59981213c262bc4f5077e0ec45ac4b3f89de2cfc28d8b3a98ab08d427b4c5389ea2be42b08b2498a30dcc1698bcc989f13cc3938afb189b1cc43a34c1189de0abc6084abb82f22aea4fbc74d13ee1c9c3984acf899e2b3a625c1b703d931264fe8be11379311e61488a8988b13bc07d8b0c955b09a45004b1d963614ac58e4bb782022eda612cb3b184a2ab2553c4f517762a9a621c3c313fd31061da80c509dd2c36277825f161930de61b84f0961b00b45864c3f818605e45594b5b87c22d6a59ac4f3165e149c59a4c3d89e22d1428e8a18987703140cc8152987306740a94c37805e30d60d48a00986713dc5a78b4d00a206dc4db4c3180aa2d3a4a6ca05129a2c6a617c9f5101926462688b2695a70c5c5694b3d961a258c59e496582a625940ab4bb985ea0d5c15a8bb8971b116c22f85069463279c36d84f109de1b1c5f38a310dc61bda600cc011719300e6018c0113212a1e6008a8695db279c5764af397b62bca577c9e717b6285457787f894572f6c5154b6593ce28545b2875c94532f6c5144b7d97b62df24f8c9e713e130b64f38a3095cf28544f38ae696e7279c5b94b6b942a2f6c4f38b6b10812b964f38bdb142a2b924dfca1513ce2f6c4df4a3993ce285451c4a9193ce285454849e9942a279c5ed89e9103d2db650a89e716d92a4e50a89e716ca1d5a50fc9e7142a287a513c9e7142a289a517c9e7142a28ba516c9e7142a28b257ac9e7142a2bd43994a2594462892561cac31525283e5618a0e9723300c5c84b8f98062e3a508cc0114212796600887113c930ae601889c9853300c44f4c2785d60bb44dc49d788be275a5a8c0d516a1309658689451675298627a853114c1308e54e874a97e7131c5f94b5f89de2d7c2b28ad698432d042a089b2983f1cf40c3873e983b13ec1bd84d3164d306e334831f0ccd306631382e90c51305e5d88471153130564f5833f02b5304e27a837b09ea2aa41e18569074930461dd8b2c981f28544f386db143d30361f98c0b88ca115a604c4f904be03dc59c4af781ae28625ffcafd0fee1f6c3f14c0787d20fb44dc4a2393ce288c60386d9180a2ffc57b4c0793e22bda602cbe70d89300e44b84771131279e34589eb0d19285650a82b113cd300643a846110e52ffe5188b7297fb00d45fdc025168d265658c899516252fe618d831d0a0d2fde27689bd056626725fac1bf16a92fce2388b2a9693016c5a44bf189a62fbe16a843e95bf1bb409e86ee93fb1cf41cc873e945b28b44fe8ade97db02fc5984beb8fc61fda5f4c6ed06ce1bba5f3c6ed02621bba5f2c2d113712f8e389871a97c31cf41cd873e935f2d844d789fe97bf078c0ee89b697bb00bc5a04bdb8f420f5c3d1499f888e267c21f4bd9866e2cda5ebc4d305aa296c4d78b6097ab0ad452a4bd3909221725a4c04f16912e9e01b8ba697a3276c4dd4bcf8e361cc25e6c2c7162d2f2e58a855f13e52f262768317059e2c625e3c2d1162d268618c89a0978b0fd41fb848e978705840b28a00978301fc04089b6977f2be42b48b58977b0aa44ef4bbb86ae0d544dc4bb98556277a5dac9b715a22ed25dbc0d316a12ed606280f116a12ece1aa8a949763128c25289bc975f040c07b84ef13c62a9a5d6c4ef025a00ac4cd4aa389e22a8c52b4bab833e06ac2824ba9836e2d525d3c025010203d45a34ba581e603e457c4ba3825204b44dd4ba1833606445544b9f85e62c5a5cec1e703d226da5cdc47908f626e25ccc47907be2d6a4c8c89b10ee2642574c85510cd284e416884695d720b44204a5f9012207a4dfcaef0fe524a63ef87f295e31f7c3fc4af395e62bc255bc7430ead2da63a1875c94732bd43964a378e2e1cb2519c7170e65287e50f870895cf2b9c3724b678d961b925b6cae70dbd2dc636586de96df2dbc5b8885696df2dac5b7884296d72dac5b6882e96d727a45b5882093d32b944f4880a95cb2bbc57287f495df2bbc5b38a33146e1ea2577caef0fc12d9e5b38a3916d21dba5b3cb6516ce1d625b2ca9116ca1d12548caf515221cba57acaf5156e1c6257aca1f15ea1c2a50fca27143e1bd2513cae7144e1b82573ca2f15ce1b32495c92b125226fc01a8a5f00452a5e4e1847b07062a5a50bc26d007d28b65168a1695bf28b432b8adf15d619ba517ca2d145e284c32c4a9395262ba25cbc8b711852e5645c88c0972722dc4604b91914222ba5c7c8a111592e3643789e4971721344314b89909e21825c3c84d10c12e16413883a97071ffc40a4b81900220525bfc801102d2df651087ea94071d8c5014b7b8eca280a5bcc73b0e9d2dde39c874e96eb1cec3a84a258e221c8a57bcaf70e01288e57b86fe942f195c5174a2d945a285c3174a2d8c56190a51fc901147d28d6480890496e72dcc37449f196e61b9a57bcb7315ee1baa518ca310d9d2dce5b989f1146a28b45118a250d2d) (ReplayFast.packedGroup 6 0x283a693c0cd1a4b04dc6104d17882a104468b4d23867a1294245495380a6254a690c9751575282624f84a11411347e55f8039162525ce06b8ae2989b1c6c62689e693c30f0c4f0497192e225cc0f84bd986862f6268ec101136d346e50d89ae964b2d5c2b18b24985306346144a3d8e8e28f268cc28909f1334651b8a2f19a1345e24e8567093133de27984d519ed341663a8d0496c30b545b04d15902227a250ac63d09da194450a8c1b1a2732ac57d8a2894e729cc4d48a5a947328a451c8afb195534460948b3e961b13bc0cc8b0c9a1f1fbc4fa8a5e947f0dec5954cb7996e28fa677c25f19dd339e5b48ce716c933be0168cee94c313d40d18a6093fb27f456e4d0d98ee1fea685c0291335306607d8c18967b2cf44dd4bf7899e2fda684ca2d16e1341e16783149a0b1fec681c8111981340641e8aea99ff09cc02b815699fb1f6c5c24cfb89aa0f8c6484cdd8e261c6c5198cdc99f3212c42e4b8595e227d46694a298e262a446558cbd152525561758954940b02040f18a04950b0fb41728a8496f72dec5144a03940628a25becb7b16f928d65018b7c996f32dc51a49e993d22e12579c9e9106d33064f4883493e327c46604b7396e6330251ec761147932fe37c8cbe99af335c27a4ac798e62b1a659cc7119652ee61f68bb8989f0ddc23a83471765282e55f8a0a99e333c46274ab7956e2bca67bc347188713cc16a8c4296ab06ec5aa4b4783b22d1a4e0c0511381324e27683c317912a4e5498af2968f03d45a34cf199e2324a51dc83d10892d965b28a3a99eb2ec424e4a6189ea0644530499d932626e258ac4ed15a62c544ce4cf3953e28ca55bca39153a2ada518ca31197d330e4078cc299e3339c3a34cef847607b2676c4f10db62f9c5724ceb846a08c2674c6690176199a673cafb0e51338e6718af2963706a458d4ce5944222ca671ccc7156d334636384ef09e21b6c5f38cd0985f30bc6614ce18fee334a66fcc7101062be266ecc4f153a1d1a66dc185168533663af8a3c99af31841e18c5299ab1bdc65f4cd3901a330a504ca09176133465b88a9e999f20c44224ccd8a8a2cca665c1550a6e055a664ca9f0e39331e54f8a36998b1f943fb49ad908a2dbe4068cc31061312665889cd1891313e38e8c4e9977273456e4c4f8e4e313c3988cba93cf1d6c51d4a158c7a13b43288c1b14712f6e45d84a71179277e5b189b9056a277a601cafd0fb5297e4948a5e963b2c742764c8389da11a416a8b18995f01744dd495586f225524d2c9a514a125561698954983303145a84cb18e7a32c439f4b158abe2c524dec345153127264e489bc937f26fc52f4a85856a2ef2580cb01150932d665a8c19195e320c6018bdb142a279c5b78866981f32bc60c8c0e94bf32d452f4aef995e30646418aee96cb30646578b64970b32d45c24a89996a2a22573cc1915cd2dae65a8c19195e320c5b549bf983232bc4df4a39983232bc51c4a91983232bc5484b6d98322db2549cc19195e2a4a50fcc19195e287a513cc19144d28b660c8a2c953f32bc54f4af5995e306457a4a25995e2892511ccaf14461c443924cb7996e26b2542ccb71509330e65a8822998332bc3874cbf995e1c324f4ccb510492a6e27683c315a62a6c58c4bf787c61272495c027010e24aa5a3c027168d2f2627682e708d22f245fb4ae5995e32d460c8ae514be316c4f44cbd953a1c9a65dc7490e2628da65cc4c700ae13da5b4cb691475316e62d87ee996f23c426b88f2996b206465a88190862206a65ac4f7041e206a4fbc73713ed32ce50d818916b132c60c38185137532be3818cad0e09308e27987290e6a308a656c14909ea0df40a384f29953311c4594acd959a32a2655cab715e532a655d89bb00aa056a653c54d0461329614384f493db090c03d823098ab10ec21a842d18aa08c256ccabb15b128be5178c198c4e18a460c89ed09d9324e38e87311925328e63a87fa945f28bc5168c1b0ca5328616a8448993f27ac2434c9d94761d1c3ad4a61827e298251dcc8314752bce6418af2947b320c51e4b7b99062dea501cc8314052b966418ae4937f320c4df49e9990627a264dc4c317f12c8e56a8b22993308f427b4b47810e00cc5a34c9789f6137c21a8b2697c71d2c4fb8afb17c53256376836f0ddd324e54e87469923124c2bc8494991f27344de4c8d80a60252645c47b152932260be81770a09321e2798179019e2cd259bc347166d321627d843b164d28162768243006a2d1c0488a0499071da4639876696e72dcc36d86e299030bb45de4c7f95aa131c5a74b51828209345a84b4b80ae06640a989778a8a05424cac2d5132925e64bc8977169531f60de8b5497fb03f45fe4c7b891215bc2464b6385e60bd44dc494b825e04ac282495585922c5a4a9c95312aa252c5b14c79917e2124459885d18c6311a5c8c9f910b128ae0ac852502b52dd627b8b4b0a4a2d325bccb7916ea1cf439f87350e5215243934c2998e22d5a4f2c9e518512e3e4f28b8e947728ec51549f193e21bea5b9cb730df930a66148b90944330a44554a2994522f6c51087ec98ef28a43f44c7594521f9a508c86d142131ce0cd83bd09dd31c64f682f709d92ff603c8bfc97e72fcc27d4bd797ae13ca5ccc43717312fd60ef8bf497f700cc5fd4bb7849a2eda610cc2109e12efe5df84f496cf))) (q (q (ReplayFast.packedGroup 6 0x13b401c8b1a93f7317467489fb15b92e465098b909b7b099424949cf8772273a5eec4f1027a2f726b0c4f104d6035c6d981a9007235825eec4f103522f726ddc4fb085a134c5454b3d89de06e412f8b3c9a0320a45098d009b7313ec27a82e7182536de4f18a5c9b6b22ec25388bc951b2f9c27849479286251c5464d7189e2252c07b8c3c925310ec27d4cc399a6330c62d8928993332646b84db389e200e41358c34927f13ec21c8c6c994313546504b2b899e2caa4a2c945127e30826d8c225043e252a53dc03914f524ce07b893b126e24cc1328d3e959306645644daf80ae2b126d6cd61140136ae0ff8d5a9b5302d401480949b4f13e46d38a3096c3134c5b04da7876a369614384f4973f0e145cf4c8d816632326d1cbe319b12ab607b8aac9433286427849cb93962f425c0c4ef054e2d7a4fec9fd10a1336e09480c719b52dfe5bf8b8118b61fea5b8ca2f16e1361e16a846906292c7601c824316392ce627c825f167130d627880d7186931a66348429055a361a591c6e319a933fe02b815719fe2c8a64bc471192d299628284a714c9345e68b84831acd3686144828715f1367e39a874a9b3b33a46244ce18fde27d467049c9992a27224ebc3b709b6275a6cdc4b117f136661bd8b2893472b5465c8b5c9433032c0948a18930b0acc4c24b1989da0b3c58c89a308812cb659684ee9b2f04c450c49af89e60f0c16a89ae9b2b290c6b84b55836a2d526c9c8510446214a6c8cabf096a28026c7c4b514012f2e5e584ec93fb27f44294c1189de2eec256833f182132ee62e8be919762b7a6c6c1390a09295e278812d14ad362e279837b188535be27783551add2cb61578b2c9b1306a406b8c209b0f15bc1ff4d85867e2a7a6c1c221129536062788107006625aa4f0c4ed08d227824d9c3dd089a111a50cc4f11432147c4d949c997d2272456f4d7f9622271c5e84b0d89de03dc5864bfb83d22fea6bec26104ce1412550c2410466329a4c2c42914a92b8e56a8271165133366668ae2966f30ac680cd0110b5303660684f5050e13e2606c4df05f210d422c8c0c93ff277406b89fe953f13bc5dd8b2c9ac7060c6b14a81896611bc5404af789e2099457b4d679ace101249ec99b127a2a8a5dec3ed17792f8654e8be109e527c64f886ed16e630b436386c50a861bba673cce7153d34e669c84f095eb090c23583e314d5287e50f8af492fb25f459b4b5796ae13d2560c4651581354e6a984f892d725ac2784d579aae13c25adc47316b5349669284f093c327842764d2f9a5e13d2677c1d719dd2c7e27d8b290aee2c7a545ca8b09f527be4f784f4974f078c5d34c299a3230a2592cb2509e92ff60f28bfc92ab10bc4aa4bd197a221424bfc97f130a13ec2678aa09af70a1427c4935926a24c456f4d79927624dc56f4c3b95aa132465c8c3a962f0b1458b4a119422216442d89f910522baa6b8cd7109ed31be2388c6e97df13545f749cb93962c4264dc4c51935259627b805716ba2d3c4b2897512a526760f089ec93a7322455e894b13a52d4e2148b52935326a44ce4b33846e08cc4a5495992b225445994ac188d611a45608ca69aef09ec5994b4382f204a45a14bd190a6317c5e84d75850e13d26b9c37509922ca26b8c1b716b9295e0188a569adf13bc19c8c109adb2e746b5c9b7049635a60da8c7c9acf156c2004c3189ee09dc1148c309acb0cec4ee89f3026230f256bc12d15ad358e0d080b71661250650c89411401358629f8b409abf31c4177823093db08e44f64c6d98da13ea57fccad06f60dd456484f2982b305457f4ad995b213ca636cc6d0af6307265acb9b09f52cae1ba84c9165528fe27d84d1147d257e02a8cca92d32b541398b2892b7256c0a8896912be30824fec44f08a6141a5adc3d116b528e651c89fd19552dae5b58ae9196a27e44144d5d90b630aa4b1c1b903d9256e4ad89631841356e0fe8c88966b094c59a4d0b9a1626ea69fc4f1174626ec0668c3c96172c2c69f4d59819635026abc129019628626aac4af167132f627880f704d232f26a9c26518112ace0cc8abb12a6031c5594b0789e209a401c8b0697c71c6c611873717c533c609b84f095eb28bc57686e319aa1c7457a8cf1153d3546126824b178127ce15784ad06c928262768bb114120acc4f94c69885231a2673ca9119cd2a4e3948a92963713b402f8b1a9a6f0914120894a9a1f1f6c6874b17859a2c5a56fc6ed0dde13c456f8d36932313ec1bd899096d3256c4b18c3c992f13ec2678c9695af04f456b4cbd825a00c45514b658416321266ec71309e61ca454e8b6a953f28bc57686e319aa2dc454f8cdd0e262a445b28cbd16d1353e5dc89b892ef27ac4bb4d4d844a087259bca53166d352e4ee8a5a9a5b286c6964d25819634926a4ccad027e2a9a6a3ca89170d351612888b09a872aec1008c889a8303dc5d181269a7f2ff44db4d2b977634aa583c1a9160d25de639897698c313cc6308c4292a72aec4a989ba9a7b11741578a7896af0ed45ab4d3b984e2a9a636c4fb06f631b269ccd1d136e00dc52e4b57984e2d5a69bc137137534d650d81a31a5d34ce09a8c39826614124bbc977187134c65e08230959f13ec2168ace92cf259c0a84d2f876a0b9c53a496b8352297268ec1071a3925864b0896b187934b64ee8a009a570cec5964d29918a) (ReplayFast.packedGroup 6 0x304c5d0837b07862e9459f4be18c7a2bb436d8b22944f1c4c3628a2f0e3613bc5b38a27183f327460f87131ba632745f08be899d7090c6754d9d96e62de259dcc73076a2cea667c7e317a61fdc6318cd3199e387e5c48a871802387a4c4cbd117a5374631e8dd094731c4c31e8b71198e28e25cdc4c7173533e668c8cf89c1338244184e1f914a387a674cce9152128e651c89891b39267e238899e9a7b0f542568d3c95d311c44c84aeb97a6318c4f28aeb15d221145438e27914e25f455a8a209c4b33a470689ca9c472ad445f4e1f92fa28865108e1e937f1fbc4df4c23956a311a51bcadd146d36763898cab1b3a2a425bbc82916ed2f5616a8469068e29f41f68bd499cf339c6114b778fde20f45bb4c799af22f425bbc7e31b761fdc5bb883113ea334a709c4d31c252e565618b9496472c8c5174de3998e378c6a14b7f93ea2dfa573cbd1027636326eac82909ee2a1c6ae885110a6317c57582271baa343a61cc38d071e10fa710c83d16ed33e65c48cf9171e388270fcac31c3d2e565ca8cb697df0f8c5f74b23980a2c8a6c6cd8d138e30e2516ca2d180a2b9a5f2c46917ca29f2607c8a5181d38063f789f5170530e6428885317a208ac1118c3897e30f7c5f84ce18fb62f8c38d8cd91a0a2e2c5bb8c0110622e4c6708ac30fc632dc7008b01126a35e45078bd118f138563ed8e1496ef2e2c4228c0116ee38865c98c63158632a470fccb7117e2e565078b00944328845ca497d944222d2623cc471729303e62388b49ab7212c42f4b8b90922e2a5bbc84910bd288e5118b76944b28945bb4b7994462de26c2ca2516f12b0e4718ac29603238c5804df9874237e24a3c1d5128d349e69384f09c33386427a4cbb945a32ea6f7cdef09e125ee4bd8d849b5736ac6ad4983930613d25d4c2091751333666684f294c3298427a4b6796ce303a4c0c98112f92ffe5ff8dba96cf28bc5b34b318256065c0cf80bd1661383e1e182e71c1d38764288853162233562298ab09c37386c27c4ae795ce335264ac7db1929386e144828509f60dd42648d7b163d386626e83c516b1385e2348a6a92c707cc4b14e158fc633844184e1385a610fa6b9cd19050a35ca708cd19163d33ae0e68cea9c1f0acc18c8d869a8300bc6a04c8f97562bda503c3db0846281a682c7db0fde27d46824c958fc6338252ecabf14b92fa65f48c95191d250e5bf894315e53836334832f0ccd382e1fc8a549b771fbc6868dba9c131f943fb8c2e937f27d44df4dbb93ea340a51fca3f09f52e6e5cd8dba9c0f13ec2688d72991f323c56f4e058fb633f45788af2932b26542764b4997822d22701c16702d236b26ecc4ef0d8a2fa46ec4b3183022cc2595c4fb08e229c45954e0199e6379a6ffcd191bfe13ec2678d729bff0a1427c4dfd998620c26e7c6e31b9d37ee24084851acd37e61d1897f177537a63948de909e537de68c828716b12f260d48bc89ab335644dd4b1b89da2c2458d89b69beb20a46814df399a62bca605c2ef09be302a5d4c1d3175130ae6158bd110b12ffe6868bfe9be32fa456e4ded8fc637b265dccc919762d9a6c6c85110a6272c11582231b1937a66648de899eb3324679499f933e33d26f7c0d704d636b26f6cdcb168137ae27c8c6b1aa533061c7838b192135ce27d84711ae52ece23a8bb2951f13b402e80b3151d2e661f48b98928f097c11a8c4a981710d4605497389e606a44b9494d929a251a671c4f30e522a746714bff9a062ffc6604c4d953a31326f4c7311bcf2a7464e4de58e26374a5c8cb911855378e62e8ade9b87370c3898be292cf1f8c6e44bef88d22fba605c459181534063f28af097232e446804995878626524b6c96d12cd31f64db8a4318f92e661e88b98995f13cc6578ad89bc304242784bad89de03dc12f8bac9bbf13ec5388c6c983b13ec21b8c1c9bbb34544a189e89bb70b9c5d784f0966713dc4a58b3304422d3a6eccd09198d257e0bd895e9683340c660894398b61fda65fc4ef095a2cb24f1c9e31869260e4c08983070a2d5a517ca2f197e1b6c5b849499292250c1028bab168136b66d684f09baf1b6c6844d7b88e235ec27d4dd599562b7c6634dd399e632744f38a9d1b993746276865118362db26e7ccd5180a28b26a1ccc7180a28da530c0f314c1361627784ad1b09356e6ad82031575356e6ad8d429b0b0aac6c24dcd8e4e331a6a0c2651a8128b65168cbf0db63422546cb6719922a343624da3944a368a573cdc515cd33064098cc095e7204c57949e9902627a25bfc81115e531de63b8b7e9b9731dc3fe4c7598ea2dfa6e4cc750ff9279e3a489e693e327c438f4ce793e21c825b9cb730e3d28ce5b9872094472dcc5114c0f981e28ca51bcc0f146d2d9e607871c945f28bc5b34aed945e2bb2516ca2d16cd344e0448d12943f287c6734aad955a13c253dca7b09e131be63784fa963b2c742764c97992e13ea6c4cd8909e135ce6b984fa9347131c4d1497d86fe25f26e0c0851b8124ce49984f096b70fc42198b5a98170fac6054a3f88e228fa6c2c4ef076636126e3c2091931314621c8c509b472de46d18a029b8b28b45764d9f89e61ca454e8d9e9b8713cc3938afb1b3d251e4a389ba9a2713d46388aa695232a446894dc1841a27026dfc2871a32314a58dc4ed04862c6a549c28509f1344e6898a929637)) (q (ReplayFast.packedGroup 6 0x228c452897d118a2882670c7db134a13bc2788be70c7a1b1c51786db16e20a1c3a98de90fc62bb45198cc913ee33646e58b7916fa31d46ee84f3172a346441e8865166e13ec67089a509de13c436386db050e1d4c27980f704ca035c66e81a91266360461b8d6c99bb1f6c5f3863d145e2dc46f487e315da28cc66489f719b2372c5bc8b7d18ea377441e8c9516fe2e2c39484f3172a34644328b3709f613b43288c1b156e343c4198a3b18c6279466e8375099235ec58f4ce191622ad42678d651ae620a44628713114633826aecacf09ed337641e8a2f16e237a464a872909e62adc6878833108a27d43f787db0e26337454e8d5d16d623147134d6589f6133c23884c7085a2a2a6b6c4f3183237046578a431ad925ee27883b509f624fc4bd8bbb184e359454b4d5b89f6374c55349a5966e13ec5ca8287134a356c70e84f10c7a2bb436d8b230ea628cc5bc87db146a339c5cc8c4f184e34644bd4cfb87c611c41578bf719f6330424f84a115720e2453a830706b6273c5c64bb3984e34644bd4ce791621b6c3ed84f30e52339c66c8c7517661fbc4fa8d3d1946231468a8dff105227d468188650e262a7438d8731193a228c5954bb389e206a427d84cf08e200e41f18aad13ba2a5c2498bbd89f6133c2388b99082e309c68c8dd3177938761438b95076a2cdc27d84ed05ce387462783c314ea0d5c5388bee9c3b18f457684f10db62c8c5198b790fb60a1c3a98a3509da306c6e88651151a27dc66c8c75172a0b9c6ad8be7166e13ec4d28471116220f41da88651bd21f8c6e58ddd1c3a13c46ad84ed09e603dc59b84fb172a13c41da8b99177229dc5f28bb306aa0cec4ee8d351b2e27ca70ecc951a7a2e645dc8a8116fe20a44628a7717ca20c46178aab06aa0cec5ec8845150e136c4f9885110a6113c70e4d5b9ab61b6c31e86c516e22694458883d15da13c45918a3316f21f6c1438753146a12b45ca83b5055e219459b84fb13ea34f45cc89a7105235bc46286530e26289c5f187e319b2372c6e48c751a2a32ec60b8c2f192a20c458b4cbb93ea18f457684f10db62c8c5198b790fb60a1c3a98a35166e2e5425689a509f62e646b7871317c6336463a82af076a269c32986c516e2289c3f18dcb1a2a34f44148dc9197623142678471116221942798729153a307c54f8d191ba52c5e42289aa982f13ec5cc8c4f184e0dec15784cf076a305c1f18471095a2a7c21c8b17147e384c528840b1a2d2a7e5cc8471095a0ed41578a9f0676309c5de8c07082e10246fd8bf69ab72e541da82af166e13ec27689a7895a2e645dc89a6934b26946ad8287166e13ec69e8b9909ee2c242798b95166e313c6138d1912f52c2627880f704ca06a46c08af7021a042c5db8a431606092c6358b09138134b627d8b9909e203dc13280391ac213cc1bd8d19127e25ec5dd8c2718a634b454b4d5b934a13c45ca83b5166e13ec6ad837509920cfc60882c705d610e46288bcd148e13cc5318a449ab734f44148b3709f62e6436d863d0d8a2dc44d2883d15da13c45918a3316f21f6c1438753146a2e54432871317c6336463a8a891ab62cdc27d8b95173212b41da82af1772269a6adc653144e37b45348d5b1a7a13dc27d8b99095a0ed415789e306f6346449f8a9f17760cec5ab49e389e200e40f0826509e606a46c080d71b822c1c6c489e3163631ac5218ad716be35a46938cae9ab732544188a3b108a318c4f28d5b189e309c68c897a9ab71c4c69e883d0ea621942798729153a37544628ab51a3228844be88a3114934ae49f83b51a5625ea69cc4f1035237045838d38948b06a4522497b89f60dec49f8aa6985f20a464a8831147629a463189e5185d26ae414863d150e284c428885318be389468789db15be2a4260fca690e2620a441e8731183e32544188a3b108a2ad46318dd51355362e6d98d191bb5269614384ed172a2cdc4d28d8b09f613b41738b9917720ed44bd84f31ab62f926c5cbb909f62e642678be51ab6362a4d2cb3709f62e542768b99177212b41da82af134d2cae64a88311655356e27880f7076a0d5419d8d3513e604c457b4b2b9a32388a4d3ca77134d25ee276846913c2134c1e182d5082629d421f8439177535be6b7897b16552c862bd8b2097eb08245fa4b9589f20a1c27a4c2f956a30ba711ca69147630046318ca9172e388c5ca49ab93ca30be6728d19144129ce279843714e629c2674c65309da24d46744a0f9b6622c45c98ac3196e2c0450788bf19ca2a1c4228c2f10612ef65dd8bbd137132065dd89b9180e3202608cb991821305e277898b130e305c25689aa974b0ab45d24b37850a13e2509ca13166d28ee51d8d5a94d320f45c54b43818e2d0a690cccb169e34845ae49bd894a26f26c5c46909e60b541f1844107860dec6c58a6916c226945ea4dd989e204b40188b449a5734ac6134b15957e2c524d3cbe5134e2eca4e6ccab1bc627346ec4dc99b922d026a0c9311a812fc6234843717e1374e1c28439164d378e38984f30e522a746f14a278c7a289a5b0cb6109e5323e42888531b2636341158c8e944f289c62e87130c7a1b14517871b09de374c6f8898d17d13766362863d1bb228da6f8c7130c7a1b14517871b09de289c6f88dd29bc7378c6554ba586322d4e1598b529ac704ac0ca8d62999f2ffc6674ba189ea) (ReplayFast.packedGroup 6 0x1c9c5f384fb173218f457687131b3a1f6c3a98a3516e61b6c5918be319b231d438d84d313ae219407b8d2d12661b1c5b88de50fc6372c6ee8d1918da24fc21688c51a3620a46f688a3156a11c41f18b1f0986310c3298a39170a20c451d8c631c3e20f44224d1f89e213ec2698cad09da13e417383c305aa11a407b89e11906347c5e18409081e105c4d789d919260f4c6b384a908e2326c7084c6589f62e6427782af095a34646954d3d972a32b469e8b95195a31942788b7f172a13cc4628b270ea618f4576871316e6367c66c8a9d0e521b6c591871b0e6232743ed87e31b962a7c6a18d9d146a31d46ee84fb10ca11c42678d7709f232b46a08d1912d135de68c88b1156a1f6c4518b769a7b319427b4b7f8c7a2bb43898d9d0fb62c9c3a98a3516e6367c66c8c7509e62a7439484f10db62c8c38d8731193a1f8c6e58ddd153e32545bf8a6910ca13bc3628d3d16e220a44188a3b18c627942778d3d118a13cc54e872910ca20f44228dd51a32228c4be4d4189e613c406b81a9028215140a18b9d1b020a0c5688a4318d635a449980f7050235044dd8af700ba01546bb8b32953f2e546568c6509ee20a42788d5d164e13cc3ed8753153a1ca4389863d15da1b6c591871b0e6232743f18b731b3e33646e58d9d146a31d46ee8d4309f209a401c81a909f637b454f8be71bde32f407b8aad1aae133c4ee83e317a2324467c883119fa338c5b886c709f62a5c5de4cf9956a22c44628865114633e254fc4f31a86357427784fb153e13bc1da82af09e213e4134803904862e540a0814317be06a46568d811b1634e46db8d89148631ac0df8b5f185233c45aa894d03e12a7e54f8471099e34646e94e05947629a44328c6313ca20a45098a209a872e546568d4318ca20a26a1c63d15da1c4c6ce87db164e1d4c51a8b731b3e336463a84f3153a1ca427886db16461c6c3988c9d0fc6372c6ee865109da306c6e88d43195638145348d5d172a32b468c84fb17322e141738865106228ec63189e508e2133c6ad84ef0d8e33b45104b27972a062c6ae4b2189f62c845934d5d89ea0a1c27c4ced99da284a5cacb9509f12ba657484fa972b2e546ae8b37181613ea4ebc4c50956275a510c8c5114634644bec8a512fa2ad45104b4381962d0a4aac4fb12aa2e6a6aecb95166e34646ae8e070fb618f457689a50d8e28bc51984ef09e22f9c36d8b71199227dc143875319b2376459b84fb172a34646ae8c6d085a20a46828b7916fa31d454488c509a620f443287131bca32544188845185e2cdc27d8b951a323574636842d105237644d284ef09e22f9c31e86c7145e1b6c5b88cc9050e1d4c6f28c9510621f6c5768a3313ee33643f789f51a0a2de45be8c75151213dc46284d306f60a0414180f7107a21941328da112662ad44518ccf10a2214c6c98bd1087a08ac5708d71143627fa6d0c4f104ca18f45768a2f14662de45f386db16e233244fb8b7d050e1d4c66c8c7509f63464636842d10522a2441e8b8b09ee2314269837b05020a0c07b886509da194460d82e707860b5451489e11b4227fc52f8abf056a2d145758a73025e323a617c8b108e230bc6d989bd13562a1c3298e0f1621376659b8b951a32357470389a509de153414182811aba2cdc27d84d3172a3464636843b085a3764238837b09ee25a443284f10db60a1c3a988b11b66380c39383e3163e130c26288290fb618f457686c7145e28cc5f38b71199227dc66c8de51bda1f8c5bc8b7d18ea2a244628437127e310c3298a3919fa20c44518e229887134c1bd82871a320b9c1e18469150233dc6218c571b4229bc60389a90842366c6c34e0389e200e4121826909ee03dc65e81a912be2a8c7018aad1ab204ac09789dd02be25c46d88a99169a08cc5324db38fb618f457686c7145e28cc5bc84ef17ce2dc466489f716fa336463a8b3709f62e54636842d10522a246f28ded0fc623142768651183628a467e88311146388a6eccb3709f62e5468c8d5d18da10b441487db0c7a2bb44d286c7145e28cc27784f117ce1b6c5b88cc913ee0a1c3a98cd91bca37b43f1871304d22de45be8c751512231421b893f09a60dec07b883d10ca37646d989330e4e331c4518ab508e20f8c58f84c50986346c5e98c631c3e21144188b85147232ac3298a1d05ce134c1bd83c319ee310c2348a811b42301c24889a914de10826eccb3709f62e5468c8d5d18da10b441487db0c7a2bb44d286c7145e28cc27784f117ce1b6c5b88cc913ee0a1c3a98cd91bca37b43f1826916f22df463a8a89118a134c1bd80f7107a2194276865118360f0c16a8a2913fe33f46ec8831147621144518c63156a387c70789ca9a37214c5e88d7f087a346c52b4d5d9a322cdc6ae8ce10fb6269427784f117ce18f43638a2f0db62dc414387531bd21f8c5768a33199227dc66c8dcb16f22df463a8ddd09e62e5468c80f7107a219459b84fb04d232f455b81a91aae133c5e88d73156a35945c387131052338c6f68af117a6318c4f288c5141d2ade5ca8d19166e13ec55b8375099235ec58f4ab78fb6269427784f117ce18f43638a2f0db62dc414387531bd21f8c5768a33199227dc66c8dcb16f22df463a8ddd107a1ca4279865109da306c55b8e05171633f45ca8d1910ca2cdc3898a9d15ca20cc51d8c6313ca2ad46b288291426)))) (q (q (q (ReplayFast.packedGroup 6 0x2e865d0897e9a0334047044c0398062e2a679ccf31c112bce14284f89447288c5794b01960232da5acccad16b22fcc27b8a5384122b425acc211125127c636d898b0e2627c2576c98b0e2618f45768b7296032fb45804c87990e13ea50aca1509f5264626984fa9a9f353c27d4a7394e613ea5f8cbf109f52f965f284fa9c27384c27d4b99973213ea4c1c98309f5268e4d184fa95c72b8c27d4a81950213ea606cc0d09f530ee61d84fa95ff2bfc27d4a93885a13ea69acd3509f52fde5fb84fa997332e427d4c5598aa13ea63fcc7f09f5322e64584fa9827304c27d4b0f961e13ea52dca5b09f52aae55584fa95532aa427d4a97952e13ea53eca7d09f529c653884fa94db29b427d4d4b886e13ea5d0c47d09f52cee21684fa996710e427d495d870a13ea5b4c47109f52ba626284fa92a711ec27d493989b613ea49bc38309f531c6638808d09e92fb614284f8929325242784b49969226da644c35506ae2f92596c4ef076a2cb253bca7709f5321e656837b190d2eae096819904b62af45d58c8917d9342e03d8da89597066407b8acb1a1524c649889371272254a605c28509f6302c6d249ed98fe25d44d14b4d898613ea4edc4f718ca06e44ed8b4c98c313dc02a822d169d296627984d514b231826cccd9909f531be27d8c3b18dd36662698d98942b13c427c8a1506f60a1464b4a15942a13b41218d1913da31c427c81e1050a2ba4269837b142a13b468c84f9050a267421d8b2095d3319462a8ae893db13e468c8a1509da0dec26981e113da285427682850486078414382691a3200e41bd8baf15d224fc21b8c55154e2da44ae84ef196604a412f8b3a93db319414289ed08762c8250acd19142a0b9c27c8c65050e304c27780c702522e8257cc47112d1285668c84f908e2285402b83c306f6134c4b48af9142a015c1e1837b09a625a41438d4b15260bd4179899103322d6427782f505e6294c6fc4991932237e44b68a73168613ba57cc28715262c9457c897f16c633dc4bb89809a97285402b8b59177e25b42778b431a96285402b80c708e225a44b68b4b19b62d825accc7303262d62511ca2316f22bec3898b72991b01ec6464a15942a386c27a498b931613e414384f49317262c27d84cf1ae613e24c5c28509f126364c6898b15a6341a601ccc51805316e5ff8c5b1a05300e6f98c03198532de68c8cb699e73314680cd0118062dba59ccb3909f12a3655a8d289bcf34246f34a15850e13e24d6c9f5105226b46ea4ca1954a328259cc1cf04c62ce24f3ca8713cd284655a8d2893cf303c6944dcd995234a26f3ccf51bce37344f34cd3907a334a548cbd3147627e45484cd399a628ec4228a1095e71ca42798a9d144537f64fa8b8697171fbc6628b8a9a0334046fe4b8993f22e22704c7ef1c112e2e4fa8df295df27d45b74a9190522dba4f4c83d13d1287e50f8a910fca2bba591caed164613c26e7c4f11b8a373a694c8bf1a51372e3f28dca958723145614d159a2a2e2a4f4c9e917152a265448b8a970f34545c34b8993d22e22661ccc315e5334e6698832947328e450a4d5d9aba13da6e9cdd309f52b8e68c8ae2945b28b436d8b6d151a33cc2784e0196f63802602cda31c0133ce6798c0516cd363e4ee8d8e939b18f43628b710e521c4c4e64d4f9732353a6aec05102863482695c4fb086e11e45454b95836e2fd2516ca2d09e12ce66358b3898cb319427d8b95028a34aa632c4cf18ca35746b984f89a5713e414284f918ca13ec2798d5d09a635ca632c4f5050e13e26aec4f91aba31945ca8cad050a325a632c4f9050a13e46ae8c6509e234ac5f389f50fde18f457687131b3a1f6c5938753146a2e0c5b986db16462f8c66c8ca31a2a1c6c27d8b991a7a21945ca8cad128622c455a8d65118a346449f8de5189e34ea6f2c6c716e237944518b769287250c6ae8c6509e234ac07b8be713ea1fbc31e8aed0e2636743ed8b270ea628d45c18b730db62c8c5f18cd91946345438d84fb173234f44328b9504ca34642a68c6d12f610ec21688c50d8e13dc4148b711a0a37945348c95106228ec63189e5114625f45098d0f19d2319427d8d3d1aba3464636842d09ee2194414871309e218f457686db16461c6c59387531a562f9c5cc80f7128609944bd86c716e237944628b7317c633644fa87ef1b3a1f6c51a8b831946345445182810506134c5ca8cad07860b544ff8c3d025e36345ed883d199d33a63298ce914722a443938c5d028605046c08d6b1a7d250e6ae8c6509e234ac07b8be713ea1fbc31e8aed0e2636743ed8b270ea628d45c18b730db62c8c5f18cd91946345438d84fb173234f44eb8b95195a13b43288dd118360b9c1e182d508d237944f087e3192a0ad44a18955105220c47028d0f15221b1c15783b5095a34bc70c8355177629c45cf8a7f14f22a0c1e98a9b17ae058452e8cfa9a572c9c6ae84ef1a7a13ec5cc82af095a34646954c658c7a2bb43898d9d0fb62c9c3a98a3516e613c436d8b2317c6336463a871b09f634f46ae89d710ca2e546568b9918ca22c455a84711aca13e41f188c5105209a45448c1717ce347c07b803917861c9c5d986c716e237943f18ded1a3224fc58f84c31886194c51c8b851062228c7104bb3989e2eca60bcc1709dd319627c8b95195a35745938d3d09e231941358d1f1ac2) (ReplayFast.packedGroup 6 0x2b3c41489db027e1d4c64e87130c7a1ca46568af3164235d45d08cb3154e33446558dcb18b631945268afd0d8e13c45f38c1b0db624ac3288a1f16de28ec6c28b7b18ee2a2427c814301ee2fb459c492b89f22bcc68c89db195a2c841418c65159e13dc11a828116d232146ba8d7109e604fc5d08cb3154e2be40a084f101ee097c49581a9007229ec6ca8c33155a01540a5814d1b623092526c8a309f22fb468c8acf13161c4c5768d851ae2367c58084f3153a28f45bd89db027e1d4c64e8c77105218f43948cad15e62c846ba8ba119662a9c6688cab1b96316c5448c010d8e31940a08143149613c45f386db1836382451d8c63171e28846f58b91168e29324edc4f9050e346427a89db15aa34ac5b48af315162b8c17383e308d22a0415a89d705522a141f6839d131a29545898b6918ca10a45e24b13884212c458989d7150211a417384f909e203dc25184a51762282455c8bc916a604c453d4b1398f62c4c27c84f101ee35c42798d61035200e46c74b1397962c4c5fc843d13aa281c4d04a5596d2319452a8985178b2ec45e249db89f22fb44c58d7109e62a745808753193a2bb46cf8a3d1a322b3c41489db18ca346456784f709ea08d44c5871315da36146b88d9f160213cc54e8a3d16f61d4c64e8c7716d22bcc6e984f903ae0b9c27880f704be2fb441487290c7a32f44af893b12c62f44508883d1a8e357459c8bd318b6372c655898719a1257e63284f11ae213cc27c8cbd04d213d468c8acf09ee262c4af871315da36146cf8b01153a28f45bd8753193a31dc17380f717da20a436d863d157626ec5d18ccb16862a8c0288961006e19446e88c5f1bc6372c62d8a89107a2f4c59c49db9b761fbc4ed8a3b18c6228c3898d8516f631dc5448c0109ea2da45798dd318ca075c17384f117ce03dc36d8729183618f45c78a2104ca354c1278b9112e626fc3638b0f1a9d276e4c58d7109e62a745808753193a34645b48af309ea374c1738acf10521ca4389863d13b5357627b820d1ab92ce659c8b8e93b733cc655898719a1376e51d8b8e962b28444b18ba29a572da45798d2b14ee2c7a4c3cb0f1a9d317e27c84f101ee35c4279885110a6317c4e58bd108a2089c5d189871aae2a8c50d8b14979313c46b884f314362f22526c651137d2bce5798a4c9acb2bcc6b24b5995e62d62644caf3191213ea643caf3190d28565798a149b332bcc6cc4cb995e632e2637caf318dd2646579899094432bcc5104d4f95e6353a695caf31a55267e579899f09f5275e57989d709f52c865798b2094e72bcc5394db995e635925f8caf317e1374e5798dd297cb2bcc5f24e1395e6384a5cccaf3173128b6579847109f5377e5798dde983b2bcc60e498395e6260a49fcaf3127d325e5798c9693472bcc4d14ae395e62b8a527caf308e213ea540caf3150130365798c0c98db2bcc6364c3b95e630ea5d0caf317412bfe5798afe963f2bcc58f4a8b95e62a2a549caf3152534d65798d34959f2bcc5674bf795e62fda63fcaf318fd322e5798c8a990b2bcc642492995e624a2609caf318252fce5798bf2961f2bcc5874cb595e632d252dcaf314b52b6e5798ada95572bcc5554aa995e62aa254bcaf3152d29f65798a7c94e32bcc5384a6d95e629b253bcaf314ed352e5798d4a96772bcc59d4cb395e632ca533caf314cd2576579895c929f2bcc4a74b4d95e62d325b4caf316d12ba65798ae892a72bcc4a94c6795e6319a594caf3165124e65798938926f2bcc49b4d7195e60b545b48a4d09f231946b883e308d213dc52782351aea29b451684f514ce0f0c68c8ae31bee36e46ed84f118c2276c6394a2d850e13e26bac4f905ce35d2639cc73175a34444dd4d8f95e60f8c5b48a4d17ee363c24b4b019a322c044c58713145a1b1c5f08af30ca613e439482871b712f865f08bce945b28b44c587130c7a28bc27886db17ce2dc25f0cbe109e128b65798b010ca6262c389863d09de1b145178bcf0e5236e414384f896032c04276898b0e2618f436d8a2d16462f3c39487271a32383657984f1035213e46d28a671c1a19a4333832917620f8c5b48a4d164230741438dad15e613e41438da516d230745338c65068a0d1c1c589fb184e37dc5df8baf18e634426d6c49704ca035c6d68af309f231940eb8099013a31526d6c96b1b5a37842778a9516ad2c064c587130c7a306c5164c35807234924b9c4f309e2194c3288973014a30d2508c025004e3192548c83d15212e265c48a88972f343c5c84a9193ea2a42672cce5172e28445804d158fde1f6c4fa8beb1a292b2e2778ba31595308e5c88c0f981e308c5468b009bcf1b6c6e784ef0d8e379a67ac65119c634241da86c693c313b45b189e09bcf13c436d8be71bcd2dc65b88cf4970f20f45c34dcd8d8e3732688c4ef018e34424fccbd3171f228c6318b8f172722c44518ab5172534566f98a90970f2e1c68a89f91be92e2e3f78b8b198a2a425f6cc0b10c934a66238d28951320a441e8a88989b13cc3948c4c9b2b05046ca4d878606361a6e6cd0919c536566ca8ad0988b13bc0cc80c5188935c65798d19159d35f66be8d7097272e4c6e68b009a5334a458049e7908a279c580cb0117da2b0a4a4c207129127364c589cc9473262c51c4acb959613ba6f1c98b1bc532e665c89ed09f52be61398af909f5)) (q (ReplayFast.packedGroup 6 0x342c41e8a91108a31246318dd5152727945104c83981613cc27a8d1909da0f0c1738aa90606320a646c4f3127e13c456d8d191337302c27a84f909de03dc12f802d1336299c64b89911642323460584f509da0f0c1738aa90606320a646cc0b125200b411d819900f632345498231174613dc1408d370372015c13b8d4c95b7153427c4b5b98c621145ad4a2d9a32302c27a8a67192e26445168b2109ee24a44ce4a2d89ea299c4c88a2d15b524fe49f84f709ea13cc533899116762fca49fc4f9181613d411c84f314ce264468c893f164224a46a58bbb19ee12b45b48d9913460f5c1578a79060a0bfc4f74ac79816299c4c88b21125232e45b48d9899ef302c2798d1909ea299c4c88b211252253c02b823919ee06e457c8b5c99ef302c68c84f309ea299c4c88b211252325c67b84ed00f624fc6a58bbb0472329c4c58057158e292404e809f01262d5c4ad895312d12b1e60584f5047213cc68c805719ee13b403d8a6713222c8449f8d4b17762b1c4f78c4f184d384e6598e129827302c221844112522b0267bc4f509e6299c67b8d1918262e845b14bf188d20b545f88a7d056a2782498cd1918a53056605805702f630544984b5b950e303a64bcc9716b6303453b4dd79bae338a605c4f9181621944c5871315da18f436d8b2317c613e4143875319b2368c4ed84ed09e236946b2882909ee31940eb8653183a13cc6268dc1035231dc4d889cd168e2f9c07b8deb171e2a2462d8dbb1b9600e450c8ce31b1e27ec5b649cd90ca26c4631898b0e262bb431e86db164613e414387531b462f8c66c8c1d189a31dc27889db09da13cc54e8da51aca20a432989cd1b96316c54489e519a236045c94cd190ca26c463184f913b613b44c584f11b4a35943898aed0c7a1b6c59182870ea6368c5f18cd9183a313463b882909e62a7432989cd1b96316c54489e50d8a1ca466883b503522da45798d191ba62c6c55a8d7916a227145dd883d108a339427889db09da307427981a9131605e406584f91b4a359427b820918ca08d40db8b75138a219439487130c7a1b6c59182870ea631346688b6915e634646e982830502075c1f1824b1752094459a8ccd190e35245318d131abe2a8423580a314da30841158d3299cb22c46728b91150e0abc7128b5f186a26fa5a8c4f913b613b42788da51aca13dc6e089b71a3a030c5a88b8e956b2c6c43289b118c613e44ed84ed131613c46d28d650e262bb431e86db16460a1c3a98da317c6336460e8c4d18ee20a42798a9d0ca627346e58c5b151227940d484f71b820a0c1408ab5188e13e44c58da509e61ca4389863d0db62c8c1438753189a33441da8b6915e634646e989c517762a9c19d8cbe954f13e44c58da516d22bcc68c8dd309e61ca4389863d0db62c8c1438753189a33444e28bbb076a2a9c4dc8cad17022e4c63284f913b613b42788da51aca13dc0db892f09e606a46e081d704ca092c06b8c7d17ba32ba623cd1d11462e3c57b8c4715ce20f44f34b1b90ca26c463184f913b613b44c584f11b4a35943898aed0c7a1b6c59182870ea6368c5f18cd9183a313463b882909e62a7432989cd1b96316c54489e509ee31947048b0716362e545c949b189f2276c276898b09e236944328c1d09e61ca4389863d0db62c8c1438753189a33441da81a9153a2bb45f18cd916d22bcc68c8dd31aca20a432989b109e2276c2768c1d09e606a427c898b1b4a359427b8dc10e2618f436d8b23050e1d4c6268aed17c63364632882903ae0f8c5b48af3168e03dc6f589dd09f213c45f389db09e6262c389863d0db62c8c1438753189a2bb45f18cd91b4a359441486530946129c2528add168635fc5b68ce31b96316c41e8bd293bb127424b84b513ba355c5708a0117a200e46dd883d17a526c64e68dcb18b628ec704803917320abc2568bbb16be26c46928d7f107a2f4a668c98b0e262bb431e86db164613e414387531b462f8c66c8c7709e2276c27681a91b4a359427b8dc1153a20a463281d70ca613bc3638cd1168e2f9c07b8deb1956372c62d8a89171e28ec7048d010072286450f8d8f13f712944fd4c1d90ca262c3898aed0c7a1b6c5918be309f20a1c3a98cd91b46276c2768da51aca20a427b8653183a13bc6f38c771452372c62d8d47151224cc50a8e0914762e3a6a3c9db0ca613e4143875313161c4c60e8de715da18f436d8b2317c633642788da51aca20a45148dcb18b631945d68bd1107a2f4c4c5871315da18f436d8b2309f20a1c3a98da317c633644ed8653183a379c63b84ed09e236946b288291a322da45798a67190a319427b8bad107a2f446a38a2909de03dc5a3886518c627945108a87108a38246758085167128a62788c1d09de2f9c36384f9050e1d4c68c86db13b6194c276898b0c7a28a451c8e0d0e4d307627c8da51a322da460e8a6715e6374c1438c4f1a752cd64ed84ed04a22cd2577caef1b96316c51d4aa797422d5a5c4cdf31711276e68c89db09de13e414384f516d22bcc6e98aa7126e353a553cd1916d22bcc27a8dd305ce276c2778ba1154d276e27c8af31a32276c6568b210506319456784f7046a0a045b48c851aea35c4279813f174232cc55381410286292c58f84f101ee097c5268269160224f458a80551862360c63f4b0193162bb46b88d9f160213cc54e8a3d1a32) (ReplayFast.packedGroup 6 0x337c27880d70786286c040807f00ae08e40db8c9917522dd413b827907ca11a46048abb1642302c27b8ad109f2015c1048c9904f209dc11c8cdf09e2099406b81e7143625144a0894904aa312a55dcabb15b22cbc5318951141a09f453689bb00ca088c50b8d3314163082604cb211816329403d84ed09ee2b4427c8469047208240db8b7500ae326466f84f104ca035c4e28a1b18e232b40a78b0d177230244e38941076a03dc65f833d06762a9453889b913322f1a604c9e9164232946058cd3174e33cc03d84ed19be13c427c8ad109ee015c1048c99029e2c344fa8239036e2dd441e8d511752079c6b4826501ae20a404187530ca237145b983c31b3e336436d8dcf189a2ffc6868c090d8a34246da8c6318f22e2a6dac9e919a632946058ba719e601ec27686db0ca2342404187531b8a2dcc6e78c0510520f0c6cf8cd9189a2ffc54488a31802286c6078ba5108a38246718db515be34a44ac8d45195131e65e98c7919c52e966058cd3194a01ec27683c5150e214c4e58453089e2e944eb8ab095a3302c6528b2109e2020427c8bc115a2376c60c8bb713d6310465f4ddb93d233cc6528c0b174e334c03d84ed19be020c3a986511b8a2dcc36d8dcf180a20a41e18d9f19b231345ff8a891bb6302c68c8bc1010613e46228983194a302c27c8c45138601ec6a784ec9bb738546ed4cdf9a32302c03d84ed194a302c66f8ca5126e25745cc8a851371329665284f8953b2a745904cf393161c4a4f4cba70fdd30ee4948a4316b230ec5454c0399a6300c66289e919e62e3a5d3cba709e131b668c8c6c987f2c84605885117a2084c61f4ba7974e13e414384f5160e13ba5d3cb21174e13dc6dc8a60974f13e45b48d1918162c844c580f704d2015c11c8ba70332251c58f8ad518ce2d2c06280c714860a0c65c8c7f1346348465e8b209a4334844dd8ad118622cc4110896f157a2c0a4a3cb2119a6302c1438753128e1f6c4c58bfd0ca237143898b7316f228d407b826900ae29845d38199195a299c57f8d9f19b231d45278bd11b5e24b46dc88290db6373c62689671bda2e3c41e8bd2925b302c5908209125a07840cc8c6b17ea35a46aa83d715662b3456a8c9e92cf259c6fe4cf3947636e44148cf29b5f325c6058b21131606645d38cad1b5e0a0407b826903c208e46988c0b1642325c4c58a4f033232b46d7828104d2015c11c80c518de2b345158929129e0a0c4bc8dab13a608fc10f89d1194e023c60549d3964205dc4e94d3194860a0c698823f129607bc5514a4f997a2c824a3cc0b164208e45d38947195a05045688a43036e268c68c8a4f163d251e5908c0b1316015c564894709f2302c590898b033236bc1408a4103ea07dc59882830a09251e6058b21005a2e9c0cc894709f2302c590898b00ae2b246058b2104720784016825f12c6262c527819919de0f5c60a8cbd1375251e27c80f7128e33bc6228bad167a290c5a44b3198162cc45904c3198162c8427b8057047230c45298ac4960f2c1c2568b99177232245f2833b16592ff66058c9716422ff44ce820d041224a45688b0a9bfb20f46fe4b0b981631bc5854b079316325c5908c0b09f213b403d8db909ee2bcc4ce89290412370468c81e1048613c4583803903522c741348d1d131e2804502815d02c633fa637cc6f18152fce5f98c2309ea262c4988bef1bbe325c6058b2109ee08e403d819900ae36a427c828116d2299c4c88d1905062b8c5948c8516962a8465c8c7f12ca031c4dd816509e2358c1148d7c9bbf13d42778c4f06ae34646ef4bef984613d45f78bf098271b6c6e74bef9642302c5f984f709da2fbc4c58b690472308c27a84f914ce264462784f109de34641418ae316522d2c65c80c718c226441f182d5182531865908c0b09ee08e402b8b4f09de0a04630822b04462b2c5d589ba97df24a45f74931984613d4533893097e32fc42764bf3929e2fca6dec4b51b792fce61184f514ce26445f94c23850e13e2669c865192f13e464b828709e933fe5b48cfe96df20a45b78cd318452c86590828709f12b6e70a8a3a964313d42798a6713222c842798adb09ea13e45168bcb09da32cc6a58a58964334645904bcb981613d427c8a2d09da0b9c1e18a6717960c0c6fb4bcb89da0b9c1e18a671796264c6df4adb9a322b6c49f84f3191a266c2784c8d991a0fb427984f514ce264459089b5185a0f0c5398cd6985b302c3f78727127e1b1c6168a230ea61f6c51a89f5170613cc27a8a6713222c844a7882913161c4c5b98c8d196628c46e18cd91a0a2a246518929192e13dc11c83ed196a366465c80570db613bc0cc886509da194c6858de71a1220f46588beb1a2a26b463189e51441323660584f5191a296c17382ff0ca631a46f94a5b981613cc27a8a671322323468c8b211a9632cc52d8c0b09e613d43a9893f0e4e262c3898a310d8e30b45b98dc319b2323468c84ef19061fbc3ed8ca313ea301436d8199192e219422e8461060a13dc5548057107a2e1c3298d0b158e379c6848cb117d634544d68c631525296e6348df30ca60f0c5548a5b18a626a46c34df3981632344fa8753127e1b1c616898b0e262dcc5188dc319b21fbc3ed8ca31bce2fac6f98c0517121b6c68484f309de13d43938d191906325c533899116420664432894f09ee20a411c80571c2a))) (q (q (ReplayFast.packedGroup 6 0x34245c78c791805262e5908cf313162e9c6698af3107a2b0427c882909ee1b6c6c08d0914862d646718c3f1c122e2c5ad4dd7974e2a7465289e919e6194c3628753158227c466c8d0d0e5228947008dd718052fee4f48cf3153a302c5908ba7140613b40d48ac10e52289427c82870ea627c466c8e0110522ffc5448bfb160a2c846528c0b16d22bcc61d84f6960b325c6058b2119a620f463884f7047213e46538af5157e2c144b58bd113f12f9e6058a030ca62b0427c82870ea627c466c84ef03322f9c07b88a313ea1b6c6314a0389f20a1c3a98ac113e2336450149f193e2367a501c9e919e62a746698b21192e302c27c82870ea62b043948a25140631dc4148bff151231c427b8057047227d436d8b2d03322f9c07b88a31a2227a46798a9d194a334c5908ba7181613dc5968b9916d213e4143875315821ca45128a0318ee20a45ff8a891a1a2bcc41e8bb919162a045f28a77171e37045fd89c31a2a26dc5718dc695032a7466989e919e632945968b9916d22f9c36d84f9050e1d4c5608729144a280c63b882917fe2a246868a81107a2ee415784ad19122f9453b833b17b2322c5c78c0317a633d4428885316220d944eb844f19a9344663186511b8236a45fd8d11171e30644b58b9d014e263a688c9e9174e20a45ff8d0d107a34545e98d1117a1318e4f48a9d19e62e9c66984f9050e1d4c5608729144a280c63b882917fe2a246008d0d107a1b1c6848ce31c122e2c662884518c634445d68c2b181d322e5d38ca516422e645dc8a7719122f9464584f901ee0f8c2488e171a6a2972596cca509de2ee42568b9917ca322419d8b2c9ba732945798dd295832da45608c6d1a9632946278e129a97352c64b8c0b164213dc11c84f918e20f8c61c8ca7048a015c4c884f101ee06a45f9838d071629b46de8d57169e3294533899115c52d3e5a78b5d12ea3182560cc0b194a13bc6278b6914ce264427b823909f2384c5608d1916c9352e65284ed07862fca61cc929187131b66528c0b09ee08e427c8ac1125231b2709c3e31c2630e465283b509f20a1c6a58bbb184e34644f74c39964230e45f94c71981633cc65284f700ae08e427c808300f631c43a984ed0ca2337c6f089391aa211a427886db04ca2a041f18af316d22ed427786c506aa0d5c1178d09160629c42578a8b15d22d3463f8cb913460f5c6918dc5132a27244d98956932b338c4ca8ca09b8b2e9c6798ca5181627a466984f70472337c27c89391aa213c41328bb509de08bc5b48af306aa0d5c5388a8b1346378458188a301061d4c03d86511b8a2dcc6098c0510522f8c66c8af917fe2a2460081eb19892ed64f48ba71816334c5908ca519e613e466f893909e2228c041875300f619446e28b73182630144148be319b22be45ff8a8918022da4579826501ae1b6c6a8808100fe30645f38bb5173a271462c8d19198a374c6e68ca509da0f0c5f94dcd97763732662c9e9174e334c6628e0915de318c5cb8c0e95f333cc65284ed189a0f0c57c4939981627a46798ca519a62e9c49c80830ea601ec3288dc516e6337c6098be319b230144148af309e21b6c5b48b991ba62eec27786c71bce2f9c6848d0d17fe300c6718a8914ce2e3c5d08ada927333cc4f48cd3174e3294605807b09da2a0404187530ca237145b98cdf18262f8c66c8c0518e2020427b823909f220a449c839f09e22be45ff8a8916d22e3c51d846917320f8c5798e151782334c67989e9174e302c65284f900f6020c3a9865119be304c1cf8af9105237145b98be319b22ffc6028a89171e28ec70a8b9909da32246224bc19782290c0db89a319122c645868a0913d631ea57cccf317e631325d0cc0b194a2bcc66f84f909ee2e8457c8dc7178231145b48dd31775371e60584f700ae371a66fccf313d22e9c6058ca500f619446e28b7309da020c3a9882919be0f0c1e083c50db6367c6e78cd9180a31345ff8a8915a2326459089e919e62e9c6698ca51816020c3a9807b0ca237145b984ed19be1b6c6e78c0510520f0c6cf8cd9189a2ffc54484f11146300450d84f901ae09945ba87db13ea2fac6598935128203dc3628d0919c6343c5b74cb3974e32946798c0b13d2334c5ba882901061d4c03d86511b8a2dcc2768cdf0786367c66c86db1b9e31345ff8e151476318c6028a891146300465989e91816334c5d38cf3194a20a4041875300f619446e28b7309da337c1e18d9f19b21b6c6e78c4d17fe2dd470a8a3b18c6301454488a3180220f44228ad9195a2a1c4f48cd3174e32946058cf301062dd403d84ed19be0f0c68c8b250ea6194436d8dcf189a1f6c5f589f51b8a2dcc60288291b3e33645ff8a89114630046bc8b6f19ea343a543cbd1150e303a56cc9e919a633cc5908ba713163294605807b09da337c1e180830ea6194436d8dcf189a20a45ba8e1509ee2b4410484f903ce35446b48a1b09e2035c41e88451b8a2dcc6cf8cd917fe28ec6318c051512228c600805715b225444dd8ac909de2e946074cb390a2303c543883d108932664f48cd3174e32946058b6909ee08244e2882917fe015c11c8b8f147611a45798e15036e32644d18a8b196627f46528ba7126e29dc60389df056a382a4fecaf9127220f45e989fd093e12c45fb4b75994a302c5908ba709ee2b4410484f903ce35446b4807b09da) (ReplayFast.packedGroup 4 0x1b1436d8d0909da13dc6e08101173a31c4083898f0482095c1418281148634745608729144a0a1c3a989f119b238044148bff151230040d480d71ad22a3c08c80a30dda3334671825117523312547c9e9174e2a746698c0b164233cc5608729144a13e4143875313e23364700882917fe2a2460084ed035231c427b8a8f1b1226ec56f8d3319c609dc6e38cc493eb2c846058a0309da13e41438c7109ee015c11c89f5126a00bc4b58dd7033236a24fac9e9174e33cc54e8cd31642280c27681a915821ca451284f9050e1d4c4f88cd91c0220a45ff8a89107a27d425a8bd3164232944fa8be7140613b40d480d70922364454b8ca517322da468c8dd319012f4e5c78bd317a235e46ab8dd693eb27a45d38cf3153a334c6528ac10e52289427c82870ea627c466c8e0110522ffc54488a318022f9c5b489f51406194c2768af307c634345fd86c5194e24a45458ae9169a262c5d38cf3153a2c8466981a915821ca451284f9050e1d4c4f88cd91c022a2441e8a6b08ce118c5588aaf13962bdc4fc4a6b974e2c8427c8a6b157e265c4b5899e93171bbc4c58dd6994f2e9c54e8c9718162c846698ca513d233cc5fd86c51406194c2768ac10e52289427c82870ea627c466c8e0110522ffc5448d0d107a31c427b8239194e2bd455f86db12d6)) (q (ReplayFast.packedGroup 2 0x28c45558be493d327a45d38cf3153a334c5018ac10e52289427c82870ea627c466c8e0110522ffc544883d114627d407b8c0b1642329450184f913ea03dc5f384ed1bc20a1c2568935005e375c1578d89076a2b5a605cc0b171e375c6bc8988981727a45d38a9d19a6302c64b8b2119e6280c32984f901ee) (q (ReplayFast.packedGroup 1 0x36e46524cf389e233cc6528ac109f20a1c3a989e9189a1b6c6e7865314622ee45cc8d1919e6329456084f9050e1d4c4f48c4d0db6373c3298da705ce) (ReplayFast.packedGroup 0 0x19e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00080a000000040002000000008000010084000000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00080a000000040002000000008000010084000000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00080a000000040002000000008000010084000000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 86, 91, 100, 123, 157, 174, 205, 207, 215, 229, 231, 234] 0x4a00080a000000040002000000008000010084000000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

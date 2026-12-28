import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1101e9)) (.fork (leaf 0x390360680ca18822024) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x123896)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7a0d416825)) (.fork (leaf 0xf21d42a835) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x106605262)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f23dc798d7)) (.fork (leaf 0xe21b43284d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x12a8a4)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xb4561234)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11e635270)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1121ef)) (.fork (leaf 0xe21a433829) (leaf 0x145683504))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xe0dba24c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023fc4087f)) (.fork (leaf 0x10817b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11161b434)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2102202402803004)) (.fork (leaf 0xf61dc39863) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xfb5ef3dc)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc4d82302)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12de54278)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 1 2 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 5 7 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 35 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xee19c23827) (leaf 0x1428d4))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdbdb024a)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xf61cc1d833)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x10ce12266)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0xfe1bc3384f) (leaf 0x149862))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf3de0258)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbd5732e4)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x125e44274)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d61b435863) (leaf 0x14585a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xe65c5250)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3ac668cb)) (.fork (leaf 0x13224444809) (leaf 0x2b9))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x116e2626c)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0xda1341680d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xca15426845) (leaf 0x130830)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x121812)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x134e6227c)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 19 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 3 6 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(inc h 15 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ce1a433847) (leaf 0x1418d2))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x124898)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x7a0ec1682b)) (.fork (leaf 0xf21dc39837) (leaf 0x150870))) (.fork (.fork (leaf 0xd613425843) (leaf 0x109e0c416)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ee39c6b877)) (.fork (leaf 0x10716d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12b8a6)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xb8569236)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12263d272)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xe21a432829) (leaf 0x148689288))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xe35bf37c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2022043c861) (leaf 0x15787e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11462126a)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x14620c11803)) (.fork (leaf 0x1e61ec39833) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xfe5f525e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc8589310)) (leaf 0x17a2844e89b)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13e8cc)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 2 3 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 6 7 (by decide))⟩,(up h 78 [77, 80, 94] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3945686d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x12681c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1a233c2884f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1538f6))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x134838)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x5702e)) (.fork (leaf 0x1021c437851) (leaf 0x14a864))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf7de825a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0xc157b2f4)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x129e4c276)) (leaf 0x1e63ac718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d61ec35863) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x129822)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3ac738e3)) (leaf 0x15626c45883)) (.fork (.fork (leaf 0xe214426811) (leaf 0x11a62d26e)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x7e0dc0f817)) (.fork (leaf 0xfa1d439835) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1035ff3fc)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x122894)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x137e6827e)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 69 [65, 77, 85] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de3ac658ab)) (.fork (leaf 0xee1bc34867) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd5da4246)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x7e0dc17827)) (.fork (leaf 0xea1942a835) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x108e0a264)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1da1b43284d) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xee5d5254)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0xb6565234)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x139842)) (leaf 0x1be36c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d21e434867) (leaf 0x146685508))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe25bd24e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x15687c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1358ba)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e61dc39853) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xfcdf225c)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc6d8623e)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12fe5827a)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(inc h 1 6 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 6 4 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xdcdb224a)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xda19426845)) (.fork (leaf 0x1021e43b869) (leaf 0x1528f4))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x10de14266)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x159eac556))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf5de4258)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xbf57723a)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x13b8c6)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ea3cc72875)) (.fork (leaf 0xde1ac3182b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xe75c7250)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x19226444809) (leaf 0x63e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11862926c)) (leaf 0x1ba36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x7a0d40e815)) (.fork (leaf 0xf21d439855) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1025fd3f8)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xce595242)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x136e6627e)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 4 3 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 23 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 8 5 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xce18c23827) (leaf 0x13e675282))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd95ab248)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x720dc1a833)) (.fork (leaf 0xee1cc33837) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x10ae0e41a)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023e47b8e9)) (.fork (leaf 0xde1ac3384f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf1ddc256)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xba56d236)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13a8c4)) (leaf 0x1e63ac728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d21e434865) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe45c1380)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x18622c41803) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11562326a)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x15222414809)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xca15422843) (leaf 0xff5f73ec)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xca58d240)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xe619431823) (leaf 0x133e6027c)) (leaf 0x1d239c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 11 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 2 7 (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 22 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 7 4 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de3ac738cf)) (.fork (leaf 0xd219c32849) (leaf 0x144681286))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xdfdb824c)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xee1cc33863)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x110619430)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x6b056)) (.fork (leaf 0x1e61ec3a873) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x12e82c)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xc357f23c)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12be50278)) (leaf 0x1d239462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xe21b43584d) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xea5cd252)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xb255d2b8)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xe615429813) (leaf 0x11c63126e)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x7e0ec0f81b)) (.fork (leaf 0xea1cc2a835) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1318b2)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd1d9c336)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x140850)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 21 0 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 5 4 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 0 5 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 9 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd4da2246)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x15a29416825)) (.fork (leaf 0xfa1d432835) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x107607262)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xfa1b43284d) (leaf 0x14785e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xed5d3254)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xb5563234)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11f637270)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023c4778e9)) (.fork (leaf 0xf21a433849) (leaf 0x145e84506))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x12781e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3544e895)) (.fork (leaf 0x1021f43685d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x111e1c436)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x2402803004003004)) (.fork (leaf 0x1e61ec3b873) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xfbdf03de)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11f88e)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13d8ca)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 10 4 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ce19c23827) (leaf 0x14167b284))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xdc5b124a)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x20230440841)) (.fork (leaf 0x108177) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x10d613266)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xf4de2258)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x11d80a)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x126e46274)) (leaf 0x1d639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d61b43582b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xe6dc6250)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x19224444809) (leaf 0x2bd))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11762744c)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x101dfc260)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xcd593242)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13f8ce)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 19 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xee19c31847) (leaf 0x13de74282))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xd85a9248)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xf61ac1d82b)) (.fork (leaf 0xfe1dc39867) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10a60d418)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ee35c5b877)) (.fork (leaf 0xe21bc3382f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xf0dda256)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xb956b236)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12363f272)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21a432849) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xe3dc037e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x12622c41803) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x114e2226a)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x12222408809)) (.fork (leaf 0x1e61cc31833) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xfedf63ea)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x120890)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13365f27c)) (leaf 0x1de3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 2 5 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e23bc758cf)) (.fork (leaf 0xe21a433865) (leaf 0x143856))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdf5b724c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xd219c32863)) (.fork (leaf 0xfa1ec3583b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x5d03a)) (.fork (leaf 0x1021c434831) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf8dea25a)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x11e88c)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13c848)) (leaf 0x1da3a472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d61ec3582b) (leaf 0x14685c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe95cb252)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xb155b2b4)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11b62f26e)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x7a0ec0e81b)) (.fork (leaf 0xea1cc32835) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x103e003fe)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd159b244)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x13866927e)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 0 3 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d638c6586b)) (.fork (leaf 0xee1a433827) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xd65a5348)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea1d432835) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10960b414)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da1b42682d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xeedd63aa)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x11b806)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12163b272)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1d21a433829) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe2dbe37a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da394568a5)) (.fork (leaf 0x2022043f879) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x113e2026a)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x11620c05803)) (.fork (leaf 0x1e61ec39863) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12f82e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xc758730c)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xce19431843) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 6 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0x14267d284))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdd5b324a)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xde19c27847)) (.fork (leaf 0x1021e434839) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x10e615266)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x4f01e)) (.fork (leaf 0x108a0f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12d8aa)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xc05792f0)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x10c159) (leaf 0x128e4a276)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d61ec3786b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xe7dc8250)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3ac728e3)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0xc214426811) (leaf 0x13783e)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x13a2540e815)) (.fork (leaf 0xfa1d439865) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x102dfe3fa)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xcf597242)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x13766727e)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 12 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 14 (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(prev h 4 5 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(bitC h 43 0 5 (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ce19c31827) (leaf 0x13f677282))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12581a)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x7e0ec1b833)) (.fork (leaf 0xfe1dc33837) (leaf 0x1518f2))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1338b6)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x110a1f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12c828)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xbc5712e0)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x125643274)) (leaf 0x1d6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1d21a432829) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1288a0)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de39c678c7)) (.fork (leaf 0x18624c41803) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13683c)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xba1340e80d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14c868))) (.fork (.fork (leaf 0xca13424845) (leaf 0xffdf83ee)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xcb58f240)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13466127c)) (leaf 0x1de39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(prev h 3 4 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 22 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1d21a433865) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe05b924c)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x2023e440879)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x110e1a432)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x73066)) (.fork (leaf 0x1e61d439863) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xfadee25c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xc3d802fe)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12ce52278)) (leaf 0x1da394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0xda1ac3284d) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xeb5cf252)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xb355f2bc)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0xb215429815) (leaf 0x1388c0)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1422741081d)) (.fork (leaf 0xf21d432855) (leaf 0x14e86c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x105e04262)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xd2d9e33a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x139e6c280)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 5 5 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 0 7 (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1111e9)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd45a1246)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xda19416825)) (.fork (leaf 0xfa1d432855) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x106e06262)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xe21b42682d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xecdd2254)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb4d62234)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11ee36270)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x114a27)) (.fork (leaf 0x1d21c434867) (leaf 0x145e84286))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe0dba372)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1021f43d86d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x111e1c268)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x610a212422843084)) (.fork (leaf 0xf61dc39853) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xa611421803) (leaf 0xfbdf025c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11f80e)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x13d84a)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ce1dc33847) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xdbdb035e)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1722dc1c837)) (.fork (leaf 0x104177) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10ce12422)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023e460881)) (.fork (leaf 0xde19c2782f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf45e1258)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xbdd742e6)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x126645274)) (leaf 0x1e63ac738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d61ec3686b) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x104139) (leaf 0xe65c5388)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3ac678cb)) (.fork (leaf 0x15224444809) (leaf 0x2bb))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11762726c)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1308b0)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x121892)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 19 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 3 7 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(prev h 15 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ce1a433827) (leaf 0x13d673282))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xd7da8248)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x7e0ec1782b)) (.fork (leaf 0xf21dc33837) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x10a60d264)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ee39c5b877)) (.fork (leaf 0xe21bc3584f) (leaf 0x148860))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf05d9256)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xb8d6a236)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x122e3e272)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1d21c434865) (leaf 0x148689510))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xe3dc024e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x20220430841) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x114621440)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x18620c21803)) (.fork (leaf 0x1e61cc31853) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xca12422843) (leaf 0xfedf625e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x120810)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xd619431843) (leaf 0x132e5e27c)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 2 4 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xdedb624c)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x20238440861)) (.fork (leaf 0xfa1ec3983b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1348b8)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x5b036)) (.fork (leaf 0x1021c434851) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf85e925a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x11e80c)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12a64d276)) (leaf 0x1e63ac71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1298a2)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xb0d5a2b2)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11ae2e26e)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x13e25c0f817)) (.fork (leaf 0xea1cc32855) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x107147) (leaf 0x103e00260)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd0d9a244)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x137e684ce)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 0 2 (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 9 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de3ac6586b)) (.fork (leaf 0xee1a433847) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd5da4346)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xde19c17827)) (.fork (leaf 0x1ea1d432855) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x10960b264)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xfa1b42682d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xee5d53a8)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0xb6d66234)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1398c2)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1d21a433849) (leaf 0x144858))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xe2dbe24e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1568fc))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11361f26a)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xf61cc31853) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xfcdf23e2)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc758723e)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 10 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(inc h 1 7 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 6 5 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdcdb2362)) (leaf 0x1622b4558a5))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xea1942a845)) (.fork (leaf 0x1021e43b839) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x10de14426)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x87)) (.fork (leaf 0x1de1bc2782f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12d82a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xbfd782ee)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x128649276)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d61bc35863) (leaf 0x14c691520))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xe75c738c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc6b8d3)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x118e2a26c)) (leaf 0x1be36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xba1540e815)) (.fork (leaf 0xf21d439835) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x102dfe260)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xced96242)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xda19431825) (leaf 0x136e664ca)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 12 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 4 4 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 8 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ce19c31847) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd9dac248)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ee1dc39837) (leaf 0x151872))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x133836)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023e47a8d9)) (.fork (leaf 0xde1ac3382f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf25dd256)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xbbd702de)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x124e42274)) (leaf 0x1d6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1d21a432849) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x128820)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c678c7)) (.fork (leaf 0x14624c41803) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x115623444)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19222424809)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xffdf825e)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xcad8e240)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x133e604be)) (leaf 0x1ee3bc73867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(prev h 3 3 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 7 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de3ac7386f)) (.fork (leaf 0xd219c32829) (leaf 0x144e82286))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdfdb836e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x2023c440871)) (.fork (leaf 0xf61cc3583b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x72064)) (.fork (leaf 0xea1cc31853) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x12e8ac)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0xc357f2fc)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12c651278)) (leaf 0x1ea3b472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfa1b435865) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xeadce252)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xb2d5e2ba)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x138840)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea1d439835) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd212423809) (leaf 0x105603262)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xd259d338)) (leaf 0x15a29451825)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1408d0)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(prev h 5 4 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 0 6 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd55a3246)) (leaf 0x10f1a5))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xea1941a825)) (.fork (leaf 0xfa1d42a835) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1328b4)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xda1942682d) (leaf 0x1478de))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xeddd4254)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xb5d64234)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11fe38270)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023c4778b1)) (.fork (leaf 0xf21a433829) (leaf 0x146685286))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12789e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x185703604))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x13583a)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x640a813024043084)) (.fork (leaf 0x1e61dc39863) (leaf 0x14b866))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xfc5f13e0)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xc658523e)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x10218428821) (leaf 0x12f65727a)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 6 3 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xdc5b1360)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xba15426845)) (.fork (leaf 0x10a177) (leaf 0x152874))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x10d613424)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x85)) (.fork (leaf 0x1de1bc3382f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xf55e3258)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x11d88a)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13b846)) (leaf 0x1d639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf61bc35863) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xe6dc638a)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x15226444809) (leaf 0x2bf))) (.fork (.fork (leaf 0xc214426849) (leaf 0x117e2826c)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xde13c1780f)) (.fork (leaf 0xf21d439865) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1025fd260)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xcdd94242)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13666527e)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 15 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 8 4 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ce1dc33863) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd8daa248)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1622b41882d)) (.fork (leaf 0xfe1dc39837) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10ae0e264)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x112a23)) (.fork (leaf 0xe21bc2782f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xf15db256)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xb9d6c236)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a844)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21a432829) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xe45c124e)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x14622c41803) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x114e22442)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1322240c809)) (.fork (leaf 0x1e61cc29833) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xca13422843) (leaf 0xff5f725e)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xc9d8c240)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13365f4bc)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 11 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 2 6 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 7 3 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xf21a433865) (leaf 0x1438d6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdf5b736c)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xea1cc32863)) (.fork (leaf 0xfe1ec3983b) (leaf 0x154878))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x110619268)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x6a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xf95eb25a)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xc2d7e23c)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13c8c8)) (leaf 0x1ea3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1468dc))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe9dcc252)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xb1d5c2b6)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xe615429843) (leaf 0x11be3026e)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ea1d439865) (leaf 0x168eca592))) (.fork (.fork (leaf 0xa212423809) (leaf 0x131832)) (leaf 0x1de37c678c7))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xd1d9c244)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1386694d0)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 20 7 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(inc h 5 3 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 0 4 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ce1dc34867) (leaf 0x141852))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x124818)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x620bc1682b)) (.fork (leaf 0xf21dc39867) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x109e0c264)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12b826)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xb7d68236)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x121e3c272)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xe21a432849) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xe35bf24e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x2022043e879) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x113e2043e)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x12620c09803)) (.fork (leaf 0x1e61ec39853) (leaf 0x160eba572))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x12f8ae)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc7d8830e)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13165b27a)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 2 2 (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 32 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 6 6 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da394668ad)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xdd5b3364)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xa213c2684b)) (.fork (leaf 0x1021e42c839) (leaf 0x153876))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x10e615428)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x5602c)) (.fork (leaf 0x1021c43786d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf75e725a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xc0d7a2f2)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12964b276)) (leaf 0x1e63ac718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d61bc3582b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe7dc838e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3cc728e3)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1378be)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xea1541a815)) (.fork (leaf 0xfa1d439855) (leaf 0x14d86a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1035ff260)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x122814)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1376674cc)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 12 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ce1bc33847) (leaf 0x142854))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xdb5af24a)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee1dc33837) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x10c611266)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xde1ac2782f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12c8a8)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xbcd722e2)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x125643484)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1d61bc3686b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe5dc4250)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x18628c41803) (leaf 0x2b7))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1368bc)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x13a2340e80d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1005f93f0)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xcbd9031e)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1346614c0)) (leaf 0x1ce31c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 3 5 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0xe21a433849) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe05b9370)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x2023f44087d)) (.fork (leaf 0x104a07) (leaf 0x15587a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11161b268)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x79072)) (.fork (leaf 0x1e61d439853) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xfb5ef25c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xc4581300)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12d653278)) (leaf 0x1ea39452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1141f5)) (.fork (leaf 0xda1ac2682d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12a824)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11a804)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x11de34270)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x14227c1081f)) (.fork (leaf 0xf21d432835) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb212422809) (leaf 0x105e04406)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x123816)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13a66d280)) (leaf 0x3d03e0780e91cc32054068))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 5 6 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 39 4 (by decide))⟩,(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe1e36f8816870b180c45d408f811e22cc2cd88b884f322d41508278870709e445a42c3858622fa1bfc4dd117d0df6187830b03ad0dc6458815109360ada0cbc747032e1d321b6c151084d0da6459814504790d9e31c863d06450d2645a828103ee09d21a3c2070bee18742f9434583d209e21a0c8b90d8a1d1a199c279124209ca198c74f12be1d32197c1c111610cb63d587ad03b50cae44188be86531e043c288ca86471d5c19143278ee61dbc465432586321cec191c75b03fd0c864598519063f0234119431d81f603f40ef431b910622e218cc8b70e6e067439d431786f20ddc0eb431586b20d7c0ef43139ab235a215cc2b917290c4615c8b92860f0ae45c8430585722e3a181c2b9171908c61188aa8860308c455342ff84622a9217ec23115450bee1188aa082ab055454d42f982aa2a6217bc155152d0bd60aa8a9485e70554549425584aa29f2178c25514f50bb612a8a7885cb095453b42e184aa29d216fc00b14d90b7614b8a1885b30a5c50b42d7852e2852169c29714250b4609c89f685170a2c4f342cb85162792149c29313b10aae14989d6849f2724155824f13750b2615589b6858f229c302413b914a04ea162c6b511750b0e45e888305831b1c3f042bf81e222b215ecba717520aee36488b885732e240008b8a856f06f445842b5809a22c2159c07500d90a963d787b103b50a564578635128618ca144c9ef13e2020e2c68083116d09a62cc88b884ab29c41038a7282ab2a3c54881539162054c0aa88b30c1e22f2126ca7f120a2a02125caab155a08fe0c088b084632a741088a9e818316ec06088b481d7297452d88fd1461038e52280e3148d002e0058a57148a291c0a0800b04be0a5c52b80eb14122864514800b052e04e452b80eb14b228f451f8a31144a285c1598a06828323ec50e40eb948e29144ff88f31401002e15a80eb052e286c12f8a0d052a27f414589ed028208fc125824d04aa08c40058d671aca25f2005c00b131508c6118899884ab09a44d1424d84aa26c2125c24d138108fe11f89d082830a244ef40eb852e097c09c828b052628b45178a1d1432282450589ff140227e44f389d901d6093c12589b9137626d44d48141134d03ae4e489c3138a03ac15242b5852e097c09c8a41148628c41588a291432282c159c9f713de23b44f842b1946223dc50e42ab8556269410089a68557092c4d442a58bb622b214bca0f041e284212fc139052a27ea09cc297054a097c127824b139627344e289b9137626d44d48139134d0a9614989da852f0a2c4f44295852a0a4c14489dc852b0a2c4f5429393a6000c4ea428b93c208144f14289847e097c4e7423f849a08fc4df424d84aa09344d7425584d209544d0426984d20a246b28d6312f50a26005898884d308c44cb425f847e093c4de423f849a08fc4d6424d84aa09344cf425584aa097c6b18d6112f1097e005898684ab08c44ca424f847e092c4d5423f849a08fc4ce424d849a093c6b08d5f12ed093e0058984849b08c44c9424b847e266c125824d1aba356c4b9424d80162602125c231131d08fe11f824b1abe35744ba424b8016260a11fc991046322a44c6400b914a25fa004c0091282002a116c009127e002a111c009127a002a10ac0091276002a109c0091266002a003c009124a002a002c00511b6001a108c00511b2001a107c00511ae001a001c00511aa001a000c00111a6000a103c00111a2000a102c001119e000a100c001119a000a0ffc8ab114e231a0efc8a9114a23120edc8a71156230a0ebc8a5115223020eac8a10015072644c800a8387212400541b7908e002a0dac845001506c63c7800a835b1b5400341ab8da6001a0cec6d1000d06663678006832f1b3400341958d96001a0c9c69f0015064630c80068317185c00341898c2a001a0c3c613000d06163088006830717c4001417b8bde000a0b8c5ed000505ae2f4800282d3179c00141678b4a001a0b2c5a3000d058e2d0800682c3167c003415f8b3a001a0aec5810005056e2bf800282b315f400141578af6001a0a1c571000505062b78002827315b40014135800e15ac0024133800e15a40024131800e159c002412d800e1594002412b800e158c0024127800e158400241238006157c000412180061574000411f8006156c000411d8006156400041138006155c000411180061554000410d8012154400541078012153c00541058012153400541038a860022080c52b001103e6258800881cf12bc00440e5860e001206bc3010009034e17f8004819f0bec00240cb85f20012064c2f70009031e17a800481570b2c00040a985920002053c2c700010296162800081470b0400040a182d2001204fc165000902760b1800481370584002409982be001204bc15b0009024e0ac8004810f055c00240858242000203dc11d000101ae055800480d302a40024067814e0012031c0a500090186051800480bf0284002405d813e001202dc09d0009016604d800480af0264002405580c60012029c0610009014602f8004808f0174002403d80aa0012012c0530009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x68e45781a31202069226ec8bf09c6248426e4197832e22e2056c20f0159109e21388bc8a5319b445945278cd622ca1c7c38f116d149600086a48a3b1f1445d451b8fc622f2289c7eb117914363f288bc8a171f8445e45098fd222f2116c22d0a8d141639e88b68a071d3c45c45018e9222e227fc751117113f639c88b68123023c4548090859b000416644fb8e7622da27bc20702490e361c688b687230e4445b4393872622da1cac395116d13d6102806c89e708040134309800a0c22214c429117910c621888bc885f10bc45e442d885a22f20dfc1bf116106a60d488ae89db068c4574065800601920cfc19f115d069e0d388ae89d3081c2f94237846e22ca11cc239116508d611a88b2847708ec45944e78f8e22ea272c7c91175138631988ae89bf18b445744db8c6a22ba26cc62f115d13563e588ba89a708b444f44c78e9a22e2260c747117112fe42a88be896f213c45f44b58f8222ea252c857117d111642988be887f214445f40ef81de22b2076c0ed11590cce26d88be866309d445a427784ee22d2176c33311690b5e19888b8801300242a54293887e111446440b585da02d453280eb14b6297453385dd115a291c5258a350526030450e41418b8e287205ac4a505ae291c522814105ae291425280b5052628dc50f82d308f60a2416582ab009e0b244d988df136905065188a3502820a4a05ac0b5143912ce62583ff189906860d088ae896322c40a281cb038d03ce07988ac809f013c4e342d785ae293a242c4851a5912be2428d2a894b0b5c5284289851227ca23dc47b14051266419881a892b341c6848495094a22f224acd07107634221b0cbf906c22fea215cb310cf22cca1c2cc4b0eba313216fc08d11721e1c45642d9800a077a126cb6f049a2db2168cb3f16822cc45998b2512462c72158c889110622f41758430855f054421742a7867e237419d429f904e11da0e2c1c511610a5e3ac87551195097e45982410475095630e862303b509361268255055e22c212ac69b1159093645a829f054e22cc34e88ac841b083410581d6846304dc208415587461d7445b4139885622f209bc137070a22ba071c7090e0a076a06ecbf906ca2fea005c24d092a08c40aa828b151a095416c82d1001604e412f829714da296c5378a1d0562037452e85cd13e103764fb8a0b01c6287452e8a5b13fe280406e85d91159038e50c8a07142e28ac51e80e314a50b461688a2505be03ac51c42d985be03ac16c8a3d14aa002c537449584962ada126cacb1592125455c824d157512561458a8905f20c04178c24b15690a2e178849505ae295414582d9147d125653582d7149e29145238a6914ba23fc52d42d7851628ec51c82b10527093c510428b849e0b44513424f85ae125424c828b0526013c1274499851227d224ac47b1409013e45889c5009e270a003cb7b000e2df2249cbb5000a2eda244cbc30dde2f12201cc8708063212243c487117633f44188cfe890f22bc67e848d19fd121645d8d2903da349a240cd49045a352a16ecd510012354a16cc2d114560b7423d825f14110b4616c848105120b42240c47b140d092e555824b116a18a455642bd97522e9c15e82ef117908ce11988b288fb22fc1e3839d109d11ee4ff808f140111e652d8a5d038317842ef81fe837b22fc42a88570e3a0f1a0ccc8b1037a024c0e04195917606640ca87c088ef206c4b1881488eb161c330446b82a6023c334823286eb22ec3e389590f910dae1ba836b03bd11a64598149083908f611e88b288cf07b445d446589be22fa1cbc31503be010c1cb445d917e220c3d1884e88b71e6c3ce81da88b318c4457423f847e188445a41ed90d213ec45f41eb83d607b40eb445790ca1e4c42b445591de087a229c243025e0882228c31d03be00c406d444f8a02091c10e444783da01b2220c0b70172075a21ec35306ae23941e888ac887722dc35987710e0e219421a4439916e1cec4ac873c886f0c5419c44358e6e22da20fc7c311750eb645c8751075a1d1a20ec2430475105e1198239012e105612281de882733743f98cde83630c541aa4193832606c44654411843623a410f440f916a0a84206c16f0665102e218890b085503de07b81ff000a0c72204c5e30bca232a1eac63f0c86232a064c8b107aa127c1e5834d037a032404981de873b1c7c1ce44079106221c45e83711165101636d81da88071e2445c44018e2222e21ffc7650ec207fa1fec74b11710fee3d387a503b50fe65738afc87ef2cc41248b3281eb03d445643f58e7e22da1f9c751128e1d3a138c27111690fc645881c712160cba1f7c7e512ba1fa21f6c8ad054203da1f5c5f90be50fa645e8883065a1f9210acd11042a344a1d6c16107590f9e45a829907750ebe34688b505320eba1ecc0f7115909a645c87870661023e047826911590f5e60e8c308427324c1098c9487a734cc1e940f1915a0a8407843d5893e0d42111c2231a790f4e1118d3a87a31e3445c43cf8fce22f2139c8b504e6246c13743cd893e0d4a1e5c8b1093e0cba111cd37044634e21e4c65f0cba076a1d8c71907610f1e32d865903b50eee45a820304dd0ec638b81da838f071c45842bb857622f21d7c8b50d320d121d6c1ad03fd0eae13988b4864b0c9445b426f84de22d21d2c7110f061db21cec71d03b50e5e1aa892d06a1)) (q (ReplayFast.packedGroup 6 0xa2c05a45058a0a22da01fc03f005213ca340c7fd0ff607fa33fc17f030220522f4c3b904e9129e45a80b30bd1126e253849b103919ee45686798b7e17040ed467583b60fec30683468cdf1e6442c466d915e076c12a85f702ad19ae45f8887088918f62c584348c7325141fa4635916a05fc15082728c6722c402588b1094605440be82b68c630bac166462f854222b21b1c36303bd17be45a82990bdd18b645c88870c53165c260462795c207845714289966219f4599424f959e0b92075c24f01d60a22312cc030c432f645f6461b95c218ec571461999ba1ff466f461795c2074c5714615917a04e4496842e8c2732ec66846118cfe07fa307c6bf03fd18165838b0e8beb09542fa44fb966219fc599416382ce058c27d41198232077a301c82b102905961fa8165086907ce0f981f503ad17f6441851f1179058627f8161098117d62fa84e88bf722b415080ec8be7310c62c45f1972e0b8c5cc45ef82fe09ba1ddc29b0775055e26c815709b517b612a881482ab05540ef45eb8526077a2f4c8b5050a103a2f3c67503fd17965878b248bc7107c0c584d48bbf22d413789110661141619181ff0d5e14122edc8bf03ee13e419942e3858a0b8c45b45d9846e242411c43ef87de22f22eac29904f50f863d988bf07c21ea445e44f78252053427b45bd8c360faa0d5c4e50356107a2ddc7950f2e076a297c7950a5d16a63f787f103fd169e433843e83db13e40f6843e8a5f1ab429745a587be0f740eb45a3833e243c0d045a18396073c0ef440b881622f20f6c1ed11750a7e30f829e8b3f22bc14681290341167645f88650f3210fa2acc79f0f42076a1dcc777077222da2aaccb719a5154665b8ccc85ff329c63d82fe8a9f3144632454d800e31022a5cc25188115266128c3a8a8f2ffc60a454597aa2fa2181cbd517dd093612683028a872cdc5a6453f966e2d4a298c2fb1641148e5858b20895b2c2c59342f385e62bf2024c04915b1124e55f8ad88913012456942e5957e2b4a164c2bd0a9e314a15ec0070a9a30f2003c0070a96309a003c0070a92305a003c00709263002003c00709122faa003c2bd05920b940038b9e857b0af45eb42c9895a0b242a38b64895b121c2a28b4e890f12042a18b3889030bec2988b2285f70bec2438b0c85f70bcc2408afe85e70acc17d8ae8856701241798ad484970814009831705650126170824b1581009e007800d040201241be80268923225c40143c5913a200204ac3c5012911ee2568490886f14fc29142638a7e098a127c24f0ab10a261278a4b051211ec53142e1849e0b8421b8a4c890b15442424215842a15522cdc5510aa9166666c8cec8b1b336c675458799b233aa2c1ccaf198916066578cc28aff31c4183457d988e317a2bdcc4918b915c66238c5c8adf3074619456d97ea302a2b5cbf7181515a65fb8c0c8acf0bf45f042b996b20ae22b2cb5b0571158e5978b428ac32cb45a1455f965e2d122aecb05162d002e0058af48ab7002c579455994960b82127c559049e288a2acca1f146d0b766a082dc860334fc16e42f99a823512178cd3f1a8902d605a8adc855702d456d400b816a002c56f428b85562b0a05ac55905e20c0417c80b505162a2a2acc2ab158d155e1558ac485bb350c16e42239a6a088a242cd25090915566918484895f348425745539a3e12ba10accfb0429154667c821487a333dc1e8440399ea0f42188ccf106210c1e6418306860b3204182421398fe084c2018c8c8427084c64d454f98721536611854b982615265fe849397ce122615e8bd285fb2e9417e42f797460bda17acba105e90c0e5ce82e4857b001c181848917360af45d5448989262ee2181c489178d0ae65b582b885a72da416942cb96ce0b2a126cb630591001e2a38303000e2d841268b70800f001c5bf45479696151659a8543963e14c6584848795f6120657282fb95a20bce1258abc85c32984144424b88f6092c17d82f31506297c170424b84962aba23dca49086f287c519404f936a013a189c9b3009d0b7618982dd0902353a16ec2dd1aad0c4e18984370902353221bc2dd1aa9085610a8d0f090e341210ac2151a310f461e88d0d090e340a1e8c2151a2d0c461888d0b090e3402188c2151a290c1e183840319210c1e1098c9e860b0c142018c8e860b084c64e42ff85fe100c64542ff8426326217ec2fd05fe0af45d942ff89262f0217ec489179d0bde17b82fd057a2ec217ec493177d0bde2448bcc85eb0bd417b82bd175d0bde2498bbc85eb12245e542e585ca0bd415e8bac85eb124c5dd42e589122f2215cc2b905ca09345bc42e5800e2e1a169c31105a609345bb42d3800e2e12165c307059609345ba42cb800e2e0a164c305059209345b942c9800e2e02155c2ab05fe02d454382f68557092c559428985120bf417a82e515090a261258ab0809f0b4c23d828905960aac164804e878731dc63a83c318ea0ee463b43c38eee22da0c7c3d1078622b207bc597115a023c2c980f6831b06340c7809f086d105e20b88b2888f081404684468a5f000437286c30d4901b6102807300d914b610280af011a01b222ac243025e115422943eb840e0faa22bc457117d10764598145083904961038179029a0492295c883117a221c444836d1165138e45a8281068909d64a5876c834b22d4138891304e9) (q (ReplayFast.packedGroup 6 0x7b60f687991175031e06380cb072920ee07280d707290db645e851906d9092e057824a83a307440e688c8829f22e426089650a0104e6009800f117a169428c814f027120d60ef841500fa207e03380630f8a02b240cc81d12a2204a407c02500a206fa1ddc3bb116917560f485d4901b315462b8385186e1522403c2b5056d201603f821890071ac424a480191720c8c0ff86bf09fd1be637c870a843f087c47782208f731c1c2f647ab96620964599472d8a0e08b2393c6eb0dda0f1a392c8b504e223e413b45ed90ca1a622b1c8270bd9157e2b1855f16622ccc5948b1d12462c6a35dc6ed10291a8e14081f704f51a6645f843f12ae12922c1c8b502fe1a8a2c0c6df0f710f0e1e18582860f0c1c2c142f5860e1602165c2cb05e90aae1558aee816b02d457845838e4a160a17ec72519810bde17b85f105fa2f8a33dc2f717bd171e17b8bdc8427084c393430598de0c12255c4ab116116be06085af1159147e45c88950a3e22ca2e2c0c10b8e22b2147c28f0d3222ba1d5c0c10b8a22b2064c5cb116a02ec1d582a10cf5015602a80c88c63005431845bb8d7616ea385c1210f551a2e45f81f90d150b0616088bc8d6b146439645fd910e22cc44185fd0e1513de35a88be82db05b427b42af917a1464157424b801a092a33ac1230ce91d8e1ee87628ebf1d7c45a452f8e0a14ba31fc63f15c5124e2ab84928ffb194432787f78dda1bac0ed40f591061292077c8ad01ea23e40774789915a0a843c447f5910e11123f9c865117d0fce1f988b88fd731b4182404b809613ca3f4c28304fa23223f3c8bf0dda0a9425b46318b4a18c22bfc79910ca12922b9c8af0ae615fa3f2c8bd0fde1afc28647e390f2134a3f0c1f70f9b0a0410e47cb83b619d608f81130c8e19d23e4c0bd017e075a3e3c3c30b0111fe23f86af03c91ece3d988b9070a22da079c8ad01e623941ec47c580ae016c10e47c398aa1f063938c690425176601080191166105404585d887ab2b841ea8ae28f7f2b840f18ae281e322b402680f080c7018c035821c80cf017c033821c8f77008400c88b30536105a3dcc6ef0d5e0cfa397c72f0e62107a3dac19103fd1ece62583a91899042652e8a5b0212177445647ad90ea134a353c6e70ed50dce5fc837317f516ee2dd86a70a491eae22d86ad0a491ea60a985bc86df2fec1b78bf88f4f2fe44988bfa8a9f153c17f478f8e2a22e2370c8c9092e074419744058dc210123c6c41319a232cc65d4789809a03ba21dc8b102fe10ea0d3c8af035223840d342c190720b023bcc8b3163610ac3b7cb2516751b2645785770d910e964a483a48ed725243b6463d8c7a22da217c2a50dd6149220ac2430829033e21380cf085d1d9e387871303b51d8e1bb876185aa0c2c31842d196820b4458d8b248ebf09dc47a826e89db07a422744579106115a177c28909f607fa15dc8af050a13b20f3c2ef0575079619d8927067102c60f281e7119102be05780b103ad1d763928cbe8877127c15b40d980fe10ea06ac0d901aa08623aac927072516262c481fe8897112c3f988bc8b97172c2e481da8ea3023c260474f826e12d23a6c88710b116162c286ad03b51d260a5823287971d2445d40559162011424f835100aa0f2a3a5c8bb10ca1e4c3a4c51d129a13520d0c03503411d1e3628524846f22cc11d88f1046d1cfe02688ac8e7b04a414682188e7700c419c47398db6149239bc2a9056d1cd63c9888310b1016615f805901d91cce01a8483066d1cb645f870d11721c44222468b910a12da31cc1a1013213b204dc219013608722f5c2db067d15fe4578601104e136227ec4f9071d024e45e84270862024c2f54495916e18e427e4485892a12121e1c3c30afd0bfe34583c305fd0c4624a831084270f0c10945578626155a126c5f104990bd62f882f4890f0c4c027848716a50bde2f882f68acf17c42b342ab86260aaa145c313051501260278313009102d618980b4800f013c2f88313000e30ea298c313009e14c2240c313009e120215ec04f0be20c4c15e4489809e0c4c244472b809e0c4c2438b4c85e70c4c02782f285670c4c02782b285c30c4c02782e081d70c4c02780ea85f70c4c02782fb164d1576005855c8a9b0c4c2f8804f0a99166e24a859a842b125410a43d1892a0f42201c4950805160e34585828b031a2c2c0430587860c12183c3c318e60c1a393c68b19551c963458cac8b6b16c42da81da8e3722d414d84e28e3305e40be81d68e1b17f445c470b917a1c260a8823a8e070fdc59f46f98e161c340ed463d8eea18f236ccb3104ba2cca36bc35f00620cf236ac8bf0caa221c25b46d38b260ff2368c8b5050206922eeca5d0bba296a367c1370c020882366c8b502fe1b2e14c82768d931a4c26c46c399ba1a0466f46b9916a0a6c05983308d6f013c1898acf05e51ad63cc84a48d5f0d6c1ae88c887170c541748356858b0b141c580830869020603f808108691a9603c824504411a8e14c83828c7f2b8430b863f115d1a861b08c028d0b088c2a983d30d091a7e41585ec8d3b1fcc22688bc8d37127c25586df0d23209440e4683917621942adc6ad083d002e189855b0d222b34346868300151a46155800a8d1b185c55c468b99420f84651431394fe04dc540404f8d16013c2bc83128d1722bc1898039009d1a166a382dc8d07) (ReplayFast.packedGroup 6 0x50e0a1815a804f05dc01348f189f20c5c26e48ef8f82152c62a47ad83fa01cc10c4231826e238a0e0c5d7046207023bfcc59186a310a166c2e70599111e03b844680df022403747038efe1eb2126c703049923b6373881291d708cc02d823a91af2cec29f47b591ae1ed2474cc35187d121e1e485048597121c16548e580b20c52471c8bb104a1acc20f48e18b52144a46fc5b30b6e076a353c7830d4d236e45a827f03ee09da168c8c705a123661fc84ac8b2304c42c8474190f61d023b8c7710dbe1db244ccc05113117262e487f691af235c59d410f862a046205fca5d021e296a013c0bf004d235e2158b1c91ab2094469c7911035150e2a1824c91a306a409b841e919f1b2c45848cd855203b2465c2fd19a9150e1e98542918f2f445f283610a8d231641e83f71675230e26884b9043123065aa82d2915733742ca8cde91532bac33948a7902e25b440945eb86b217aa2f6c8bf0f3217b2452cc0311310aee01a82ba914707ec0fe81d691431dc413a471b916a02cc38d489f8dae077a257c3f916210f4e1fc852286230c4425783d2913b2f6c5f6489b9806226461445538aa62262430c6b310c1069e457827f02de069a177c259000a0bba41ecb111079222e00284788d0b1d7468e8684907b2c6c3bc8b2511151d6e61f87c28e57219442c46d396a20b2a037c06f09e91aa6019835f06751a1666a8ce708061a12350c27911591a463c886908be317c444c4119867e238419e4115822a04622a3c5450a8d1a2e35487468c93191c32481da8b23049c45c832304d3164413446578116077a31ec1f703d21a2c4594625826e13621e7c8b90eb61b4a0c2c8bd115e1fc42ff83cf030a0a521ddc5b90b5a0eec45645f197ca2f441b086248a0b1c04282455397ca2f6c5f686a087df0f3424b43198d5a10d2189c70d0a32129212ccb3104b22cca17fc60b07dd058e10781fe80770c640b181fe805300a401d42d1985630fa164c6ad0c79084e2a983d281830b4432b80c10425013e16880c10cae20f417f85f1009e0c4c1648c648d6f195c06086b68a8f0b442a344878182195c243456f85a215ba1ebc2d107ad01260608048800f0b440608657107a001a298c0c10cae14c2240c0c10cae120215ec2d10cae030441e82bc8913030424447038182195c39542f38182195c17942b381820aca075c0c101d50fe632b83f885f7195c06082fa8abb195c2ae400b8cae002c5828b188a9b0b4432b80c1107a1532111c70304450f4e38183d291330b4460c48978cae2c0a339c657160113ce1688c1a807700ec27945e78ce6179a013c02d004d1a1638182150d0922561fb8b1a8d0316541078680830705ac0c1841e8e9f04dc28e896d0e9d222e59e8b070a452226413861f102906862468827034222ba43fc86500fe22da43ec5950851167645f87070b3914fe29f82ca90f324bc19a42cf83be0c54167833c90e7209c40d486f904a1e6440a40518142077a012c02500a20fc2436c7990d211d4e35987528f4f1e9c5f2470391721c0c45e8d2f112234c2381cd2f0a3e34c2168cc0f0f1e304212ecb2b05a1096612e825903bd05ce0b988b08caf2bdc0f88af883f322cc58e8b290e0507c60fc88b50cae07c445946e98eba3352372c6e50dd2076a2bcc543049900e62bc8039115d1fbe45d87ef079521a614686a48a4b0a6445a450191720ff44b4850085c3076c3b38524847b105411e414185c2030650e8141018222b23dacb11164a1ed2431c77101c609d239cc5c717e10576387873882b305740ac83fc8dc71b7437181da90c322ec41284d484a70c5412986ae85c30b8407585dd148d1d4e45b877107e916162cb8752892b22dc24a8585087104962d28124879f0f3c4af850890bb04dc20f436b97f20dac5fd485785962cec5a84855813e077a1a2c8b504fe0d12429c853096d1d063ba858b0e81084e41e8213062617c402782c918d50b2e41e82ca849b20f412642d3907a0b4a2b2c83d0ac90ae641e82b890a7254c252485188ce1292425c3b7116d1d3641c881c8e4b16cc42544ef916a07dc1408724845b13bc116422f8e221d32115c22f04560ada2fdc8ad009a17ea427c8bf0e2212da401c385186d181659f82d10856181234ec79d053d1656225869d03bd053e45c888f0b2a053a3ddcae10c822b8a3dac3f71675140e0ab87b509b5057e45c875b02be140a06ecbf917f603741b1450590ca1cd2118c12d026614120ddc1bb0461125e24b88b68f4300140ff423991660a6c11c809704651c5645c83231002164c16b458987921cd224bc58906490f3645b87571005091e3d083ea8483022c3dd4237862a0f320ddc24704822322053c8b9014e1b9c1d241b1916a06041f340a9811603ca053c5ad115a16e426784d7099202a40538715116a22cc14d88b10bb210740d8831507820efc1ab80c1092e0eec19881bb0fd2091c11b41b1809a176420e81b0909b22cc1218149046d0d5e1ab88e506a52126251804d06991c562db800111721c544438849078e21642d982a4909716dc152484986ee22dc43288ba89d31834274436d86da22f2423c0c501860cf21b6c4a306d9211612280790fc1123624688bb104e22ba421c8b1053205fc1b847b9917e1e643dc483d96be0a3c5ae40b5816a2b3c56b415b82b605ec0ed439580fe0a3410c8919042d)))) (q (q (ReplayFast.packedGroup 6 0x20bc37844e98a3213a22fac1e905021a9228fc51f117a224445c44fb87ee13ec45945ef8bde23b2155c2ab15c202d41458abb1572245c5714521917a22cc4498520891f22bc418848e89d31ad445f42f3823e17d2025c0110095044e08984e882b70bcc0ad45b58b6a22d2480c121120116ee38885ba8bef048c2fb4795927622ea12dc25b116107f60fe891885131e54144483f907224423a9c5b91169125e09984968d171bfc34547038ea622da25fc4ab107d10fe45f84bf12d610fa104c37904111a5e3778936824b1a5c381400f801e0492217c71d085d05560aa8c4a81eb03d445f494d803a0064313494b8046007c313459f806a167a476c1b111d921fe233886710fe1cf22d1c5a3115d0c161828c5518ae0e1461085488c13182445b49498f2603d2427c84f117d18a645c888f0c5120364068304928f0844259470d8956206a35ac70d0d6a25164b784b690ab12ac1a84749838a00f442a464191660a643a4431b863613fa1c7c8b700fe0e3c1c9809b01a6207a2fbc8af04aa20ac2fb44598c82116211ac06b00ba08d20aacc4d0f660552312c6250435250e03184508c130b541c745f78bee1b222fac6090be925060e681dd052924ce2d588b4921f24cc45e49038f46115201ec1c5007a0ada40bc903102d1b5648781be8c9b1b5445f445383e219543268453116524fe4138035115d0d3e251804d069e212249ec799111108f611e88b28feb22fc38886d58fea25bc36a420980ea082249dc60110ce139249bc1e70de60d3249ac8bd0b4a24ce174836c8c07187c301491d8e261a9a22ac8390dce206221ec1e904fe11521aac18f087a239c1aa4831906222ea200c18f08021daa402c28109f207dc402474783ee13e404d418b8322062c14a43fd898e24741fe42898d561d1a027c531051215e2003c0070a9e013c498c3851841056e0ad86d2925f22e43c183f28ea314ec2dc88b487b31d441ec43418f0e0d02496c84d0c0b077c18a82e906ad018603086049257219c39ac7110e690dfe1bf88be922312ac15a834d069f24bc1a74387870e240e4b8881490e722ec37687f708b6240a1ccc07d00c60e62206c8b5050a10323aac1d706fa012e38c804a872322dc3aa83908c0b22dc035875510e503be2ab88b1159e2b5c488405f961e07e4595860480af015c077806900be0e4202bc05700ba0e42439c06b00c20e42430c23f10e50bee0ec88b08597218445d415b8282155c56b88a916220bec0ad82ca925315dc417863691a3209c40a48cd811e131a017c8af039e00bc468424d963a0932046c8ad011a233248cc00d062e01dc27a42dd91721e1c16e462795c22b8c45886271231213e32a84b68df322fc388845c8dc722fc441884e8d7307c436845db917e14ec2ed453f916a0a040f486b887f32c1c4598b1d07ee001a165c1410aae2b5c45482e507f21be458384810596225429f45598dc6194c0ed436386c60ba41a7437f8a320dfa1b2c8bf10ca156421f436386ca0d8a451c8a303ad13a619684e89147228c057806e88670ba421949278bfa22e2492c8bf087e12940f885fc8fdf22ec35887ee84af22ec413879104ad20b61eb85708e0720b43814923883a0c5248fccc708463322128c35906be09422ffc61b0f7607fa12bc8bb0bfe1fc41ba425184ae094248ec1e708790c063ca8300879f22e444783ce92370ba40ef481f882a207c0ef47f5917e19543fa491983b2077a18fc2a9063d200630d87bb100115fe022835288af01141a844499176046e4138799083d045e08b811b03bd110e224844311910dc645f870108ad085e2bf88be813b027410b425b85520dc212bc25b04ae077a0b6c1fb02d92446127890b8d1a22a2293c5270a522554459490983fa01b2483c8bb0bfe1fc4273481f80f2207a482c1e70d8e0d4a119c8b30a320544119470991661464384476f961e1dbc369424f8926093c33949038bf2107a480c32d0e8d23fe29d80b311fd02a645680fb015123fe0bf82a10d4523f659d82d291e7171c47948fb980e13ca42ec57908560c82391c48d083d14c61908531085615e2390c7230e42217215dc2bb115d1bc635986f091f3006c45542dd8b2e131a111c22305b923de263895b07f91de662a830485130a2423c452d8cf62fc2104c2090a59102652e840914b50c06356874685e30bc418043338ef21b4a106c9390665009e0138763041923d607582e491e72fc4478cc070e9d236e61a8548918b1fc41d643ef90f60fba365c8b502de1b2a44bc5ad148d20f627c807f0439097e148825e8f6b05bc46d40298052075a021c04300c91be65838b0f095a231220bcc4518b10c8658384810af22254126425384120c82128c25304a21aba045c0210116105a190c8b305520c8224bc131024e125a2ddc8870cdd08be393822e84171f242d688ac824b082c00981248497004c00a824a8adf047409186f8885f0474090842e8acb047409085ba85ef159417b42b985720bda2b3c5650acd0be615c85668447088c17c42f184460bc2279c4f30add1e5e2798c2e8e9f13cc61642ab8556225a05ac0b5112d0b4e5ab82d28ce72bb433945898e22162239fc8f1117d0eee2e283ba8e171e0c0c787870e7e0d42329c11d0e1518c600886308b7b1d3c45d42c78ca61e5c30685bc827704dc09d4177826e0b1a0adc7b51079) (ReplayFast.packedGroup 6 0x75a090c11f024216d23ebc7d710f905060a08673159e0b92063c83b018e10a24bfc5110a2e1aba4bdca31129125de46c88570da625961fb866a8f831f042598c54833322c402682a10331256e145829f0aae2ae45228a31051a1bfa4a4c8b505ca2ae413f86ff115a29142ee8488926722a434680ea92330f4c3468522920312ac24f881a887722c4150843a91ef22e4191850083f320840fc466b96360f4a075c0eb0ce62b3c47a45ab892612bc3358ab88abb15742d542b98d6e20842af842b0571234e35b88210abe07e415c4049853e01223a7cc090e9d1e5e604879689e73024279467b980e1e5a2b4c67b0ad1217633d8bf28b8f171c2b448538b8e2fca169cb3d05a51b4e59e86d285570aac589400b8556002a05ac0b51625208605a8b148d6f02d400544ad8d6e12b2291c6b70a45124e35b8b108283050424945578282155a075c0eb092508ce11988b08ff72464458473d930622fa1fec8f707f9165e2cb88b8832307dc0c846ff92fe22d236ec83911a51b6e4a488be8ad7007c2b546cb8d9622d235ec82512b50da61b488b28d0f259445c46298c5222e209ac1350d790c3e0f8868680970c3c02542f382460bca089c6590225047608e87fa876b214c45f422d876a08b2345c6dd0d1517de08f85f686031bfc18042898db61c3c14445ab8abe16aa15cc8c1057116ae4bd82b8853f03ac2ab424f8f320a7a077c24f168e0be439e85ab1266291c07580ee8e7b2b3c155456191662c741fb8974885722cc58d842b12e9093e2dc8561051602d45a482f90b5625dc12745ab80162c542af45618b7215842ab80b500162d2417c855f01de2c5218ec31d01b5158639e80eb148a291c56782ab0b562d2417c80b30ac20a6c271473d957205bc4584561963622cc00585610abe10ac5838b1283fb1c0445c4131890204c2009c01303f91b8e03881de87b31b8c0eb424d857e063c1ec41fb83f61cf2098c85d04990236456804d0119049e09881270e2912664108498913301fc39e42d9821202fc16c8478815322b4059829b01511b5645884a302a21cdc154804d0da91fee09183b11201165e2cb8787098118d645a80b30c69112e66e8cdf0ff6112c0b188af0cd7185c458419183e207a433588b2831306240c883748a8b17142dc826e8943229444c87a70a8900261e084a1001107ce0f988b6909715e4177c94d0f760bba304c84b0c11262e2dc81f711691cde458804d09461cda139c8bd05d60db2016c1d7005a1d520a6c8b1116a0a840a682728b0b223c2c2498990ce08321d0c3ff11710e6e1d0839b03a1261e2dc88b4930b01fc2274983910e0f1c25b4447817a111a33ec67d049222ca21dc8b1009a10ea4c0c8af104e0a523a6cbe506c215b20cfc6e70e9906360c6819e927704bc49d41f3876e1b8a036c1f300d925fe0b7827892fb1e8c31e497b80be23020e5c8b102de072a4a3c6dd051115ae00c802110690536458814d0f910b8636282e0850f251c0aa422d850e14cc245822c82db0f7c0b645698ad215ac3d38bf0869b013424f834c85cb050417247379162054439b42b589560ad4197497995ae22a24bbc0eb0b5a291a428c07f043a20f442846cb84061b2a06cc08301b125c6441870110b10a76148829d1191146e45e850d12e2146a3a0c7450e8125d65948b3e92e702fc177496d88b623424b5c619096521e6412887882c71eec0b1473b8e761052396c3b50e591a4636f869092d316840e242cb91762194165441f85c6107a4b1c9631179072e0a281cb038921e649f848d10f108ce4598151007a1c24119805b1231236e46d88be8b7b16f41e584d5091a168a120c2411165259e1758848922f245c45849658b2e1e1c0cb46298f0e18a24b1c60b12c322f43f887910a19257e458814d809a22c40a6891789460ada43cc87912b5137e457857709bd18ee0e9863b115d10160ed8405122d0e7e625839f18990e2e18a84a308ae0e2a4a0c31505d20d4a3c4c7c500ce1e220d3c023003e22bc09785a1034d08c610e822108ce08c2087c12f021d02b645b806300fa018405641e39282074446481e3052925762558904929f0d644a7495b891a24fc19b46e3916e01fc27c860881bb2f9406e856c8cbb22fc32e86e28cbf22fc32f86f88c6f180431b49598dbe209440b4089811222fa403c4ab100d0da6121836892af0d641af88348d9320bc30086c8838f20ac0e3488b8212186c445862692ab1e3c35388b880d701ac1c649538132021c0e249518dbe21ba4a7c2db0679167e2cf88ae91cf331c2128cc88d171e9434541c78dbe24da025c0b90056012a0e2c8b1038a239c0e3493b83de104249bc61f102d0d0645c8597111e0d0238fc71d04aa0fec37688168e3b1e94375881c87f709541fd881a82c7186c0b18626873b1c7438f839d04aa1aea292c23f0c3e22c4292838281131e6404448f791ee22e2259c4b30006055248cc749028e077a3b8c6fd0ee11af645c83230d7a1bf449749178ece0a2227ac07f0e8d0226433843e80e301c404484f492230a9445f4365917e1c1c1b248ed998e1f54664438b8716077a2fec8b90bfa130246dc88301ea254c25b4893851e1362448c1f105021a1a3bec7c111b6315a343c5c50d0e0e0a395c8b50a7e245438d46f1910e1bc2106c8bf041a1192378c7010f321caa35ac77d0aee)) (q (ReplayFast.packedGroup 6 0x1d445f88670c021394251843f03e2192c11d8717076a2494189803d11d61f5c17487fa84770f840f886510ebe11c42b141f580ea22fc45d886701120f84459864b087e22e2044c0750112156c45c408980ea22fc04487111171022645e8075117e22ec43388af0f32209c04485b9116a0ed40fa86990a3e07c4328864f11660a640a8823b11d61fdc24d80cf0e911a3e3cc88d08bf722fc44385fb117d1a16150895e8bf71c441da411b85c622ec30088670235022645c85b9116a06040bf88af00ea22fc45d879901121ff4468455b917e1c443d188da857b166c15e45018426088a13cc0b304f113fe4d8814089b733bc201449992f21dba1eccbd10e9e1a121a0c8b90e1e0d021d5c17f0302205a074c5bf01d10e1e34080a08687003c3d040758b5a01d2170c8bb0f36156a11cc3d310a62462104ccb10c25062e17981fe81ff30d44ce85f30fd60c1c614820881d309544b640cd87c2260a03ac5b9116a22b415080b300ea0a0417640758b7222b4253818b0a0222d429d818100ea033445d88af0c02209c3c8881b0f9e0dd2066c5b9116a0b84066818111761bbc2dc88b5116602a403a88b90a021bf4299853b031622b402684a7115e02cc30088270f22206c24c8901106e0cd41d584ff09b61a5c48280ff01d20c544bf8238866b1dcc34a87e285c316e445684a7115e062c28088b50a76060440b88271175034641586df070d03360c585b9115a129c4578675019a16cc3fb40cd8b7222b425388af0bf620c4415818b0cea22d40c080751172140437e853b016616cc3b583d90b6e063c3d282e101e2204c17180d1019a20fc19b8343066917ee2dc88ad094e22d4280818b115e19d40c0853b102e16cc3fb45018b7222d445682a101660d2226dc8ad054203c4079818f11990eae26d88ae831722b42dc88b5054202cc14082ed02f205f41d585b9115a22d405984a7115e22ec413807510f61804150828105da060447f818b117616e445a88ad054202cc14082ed0302129c45786930ae614020c5c8150d7606ac1ba86eb0c92062a1d5c8bd1166094c3d0418b915e1a4c0c58157075514062d9845a89b70a5c347836709b50f662d985b70f95014645e81510a320abc067805084131404658407580ea16e445688ff116901d62dc8075115a1c6c45688b700ea08242dc88b502f205f41ec45a78fee158a03ac8ad0b7222d415080b300ea0a0417640758b7222b425388af116601d433a88bb104e22d40c0817902fa205c3fb820507b1076666388ed0b4e139203ac5b9116a17ec49088ad117a22ec45b82a10166264c176817902fa0c5c3b1871900e222dc2dc88b5054202cc17687630e3201d41db817d02f20c5c0c084a3009a129c45788270c0213f416d8451028e0a540ec81be932716e414088b48bf716e445688b501660a841a44501986a22e46648c3f13461fac3748599089a26aa27fc4ff0a02063c2fd444d999222f46738ce919ba337c30c8cd1089a264a342c5f10d0917ee04785fa857b0af411149b382c217824d8c68d12f126be48a82228d0b30a434249ab933e26aa342c57d187e1f1c4d18684809303ac34680488d0b161c3f5868493570bc420189148d8332ec4d546738d8218b215ec4030425030615e8c570181163656b86728aa3154467242fd85fa16324d6c2fd19ad1d763ae858c93571d7466b49a3988a316a2becc430af91ade6218c5a8abf1adc2af400b8016157a2cdcd1b0b35085668d82148427346c109499f9a3a166a4cbcd1d0429245668e82128dc702f437146e18dc222c2170c2e103b51f5e28f87d691531f444cb40ad8f8a019c056488b81d6222a28ac64b133d08e611c88b289fb13f445b44ad922a22c2249c3dd095904d60968134809700340254113823e044a1eec141092501ce03984508093012445442ad87ae15ea139c8bd07ba09ca004c515055a0022485c7371159094e459815104a51e8645e85a504e6075a1ecc8b7076e0c5c1ec44758aae2b5c485848908ea268a2f0c61b0f761e821f8ca5d0bc2296a020c04107e10dae599867d1661008e011802106d526a600c801b06d5242e48581408f431e8431349a78a3e102a4d2c1e7069d1e9e4578ab90c361e9a371c1990dc5263e2508c2892672b5c49942c1963a263c4594187917a1b1c41c8513030e0b0223ac4930d1a12ba1d5c5e708e909ee14c83ab04f5268e592898c88eb11d40ff4797914a1e5a4d0c82508b620524cfc8670b7526762968990874f312c1d38c4c9337186c23c474f97b21d3a445c4af1116124a4c7c4af131d266625788d887470e8c31349978f9e0eb2470c8bd02c223823a7c85d0e9d23ce1b088f28473080c11c492791661054493408b9166006404540b189d602c24cac1fd10b1150e4598b1d07ee150a4c9c7c1197526461b088f0931f2c944c6c3f710ad2626583897692730e1461b8c3e89fb01fc27e431f863e22ca429c1090c4d01960e7804500c910ae2158b0700bd10b65ec885286072f6c18140a1917a10a449c842c813b028404e4915894606622d3c467131107d62d388be80df02f40fa806e866322d41c189150661195e459865704791e9e47a83d28e9f23c43a787a717d917f620a823d011e17f23a2c7450add260e46888ba90fb0a3414088af0c0622d2398cc1f0e62308241dc8b5053202dc27145b58096) (q (ReplayFast.packedGroup 6 0xec45e808b0ec622c40b68921054209fc0b787c90b720e0a0c5c5b9116903fe63088bb070a16b42f9804f0fd630ac61f877c807700ec45c80ff085222ec2d988b70dfa1dd445786930b1621ec25f882705e60f3422d84970c92076c336818a807722c4045803b0b7222d4150865685e722dc43d831881ff28c42ab8b07016a22ec01d88b711720e1461a845906c22f942148c1f011622f44588acf09fe017c4c381f70aa622bc55c82e518c216b424a8a470b722d242ae88c1026615b44ce812d07ae15f407f8cef02fe151201dc8bb116e10a41b186d511721bf42d9858b0eea21ec16486f7115e12fc34988270c02192422d81db0cda1984179803a892b22dc37e87750f3221942d985bb045e19643b585b703b61d1424a455384fe103a1b1ca310aae2c1c05a88bb117222dc04586d50b5a291c630853b19de0e1461a845906c22f942148c1f199222f44588acf09fe017c37b88af15720b942dc8b490aba2304099856d133a0f5c2bd85f30fd60c1c0968c29187e100c43285970b7504b645d882711620a8402684a3159e2c1c2d68a310be2154c36f85af0ee204b42d986b50b6e063c1b1845b0cfe12b237bc8b1011609fc20746d58b7222d2252c6e7104e14ec2d984a504aa1c143cd876b0ca61bdc40e44a58dce16cc2db896c859322dc43d87050591116645c8285116d10a62dc808b116a0a6e459829b117a22c439b863304a605e43d0408b8b72022a185c8bf10b6220425240c1986a030201ec8b109460d7c022803d06161c6211cca3115720b9458e8b0704710c4e610867c857b22bc2ba8458847b22cc0f4829902a2001411e8927011e065a0c8c42901ca0e3200fc019003d022e45c82bd0b5a22b445f8701116a22f41da88bb10ca17b43cc819111660c4c14d884d01160c5418fc8b3053622c439b8633094601340a8817906160c7c0eb44bf915e1a4c25f42eb91621cdc0bc829b0c661c443b584010f0e0d3c17587c9011a075a1e3c8b102a210ea120c24112590af665888bb0f1622e445f871118c230845a488b5199222f4518855711622b3c0a884ff1042157c3f18be506c2128c3f387370daa013421d8181115e2ae461a8cef12a2209c172879917a219fc35d82f90dde1bac2b683c707ae07e4460873911e20af461485f1058225344a5801f0ee51f9e2d688ac8fc722e41da88be878f0f1c45f478b917e22e445988870e2222ec22288bd0b2e16b445645979162196432d86e503e2221c38888b50f321c9c3b584010f0e0d3c17582bf104e22bc01680bd0d2d0afe458834f05d6079c02682a10cfe1a143e48597004b009415f46e58dca0e92226c44d1161010645881e10081165e45882a10fee165c33f84ad0edd012602488b08ae71bbc1ab402d916205bc34287c9005912fe311857283ab07540da84be85ff223c17f461b9296186c16c440f8b5e16e420747259312185c39246118e9e1844614878a888b22fc22284b6847722fc3888887128a08ea115c8bf0f3212da076c8b1055208ac07647d78fba130238bc20711bd0f1e443873d078e11164b78444889b1c6439b42bd987e184433987c70fd61ba42cc844d057904b652388ad129a04b2317c717128d15162d6862f0a891b260c0816f0d911ed630b88ae8f4f1f0c498867c83eb05bc0fa47a5915e0954364c6c9115d1e2e2f98c3f0fd61df618384028db3052c40344038f86232c2cc899f04462454201844d196119f62a5877c8ce723a44d14611986a15f2291c67d0c210bfe45e87f105fd11fe2fc837486e722d445887190299019636c806486df2c1c55c8b1b0a4622cc457884b06410d9e1b9802306dd044e2fc8112847315e411c800508fd0a5e1b382968227187408945fd91721e2c38b867284732c1c4598b1d07ee08e2099ca310e4a04245838a311572050458788af12ee17f409985e088ff2ae451887a708fd17f65838a311572050458788af0e4a266c4bb4239847215e217dc5fd11650a0e459815105321464475427d84fa0a0a0a3c14705f50c2e175830b06a500a61be80288d2f1a5c45a47739282077a16ec711110e0b721b1c05906c51dbe456804d069e016448d436386c6077a3a4c7270fcd1c965838ab902822c3c457849305661bfe42b86d9160e25dc42b806589f61782019c03300c90dae5838a4701d62c3c59288ad14620dac42b86d3000a096405f852285f70bec0df469784fe1bfa34ac6df01a21dac2d9870f04a9195e3da88b486d703ac5878a31164a215c369836b08fd11760f881ef08b90b4e05a855e809f291c456804f06c2151a141c2830d5d007e459829b03d2007c0108241121a195a027cb0714620b941e9804e850b1bf4353425f91fa25941694131916607a412f412d817e04c2027c04f025a0a12152c2a50e79192e65e89ac8bf702fc1f88286889b339c209844c89371d742cc8413199111fe23c852286df07a41b789a90fd220d21dac7110d4d0a16583857912e604c211dc8bf0e22221c222407580ea22e2044c03508fd01d603a88bf11761e6443385b9116a08ec14c8089050a05bc187843e847701d445f872500ea22cc2fd88b883eb073c020c2a10081022604480750ab622e2044c075117e22ec433808907c208ec03a88bf03ea194432787f6847710fc45c41f583ea22e445788bb104e02241f085b9116a19fc45e81510532) (ReplayFast.packedGroup 6 0x1fac1498222854b1ba43ae824d849a091c4d7429f8be60a560f087eb05e20a4e3748247122909be45881790d0909b62ab84ff1161099e458829f12650856674821484cb33a426d425d99d20f42126cce7132d091e67384da847b32f4668422d997615520facbdb10b9078e677831083c333bc4cf41db99de166a0eaccef0909073647d857c836f13cc2be416d87ae15f20a6c8fb0ae1051e279857a825b0f7412e40ff895e0972079c4a1185503b64528c2a819b08f4458408b81da22b2037c2a5117d009e013872480d3051c458405d85fe22f2020c3db019900ee3e781d4805b20a419a4027809216aa012c049159e12242d588b111b21a3424940098116002414d85b911690026045802d00820024458817f03ee1512004c02711761e64045803b005a010445e87631162013425182a111720ed400488af104e16e41b9814d0b2e081411f867f0fee17e44c0837900de051c01240418b7222d2016c8bb005a022c07f80271172145414d4007946215242a785fb02aa2534003402d9176022c07f85370a6600ec45e80410ec6009c3a884d1099e12e445888b9053600b415088af0b72165c3788123004a01f4056839104ce0ea4034805d05ba03ca012c71111620a84026812d047e18744af87c9004a1dac37588de825b0c5444387111162128c026879911a21bbc375877306a617142d688df03ce09341238153101d048e45884ad04ca1c6403b809a81ff16e445a40bf8df6229a020c027076a22e2014c48d0675009e045804103ee22f4045803b00521d8c27c820d06f216e41b94009804e08b44588009005901c645882a10ec61c6413786850f9101863bd882309a501062dc88b4805322ec01d88bd011607343b1812d01fe14dc299892114622b3c0168ab905ca00a41bc844d0082222c2d68a46805300a445e808b007603fc49085330a6e073401684bf0b66116c5678a3115720b94458804d09460a843b1812d0c02209c0308ab91462222c2d68a4680c3010439b8151089a0604135867f037e01c414a86ef03c2051c3024041917a022c01480ff0a7604b40e6829b11620a8402685b3007624842998537005a12fc22d81db16920ccc0e6836117ca22f4045802901fe14ec096829b11620a8402688b90b6600ec49085330a6e00b425f845b03b62d245188557159e13fc15c856d008212fc2d9845b0c02209c349853b024a162c43d86fd0316048c323861d068e19b433082951036199433b86710cc6179c0db8329032d010661083d7104210ac4608041117a022c01d89210a6614dc01684bf1162013415086c90dbe17dc2d784ad004a1d9c3b5404197a230d430088270d2631846778cc903c607341b08be5117a022c01480ff0a7604b414d88b10542013445c85b3007624842998537005a12fc22d81db169228c42ab8acf09fe0ae42b688210856230429688fb163630d430088270d26253405f8041011616cc55c83610a7633bc6648385031615c42fb85f10cf605b2020cc2100c21b2402084de80c3073400c8c35011603fc45c8c610a7633bc66480611961078e2f886111162055414384ad0302055a0edc26d0c8a222448b87a90fed073607f808b025a14ec37388b9123a1a9c38782550b6e25b20c5c7f70dfa1dac2db81db0d5a1d04329416d98c228c41c285ad0be6291c3f58531060e0b44201402d8ec622c40fa802d054205bc251804d06f202f403884ad0dc60cbc18a82db05d20e6c0e68309069e0efc149412d915e22c42dc80ff011624842e2869681ff16e445a406180c223e41ec406197a217c41ec896b0c2100a60458419007622f40458763130e0d8c458816d115e022c4c382a1007622e40c5804d117a1d8c45d882700c22c1c4588a310aae2b3c27f8b0f16362c94045816d115e261c29d8cef054222f401d88b9031630d4026876306c22f946308ab905ca02d402f88bb199208fc30f86230c3a1a142568b490ece1f242ae88c10dfe15b429688fb00520d845f288b11462155c56784ff160e02d4457861f169215742b6805f11822c3c58d8b2515720b9437f852d11f6261c45e86230c3a1d9c61a88bb19920e1409685710cf603fc3b885b3031e26942ac4029984200943b586df0fee2f442f882050c2200a40aa406180c20de43c787190d0a12b43e480250eaa1dac01c86eb0b72237c17685f91125018658388b11462155c56784ff161e2c6c592816d115e022c4c382a10a6e14cc29d8921117a00ec45c818b09461d8c1b08be515720b9445d8827016a017c27c85b91692157446086ff0ada14b447d806106c22f944588a310aae2b3c27f8b07016a15742b6805f11822c3c58d8b2515720b9445786ff0a5a23ec6778987117a30d445d8cc9070a04b42b8867b01fe16cc36f85b7134101860f182050e321a1425687c906fa00a43aa82ed0c0a00e4147807d00c218920f1cc2119de22c415088bd186a01342518c61115e209c045803b09f2332421486ef0dbe1fdc5e885f10bf218444c087b3073e0e9c0a381e3062a06fc179835708421372214c5b712d9106614d85b911690d8e226831986f2111a012c8b1031e1e1c012876e81ff318445d83850be61fac1838403187e30ac2d68a4716362f9455c88af14622f4446380ff0c360dba179c4190ae603320c5c8bb115e022c48e86a70dce1c3c12a89870a7616dc4b6416d8316))))) (q (q (q (ReplayFast.packedGroup 6 0x197437585a682fb16b4456415b8be619cc1c28272825703b43398c3f0609023600488bb116e02341b888b8811b16e404688b1116607bc09588bb116e00243c885b30b5e1a5c4578373117104ae2d688ac811b22dc45d8009011a0dc445c408d8b72023208dc7eb0255023601688b1116a22ec004808d115e046c45b815b02fa331c60f836117a222cc1fb8b49160e2c745188ab90282179442b8be50c42226c2ab80b50ac223043a782d30ace171c2168147159e104c63088b9186a16b41c28c3f0d6e291c3bc87c304720c1c46588c705fa091c2a481d50a9e0bcc111417d91660a640f78519003e248c18f415b917622cc45888b503de00243c88839094a16bc2f7411b8b5a22b2046c8b3116222d414c81ef04fe05bc2d7838280c30c243e1402d8b7200b202bc79717a2231c079824c809317cc199402d9176015c45a88b105422b3c00488b9005a16cc4478b490a2a046c4578ab9097e1a4c33a808d0f9601843fb876717a21b141808565184205f402488b5001220e445784bf0f96209c33a8791068204b2024c96308f2331c630800910720d84518855704da20842af82f917ca15b441b82e5104e1e4420982a107561dac40387870f02054c523850d00921fb446083d519621ce40ad82fe82fb00b42d98009023622bc25f87cb104e1c72096c7f70ed6063c15f412b860e082208dc8b11172002402b88b50ab609fc20740ff987e1ba43e182f080af16b445640498aae012441080ff0d1a04b2019c75d0d820cea016c8b5116622c414c88b9005a00cc02b808d1175042e36f800907561512046c5b30d26002414486c90c021e9412a892911aa074c15a4057916622bc45a88b102de0a642d78344806716b4456402d916a22e4004855b02fa3184299853706c222cc5e888b1163a00b45a48a310aae22ec65884130f22015c0468827159e067c1368be503f2234c2b688c10e72042c05e8cc7006630842d6825710f61fbc523847908ea188461a82928067002445d8791104e067c5f28bd1169228c42ab8acf04da07e4460873906c223c4469856d082632c4152862100662ae417282c1129a252c0aa82ad0f8e0e6c3f58c350be5042e2d688ac817b1d8c1294033809a002445d8791104e067c5f28bd1169228c42ab8acf04da07e4460873906c2234c2b68cb1116622d414c816f039630d40e687c707361fac2f9839f074e12cc0aa86e10256042c019408d80ae002445d8791196222d445c8c6111662f444588299005a2d245188557115e2aec30b814103f2234c46085c7011a02f4663811b17ca1a9c1428acf0396308417282c10e9e30d418187c707361fac2f98c4d09661d0c0c3411b916a22c445c8009117622bc04680bd198e2d245188557157605044698bd103f223042e3861700ae104c6588c6106c21ce461a82930c420b0456782e4817b05bc39b88b2811b16b44564057801222ec3c888b51172156c0be88b311620a644418711099e12e4495864f0ca21fdc0c5876b031e1e1c456804d0362209c08d85a710321e541d5805700021b1425588070fa606640a580bd062a02341be870a836322d445988b1053222bc0b785af068905f61da83a306c222d445988b90012156c1018bd111620a640168b491462155c45d8cb108261e444138601159e09b40fc88d31182171c2d783e70362177c0bc817d10c21b7455c831717ca0b940ec83d118c216b4523834705290f462d688ac852b30d414a41d983b222ea1ddc6ef06fa20641d586d8876b0e8c45c80090ab622cc45a88b11176209c495864f0ca21fdc1d583ba874722c445c80090ab622cc45788b50532195a199c7c70fd60cca1cdc8bb1962104c3ae86e906770784123891504450bc645d8cb108260bc2116c64b117632c4209849b04590c260768c3e85271e5c0e682a50f8e30842c383850525093633987eb039a30fc3e387a704990c0e0b6882d0e9e312c62687b307460b0214fc8bb1962104c3ae86c1053d08b6123822d06110b2646380ec836f232c2cc81db0446084c123878d04c9064e181898e805b22e40db88b70b6616dc37e87750676173c45d88b70dfa00b434987750b16002441382c908720fec12a8759106620dc0c98636867722dc349858b0bae15d419d43738dbe1a2c34f4253916622c4129844c868f2c744598a3104da0b0430d8474817b22c415080bd0f921c64226814b100e142a19dc8b7001222ec12b83ee836f22c445a833b117e16b44568553115d051e0a38803036d0cee45b800910d61e8c45c89710c9e19440c588ba866b22ec658841306671ba43ae829f83b6091c280424d8eba1b0412642958e7218843cb81cd052a1f1c6108587070a0a7a188c7eb0cfa1ba4178c61319c60bc214ac89b05a219cc14a42ff8c420a92179c23d05e50bc62cc826505fd0a963cb889b05a219cc15242739842226a0f1c79701da19cc3f586e9048e06dc61f87c70b0e075417881e319c61e9c3094233916622c414c8203117a128c139890f0e3208ca030c87700c1002600485ad11590c260ea8ce303c6088a17fc1e303aa088a179cce303c50b760c088d1115d0b4661a81b68573155c0248821025a23043a785f30ce6312c62687b311361d942f0832106050a563e3858705290a963e387eb054900ce3d98287062a00ca104c8cb0b320784111891504120992149c5f303c2) (ReplayFast.packedGroup 6 0x209c2098061184201640c78c35105a04942d685b3148e1c7c09984ab0a5a26442f987eb060e049c5e88621113630fc3e182fd0412078466382230ec62454123864b0a9e15242a383630c0a04241b741278d2a0022092c8bb0012001c08984010dd6237a02cc08d1176002409688b1009a261c15088270b5e16b402c40619462155c0168b07016a22ec004812d159e09b402f88c10aba1d345f28155000e223c0a78ab905ca31841b088270f221bf409285ad148e04cc2968c35029a062c0d8818f0ee2049c3b588010b662f4437587f70e3e188412a860d0bf20fac41988370f2e26042f987eb060e0a5c16b83f30cce1f7458d8cc7009e018410441b1811a04b44c388bb001216b4458804d0542209c2d780598b66016438f831510a9062e003800911761e444328113045e0c0446f417d801222ec096879108a9053e04688b1130e09fc207412d8b7222bc0468009116a09fc45c88b1054205bc096808d115e22d413f840f116104b618786f88217001c00488bb0216209c09682c7126e16c43fb412d811a22dc08588b9028a0d845188557005a2c1c05a88bb00122b3c136805f169223042ae874d17ca1bf41c28007111e1ee44c381f7116204944138c1f0f2230d44168c610b5a125452385af0b661a5c4a4871f06e604cc419883717a21d3c31085f311361fac61f83070f860824663814f025a1f740c7861d0bf20fcc14b8980829f22c402682a10716259c137820b00b1051645d8827000e002429787830d8e1b740a7825481832664060410b8b72023445788b71176001c3dc88b504fe103c45840c1931a19ac36940bd916201344248425122d02362d688ac80fb16b44564007801200b445d87911462155c58380b505a622cc58e856107ee05f445c818b159e09b42f288fd05ee06c455c8007117e061c3888903116a2d241b880f506162f943a688571842217c1b0852d11e202345e8862105a2226c339807d0012062c00388bf120622ec45c86f903e2220c38888b3116205f4154879106d2107404780bd198e247c39b834f10c2063c3eb40bd8012062c00388bf12062f9401688b307ee28c42ab8b07016a158458e88bb159e09b42f288fd1172061c5a488570a5a0d841b88c2111e202345e88621113619cc16982f70e9a0b4461a81b115720b944a58543118e04ac183833480fb01f4377881918c21dac1758833106e1fac1e187870f02331c2048a4707aa06dc2a680c080fb02340be88b10012062c00388bf120622ec45c8187116a1be40f8807d0012128c00f8315017a0c7a03eccc7186a00240c58007117e240c5f2802d11660fdc5188557160e02d42b08b1d11762b3c13685e511fa22e40c38b4910ae14b41b08371184223c416982f70e9a05b40d88ab905ca22c45e8862102b6226c61f8c610fd60f0c0db810b00f902f62118356811b002445d818b1172001c45f87910c5e1b7c2d9869e800f16e40e58007169205f404688b5017a331c1b0802d11660fdc5188557160e02d42b08b1d117600240c58acf04da179447e885703622ae4172894b0a8607d44588c35028a0b4c17b856918c2209c45c817d05521e4422a8be5113a1e5c168815b0fd60f0c104807d0dbe1a441d5880680fb22cc1fb8b07163a28c413685e510ae2f9444e8c61118e01f407683128397001c45d8009031605f404688b5017a331c5a4836111721e4461a81cb0dbe0a242d98562839700b445983f7160e2c7451888bb0012062c567826d0bca215c2ab80b50ac223f43c8845517ca14b416982f70ad231840d88ab905ca22e44588bd10c421e5c168815b0fd60f0c104807d1842226c33e8c3f0399042e0e587c280fb2f9445983f7160e2c74518826d0bca215c5e8862118c20e142d687c3148e30fc11c82c8800f22cc0be808d116a0c6445d818b104e22c415480090f220eec01688b307ee2c1c58e8a31117600240c58acf04da17945a488570aae02d42b088fd12062f9429682d305ee15a40be808d116a02f46638c6111620d840f781b115720b9441388b90552104c003894b083a150c61a84c5113a042c46381e31961001e01688b307ee2c1c58e8a31117600240c58acf04da17945a488570aae02d42b088fd12062f9429688b911061c4416982f70ad202340be88b518c202f4458804d06c213e40f781b115720b9441382a903aa144428b84c9098a30d40858bd10c421e5c168815b0fd60f0c0e984ab106620dc0ec8351120a1c2c200831b02c22024003816109f222cc0f78019004201f4122856b07520bec10d828f0722054c09b87570a06146a003c5e10a86231c0768c3f0f4e08b400380090316240c5f28c6103622ae401688bb159e22e45188385024a16b43ac854f148e10241fc40079842001c2d68a4683b309f44ab41d5916a074c00488bb116205f445c88b303de220c0c589030bb20c54388808d017a0c6402681b1104e0aa42558351120a0d5c385840109822024047846b0c82146c4b088a90006077c17387c90e320ebc15e832e83a7002445d818b104e16cc38f41cd8f86151c0e5c155129a150a0d8c8bb0012062c45c817d1162072c2dc81b083971be40c381f10b5e1a5a0d8c17d116622c40f785af0d2d062e2dc818b117e22cc0f788af02fa22c42d78696831716e40be88b1115e22cc00488b90e2211742d78696830f209c3c889370cbe)) (q (ReplayFast.packedGroup 6 0x1c4445c40cd88e603341a685ad1159033629d88bf11761e640e881e715c22b8c30b88af0c8618fc45c81d306160a040ed8281117222fc30b88af129a0ba4313816303aa057445981d90199076e45e888301ea075442f8021065226ca0ecc7870151075630b88af02c6189c0bb894b129a085c11584f7116e07c423388350f121a1c45941d3917214ec45f8ae115c6185c45786430f7618fc4a6800911761e8c44180f50df2217c42d83290ed60584393880b0bfe033447041d18a7622fc38888b8839b17142e18270839717142e186d0838b05fc13d86cc838301d43908804837f19543374065960e019208ec48d023906de1248523116506c6003817f03ee15120d3c8b30a3221320c2c8bb001216a445c8513030a183a0d1c8bf02ba213a0c6c2e30e95062e2dc88b500ea0a0403f874702ba22ec0c5809b08ce13dc38888b8831716e445a807500fe0a040f888bb0e8e05741158711117105f63d1800882ef01d4076415d910e22e20a7c887117105262468825023b209c49f811c828b2f441b080ef0ad9019603287b504bd04ce0f48524809f232c2cc81db009e088a096c1770ffe0f14303412b83d2160a032cb0711fa019412f4127915e0a34246893f0b45049645788c903a2120c0d1412382e621ba08ec8af06720c540978639031a0882089c5ad1159042e2f480bb0d4103f605b837c81db001c2dc88b5116205fc07681f70a761512076c8b90ab6002205ec3610299027e355815c809320b4024404f8426013c132409991761e7c341407580ea22c203ec8f100f9025e3cb82d102b60cca046c7af0f6219e2045c1491235021e03a88b0808703f4018835f008501f6168889b0ce60cca03bc8bf09f207dc1064071912e23d2034c4171272268a030c7071141016655c828b115e17cc0ad8c4b189a1ecc31087650bc21262013c23d0b3208540138222809f32c43094027842609746588550801b215c17780c080170aac0054007801222ec3c88007001a1bbc01388bf110a22e43fa86f90e2222d432d84f7116216b445682a1009e209c40c85630756201c362811d02a61edc2cb850c809f002445c8027000e1be445d88b10fea16b445681f1115e16bc34b402d82de0b72013c0270b7222d2013c06100b2318401688bb001201dc458804d001a0d843778827126e2d245188557160e02d4567826d00be23042ae82a100e2308400388b9111e1e442098455009e206446883ab17ca1d3425588070c4618740a987670ed6063c3c3883f148e079c473842512c212cc16c8489004e26741568069157216bc2d9808b080a0dbc61a8bd1113a231c4c782b9025632c4183831080d301a44584077915e016413f840f116101c645c800d0dde002445d8791060201c402c88af04fe103c458406180ee22e445b800d0dde002445d83010f2201c403040778b7222d2038c5b30ac501a602c827f081d018602c88af04fe103c45840598b5a22b2006c007001222ec0068059117e22e43fa86f9116a196c32c88b1034e209c03085ad115901662dc8059001a01f4458804f91722d245188557005a2c1c05a88bb001222d40d38acf04da017c460855d104e0a840fb84f90f56252c3c8845517ca1d341b0804d00d231845e88739011a021c10f821b04fe01dc55c804f116a07dc27c8763024601c2027c2e5198e0304310879705a2025c04c802d03ee002445d87910542069c4138455009a023404380971462155c58380b5159e09b402f88c10aba1d345f2806917a2252c10f827f15720b9406086210e720d843cb82d1198e3184003888f042216b41c28a47186a17cc08d87c3187e03b4463804f06422c6c1f884790d7e1f9433488f68133308444d8673023619f44638579186a30fc3e185fb090216b452340978012069c45d8827000e044c2d98060810f254c04c808703021c340df408d813e025c0df81c503021c32030c71f0fee0182034c7910dbe1a6c1d5819880b316e402c800d116222e460f8b491462155c0168b07016a22ec00488b5034e2b3c136805f1182157445b81450e9a0e1461a882d000e209c046836117ca1bf43ba894b042231842d68a47017a2ae417280c1133a17cc085804d1176069c00488270542128c256806903020eac4c085f90b661fda085ccc702361f0c61f889b113a18841908bd114ba296c2bb85cd0ba2070205ec27f081d02363c888850e0e21943378727103a01861d584ab033101662d688ac801b001c00488bb0f2202340968827130e22c415080590b72003202cc8bf110a240c089839d09ee08ac02687270cb6206420083ab0ac612ac41f80bd056e079c0a9842f0f6e146a01ec8e506a100365188557005a2c1c05a88bb001204b4567826d00be2d24460814f15720b94030894d0182023408588b9024a2f942968007111e15742b4835f0006261c63088b1009a0d840998059031e049c61a8bd10c421e5c168815b0fd60c1c0068cc7041200f425987c3187e05f444d4059825a049402c417d98421bf438a403d911e1e4430587f112c62574284400d86be22c41508009094609bc1ab841b084a108c01e800d0e7d04ce09688bb00120494003811300b2100437588de824b002445d879108a901865188557005a2c1c05a88bb001204b4567826d00be2d24460855d02fa1d345f288b902aa02344c3810b029e2ae41728c6106c2) (q (ReplayFast.packedGroup 6 0x22e45708ae30c76252c01187910b220dd44568197062a205c386881b0dde1c2c454402380c6008404788bf00ee001c1408ae11296253445e84a300461bbc37387730c0a06bc0dc81b31159008e03188bd05d2023c45f88bb001a22b42e080e8801b018c45e82e9094605dc0028617115e1eec04788bf03ee01dc0038281107a06dc402802115c62b840ee894b129a065c137804102760db409e826304c20414083810d0a1e024a005c177160e2b3c155861715720a2c45c8077116e01c42c6805f183e22bc03180210bc213ec011808f117e07dc45d8827196225344a58155186a3184003800b01ba05dc5838acf0556185c55c828b117201dc45b80710b1a017c45787bb15c62b8431d8323183e018c01085e109f6023c45f81f71176112c4a6894b02aa30d400382810c8618fc2c9800d08ce21d44388219065204dc3b882d7098e2f4444680ef064e03ec375876c801b185c45780630042178445c859302ee2c1c56782ab15720a2c03b88b700e2163402f87bb15c62b8431d8323183e13ec04788bf03ee22ec413844b196225344a58155186a3184003870317a2012c18a80ef026a22e42c9817709f6008c00288bf03ee209c61a800705022c1c09b862b0d9e08640db807901e22c6c2f288fd0b8e20b43e3800d17ca1b9c05f892e801b22e42c984fb186a2c6c2f288fd0e7223c42f987eb00661d743e181e1187e088c44d89150c42091c00686e91692331c664888f079e1f7c293413585c203ec2c881d500f1037658e85e511fa0bdc09a8791033e16440718be501ba22b45e88739105a065c18a88f10f8e205c40d870d0be61bbc3f5870b038e0e6a09ac8b30532018c04788bf0c2e22bc45d88270f76253445e829b121e18cc25182e902a222b41f085a50142170407482050d0211fc3fb40fb804622fc45d8827196205dc58388bd1992128c17480fb0bca2c6c487815107c20284340837481f7318447e85c7105a1f1c2c381e10446245412386e90fd617cc478874f0e7200345f28b490d3a172a078c229126a243c05b84bb121101e645c8791111e205c38686ef07f9018e0bb808f117e185c45780771176209c2258cb1129a252c45c8155000e0a0455c8ae115c6190c3dd8acf0c7618fc313825902c601e4078806303ee22e414085f5048a211409b883d08ce22dc0ca83230dfa07641f94063963605840bb8b07055625d41b0800700f222fc0fb8c3511723184140828b08ce1f14031814f033a076c038813503c61dc42c68be50d7e2f442f28145117a332447e8739029a1f1c2c381e10446245412386e90fd617cc47880fb183e1cc4125876303a1078e45c817706460fcc0c787870f11076e0bb8281117207dc0a7806300f222dc1db839306ee0de40e887690ed505860b08137100a22dc37e83cc82c305dc0fb88bb104e22e40ca81db09f2018c0a7816107e61bf43c7839083b7065445d88b9116e0c8c37e86b107e612d41fa87850ff20c9a0e8c76d0dd61c5c2da419d8dfa1e3c1c84161835a067425a414f82ee063c3c3878881e305dc0fb88bb11660a0c2fa8845117a04dc23387910355023e03b80070c2e22bc3dd817715c62b8431d894b011e185c45780210bc201dc45d879911721c444138007050203c4373878308ee171440c81330df622cc0a7816081e300844a5831501e203ea047c62702c6023c45981e903a1071e6638cc90fba1f6c0b040fb8b5a22b2078c8bb117201dc00382810c2e22bc15080b301f6187c11f80f1032d03ee30b88af0bc21e6445c8711104e252c4a6868f0e1a1bbc30283570e1622f40f3888302c103c6176817c811f22e40a787110d0e22b415080b301f603c4026818f011d038e003828110561b7c0e388170756188c30e80e310c602ec45682a1032e0bb44be88be83ab065c45641b38b8a170c17640e995c6185c4578ae100ee128c413800705021eec4a680e90b8a170c2df879b0e0a1ab4329896d0cfe206431582ed0fba139c0d9838683a7057445941d18502252c4a680210bea058c40f88bb026e119c41387990355065e30f823f0119061638888be82fb07c40f4823b116503de38886da811f22e407b8196811b0a0413c4077811a01dc37e88b880ef02343c7808f02fe22dc0be88bf0bb601dc0fb84f907c60f9423281b1116e05dc0fb861712960a044028441107a04ec2ea86a3020204f415184370a4105f604687111171023604681f7011e05fc2a2408d811e05fc45f817d0502061445f814f011a22b431a88b90c9a22ea0c2c185116505f6004817d0c7a15120c2c1e90389023645f808d0b8a059e25b81a30d71023e29d88bf011e1b9c066c3a51171023e29d88bf0c2e22bc3dd8ae315c218ec066818f03a2059c0f3834b03a6023c45c853b117e11b40bf829910860adc2038153075a146a047c8b3029e18b40b084c1115a178404780b301f60fb20b3c1d1019a063c29d88bf08da11cc238817f0c2e22bc3dd894b030a0744066818f0a7622fc29c853502fe185c45787bb02ee2b8c570863b03ba1efc4a582810b5a22b405982a1009a10ec1df88b9080e054c46481d5116e01fc27688b301ee065c26385ff02ce22442944185801222e445d876b0f461be429588271022202c39388b3030a16b44564185809a1cdc11b820f0309075645c804d0b720c8c39584c701ee22ca0e8c53b117e) (ReplayFast.packedGroup 6 0x4dc02988b0800b004c45b81fd01e222ec4328799115e00a40028173102a1ef404c8006800b03c40038013116e07f445d88650f3201e442c80e9115e0a34014813702ba22cc0f786a50a3e00d40d081a9102a20744588169039e168400280510d5a024c39a88b8812700a407888bb0f32001c1468137034220540b488b1116622f40a880cf099a0322028c8bb0b7a178c0da81c90b2a1f3c096402f81e2001c07488af051a00a409b815d116607bc35288bb002622dc43287990dbe036443688250d66048c1658231043222c425587cf005e12f4028407981e2001c45d8013116e21940fe80790d66026203cc0790b7222d203cc5ad01e2001c45680b300f222cc0f880e9115e0a3401481371176004c45b886503fa1dd42dc871b0a7e024c0ba84b9118603543d682c506fa046203cc8b101e2004c45b81fd117601e445a879910ca02840f880650b5a22b2014c0f1002622dc0fe88bb005201e445a879910ca05744ca80a103e222c403285ad1159026645b87750ba610d2014c7530b7200a2045c8bd0b2a18540458430805303c40038281116607bc0148013116e22ec3cc886511c60264458829905061c2405c88b1116603c400385c5017902e6457882708920dd417180dd116607bc28c829908d21c240a88283000e02e405b85a509460c540798031082a165421940f3867a1bbc40c87d50465037636884e30266133401688610e1a1bbc3ea86d700a102ee1718722812703c4003835b06ba024c25c84f1017502664588cc7117a22cc0788013116e22ec3cc886511c6001c2e280bd115e115456780ee8053004c45b88bb0f32219447187530b72026437380a111622b3c079875301e222ec3cc8013116e219404c80a1116622c414c86e70dd61bb437785b903ee001c1de88dd07661464251828302a211a418a8131063e00a445685c50b7e072c05e80dd115e1f5441383fa81e722f466385c501df0d840098c1f17ca2f445a480e9160e0aac2b088c10e7223c445983f7163a03c4003814503ee002c63088b7196202f44ad8ab912f2179442b8621028e226c3e380690fd61ba41788071014d037645e8537099a110c15740bd8532103205dc4eb053a0d22053c36117ca2f4445983f710ae188444d8b070a8622e4463838511dd02860ae87271329026600988b70eee07f445d82750ea616e404c84951171026645680f111761e6400388b30e3600b44584065800e00b4046402b986a0e143ad402991c614741ba82e30051004e07880070056004c45780e901e2001c45d81370bf2201445a85c9127900ae1db8753014e03c445d8865002622bc2248729189a001c3cc88e317a203bc171882706ea02640748b0715720a2c05a81fd00fe13e4658800b03ee0a043f0874718c202ec37786e70dda2f941b086d70ada22e461a80dd11662c742b083f70ad6255c41a8595067a00ac05088830a0a22c4567897900e217941e98065198e23b43ec81590e3d0196243806511ae2d2439c80bd0c42150c3e3879702b6151c3f580f301fd02860038281117a1d8c1748139062e11040eb813300da1c3411280a0817722ec3cc882710ca001c07d868f0176216429281d2802722ec053886501d203c4003807f09f21e6414681fb01ee16e445a8805026e0edc01a810501e2001c05388bb0f32219407485b9116a201409b88e3076e07dc146807f09f215ac08380f1000e029c07485b9116a13e403f81fb03fa1bbc07e837d0ed60b7c0094107821e047420f4105916605744ca872701f621e416d82d5020a044a07dc8bb0f3202640a1881481ef029c0fe80e901e2001c03f84f911761d1c04d88b503de03da053c0e901e2001c27c80a700fe03ec083800d0726262c3a9810b80fe13e414087470166250a083c0f1076e001a07dc5ad1159029e083837909ae029c26780fb1161041e2dc88b4820b02bc18e40fb8e32151207bc0791165006600c801d072d03d636888b081e322c43a885b9116a07dc0bf8544801b00341c9409383de0d7c1ac809281d301d407640e58dde079c379835681bb1c9c37840d7814e063431840d3917e0cb407a40cb879222fa05fc54b1019024e20a828d1276207a047c0f7117d020e45f8799034501e6432815d037d01de38888b880c705fc0c0816f0d1e22ba029c827024d013e027829f1991011e023805301b5010645b831703e5002e00588b0804707dc45f81f103d2074c222400d81a613f2005c077000e22e404788bf00c6002c37e878f116e01fc27c819d01a60edc27e400b8c2e01dc003800b00fe22dc45d8083115e1eec45c8ae315c218ec19187750871002e011808f117e01dc003800b09f2185c4578063004217840fb88b915c22b8c3dd863b1296010403c83ff001a22ec413800705020eac49b810b05b60e32006c8bd001a0ba445685e9071a0e4c0e580d70986132c205407992962b8c570863b0c2e22bc3dd8077000e023c45f8063004217840058023008207dc45d8827117201e440b819704d222b203cc94b15c62b8431d8617115e1eec03b8007011e22fc03180210bc2002c01180411172003445687870ed501060bb880509f2008445c86ef0dce0b6c0258315076e13f41c6831707fe032c0728207010a0d543fb858f05ae269c263402382ee018c30b88af0f76023c45f81f700ee001c0058805026e00842f088bb104e)))) (q (q (ReplayFast.packedGroup 6 0x22b4001801100ae1e1c663890709ce0e8447687d90b0a1c4c38f405785162c1c05a800b159e25e402f88c101b22f9429b84f9000e01fc04b828103ee22cc58e825307ee113c03981230bca291465883df10ae23d4220852d0a8604cc61a889d01a2015a041c8b10f221b7c4ac82890082187433c88ac810322dc45a88b1000e0a040fb837706f21e3c38c808d115a020401f88af104e22dc3c8819f16922ae41458087160e02d445a800b159e25e406c8c3518422f9402f88c1116207dc003837906ee1c640468a4511ea03044ce816d1172128c20980790a6614dc140883d18c2025c0f387dd0d2220645e886ef06c209443108353020a226c65880450fd60bd461f81550139020631488b3053206ca03cc8b503ee001c2e280f4807f16e401f80071162129c2d688ac807f00fc2dc88b4807f22ec01f8023030a22e201fc8bb007e028c34486df116200a403285ad115901de08f8111003501ae0628029010611140f8806480cf045c08a8124807f16e445a88b7000e0edc01a810f129e03540968107117600a403c828d00fe00fc16a833702321ccc36b848b062a0d6c033806b116603dc20a829d10a202c4458403f916a22dc00383b7006a043c4a780b7015e03540968107117600a403c828d00fe00fc00380d5015e22dc08380b7076e00d4087894f025222d201fc8b3007e020403b869880d722dc03f80c50d322144233806a80cf061445c403f83ae1104100803f01b604340ef846700cd04a645885b5053204a40a5886912d1043e05b80af000e03540968107116e22ec014828d06fa226404085b9116a22c403b810f0d3222cc14c830e816f001c08385b9116a02dc45886970b5a22b2083c1f1117604b408381e911660314115812d030a22e2083c5b9116901e6096800701aa0a3445b807f025e041c09588bb116622d4014839500f2119c21f88b8825b22c400385b9094e16b445640af815e22c2095c0f1020e22ca057c16f0b7222d2055c46710e502763e1803280a722cc37c88bd02a2061400388b700fe043c45d822b09d204ac05880af03d6027430480ab00a504ae45b88bd05b60ba40c840af916e0edc40f81df03d608d416a838c80db002437c88b8808322240324017816e005403640118022005c0204097850201d427a4087810e03b2002c0af0009000604b80010525016602c88b880fb01f400082a4824f03140b3406580ca22d2091c07506cd02c606280b08037031423e401980360062090c12b11690476490817c805b05fc016411b83d20712064c0c50191044e000873e821f13e40f688be821b03140de408d811a22d2083c007031622fa082c15b117103fe076836a81fb01d43e640fb80ea1f8207bc07509d903ce186800681e301d421e40ef80ea201205dc1e501760cf206ec075160e02d4155895b159903662ae874c81af2b3c0bb8b07055501d603a80ec81ab01d407640cf81da2c1c5188557016901de03b88be80c7018c45f40c98e9222fa062c15d117d030e000811a80af000402b4033800200ca05fc6e5117d02f62fe88be817324f445f40b1924e22fa053c24f117d028e4a888be81431c4445f4099873a22fa049c401117d020643f88be80f3114c45f407380020dfa034c449117d018639388be80a70ac445f405187d222fa021c3b1117d00be32c88be80571e4c45f40298f3222fa009c89b001f00ac45c400583ae228c039400181e2001c45d8029000a17e40008281116a24f409087f680031d4c0788007005204dc00088bb0f32004c45b8865014222cc00285f90fee081400788b1117a012c1a1400f98c2002c078800700021b9c0178be5028a22ec3cc8013116e21941b0898b005200142fc87f7040a028458e88b30dde2f4460f8cb101d22c1c4588acf05320aac2b0800f1176004c45b88650dd61bb42c488b8801f2d2400788c109721ce436582770a7e23c455c88610e32291407588f50bca03042a180a70c42064c463814700d202fc3e386c105e2331c47680d6801f03c445d8799002622dc43280010dce001c0748029026e262c05088b30d4a10441218315043200144588299159e17e43fb82050dde00bc413800f098a16b445680b3063e331c077400f800e069413b8847018a030c0c08719059e1c34051857e800303c400388bb0f3200a400285f9104e04dc074893d102a22d445881f7032e22b402184b90f5a19e407888bb0f32004c45b8865000a24f445a88271162001c025881d005204dc00086ad0ade075c1e587d1001e22f2021c0f1000e22ec3cc8005127a22d40fb8827102a22c40cb88ad047e0732017c0f111761e6400988b7000a00a409b80e9000e1b7c06c886f10fa180c461823f09de01844564005802622dc45d886500f2001445e87351171001600284a31161001600988b701e2001c00286e703fa22ec432879900f2216401780e902ba00a4457851f0dde01441718053117a010c2d688ac80870a3409b88b303de1a9449681a700321b5c354804307820efc1de8483016206ea029c013116e22ec43280790e6a22e2028c013116e22ec432807900a21cd445c405181e2001c457828d002622dc0fe88bb10ca1e6403c885900a2178c26a877501e2001c0748029026e057445981ef0d4a147c45d8013116e21940fe816501020fd410c81ad097a07fc001808a80a303c445d80070052) (ReplayFast.packedGroup 6 0xb6402e80f300a900160768b071462177401240018b7222d4002853b000e000445888af094e16b44564001916a001429d8007002e002c5a48acf116203a45838001018201c455c84a70b5a22b2000c001116e22e41c288b5000a14ec458801301c6001c45d879108aa2f940a28bd108260d845a480e9160e035c00b805f1182307c63086211136003c00a4017916a07dc0058acf116225e4133895b0166291200acbd119623184027803f0ce61f1c00d40138b5a22d4002853b1176209c00381f700162d2406b8acf116203a458388ad148e129c0cb82671572017c2ae88f5118203042b4801311761e6c3ce88de802722d4002853b000e07dc458808d19920d840008c1f116e22ec630802d08ee1b7c5f2804f17a230d4020852d0c42011400980c2800b001445a81f711621b4405985ad1159001645a81f71162001c0bf8544800322d4000853b116206c400088b1116a14ec0fb85c50da100061b080e909f222d40fb800b1692035c56788b1160e3184003807f050203bc1db80fb0096015c1f080850b8a06944ad85370a66014c4bc805104a22f9406c805f0dde1b7c4608bd10086015c1f088b5000e0a0445881f7001a171402886df17a22d240748b0701ae2b3c005895b12f2017c46086ef00a603645f284f900fe03ec02580ef010a0c5c09b83b7012e0d8465888bb18c2005400b805b02920dd403084a7011a00144578ab910c222e461a801d00e223b4455800080c316b445640438b6a169405288bd198e046455c88b9186a010c03880c080af001c45a81f71162018445d805700ca22c445d80570f2222f445a81f7000e1d8c3cd879d040a1c640468679115901962db845a80c31714368405789f2001c03f88b501f614cc29b8251076e22ec02886ef0dbe016402886df0dde014c45a85371162001c02580e909f201fc07d83b7012e03bc14081f700ae05bc0c0817904d604ec3868317022604fc09e8095086e018408083b700fe016c1138065003a1484302809080cb11440484061802e1c6416a82cd0732227a02bc8b5000e03bc02886df0dde13e403f80fb0a6614dc12888b100960edc04b828103ee023445680570fee081c089810100c200d408c81e5129e0b540cd844100ce036a030c0e909f2001c03f88b501f622c402580510a6e03bc0fb808d115a015c3fb82070226040418b86df0dde0edc04b8281027604fc09e8095086e018416a8761059a1b5c41a852080c322d4458804b062e07dc04684f900fe03ec0eb80171076016c0484059891a24fc19c40578dd6047c33c4051916a22c445d802d00a222c4003804b076e0a0400680e909f207dc45d848d104e21e445782bb0b3e0b6c16a83810b4216d43e2801680a722d40fb88b111761b9c02988bb0f3a1e6c46f405380ca16b44564051916a001c0778137001a07dc45888bb00ca1cbc45682750381004e00988b6809f2f94023cbd111e501164c8816c800303040004043917632c420980008083010445c40199172063c3c3801911590006296800080830e143bf403f8e9e0ab2019c16b09b1006e3f580328027307c00940018c420002008cc21186a05b2006c8bb001a00a401f88af0036209c40a86230c3a02e445a8011116222e402180230081006e36f8011802216e445a40118b8a003400881851171004601f88af104e006c11f800d00521aec63088b100c61bbc386881b122605e40038281116e0edc008807f00d622cc0278003008e1b5c018804500c20b5445c875501b60d4c0c78205101e079c0a9815100a222f43e788c4809f008c458800d00c61bac01f88af104e08fc01486bb0e1a244c06b8177160e2b3c55c828b001625e402f8011000e012c1408361116e0edc5f2814517a201fc61083f700ae22e461a873d163a179447e80530e72032c4788b4902da215c02c86210fd6226c1838c3f009e1f0c625815506f6026a02bc023000e0a0445b83b700ae22e2035c6eb00ee0322030c04708ad015e00388b7116205dc03f800d071e119c27b808f0a3e02c445e8151018d006e45c801b000e0a04458800d007e22bc08e8057117222c400d811d001a061400387f50476023403088ad0f0e1daa02bc8b305320e0c0c388bd0b86242a00dc8b1001a006c05088b88037001c14085d5116600a40934011801a00a401f88af104e11dc01f88af0c461874458800d014e209c014801111661b9c04c801b00d602f44564011800e22d414084770b8a04ca006c5b9000e22dc043807f116a07dc27c8011076e00341c8810b0b5a22b2020c6df007e22bc02085ad1159004665888b1116a22dc1bc8361117201e426184cb06ee004445e803f15720a2c0438b07016a001c0fb80ef00162d2425187190b6a0234103807b115a291421380eb03ce017c2ae88c100ae2ae452280eb160e030456788f480af25542b48be500ae2f4433c879b013d015e61a88b90022332445b8c61000e22d404b8c210e7223c40b6862100fa226c0828619187e1f040614011807e2ae41458087160e02d445a81f718c2002c5a488af104e30842098791033e2b3c5f2897900be036446080111172020c5e883610e7232c403e8621018223d42d68a46802322e46638081007e22bc41388b70f22067c2098079010e13e4003807f116a03bc09b8c61012e0a040fb8b4915720edc0568391001a13f408581df05c6)) (q (ReplayFast.packedGroup 5 0x1bb436f85b3005222ec001806300ae00bc0038467116e00341218957001e0042001c001000a32c445d86ed0b6622e4375805117ca1b7c0a28c350dde16e445a81e9169222f46648009076e0ee463088b7183e0e1401f80130a3e002c059872b003e24b442680dd062a000c00c856101ca230402380490c321b0c0af8324801716b44564009800a22f445d86ed0b6600a445c86eb00a21bbc2dc88b503d200241af8359082a001c28f82410b5a22b2004c001000a22ec2d987f70dda1b7c37785b9116a01d40f482810012005c00080051176002401488b900aa16e445a804b007e004c0bd816b0a3e060c27281ab05c61b5c19f833d023200dc27081c30312002c2ca808b0ffe1184248881b108200ea00bc8b7001a01fc00785eb054e0ce41718031006a105445780ab043900460028001076e17ac39d400f800a00042dc88b50502118c08d88b0801700140f4802111620a64027400980b20002003c005000207a4140807510a200fc45b4005800a16b4456400591660014003802d1175001600088bb001a00142dc80b3000e0a040118331054222c2003c025117100162dc88b4800322c41b088bb117200240178c21116e16e445a80250046005c031800f01e603b458380cf169228c40308ab902821574002805f118215a445785ad115a0a84003817f001600046638c61148e16cc1878545051e006c5f2899d002200cc5e88621113619cc3f58307104e118c01e801d02d6187426c81570072173c61a81e514ba30fc1af82b3050e150c3e188c7004d00f62d9801b0b5e16b4456804d000e127c07985b9116a0a840bf87f7008a066401e4027919615242a78026806716cc2db88af117622e400482890aee20bc20281430065006e45c8025001222ec00b8063001e000402e80530dea05c400d40618b7222d400385ad115a22ec45c802504fe05fc1508009002e018c187800e800316e403085ad115a019400088bb1172165c45f4065916616b44568007078e22d2002c5ad000a215c44a80fe80c700041954061800201b202ec001019a22fa02dc00100c5015e00080d28093000402440278002009a02ac0010615014e00080be80a30004037404f800202c2025c00106c9011600080928087000429e4041800201a201fc001042d00be0008370805b00042f6402b80021672014c001122100960008184803b0004017401b80020b0a00bc001005500560008028802700043f9400f800212da002c0050b5a291a002c001000a22b40768b07001222ec0158007117228c44588acf004a09b452d81090bca2c7458d87f5055222d400581e902fe26644bd88f501be038455c84b104b6) (q (ReplayFast.packedGroup 3 0x1fc25581e9050222ec00a801300160004002800d117600ac01f8015076e16e445a850707121af436b870d02f6003c004803501e2253c0ef86790151003e0008005076e00341c486d700ea141c14081e9130a17ac15380f906b60a7402788b0801703f404d821912ae04dc00880bb006a22bc00488610206233a004c0050002039c45d8015095616e445a81e9115e123c430847b1162150414c84a900861d7a003c005000216e445a828100ea07a44c2807f00061bbc23686df08de117c3af849d076e1cb445d82910b021abc04482e3002222bc10e86cf08ce0102001c6e7000a000445c86ef0b7222d403a81e90502) (ReplayFast.packedGroup 2 0x400285b9116a0a0445880030b8a0482001c005000200342dc88b511620a640018281117600ac02d830e8007000c01288b88007001c45b80030012128c4584009917622f401788b8800f001c00186ef0dd61b7c0008005076e00342dc88b500ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080000000000400028000000000000100440a0000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080000000000400028000000000000100440a0000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080000000000400028000000000000100440a0000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 79, 86, 90, 100, 155, 157, 174, 219, 235, 250] 0x4000800080000000000400028000000000000100440a0000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j2.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)

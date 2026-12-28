import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe21bc3382f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227448821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16224447889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf61ac1d82b)) (.fork (leaf 0x10f1b3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b635469893)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10ea1b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb0d5a2b2)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1d636c658c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12681c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2bc53827) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x10415f) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1922a444809) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc568a9) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239454869)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13c848))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x11e80c)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a232463889)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ca2d452825) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16a2644a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xba16c2a853)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x5602c)) (.fork (leaf 0x1622bc5382f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xb8d6a236)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1dc39837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1da39452865)) (.fork (leaf 0x13e2744d88b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1da3ac568ab)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1c23646a899)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822c456891) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63ac718ab)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x120810)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1ac2782f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x10e1ed)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x340580a012223846010) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x20230440841)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x102a03) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xb4d62234)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be33c6584f)) (.fork (leaf 0x1ea1d439865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d22a453889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3a472865)) (.fork (leaf 0x1422644a889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2ec4f89b)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235c6a899)) (.fork (leaf 0x19626c45883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c457891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x11f80e)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 1 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d236464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x116a2b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc53837) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b235c63897)) (.fork (leaf 0x14624c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x79072)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2844f88f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xbdd742e6)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e234467891)) (.fork (leaf 0x1021e43a839) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1de3ac678cb)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63746d85b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x15a29416825)) (.fork (leaf 0x1762d4598a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1c22844f899) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x121892)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19e324638c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16629c51883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a224446889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba354698c5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1622b44682d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb2d5e2ba)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de3446788f)) (.fork (leaf 0xf21d439855) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x109147) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1101a7) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1da39471865)) (.fork (leaf 0x13225c4a889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19623445883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc56831) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de3b47586b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xc357f2fc)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b232462889)) (.fork (leaf 0x1021c437869) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1131a5) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc59897) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x20220430841) (leaf 0x12c828))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x6604c)) (.fork (leaf 0x17e2bc5582f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4b88f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xbbd702de)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e43b875) (leaf 0x128820))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x112a23)) (.fork (leaf 0x15e2b45582b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1762744d893) (leaf 0x13683c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1be35c678c7)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3746d85b)) (.fork (leaf 0x15e2444788b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf616c1d81b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1822844f89d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xcad8e240)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 7 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1161ed)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a626c49883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xba16c2684b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba35462855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xb6d66234)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x102175) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1722c454889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239452865)) (.fork (leaf 0x1b22844c889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce19431823) (leaf 0x17e2dc578a7)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c64859)) (.fork (leaf 0x15a2744688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13a2540e815)) (.fork (leaf 0x1e22c457831) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xc758723e)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d636c678cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d639c728e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2dc59897) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x15224444809) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x640a813024043084)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c64869)) (.fork (leaf 0x1be2844f81f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xbfd782ee)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762bc5588b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13783e))) (.fork (.fork (leaf 0xea19422825) (leaf 0x1be36c6b8d3)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f636c6585b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x620bc1682b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1c22844e899) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xced96242)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1151c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c629451883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x14224446889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1b635c69893)) (.fork (leaf 0xf61cc3583b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1161fb)) (.fork (leaf 0x1622b45588d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ba2744d895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb1d5c2b6)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c6588f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x2023c4748b1)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619268))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1ea3545a895)) (.fork (leaf 0x16e29c4b837) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13623445883) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc56891) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1101e9)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xc2d7e23c)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d232463889)) (.fork (leaf 0x108a0f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf61cc2d853)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2022043c861) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x5a034)) (.fork (leaf 0x1622bc4782f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xb9d6c236)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15e2b45588b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1722dc5a8b3)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23646a899)) (.fork (leaf 0x11718d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e22c456891) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d638c6586b)) (.fork (leaf 0x14227c4e899) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xc9d8c240)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1121ed)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16625c49883) (leaf 0x132834))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xda19426845)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021f43a83d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x2023e478881)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2844e81d) (leaf 0x139842))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xb5d64234)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ea1d432855) (leaf 0x12781e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3945a875)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b22644a889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1da394568a5)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23646b899)) (.fork (leaf 0x13a2444688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xde13c1780f)) (.fork (leaf 0x1e22c457891) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1be27c4781f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xc658523e)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 6 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b633c658c3)) (.fork (leaf 0xee1d439853) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x202384688a1)) (.fork (leaf 0x16e2644b893) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2e45b837) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be35c698c7)) (.fork (leaf 0x18628c41803) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x610a212422843084)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11d88a)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b627c4d893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xde19c17827)) (.fork (leaf 0x1762d459833) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c22844f891) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0xcdd94242)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3945686d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a228448889) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba35469855)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023f4768dd)) (.fork (leaf 0x1da2b44682d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ba2844e895) (leaf 0x11e635270))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x11a804)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d439855) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622a453889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1722644b889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x14227c4e89b)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15623c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x19222424809)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xc4581300)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b234464889)) (.fork (leaf 0x1021c437831) (leaf 0x12589a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2744c895) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf61cc35863)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b235c69897)) (.fork (leaf 0x14622c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x6b056)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14227c4b81f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xbcd722e2)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c234467891)) (.fork (leaf 0x1021e43b839) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1762744d88b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1ee39c6b8c7)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15e27c4888f) (leaf 0x130830))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2d459893) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x14227c4e821) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xcbd9031e)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 7 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae33c63847)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x124818))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea35462855)) (.fork (leaf 0x1021fc3785f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xb7d68236)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21dc39837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da394628a5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ee39c5b8a7)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63bc758cb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xc7d8830e)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 6 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d633c6588b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2dc53897) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x17e27c4d897) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1ec3983b) (leaf 0x129822))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17627c4d81b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1da3ac728e3)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f636c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1822844e891) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x122814)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10f1c5)) (.fork (leaf 0xe21bc2782f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14e29451883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a224447889) (leaf 0x131832))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1622b41882d)) (.fork (leaf 0x1141b3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61cc3585b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x110a1f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d239c63867)) (.fork (leaf 0x1422744d895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xb155b2b4)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1d636c6588b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x10915f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x11e23445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x14620c11803)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x102169) (leaf 0x11e88c)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b232463889)) (.fork (leaf 0x10116f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23bc678af)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2022043e841) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x5702e)) (.fork (leaf 0x1de2c45788f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xb956b236)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1cc33837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762bc568ab) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ca31452865)) (.fork (leaf 0x17627c4e89b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1f63ac5d8ab)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235464859)) (.fork (leaf 0x11518d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822c456831) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x120890)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x10f1ed)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x12e25449883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xba15426845)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3646a855)) (.fork (leaf 0x104a07) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xb5563234)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ea1d439855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1722644a889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x17a2d4568a5)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c6a859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xda1341680d)) (.fork (leaf 0x1822c457831) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x17e27c4781f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x11f88e)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 6 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1d439863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e2bc548a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023846c8d1)) (.fork (leaf 0x16a2744a815) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x18624c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4781f) (leaf 0x13b846))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11d80a)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e234467851)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62b45588b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x17627c4d893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1f63ac6d8cb)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6985b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762d459893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1822844f891) (leaf 0x13666527e))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xcd593242)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae324638c3)) (.fork (leaf 0x1de1bc35867) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746a89d)) (.fork (leaf 0x16228448889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf61cc1d833)) (.fork (leaf 0x17a2d4598a5) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12a824))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1da2b45288d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ce38c63867)) (.fork (leaf 0x17a2744d81d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xb355f2bc)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1d439865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15229c52889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1422644b889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1ee35c5b897)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13623c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x15222414809)) (.fork (leaf 0x1822c4578a9) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13e25c4781f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xc3d802fe)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d232462889)) (.fork (leaf 0x1021c437851) (leaf 0x12581a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1161a5) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2744c895) (leaf 0x133836))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x12622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x6a054)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239c72869)) (.fork (leaf 0x17e2844f897) (leaf 0x125643484))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbc5712e0)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233c64851)) (.fork (leaf 0x1021e43b869) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1762b4558a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b62744d893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1de39c678c7)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19e2444788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1422741081d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xcb58f240)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 7 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1a62cc49883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12b826))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x85)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11b806)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21dc39867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22c454889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1b22e44c889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1de39c578a7)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23646b899)) (.fork (leaf 0x13a2344580d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822c4568a9) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xc758730c)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 6 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x114a27)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2cc53837) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ee35c69897)) (.fork (leaf 0x19224444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x102151) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c54869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xc05792f0)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d62ec578ab) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1d239c728e3)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e27c4780f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762dc59893) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1422744c821) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xcf597242)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1181c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15629c51883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16224446889) (leaf 0x105603262))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722d4598a5) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1b635c69853)) (.fork (leaf 0xf61cc2d83b) (leaf 0xeadce252))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1da2c45688d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c71867)) (.fork (leaf 0x13a26c4a81d) (leaf 0x138840))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb255d2b8)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a233c6584f)) (.fork (leaf 0xf21d439865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10d1a7) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d639c71863)) (.fork (leaf 0x1ae27c4b817) (leaf 0x110619430))) (.fork (.fork (leaf 0x10c15f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15623445883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12222408809)) (.fork (leaf 0x1e22c4578ad) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xc357f23c)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a232462889)) (.fork (leaf 0x10a16f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1111a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2744a893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x20238440861)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043c841) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x5b036)) (.fork (leaf 0x17e2bc558a7) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4d897) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xba56d236)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2744d81b) (leaf 0x115623444))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1ea3946a8c5)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b23544c859)) (.fork (leaf 0x13e2444788b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622b448831) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d638c5586b)) (.fork (leaf 0x14227c4e891) (leaf 0x133e604be))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xca58d240)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 7 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde19c2782f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1131ed)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c237c6789f)) (.fork (leaf 0x16626c49883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xa213c2684b)) (.fork (leaf 0x1722d452895) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1021f42e83d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023e460881)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a2544681d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xb6565234)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de33c4784f)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d22a452889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239462865)) (.fork (leaf 0x1722844c889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ea3945a8a5)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2444688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xba1540e815)) (.fork (leaf 0x1622bc48831) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc6d8623e)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 6 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1cc31833) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2644b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2dc598a7) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be35c69897)) (.fork (leaf 0x13224444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23a473869)) (.fork (leaf 0x17e2844f81f) (leaf 0x128649276))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xbf57723a)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x17627c4d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f636c6985b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2cc51833) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1822844e899) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xce595242)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x123896))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a22c448889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x16a2cc52895) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de39c638a7)) (.fork (leaf 0x1422744a81d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xb4561234)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be33c6588f)) (.fork (leaf 0xea1cc32855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722a453889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b22644b889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x17a2ec4e89b)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19623c45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc54831) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xc4d82302)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d234464889)) (.fork (leaf 0x1021c428831) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1d239434865)) (.fork (leaf 0x1722dc53897) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x18622c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc214426849) (leaf 0x72064)) (.fork (leaf 0x15e29c4782f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17e2844f88f) (leaf 0x126645274))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xbd5732e4)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c234467851)) (.fork (leaf 0x1021e43a869) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762b45588b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62744d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1be36c678cb)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19e27c4888f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xda19416825)) (.fork (leaf 0x16e2d459833) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1822844f899) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x121812)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19231c62889)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x124898))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23bc758af)) (.fork (leaf 0x16a2b452825) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be36c6789f)) (.fork (leaf 0x13a2644a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x87)) (.fork (leaf 0x1622bc5388f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xb8569236)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1dc39867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da39462865)) (.fork (leaf 0x13e2744d893) (leaf 0x114621440))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1622bc568ab)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2744680d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622b454831) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xc8589310)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 6 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d633c6584b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d6394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x134838))) (.fork (.fork (leaf 0x10115f) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2dc53837) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19226444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11620c05803)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239464869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xc157b2f4)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1de3ac738e3)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14224447889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xde1ac1782b)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1c22844e891) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x122894)) (leaf 0x3883906a0cc19031442044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10a22a3cf391e9112ee25d8da08a6b12ec6cf453389763672290c4bb1b35147e25d8d9888e311c465a451b88e232ca28cc4711961145e2388cae8a2b11c46564497892e329a289c4971949144624b8ca28a1f125c650450d892e327a24ec49d1911142e24e8c868a1312746424507893a320a282c49d1901140e0058c788a0312ac61344ff8956309227ec4ab184513a62558c2089c7126c60244a389462fd2270c4a317e512962528be6895b12945f2449597ae12b424a8bc889a312b45e244cf95362002266ca9b0ffd132e54d84e0848f2a741234085953a021203bca9900ed010654c8040847708ec55744c990362652263c3130601131655186bd167e1aea261c6350d75130636086170d2d12fe2f985f5157912f63e38aa2897736540008d968973322c30f8c8c896f05a455140fb953a03e407d44b58c7e1d220a3c1470d3100ae554827900560a02259caa10d2e2ce434a44b197fa2ffc253c5331549127e2a38aac893b31f42198c7e892f326c64e80f98c822a8c07c8643154d11ee6458af1191911e665b8cb9023f047c0958aa10cd22a8a238cca908a632aa0f9cc6b18d22bac62040c181823152005c00b18ca3154237800b095212ac63281f3182e309c61c800b0956126c63281f318ce31346278c41186a30942588c1488df30ac5738c2c83e731546068adb181d002e25981f3095630a42548c1b094e302c2518bfb08f211c423d8497093a11bc0058f471e8a2e2a005c00b173111be2378ba6893b12745d84497892e2efa23dc47b179d11c62388bde88f3127c5f641f3895612a424d84a3094a30f461f8c2d184e305c60c8c0f180e2fd45f384b5092a11e45e38bc917862edc0f98bb4896b2f5c2dd8bd2896712ac254849b18a2314c62084af1872309c60c84b1980a2ff456c8bfe895f31046158ae1185912b62568bb3085a2ed2256c479176d12ae60e8449183d12a624d84a71811126e25484ab0936125423c8bd917b62f4c5e38bc917862edc0e38bb4895712945f444a989462fda253c4a7094a127c5f544a789462fe2252cbe100062f8a251cbef085e2fc224fc47109362f72238c47b08e22f3223dc49708f62ef224bc49d092e2eba24ec49d093e3d147a18b88893f002c5cb449d88de2e9224dc471092a2f2a238c47b08e22eea23dc49708f62eb224bc49709363d0c7a08b868937002c5ca449788de2e8a24ac47108f22ee2238c47b08e22eaa23dc47b092a3d0479f8b84892b002c5c9447b88de2e8223cc471175211e423d8f3d1e762e0223dc00b171d11e62378b9c88e311c423c8f3f1e7a2e0a23cc00b172111c65cf846f953a2e6a005ca99171900260048b37001511b60048b35001511ae0048b33001511a60048b310015117e0048b270015001e0048b11001500160028acd000d114e0028acb000d11260028ac9000d000e0028ac7000d00060008ac5000510ce0008ac3000510be0008ac1000510b60008abf000510ae54f8a9b157110a654e8a99156d108e54d8a9f1569107e54c8a9d156510660058a9500111056548800a88172a3400543f99512002a1f6ca6b00150fa6522800a87cb290c00543db9482002a1eaca3f00150f4e51e800a879324d400543c79062001a1e1c82f000d0f064168006874f20ac003439f9052001a1cec827000d0e2e412800686f7208c00343719042001a1b7c81f000d0d3e3f78002869b1fac001434b8fd2000a1a4c7e500050d0e3f18002866b1f8400143298cba001a18ac65b000d0c3632c800685eb195c00342e58caa001a171c653000d0b76328800685b7193c00342d98c9a001a16ac64b000d0b4e304800285a3181c00142cf8c0a000a157c60300050a8e2ac8006853f155c00342978aa2001a148c54f000d0a362a68006850b152c003426f8a92001a12fc51b0005094628c8002849f1454001424d8a1e001a125c50d000d091628580068453142400342258a0e001a110c505000d087e2818006843b1404003421b89fe001a10cc4fd000d085e2688002842b133c0014213899a000a108c4c9000507ce2628002838f130c00141c5800e130400241c3800e12fc0024175800e12f40024167800e12ec0024163800e12e4002415f800e12dc002415d800612d40004143800612cc000413f800612c4000413d800612bc000413b800612b40004139800612ac0004137801212a400541358012129c005410b8012128c0054109893e0022083c49d0011041624d80088207125c0044101892a002207fc471001103be237800881d711ac00440df88d2002206cc42f00110356216800881a710ac00440d188520022067c34f001103361a6800881970d2c00440c986920022063c251000902fe1278004816f093400240b384960012049c21f0001023e10c8000811b085c004408b842a0022044c213001101d6108800880e7042c0024069820e0012033c10300090196080800480c7033c00040618196000202fc0c900010176063800080b7023400240598112001202bc06900010156032800080930184000402b80ba0012014c0590009009e02a8004804b00a40004023804e0002010c0250001007e0028023000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x20a64148bd489fb13f462e445188a23c32446c4511e15222e27e8c5e896312c4600480990123042444c17f0db22a8a35ac6b5154521fe55287590e4121867748a2b1dd5215e70182ad1c09214669f875d1a81212e55287570c2e1c92424caa5154e1d5c39282d50e9d211e72788d31ca1211636b8191085620fe0028428906735ec1028d78906335346a78d3f1a8234d45868d2c8e8f1d1c553482f85fe2b7c184427d84fa2aa202fcaa905022b3c13e405d80be017425b482d815a121c0f3417182e22a8a415c30516320bfa3e6ca310ef627c22d3c8cf11962af22c6c5ef1559160e43e85038b1a2ac227fcaaf046e113c1bf44e38822044c1eb44d38cda19cc2114205840a1f3455344af83da0772255c1a30342107a254c5450bad1276551863f0d65126e34086830845125e557835b07be0dfa23dc42d09a511c633e86770845030655386370eae1d2a005c47b105611c424b84a31932127427f84e30016126c25484ab18f231a463d8c2b095e03046168c6b0b062ffa060cc05183203046168c6b0b4e303a060cc27182a309461d8c4d01823182271c4e3186a140c0f98c4889ff140c0f984ff189a318c0058c7a905711e4661447b99ae33544158cc508f6331a415c4a3192a144c28d850b88f23302251c50b105613f463184a309fe313a415cc7709fa317462a8c7518d62bb463444fd8946312c62484af094b125461844a3892a138c61b449589fa20ac41684a3094a20a424a482d8962300a415c809182520a65e884fb17a5209e6c380071b1120966e080051b85208e5548dcf04ca374232ace7d0caa39fa410caaf1dbe0fd4770445195623c242288f06903f3ca42368f2a8a033cc40048f3289ff138c61d8501101212a460b44e389fe207c25884e2903f202460a480b955a36cc40e8db4835b06b45534809981a127c607416d9bfe38447098e031c0a37e458f8df082d313642cd4065954605a4032816c900310ac3ffc44908511ff626e86988ff718d435c47f5800209743fa47f990b2218c27787f7085621a455e47f790ce1fb23fac22d04451fbe4fc8b7113e51cde18e83130e6e167a1dccec307723b123f6c86d08551fae3e887e08fd3158426c84d28e8b03e424f874503591f9e2af856108450ad615a8aa88fcb2a8c51885f90fca205c3f147e58ef621623f1c5f908451f8641c883f0601093655186b70fb6093421547df913e2aaa38dc71b1549064e0c98aba8fb72a8c35982d90d6d1f6615b82b108511f5e69f8d410eda2a92205c7ab0816186a0dac1b5154d11462288aae887f10fc55847d5954204741f381508d271a4c55047d186362aa23dbcaa305aa0b8c35a47b18bb61dd43d4c5e708551e6e056833306051e4e554828100562abc1c3837f017e01a421447879036231a3c1c0f503591dee41b883d08450ec61d883b30851026e04d809f083d0dae1b6836b083d1dd62ed82850bad1dce4508aaa8c1b2ab4463860d11791dc647188e708550fd61fa8aa88d671acc551476f955e0ecc07183828be3081c08785f08dcb149c2cd46e18dca1b8455e47658c76108a3a8c6bb16761ae23a1c8df11b210aa3a0caf302dd1cfe4d689b3157900be0178aa88e7b2304556473b928a250c21147378a5a2aaa399ccf31a11198633085f88e632cf42f0471190321c3e4638b4911811c364548aaa8ca30d54328470b918e2d2c4624343955a20541a188c48e0b0eec55d4701954605cc57a85b48dff18ec4ca46f78b5216ec2ce46bd8b5216ec2d146ad9de611a477a46a9960e0772306c2910c191a9e0ff86228d4720644ca46a19d863b144dc89bb08551a7e556891d0bdd1a761aa8aae8d370c0c59082fe8d1f199c4fb46859c4e38ea334ce8908be3a2a32bcf130cad197e4928aac8cbb0d9421c465b9646110232cc751154d192e1ad843a8c5b192c316899a88d711ac78e465788d63c6a32ac92b1559194e3e387c10fa2188c5534651889e110a167c34f059d193e2ee8b3b0bbd192e3258aa08c5b18b4550464d8abe1472325c31505ea1a3a212c80f118903f621280fc8c931b0c35d46478d861b1c55e46459d860ed4762464390c62cfc430464191b62af2235cf1708d63c62317cb25060d18b616a82d90d1d18ae27c86268c53175c5a685d88c4f1f042b185d68c4b094421146238332076a0b9c173154518863d28aa4853f0a7c172842a8c3b1acc5af86b48c37166c5a685988c331e9455242a3854610aa30acaa10d222d7c34742cf859e108a308c81510b118361e3842a8ab7156c5554609890e2ac2303c43d1561181612d8255083d180e557837f070e01a41d884288c0322f41bd88c28bff2a9c07681b48bf71b6c37085588bf32a8c31d86b28beb10cc309866d0c1506962198199034a2a9c31e860a8be72ab440c88bc8be3079458581de8bdf23145b688c28ba7067c55345b582da2a8a2d8c85d16d621822d5c485034204bc0ed4597907e289c42c4593857e2ac22c7c3650b1b118c21c458788ca299c5534559919a15622c2c90512022af22c0c31b060215fe16482cb083d156e16088a50ab323442154557954e118c04181ac8aab2a8c35e8b5b0d6d154e52b84408aa321e443d84228a9f2a9c0da8af703610ce619c8aad119a231a160caab11420e7c45242bd85820af420f454d84c2131a2a5c2c7058a107a2a4c2a50556) (ReplayFast.packedGroup 6 0x2aba488c033025a22da47dc573094108ee11d8aa8908b3a9475c48339d4a3ad2290ce991cea1482414ce531cc5209e7178e40904b382470f48239bc237d2410cde11bf5207e4138822901735146ac48099a8a357a402cd1b1a61200668d8d368a1b1434684404f809e33923fecccb19c91fee0278cde8fd3332c66f451f8a1e20a4705450f89c220946fb44e18fd21384287851f1b551fa64058de289c31f4c27088211ae11f4e396881f1ab51cb639588091a8d1cae28a87fd1a65145628a87fb1a39145628687e91a15143623c851519e911e6027850d19c1013e2828479199900b6007800d085a013c302802c867b1b9419e42b1856e21ac43a82b110011396367818d1089124e3e984e4892324c440243459476285a107ca831389010e107804284930d14124407d868a01f21a0c4930681116624884588577124415d4495892a2442258c49518b212c43968c708a0b1254282872b18b5114641984508d5b1ab447d4953906623ea4a8cebf1da1253e7608ece929b3afc767494b9d3e3ac24a4ce9f1d5d25067368534927f392c72f493d9c9a397249dce4b1cb924e67138e3c926f38a471d49359c023852499ce011c2d24be28c8dec8977359425d492d9ace12ea495cd3d1aa1249e69e8d528017002c6804917801633fa488cc590a0912564888495186524466178c468a033c84280451b9e3e1402289cf211e49142e78f8f248133026467444d18132339a005c099001633aa251c4d1199d0266488850b0a36144c04c84a3192d24462688cd29207134466845019e461402235cf1508d51146782845091f73c0c228488d9e022232472ceff11191ab676e86ac90673b6c35647259db21c92391ced70e4919a676a87228a6b39ec29a45339cf214ca32ace770cd2195474146698cd23a3a414cdf3104b202c6ef45199b62146228bcdaf0a2d14466d68510904736a4287480b8a3e208c4128da7101636da412c8251b89208e4118dd2897735dc25d45079aea141a274cd7309d1209e6b784e08a3f208428f88271ada20cc6be4827904e362a410cd57103f350c404cd2f0ffb34643fdcd070fd333c428accdd0a1b11e4664450598de12c223cc72d08f214542868c8f18da141223cc47919751cb662b872b985e310a256cbc30959151e5e084ac8a03151c280881f1e5d14062808f368a8f151c395881f1e591cae2808f348d5b1ab477888211dcd1ab63568efa8e4b1c9477788211dc91c963568ef88e471c8c77688211dc51c8e3568ef68a6b14d432a8e868a6b19a474945338a66195474245338cd23a42290c5210caa3a02290c6691d19146628c8521101636fa290c8251b9914664118dda8a2f145c28c880b1b7914664128dca8a2f208c6ec45118a22145c4058dba8a2f20946e445119046375a287c50f0a22202c6dc4511904a371a287c8231ba912ee25d850f10663612287c8271b25141e29a85071066360a283c8271b2113a629984e910663602274c8271b1d138629084e1106635fa270c8271b19134626885190132324c28844d188f232fa258c4b10a2e143c2838c90896311e465e44ad89d2202425884e1095a134441446e5924e2ab2291c4d30ef6108c27a87e888cb11943c340d78866049407880d68a3b10bc291851c8cc32a8c36087fa8c9b1cb4395899486b310cc1ac80dd01ad174e18d873681232a8436287fc80d710bc048808300d50d5e21687e88447000411683570445163e2b486e48abb198455144c1885e193224cca01143627da23bc4c1154110e65588a6314c2174c21c446d8b1e2ac21f1c59d1686168a1c1c1dd15fa078205fcaa50e4a2d143914085863211b41f184770931015602a849f010902ce55780b3017e0e0a220c52f08921da4472855c887b2ac42208b250879110e5588443161610f2300c60115591ade35b8aa291df110455848e788722ac2471c44315611d3e3a78aa68e971d2c55347218e422a9238fc71f154923863928aa48e9b1d3455347498e922a9a3eec0070fb91ae635c8aa28d771aec55146998d322a8216bc2d715551fc600087f091b711a452348d988da1262463c4490ab9229e4538aaa918b231455648bf917e2ab2461c8c71559228e4518aaa9183000411148a5914a2aaa1bfc37f155d22f621980d685bf0b7c555435188be0d4245dc42f00d509e613c8aa8916f10b4016416f82de2a8a13bc2771551094e0028252870f0e1c557437d86fa2aba445c383155d0e061c08aae870b0e14557443188d210c20b5c16b1545055e0ab8aa082a30544550414d829a2a820a9c153154105560aa8aa08c1710cc30541af835e2a9a0d8c1b1154d06ce0d98aa685030a04554427f84fe2aa213dc27b15511a5634a8aa08d2f1a5c55046918d222a8238ec46d151d17be4618aac8a1322f4556400980122a4a27ec71d154910ee21d8ab0894b17bc55644a1885e1472237c009094100f601e8aa88133142404c8c7318d217b46354099911613f462a846f09fa31544458099094a311c61784e9101212c427084ad105213445e08ad1178511be6208c4508de129204ccc2b013230b2455c20103cd053e0a78aa0915302ac053841e91431e64298859e913f1b9c2ac489b954603b40bb8172913333b43648cee86bf0d7c20f447f801211fc25044c395461b042614897954615543ed86c50855224e47088e51579))) (q (ReplayFast.packedGroup 6 0x12e43fd47d3897212b43e94b7b895a12e43968d588a1b12e4256850c88f312e425684788a0b12e4256850483e712e425681f28a2b12e425685151a6d254e43089528d5b2184356472590c21c92391c8610e45252e2a3894a9293151c4a4453395f614ca29acafb1cde14d25bbc5471d352dc62a38e9c96df15a42b6842296d703d445e4b678f322cd25afc123024e107a5abc0f703652d560f18ae903c92d4e2b0867d08f52d3e0978131083d2d0e4188d151a3d2d060b384ed0f612cfe3b5876708552cde57b835115752cd63e0867b0f212bfe0b58aff02e52cce70182b11c092b3e4838ace96632aa40198970965f13e451b8858965b0974131841e8ed314f439e424d954628c412689da8a5f2a9429787690e352c9e08b84ae964331ac2f68c68963b30ac2b38c2c963704a4589c1ff03c52c4655688d1050a17ba587caa109b21e943484b07895a12e423c87330a1a226466d4af7854e0aa455d4a81923223fa273ca811559135e27384d708f52bd601d83f302b11b8e6768a8f0dc62a8248bc46b11ca195c57b47498e922d943a346ef8dde2a92005c4b9122e2c1c66c8afd15ea002a583c4d100152bf65478cc48a8f3a544a38e9689732abc6458c8d0a8e12e4552454781ca2a82256cafd095a137c2a34afd95422aa42a3803f09592bee73983271ce12bde793850095eb128c04c453f8aea14fc2504a57812a081c52b4af3823a2bc620383d68d4b22646634187873e0dbc462404b8d4a061c02587008be302542f84aed884611c42bcc57909e611ea559cab313392bae18b830a95cf15d42bc842295c70f041b888be9427284c5514a0594ea2812570c4230e7618f42fa474d8e9a2a9a56fcaa10846134c3098a18843b087412285d895b7177410d85d695b32d042ce4ad78bd217ac55e4ad1955608ec567c5310ee52b365a1870c95970f041ce88a2959310ac27787b0808b2a8c51884f908e225ca017c02f008a22da563c40907ad130629f84c0958b206c4d04ac387ea2aba560c5e90f42168a4dfca3109f2216237bc5a90b7626fc37b42e589fa0b94390490f84822302193c90f064e2aa2487c90f15552afe01a88b69573092c1148598956f1514314461d8c3a2a8a55ac2db0d692ace1c58994888b111c2224a9f8a8a1d4a040c463088901b6040806c947f07fc51f4a9d8d8210aa148c509145a230c148842a95371b0c35b4a998a8a142254bc26304ba065a54ac7f30fe10ade15b8276952733b40c38cee8963226466d87e8892b2a9438f8b530e4107ce24a81f309610f961f28abc952337946fc46df99da1b7c6774a8f99da05fc6774a8d942e1a4a545c2450d252a2655685590e1e1294409853b08552a1e5518635133a0c5435d470f8e1e2ab2541c30d0d2d2a06468853b0bdd29367538eb6942b29345514695942a1a5253cc50b0a352926551849d0c7e2922537cced0dae33ba536cd171a3d19665518aa70c661aec186865894d72a8c55386330e9e0c3435d4a69851a10aa3b8ce4f0ee23942137c29104de22920cbc195032e107a533c85d16d2217a532c6130845295e0f6810f03bd280e67686cf19dd0ebe1d78a0294ab230c148850894a734fc3b38d40949f07c40f58aba949b18fc514849d1493087435d4a458eaa2912523c423085a12aa522c75b1579290e7238e5880db01b445d424d82ce057c10f824c9483368c11d8da4947f04a40ed4a3d80a200c2121c243118128ee11082190bb128e6051831b060228ce131825d095528b6556880f11860f0443146238402188a515c0d11575287e5568b4b0a7a271250ec3170601286634882250d2d285e5008a07157928565a98692942728a424e4a119d56283675d8eca9417206c51388629413254c391846b11ca142c32b851a940b28bc0044a03875a2aea2f8c1ed0be127fe3ac842a84d309b413484aa93d30c1458e830093bb347c69a49d393a62da44edc4f11462217a4e9c4f1146221724e3c52909410a8e55685450bde180415185dc8e9b1d6429e874c938324944e049c5955a1564215880f118527062a284f90bad26fe5a085a0937b149425049b383b62bec0f049ab8bc22d242ed49a98bca14ec2ee49a78a8212824d2c3fd07ad268e29887a50b35263e27686b7048a176a4c6c1eb03ee07824bccaab0856156429788a68fdb2a9c31f854514c21d1a3b6c79d12f1115652b845515551cde439886f1579028618d85e50e6d027604e80a1083d1d8e3b187670ed626323b1c7630ed61db43b387ed15792636438842a931728e42088858930f2aa41f3803b04f1260e0d78af3036125d6211897508f52606516800892ff0664498497b8f2e25e6331879092ef2a840a88aef02ad14e629c85e50bc525d633c86750845046608c841e92e7216442e8371049925c613d8b1504fd25be29685e50b3d25b62bd89070a5a17943ce859e92d71e5c338879092d319645ae874c9263028c4984911832a035a3a0caa30e8216d2266c261014224421afc35d06bd082e0fe820b157508e65558aa90472283c2668491143100c601880a1022222da328c6511561259e3c881990f7a2a9a4b2c19f033a107a4b1caa9006a255a4b0c22f1181257e116841f01ba0d8c0ce895d81e222f24adc36906ce107a4acc17702f610a24abcaa9046e0fcc13c4955889e1112498c1ff03da043c0f3445588aa) (q (ReplayFast.packedGroup 6 0x28444304bff96ce2ffa612c6130699308e2b187990f2130860ae813f154613e45f64a6d9a9a20c44288a6c983f03ac06f838487eb0fd44a3837e97832a8c2788bc09697161c231899695bb2cfc5524a6b96362b7451f4659954e19645a58a6a8dcf33b43738cee983b2ab440788cd0e15306e55184f90f821f6a60cce0310ea381260bcd4b1a2a20124e0c7c71381305641d84f710b1304e1bf80e581ca2a92608c4e71389303e27886c50d6d2e2e5c58aaa8deb1b0455586c50dea2a72606caad0ab22f8c29e84a498172abc24b83df00d301a41c341af893e06ba604c5410bad301e5568aab0ab614b45f14b8b9716156a602c7ad09f91276279849c96e303943cf86c3028d14de09586a68a3b14dc28e4b398c7a182a582c3f5155d25be5b88b3912dd252e6b587ad1ad102664a580991446338a04cc09919f5288e6768cef19b62c1466c4a1d857e287237ac52d0ab508d611a837c8cbb1ba437a8aa71562118c15f84830cb921c611682788aef288c438885a8ae715cc2bb84228a4f05f40bc8aba8943149c2504c03957a1d6c525872098032ab42848b75117d23e647c826506012d864fd8b6113e12ffe245812903cd2ff65548313046e00aa5fdc4ab177222f25fcce471d7639642998b8c97ef331c3fe8aa119ee33e45478cd90fd12fd64c88eb283bf028c0f681de8d532a8c10284f90d6d077e35481de97e722945f8c31d15512ef612b8bbc94bb29740044bef85ca10aa1eec3dd13492fb655184710d652fae3de85630bb923562b187908c8323543204be9954628a430e4be7902a2ab240ec81d15592f9631f8a29132924ae495847a97c72ab42ac842b1026230a586c13d16192f8618684b28ccb1dec3324bdf86322aea5dec3130611127655187c709392dc629685e50b412ade4928ab6961b134c1ab492b807e2aa2493c92b124e34fc6a08d391a5a2c346954a41890a0dac47342978b3a0a5c2cd40e181c2257229acc55163a07ca28ccbbd155d144629a851889d313a428844d189a233ea4a5c09919f914665b8894a8a2f145c52085191bdd2f1e28b8dea9723145c6f44b67815e2f1a0a3c4df028d1eb63d68aa4938f04fc4e34b418ac62d9a2bac8770a5215d2570c163168128e65858a388f67158c3d985e90bb51fbe1ef83f307ea2a8433887ee92ff121c4bf48fb8de614a447d445788aa115a1b3c15d15c10b161b382c495ff13cc5c8490390d61f6443a8902959b2bfc5514acb873a2aac1e08acd159519ae37886130cd6182a4b8c971155101de2538076899f08ec26746e38dc633ba3fec81f0ff91d263a48aa697bb210c420842297b70fbc1f58aba97b3034c55d4bd796a6268a3c3caad0362298c3c34bd581620c025e9c61309f91c2e3858aac8a6739a42994bd189f21aca5e7c94708752f36556887b0a8212925e5c051116d2f2655187bb12e52f1e058841e978b2ac424389e9087602c45dc4b5389be09e226dcb5309b609e25a9c4f316a52f0e559842a808b2a8c4df881500892f0636286b88e3b294438e4a15902628542154bbf840a26ca5dec381070e03941fa8690810306640404bbb95c2108a5dcc36106c6107a5d1caa5174613f25dbc33306152b8609f813b0dd62b824a4c0a50152107a2a3c54712912ed623c850d0e662a3c66c42eb85d62ab44238aaa9767241c5554b779caa19565bb8e650ca9260e4c18aa6963f167c59c85a0953b1b1454e489f99da33bc36f889e8df31bec37c84228dc31b8421542eb9c9e0bac72844b594c212d2414ce03163e3812290c8290a41221e4438aac97632aec201817d0b69217648f84f910b92ebe340894513e12eb648f8bab920e23fa5d4c81b0b2d055e550815715a6055222ac45515492e9e33b8a29128a27e24dec6ed0a8626f2264ca270991243e2b585250dda243a5d2c1170236107a4e3c551138d2e8e5b2871a84cb099455440b7816e10a25d0caa71a5621445cfcd351a9128465b88a10973b24645564acf959e2aaa5cdcaa50f4a212a5ccc883110a108a487c8850a861282162c2c5045609544874b97806609e2418cd4f106234ac69a4b9583c62b740ed409b883e026c45b466589ee19945c9c4d908f52e4633283568e0b3b0c76283b90e09187e69f8b3f1a810396072861f15412e3e72c8ecb1cd23aec2998b8d96e23aaa5c5c52d08552e2655280dd01c22a843cb84fc970f246428446c98d9215525c2c0f103591d1e3de874696b7267c5ad89989707185c2154b818f3214c42cd4a9b95522abc11b87928c4b20643f8434d9542054c072c0e5155d085e10b834d0c491bbe6f88e0f1bba208a2bac575134d066e377819b154d0f6655187b9153506461ec89a4831b33b4677818d032210a23d4c5e50f512d1e2ed8b470bbd2bee27c85da818f031c214497b8f8225ea325cab1089e192a504c5670b3d250601a811b029d240e229842a89732aac56688a2894712e466d8aa31542331c54784a319c633da430c8611411114643084508a8f2bec4a045218a8e2bec290466990c219a232acafb0ca9207e25c890289c3290440f44ad8972290425684e11bf5144652085108e5b12e4256872d1abd145e5208516925f290449744d1897213425bec4b90945013e25684b9009d026625c80988a1f12e452084ad0a1d1cae25c84ad0e55147e25684b91482147c70f47fb895a) (ReplayFast.packedGroup 6 0x2a945588c4f1902301c44a8553124a1192603caad154a14c43cc841115620b544c388a9180e15fc651c0350155301e5568643060220ac53183270dca301c55c8862930f2ab4492898b09de32942ac85c909490b56650871b05ea0b54096489d994620dc55883cb078a2ab455287990a62227441b8aad102a2a8c2038a68913b261c4a18625089e22741bf8ca781ca13f2651caa307960f340cd8c4f130e2ab42038837102a29a649289be930f250c5588837102e2a944c386e9154e066c3f883cb078a0f3c1e883cd155a326c53488950aa624942324a69954a1ba4553819b15461f0441b8aad15022a94298879912862aa440b8a951546289c5348ca309e232b435b8281048a08946544ca3944e250c40b8aa50a62302c5568aa9106e2a543f880011562328c55888a901ba22f444580f901d2266c61589bb077a239c21582ed089200ac2144ca38ab2329c5f9871b06060c04140827901ca1b9414582cb006a312c20f8c9f81d222f2605c6351942266c17a871a94d3306c65249879286205c5518cb1128620dc40b8a950fe22a8c000898715522ac455285310f320f2c1e283cf079a115444a837f1816039406e88e1193e0a4c55881991562154c6158aad0c6a298c158873d13b629a24c3c7c1128620dc40b8aa50f3214c439082e509fa2a543f88aa9079e0f345138ca30636261a651caad194a14c43cc8aa3106e328c0568ca709e2093435b8333048a0894654830299632a9c5f28a61155932be45482fe995b0a4c43a89da9503241c53d8571150132ae53d85710f2132a618e8598994f2ab45c5855908560c7414683030dca0d0a652c563124a26a45644ca38f32241c2b88c8a99430b6c194899a993f2aa4558827d006a107c0cf857f087532762a88aac9907108c5b784f7190625d2515c88b145603be1bf80ef1115326e554831b130d147e5578ab1088e238c07583868a1f31941618b1d0a1e2094647851e922f3234356891699332a8c27c8a310d6d202640484e8992f13ec25b4c95954203741f9814e99271ef4374896a992315244b8427795520fcc13b4c8f905237c2646caad1e1e298c78842c39c320b0c70c8aad10fa386a161caab0586386a418cd3b10611d763ae81c1154d322e38b88a10b363226110829e822b19fc08a8aa294cb13645324703859a160c4738587144e267c4a2873b038e1c0a643c4fd053e1c82642c2af09f9320e10881c7155224ac1f9827c990303744ae4c77955621dc48388a498cb340c0cd8d0496872a9c6968d391685313e558844f057e10ea41dc0a306360c02325cab109060afc325425f98ee20ec12f8aad1452204c09d8c64878f04ec27b870284bf317412f883b078e313c21182d314522aca627caad155621e425c46439562313c473430786360c1a12fcaad10262abc12f8c7703362ac455482bf089e0c4c243843b0c8631e61b1836116cd190e415830113d21b94132864296b70a2c140483b878e320241ac2371772008c13c46fd971a3aea1a2c8351076108a12fc25f15622aa455783df06b61bf41e383448dfb2aac556881316b626e463e45858b0a1c321a2caad102621dc387425f878e097c6408c7884bf28a455982d318ba0f1c1a28aff04bd0d1662e83c714522acc1698c851552320c31f819b068a31741e38a2915660b4c33e825e868b27c453d8a71155a097c409813916b61bf44d68344990b28a44fb867d04bf2ab4409825f141d320e5148b0513ee199c55083f3155d125e5578237092d0466090811899032ab4409825e9017202c2704c7d955e08dc63e4c7f89be00fc5504c7d889e0e1a63dc03f0b3531e65148bdd05a62aca63bc37107862d6a63acd3f037e3502639c1c11a2a350468f8b9e98e3080405689b298df080408e81ed012a12140f343c786f60f1c5ad4c6d8786216a635caad10262d6c1e3870e98d3048c093857e812f0ccc04b830298cf248450243078666025c1834c658ef6316a5bccaad0e7a2de445f4a0f88462e643f847038ef6299a1a2ca0f068a1c0a631c2cd05fd318658e8c55164211e2282cb1d0a09317e6908d35182d31761b783a716b5316e27c892510c9316643b8aac98af2e446fe4c53889e0d6c3258b0911c5097e12f824f0e7931463c48d54989f2ca421f48b38de21bcc211450596421412457c559115e22cc56d4c4d93f22dcc4fb4c4b8562190a624c30915d20c1a305c6810c1504b64cd8b6d13390496092812d0afd0c461968311060500a655387c70fd9009e014802704f9311e2d0859f163e00fc3d6814e97bf0c3c5ef4c4581ca2e8a3ecce030fb238125f7c4e91a923572481ce03120638124d0c63f13410a5627d829510b121fe43f8bee988703741bf405b85ae016c16f4c3f81ea0d62274c94b09d113864a584e08a0f252c283492d929624b225dc94b0975143e4a5850e8a3f252c28f4c3d955e113c1aa8386975b15945d64c3b955213e451889bf10ca095c61cc2ad050130de33d87c10d6d30d61928aaa98670d7c1ef83d698631c8427e859904360a7a617caa9057e0c4c3f04c2d83fe076a055c0ab009a22da615caad0b0e1322614cab1107a28c455689250a06239c2c3881b180215043bd873b0c762652613c0ad0ace2702226c44d11b129ae2428a6a942303dc1d549379bca37fc0b689331c4a24dc71b893b1c8e151c72c894d0a66)))) (q (q (ReplayFast.packedGroup 6 0x2c743fd4659963a31943e94657963a31945bd450d963a31942864479963a11e20f9cb1d03e5193663287328a2b319458e8514801731940058d111a5111ae646846a8c73323432b45dd8586388a2c7cc651a1d10e66328d0c849b0b0c7124247848e093220ecaa919760a02126c0d107960f144458aaf154a1e64558853101ba03941e583c5079e0f441e68a2707f6034c1ee83ff01a22a8c1c3867b08aa113c27e86f30de21dec641813d193a2a8c33d8ab10002250c40b8a95155209f4140805f007e00d418e841f0b362ab43bb824d0afe2e2c21c8a8686af0a04193833f9552326c63d827c859f20e454042bb95521e644508c0707c50ae639885dc848f0f141e5858f155a091c5538879196e2a943cc85310dd221fc3ad87550eb21d5c43d849b079e326c3748799078a0f3c5138563124a304c3de880f0f2227ac53b8a730ff1092639d863d1329091e1e683cb1562163c1668b0908aa2a9429887990c9a13f407282e5078a21fc5568357088e112c629887716ea21ec43c83cf07a2289c5548c9b05722b94193830f0fbe222c15d857d0ada2dbc63182cf08660abc30986e5020e2f7c32c8639006a091c5588503071e067c3974247883a321440d812d084e067c1de8249083e091c3fa42bb954a21ec645859b101e0e741d381990e050ae62988799155a0f141e78c13101e1d340028563155a21dc16683c5079e0f34207876f064e0a040158309019a21ac15c833d05760cfa3b7c80f124a21e443d849b16ea0f2c1e687df0b360e741d38a0b0e0627ac4b3474d954629a44f58b408e5f088c20f46398c26039431c8c248cb313f40728ac70a4e054c40d812d007e26e42cc8c31190e2ae442d464d955a0d5c2c78aa510f2289c459883d1036136e49284f510b10d5e55883cd0796163c1668b09154a14c43cc84550c9a2ac41e6858f059a0f2c0cd88e70b0e2c2455288791166111c22a887b09360f3c64d8aa90ada0f2c1e283cd09c62a8c20683d115e2289c3e084f30fb61adc12f89e509b60d5c4958bdf03d2063c3ea464d85ca13f407283cf07960f141e684e315460f445788c9b15620f2c1e283cf079a289c5a08c1313c6066440988e70b0e267c4dc888a8c7302340a7458f8e5e163c5538aad07960f141e78a2719362a943cc85310dd21d343268aad154e2aa455285310e9a0f3c374879915620f2c1e283d1079a289c2048aa30cf61eec32c887f0ede1d6431c884d05960b24533857f01ba222c1c88bfa909b2a8c55286e91562212422a84fd01ca222c1c6838f11ce088c6138925095621345e4464d94c221fc3ab8a2d103629844f289ef13d6132432687910c7a2dba660c4330afd32de55285310e992ffe55c855908560e744534a67955200d413c827d05da0ac455f84fb14cd213627d8abe90930e1c1c688e28c732a8c3dd867b155a27ac3c8856916de18e45f684f1109a213c2ac870a8e9b2a9c55286e90f320f2c1e283cf07a20f342718af1154619ec3dd8a6110921d3450a8be513c625145b7879096132ac44718b09087521ce5318c008b1f2ffc556887310362ac455483cf078a0f44513858f033a15fc01a827904fa0bb455f89250529163e558872f154a1e642c783cf07960f141e88a27196d32fe172855a996f2aa44928a6910b22a8c27d8c810afe00d455f82ed04f1163e1e78c9b15520f2c1e283cd09c60a4c551827d050219ec01a803f064e15fc2c78433196d32f61608c8699732a8c3e08cb189e62fb2439caa50f322ab45ff881b154a14c454083cd1562314c1e78c9b07960f145138cbd155a2aa43978bff1962206c5528531079a2ac462983cf07960f14513819b0de61bc445986430876126c5b7846108ba11542258cb71972320c27b83c7195a0acc495885910e62aec13c8923000e0c9c5f9855b0b4e302c53989cf0e3932e6556881b19722a8a65eccbd15520a841498563061232ec13e4cbd997e2c24471845505ca32f265fcaa50a6210ec22a82e5155a190c5318a2c95cb0c045728308997b24946098acb10c532ee1938c7a945b2ab44928a2d182532e627a8925131532de271829319062a8a3edcaa30f8213cc3ed8c12996b0b046454cb3866602b417f4cb1879a2ac41e581990a052ffe556872f13d620f455288b3196a1cbc1e283cb19620f3c64d83d1081e32cc55882c9155207fc0cc8c810afe2ffc01a81e904f22f7c223845d087932d65a08aa2996720f455288b30a621e6440d89e507960f141e783cd144e21fc6508cb2990b2ac4321843b185611546424cb3954a2ac40cc89250c8611944668c12865318d4194812c996327ac397840915462a9441e88b3168132a601a827893ff1d5c4ff402d806a00b2609c5310f322aa42b187a90b462284603cc7f130f0c9c13c489d81ba22f23f8ca6117c91cbe00083cf106e22744f3867b1546205c3f88a951552326c1e283cb154a14c43cc83cf07a20f345638411144e2ab4540872f15622a942988799158e301c0cd819d033e21fc20f8ca1006a02ac4c3489d906e000444e8943102e1fc454a83c507962a942988799079e326c1e883cd158e10445138aad15021cbc64d8aa9158e2ac40cc8c06911f086c42f487f8e4202fc22a8c128e5f2a9c3748a61132a21fc22a889506fe1cf4072872f11c121fe390887f0e5e1cf44478ab910be08646184c07955a) (q (ReplayFast.packedGroup 6 0x11b45b5857e81df03bc5158bdf065e0c0a3eac83917591ede3db871b061a2ad238fc30d0e3513061f18c7f0981138e55184f9124a1dd402244c1930e167a25acb5b0611111622e844488b707a40fb81e287cb086c2cc43dd936226dc55e42498492108a1e4c85f167a218a0d3c1a7155903a61e883cd155a206c1c480e9154d0e263538a6915450d5e37684c0867f11542a9838d070d093e4dc842a848f21ac215403f956200fc0cc8aa7155a069e40d80e882c30f241f2415b90722ab443b891914c223fc42c88630a12278c10f8a1f0c6e13220aacab1088e116c47141418eb21d5c5228869085503a6556892501a715145308c008113092c4ed403f879a091c01f83d103ba0f141e583cf109a0e240f789b300ea0424554808907960f34123803f154a14c41e881dd0f5a0f141e789b300ea042448387d481132094140830f145500fe0d3824707a20f3401f81e903c608140fc81f715461fb4556403f848e02240588567034e2aa455883cb078a0f3c1e883cd144e05543d681ef154a14c41ab803f081e04144448aa30c86154c193857f155a03740748028807f1eb4552853106ae034c554803f02820cfc5ef8278807f2a94298835701a6326c5548ab107121f4c25a8bdf09c62aec1728279059a00fc55683e30fb624943d48c1d154d05561238089016202b42b38ab107960f141e783d1079a078c084815501ba2d9c2bf88c108760f74223844b10c1055612383d1079a078c0848205011202b405883cb079e159c0d38aa915620f141c48aa50a62093c5ef828102b6112c27184b5059a15fc5568433117a24944d38161135205520adc3c507960dfa0aac77b0089022612383cd07a20f141e581a70ace241c0ad81e903c607dc55381f91546022455483cf1936313c17c82f1087609e422a803f154a14c40aa85a101ca037438f8b670eae23043d4881d058223d44798c3a91132ac40848105172a078c32188ef154a1eb41668455089e14c42cf859b10fe0b0464484fc8def390c2998e55171a195475d8ea71d963adc3568ec708d61c9453c828991ca18e20adc9070ace2aa4558824707960f141e783d1079a289c17c82f10876239c14084470896041406984b5154a20e455d85310566247c3ea885d10c61eb4551881d03c6056c460815501ba2d9a0d3cab1048e0f2c1e283cf07a20f34513819b034e0374552884d0ace2224556819b120e069c55280dd123a2aa455883cb078a0f3c1e68a2719360be45b382f111ce230414082790b0e2074144803f1072300437b885891132d9c05680010592230421d88e7088e112c08283dd10c222240f48b54911308140fc81f715462a9c37586ed0c7e32c421148619552138c5ef828087bb0f341e583cf07a20f741ff8aa3155a207453489c118522a9a271c0d309c521364d981dd021201d40a081ef067e1fee13c827d019e2f6219fcab1088e23bc0758386834f069c556424f8a622aa406a80d305020d5c19387ad02ab2bd40aa815909be268a0d3c3cd078a0f2c0cd8389048e2a943e9853115520f3c1e8833f193621341e283cb079a2a943e9833f0a62066c55483cf0ace02b405881a70f5a07bc0f4835701a6093c15380e905da2f7c08288e6849f0f2c1e283cf079a289c5538b650dd61bb4127892513821dec551840f1036136c3fd8422909b26cc0ee810900ea1eb40f7882504fa0a0401f83270c35209606984bc89c72f7c55d80cd06110e265588447071203ac47744bd97be2aec0668302849f2a9c2a284e3097a093a074c0d315620f2c1e783d1079a289c15384b5124a1f6c55d8107081e10141848aa30afe13e440d88bd01d229a442d82b113ca0b523edc925019a0acc184857f19022a8c27c881b10b512d62068af6854f2ac4223845d11dd069e1e283cb079a091c55287d3067e066c5548ab107a2078c08482a703ee1f6c3d2815501aa12d410280ad0ace2aa41e283cf050224944d481a68fb70f341e883cf078a0f2c55282a703ee04242b3853103362aa4558835701a612d41e783c50ace0f2c55287d3067e14c41ab83d1054e326c5548279007e0f8c2f281a68eef111c2258aba896b0bb43bb42a7840a02b40cd8aa70dd61bb46138ab709ea2a8c2118161000222f45b3424f954e138c25a8aa2834f081405680b1144e07fc0fb8aa3054e2a8c102819b07960f141e783d1079a27bc0d3892509f201141278628854f20940848ab107960f1415387db06fd209649284f90d6625cc31482d3049e1dea0d3c10915620a2c15383090afe22f40d3843d0fb7112c51547d388aa0dfa19fc3cd078a0f2c1238aa503360f3c1e88a270fb627b45388a75120e14c45548ab11936313c47e8c77119e0cfc4838aa90a62311c178827915ae00fc4d1859b0f5a078c0aa815b11121aa219fc9b303ba042403a87ad067e1f4c2cd47fb87960f1451387fb07960f141538a2a8ff7205443182b314551fe640c8be48fb7241c1e683c50796091c552853103360f3c1e887db10ee241c2b3891d107223fa3edc9b303ba042403a87ad0fab326c5548ab10aca186c19f87d398fe034c13c82ef0eef2f7c223843a85870b0c64689368edf319458e8bb48e9b319458e8b068e673234430473185862092256cc65163a252c256472d963a3194396472f858624e2342c2c30d09013e58e804e8e572c74632872a8e07) (ReplayFast.packedGroup 6 0x104440d82d900860b3415f82d30ab2156c2a985870e1d010e0fc8aae8047008c16682bf016a03342a987d30b0e0394048855910361c3a011c03f15420084333828d154a14c40ad8ab107960f141e783cd144e239c21d858708aa2abc627802300860e342ad8973128a18ec61540e190261c3a066caa10cce22942ad88cb119e1374533859b0b4a280450385fd0fda2af410287c3172902d65508667154a0f2c1e28a2708ee008c4e7845510960e1a021caa10a62010c26e859b105e0a2c02f4043954214c42ac855b0fbe21ec5548a79096a10ac18d8c5d1346136439d40239542199c55284770c2e273c194871a8043069c5538aa30822103c1ff828d154a14c40ad8ab1007e2a841e583c5079e0f441e68a27155a206c066832716a609e4140802b004210441468aa50a622ac401f8aa1078a0f3c51389ef13ce2764338862d14d613041e4886b0f5100861698aaf054e010401089d7139e008c43a892510c5008e2ac8ab1059a2abc193828104f224344858aad10362a9c01184350b0e11941bf83870f26267c49180e5028e112418a89b9136e1b82011caa7054e2aa45568ab111de112c4928a0b094a0ac4159849f01da02d2010c2cd155e2aa4193802b050209e45508b53155a2a9c55186910d260394070837f016615fc49284350896008c0198021097a13040fe8185048a2b342ac80ed094a10a424f8042819b0a345518411155a206c5538aa50a622ac401f83cb079a289c5578c4f03f20b340668ab1007e2a841e283cf079a19c429b8a6b05da2f5a066c2d305b2156c2ac8553124a119205ac20b0359010e0dc898280830c9c4ed8ae5061202d401180cd067a0104021834685b32a8426e84df0b4a275c125888e85a72a94298803f15420f2c1e283cd144e185c16d84550aa60e1c2c389bb1696267c16c89cf0d2d07e61e683cb054e056c627828d08222ab440d8aa50a622ac401f8aa1079e289c473843b0b0e115422582d31036103c5528531007e2a841e283cf07a20f3451389e70ce219cc33682d503f215442f3855a85a70b6c1c6855b0ab21f7c1c8887b10f22a9429884d914ca154439d84fd05a630aa1c8c59b0b4a20bc3728c01050a10ac1d3839d133e2794431438d95420f3c1e684dd09be166c2d289d7105e092c10d86e50b610b6e5528aa10c2e0b5438d89cf17c10a365528531156200fc55083cb078a0f3c1e883cd080e1024551828d155e0cfc6278ba301ca185c309888b07660e441c688bd11ce15fc166842d155a0b6c4de8327124a108c3bd82810dea2aa2146c03f154210245518667080e2a9455883cb078a0f3c1e68aa708c611b44778553059a2c8c55682db064e0a041468a6710ea275c4e9428d807e2a942048aa31542199c1e783c502b60f34553846d15620f2c2318553059a23bc5918aad05b60c9c5a981af005609e4486890b155e101c29883d1030e275c5008559098a10ac22483b1111603945b8871b0a5e0a3455e89230b191bd640a8c4a898b203c53441af95421b0430b8698830f2aa4193802b050209e45508b5315622a9c23188ef155e112c153846d155a2c8c166855308122a8c20283fb08ee1a4c30a855901ca12e444587db07220ec44928023089212f454e81b9035e061a16dc03f154210245518667080e2a9429883c5079e0f441e682c1114a1bd446588cf15022a845518667154a11dc30b871b0d320b6c3af8b53098a285c17682050f86076a540c55b09ba299c2d289d70496274a3b4caad11a21da24b9c87b0cca154237dc6fb12e529e655482cd014212d2516ca591579212e31a89bb0259186618d8b9689bf28b4550415b807e2a840ad87a51549056e0ad88771559056e01f8aa10c32137c0cd8aa50a620f141e5887f1096056a516c4dd151616920adc759120e056c5518aa10cce2ab448388391232307447f842b13aa299a4f6ca7b0f761e420adc3cb078a0f3c1e883cd144e2b1c208815a89bf00fc55084df0f4a2a9226fc4df10ee2ab23fdc2051729137e01f8aa1154a2abc26f8aa30cce20e448383cb078a0f3c1e68aad1232313c53c89d511fd1ed63da87c9142d137e30c890707960f141e783d1079a289c563841102b507e62d284c109be2e540fc87fa82b72ab440d815a8c3300fc5508619155a2ac451683cd07962a9c0cc8c59155e20e45528a81154600fc4f68907078a0f3c6278a7913aa247447f4ab5815a188a53cc531120e2a8453384770ab611543e9843b01ca0bbc53c4a81954e0664483803f15420f141e783d1079a1a9c53589a305e22d4a53ccb530c29299e55086c509ba1a4a4f6c9ed175928b61678aac945724ec2a346a599b21a9455142218442167a50fc32f061e0c0a4f1c65309f22ada4edc327120e0c024e0c4ab11cd261e483859a8fe3206c3f849738a861282352c7030d490e2640d858717ca265455382d30ef60e224a5c4f708f524e61938907060524de0fb81e69257069c55346f78eba10a2352c64d0d4a1dba36bc92900110b3e43b82ce8d9f059c564416d9be2379c0b68df9049a1bbc71b86f687170e2c1e440fd8d9e1b5c215403f807e2aba03dc0fd00f523d63e08ca48983130455448f38f522b8427688e596921782444c91d11fd1bde72385dd1cb238cc37b44e38ef6138a434cd3f1a9121863d4859e909b298426447ed8436091435b47db9562))) (q (q (ReplayFast.packedGroup 6 0x223629d88c68f631ea447287b090ff2abc227854b179d0e264a6838890d71f3c36b484997722c22417c8d1114d193632688009053095c3cd40e982ea03a2412c201033226ca408cd150cad203627986b28ff3121c3fc47d38ef61f4a3ffc8390fa51fe60cc8c708fc7298440c894317c91f6e2a0864e8fa7206c534475d954e29842a287c70c7e1d22251c4a308711cce5fb84388bbb383c2ee473181ba054a37bcba511551bd633d89ec8ddf0efc6a446e1965a2afa360c7a90fce168229ac5350a0a295c620469b923e26fa339c64d000a31cc0c6466d955e0e1c5778380805b02a401643f188aa113c3b941f587e2112c0fa431f840e079a0fac31f03ea2362062c10d1901030e06180c48cd311542278cbc89431284211466598062a921dfc8511a590ef67618ec50d420efc1de87fe871720441c5899e8bfb2e940ee43cd879a17f43f246599a7e35040dfc1bf0ded0b4e08682d28c732ac40cc84870c8517c66968d49182e17c430f41c19a7e350430f81c1037e20fa318cd3f1a8207040df85488c5b31fc2cd462383d2079a310cbb9189d0df64458b2906f918565dc87f48c17280c59942479c06381460c82468bfb11c440b8b2e8be329bc32645e189de2d1a2ecc9af15ad0886110859a898314c42f487a1098116c629a85050be231022ccc5dd10521bba257c0a3095d0e2e1e1838a8b1b3584283455d955200ec068453f99ee10e228fc117187d138e5b381dc89bf14a425a44c59c1a177225ec7e90c9912d6376853e84a70a94129443593ee2d8c4fd44078c9a3482202c64d10090fee334888d0c710f4641189030e610f3e55184710fc50f3641b8aa30ef618ec5f643cb9c1a1774719426f8bca09bc2f040fd99da33bc0c6844901f90f264a08aa0878b357427443b38c9a348469a4391955200e4155827c818b031455d427f95520a04569827e871f1964270438d950e2f0a1c4ca0d0e650d1e1de83bf08510cfe6078aa285b715cc21184f508f50b6630786310c150b4e0ce8c80856718dc4dd89968563185c05f428d8c7619aa145ca5114962af2128c4230417150447d41878b76170402141659546138c27c8925181104264118730820f296c5024103854e2aba077c6eb0dda108a074c15f155a156429d869e81a32aa418d827881930c0c34d8bf2816b1dec26d403f95620afc62940218042158c01f40759a7e1d746a040458c7617d201fcaad0042159405a840507f62a9429880210ace0f3401f8aa107a22ac431083cb078a0f3c02282cd04a221e4631830101922abc28f884908aa112c55d8103033601cc27e838f0c2623045234045807e2a8405a84091546199c5528531156218841e583c5144e01140cd819910fe2a9c3ac80d1153a27fc5e084f101d1011605a83cd079e0f141e5803f0042159c55083d1156218842048aa3155e10141fd8aa50a62076c0ee833f00ea01144f18ba301ca0dfc22580ef155101160108567079a0f440ed8205078a0f2c5588aa5079e00fc5508621016a1024551833f155e313c33384070a62289c55386230d52011436286c113ae061c2ad410383b601d40ee40e996b21ada068c925183902d61e68021156202d455183d10ace1a9c0d38aa6816b2ab455880b50336066401440b5879a0f141e58ab1016a0b341e883cf007e00842b3825110ee0c0463181070a3e032455285311542188451381db03ba239c03a81031576269406880e900e627941c440b5955a2ac405a819b033200a205ac0210aca00842b383cd07a2076c0b2803f15422ac43108aa50a620f2c05a8aaf0cce04242a98587041504261e680210ace0f440ed81dd00ea0f2c1e68c4f021208145528531156200842b3803f15420f141e78a270416298c477844708960a2c1938281104a2aa2020c81300810a2e2ad82c102be02ca12fc6e508c909163e18008841715842af8aad040a289c39d820b1546199c63580b311a2139c38785c1103215743f3420b83fe24aa0fec2450b31011655184f9169a24940fe855f008907f629d85d883f32a843238a8c837313742f383e282b7203454a4147929a1a1451540cd955a249460840b389862a8c21584ed112d008601f8aa100421e945524073870e222c22a8ca6804300840d38aa6808326e44cb4021804206645584023902221ac42d4021807e2a84010828d154a2ab401183670082019e09c8664808329842a889bd08461cec3fc4023955a00fc55080210cce2a940ad8ab107960f141e783cd154e008c193890b16a609e414081af00820b3440d81b90ab2019c2a987d3149611940728b711246285c30a4067807e00845538023078a0f3c1938281079a056c1468aa1154a199c5a983cb155a206c0dc8ab100820b340d7802b121a242c2988147086a07e440d8293007e2a8433383cf078a2d4c0d783cb14b6296432386930d32275c50b80e5111602cc0fe84490ec217dc21487dd00ce01cc06641fd995a131421541f9955a206c2ac89251185051e5508667079e0f1413c8ab107960f34477837f0f26161c0728147089213f430a8a9d139e097a0dccaa10cce299c4eb8cac819b08140d940438ab21292020c32700560a0413c8aa116a6239c25a81050081008e556803f15420084333828d154a14c455883cb078a0f441e68a2700462ab401f8aa10042199c1468aa50a622ac41e583cd144e) (ReplayFast.packedGroup 6 0x31ee3d4842b0a76177a63bc22b05ad2be6245826b196527d6555831700e20b5a0c2c179030a12ca05aca27016927ce4f989f482d72be40b54bff955a298429e8c0087832ffc399424180e201aa111c24104450dee1bd83c110b529165538a450dd225a22cec3e30b461674253832705ad12f666c8aa31542331444c84bc91bb122421d46ff928a28a437f48d791ae237455e4c738146291a638ca3718b5180e55784290466180a32ace570ca931be48e85f2883b017c20e4c4398862aba316caa905ae09e4253862c8f27016c3c94c67954e1ef43a445858b4e1612303c607156127ce5bf89f298cb1eb40f6859a98bf107c3028bcb96be2f2a5ffc81f1546336c6718bfe94db347c5a18d3b14d9314e07c863f0359312e29889070b3d311648c883910362162377c6e5123a0c1216dc77b05b51456282881f19c614fc69085150dde2a925f5cecb0bdf1c8c2f74a9395ae2faa1dfc72b077d195e696865687bb0f7476149c3866e0cbc2934917868e270a2f7c6ad122e0a245eb850a831b2ab448e85ee830733b4677818d154222645518a93030530fe5b38197185921ce556881b10e530ee40d892510b12bce1f38af2986f04641f383d6985309ac61449bd8af626f2303c4630c0d30a66148ab093fb285c3bd8a2713f930c637383bc8edb1f043b64c2b864e2b92444c87711110dfe143805e80d301a41bf4c29955e0d6c208848302520f5c1ef8aa888ff0cc4230847e984b08fc1d545878b0e2ab25ecc57f17b126f63de89bc984315ec6494c198d0a24ea56dc2a900bd0a8e56d82a2982f02741804c11953a1afa069c0d315590386556855901c210aa607c6e50611293e52781e698132a9430b8697061a02fa5a3c617168d23563ce88d4980f04a424583d68307060c21440e781b6039c49741b7836e2bda434c0bf0d2e28644344bd38de22f4a602c0f90e8d09462a8825098071b742d343b7876e10c2104caa704122f825ffc4b117f72bf429f4bf78a8a15644098a6111912fb6198830289af135c2114be58a8214225f0caa708c603dc0d64b57954e118c5ab4b9f973e0f12258c7fd0a7e12c421c44a98f7a12a24d8c9b11d852f661998cae9647345468f8b2315492f5e2448ab096572cac5524bc99a92141a5e1c3f3155d2f064a389f096bb267c5ae899a8f171e2c3c789f090cf1414433496992d22a9a5dbce1104992ed60f788d8975b069c55349779016214455248678ffa14fa3a5c977069a301224ec49d15450fd629e874a814b068c05289b280c301841fa414190ce05025d0c333015a20aa5cbc31b15c91dc60af87709717068c0d084ab165a23025bdcd1f17412dc640a8a688bdf15142f74b69995215fa3e4c91b14be1f240044501876a30f2235c46b0a011cf62f78b690e792d963cc8caa96972d2c5524b63833a30fa5adc45516112d6625584ae96a7206c4928b2e877f20241df84e891e7058c479431f812a0c7a5a6cb670d4d1e563ca859e901b2a8c3e0880c80d7067c0354b4b8a621e64172482f8a5a20ba524caa30c7e292435d83a108552d2625581ed03cd2d1e37489ff017d2cae298879917452c8e40086ee90d30c342ac451b8c7e2aca285c50b0a351fb631a89968be317c443446cb8fda10aa1d0c6cb0d9a2af21cdc3a10736239a58ecb2b08752c4e12b8bb6961b00b416284aa960f00c42c0431f83da043c18f4af583e61fa2578ce110b1d2bbe15f831315c917f616482cb16ce17f2576c57f0a052b860878b1295a71ba46114ab789f21f1c55b4acd9c923962564cced031e33ba2abc19f0aad19ce46888c48aaf2a9c10485568be334b455385f10ce6305a37dc5690df52a562bf882a8e272aac3898cb4863b241c18e492f802e004c5fd492d827a04e465c42d9928a1bc416c4517925a145a25dc4bb0a2d1cbe496892e8a2712ec497446b88d6144a285c46b0a150936126872e951b093471c458f849a38da268c4d10b1d026604c858e8a0f358c283443999f210e241ac83515512a2e5ff8aaa94af025452b45198cda1462310c6211561240e4818ab0948329045584a8197ba2bb24b3c19b12cd019e09d806694f3066463743c782720f1a537cc531561278e2318c2a938f30dc551488182722c32354c139138d14960ff86a889bf1eac4f144739102137a169c36305a507d623981f486af14941ab460d8f9e319a09fc13f02761cea18ac3150c192046622837c805b046c01644e1902213821bec37d155d1bde0cc86f686a3234c1a84a5783da1bda523c2bf062e27a21eec3dd1d891d1e55385450e8d08f611e88c09457260c088c263022118f631e884c941b06740cf8b2c856f00e415b4a05825a267c53187449407071c42c46578cae13820dac1b1036a03e4615430784ae0c6c1838b25012d04460888ca2936326c476249ed8b4e12924f1c90d0e39276653d883913e1260e165898293a71eec4dec6e90f2118be0d680590365091652d8244863b0c743178938930715fc5dc82d2883b107413e46ef8dde317a12fc82b04be190a4b9ce3f1c85022604489d30452168a4a0caa30f820592479c16711e524ae15f84c68e5b18ec61044e98e5a13a2489c199040220b2481c44f0a962c2247dc9130e7d1bae553863d0dd61d2a472c73f133d231e5dc843a912f246450540b5903602d22b5c56b0ade108a447c2130845)) (q (ReplayFast.packedGroup 6 0x2b462a86e3155a063c7308e3f1bba3104282845b103e02646928d1514da2c843a68b230a0e2e4405884e90016249c3978aa5160a1e740dc81cf00b207640ea8aa503ae15f40518ab1155a313c7158efd031e39844238e3f154237746208505198a116c40f80991a4a34545368b21015a31543a68b230a0e2e4405884e90016249c397853101b6336c5518ea30f3a06e43de87791a5a174c0c18eb30e3e05d436f8a530d420e3c16185db00fd1c7e0ec81d50afa028c5588aad189e13a4550879d03721c7c22a8b5b19520b34066405980b23b4c4e789d7139227541eb8c29187625ac01084f50de208ec45985510c4901666278e2b1dfa211c55285311d463774582879d0afa24944d486a105861c9c75981df00b215fa393cc4f1c563bf42988ea31bba19c42e988d51d66275439346e39882141422d8b210e9a2c8c55285311a2a281c500879d03720efc0c18cef0dc634b43438c930dd20f8c53b85eb0cc91c9e76982c28e3f028c2be8aa9155a02b40588aa50a622a843ce81b90fde1daa2edcc291da513a6550857d05462a945038a01154e324c53b80ad155a2a9c2a286e90f7a25a4522875b122a2a4a06dc1d703b2075455880b1154a14c406d84e9155a174c3ae44e983b215f40ea80a315520a8c55087c10ce2036c3b689d51da62a945b28e6113a229dc6278e2b1bba3104282881f0132331422d8d25164202b462a874d1a4220c4591850717223bf42988d150016249c3978ea3140e28043ce81b91d662ab471f88470eba2d4c27486a1058613e461389251a5a176c4028ad70fae20222e9c4630a06154c2bf8b8906d1036e0518aa50a622aa455087c10ce21e2437486f10de62a9c55680db154a1bcc378877a81b72bfc211855114521f4c39d89f109d2056c61480b280b32a943748aa701b6118c0ef836901ea154c47782ed01ca0de40d981ad0e3600ac56e8059107d15563788945008913a63ce857d0bca02842e980af01620754574862115562ac45dc825703ae028c224896d0a92036c5b3857f0fea0a1c184418f8afa29ec43b818e83071d3468a88050a0a116c5918aa5101213a403a861f000a060a151c0a315421e742be82a303b22ac40ea8aa90ce206e405880ad154a15542198aa10f3a2a9433881b9189e1c9c22a871f0ed62ab2393caa5154219c43ce843b11de2ab41668a63124a082c0668523125e185c40a87890ef212cc38784df13021c9a2aac55508aa113c38f87ef0ed62ab23f7cbd315491dae105852310f2156425c823b06921fcc6098ca50f021fba38fcaa51542185c38f84b28e4f17ec6014555816207540ec8ab10afe10ea151c5311549099e2988aa4829f136463f814e831f241c48e883911fd054655187c10c8e1aea06fc637054503665548ab103aa076421d844f15562a94298879917e215f45c0844b08aa190c06f8aa103ae072c63f8c95029e05440728b2b09fa2a9c3bc878508c22d9c00088b304ce071c06780d91576149c0c7855481b7036c64f45d38ba62b4c4b846cb98361b2a171c2e3061a1c9a272ccef19da34fc6a080750ed61392658c1f103cd32b603a8cac97d73aec4a78bea84cf14c420e41218242099c55f4caf94c6190a4aac2bf12a932b6428861f154e000c63a842898cf2a8c27686c50aa911fe101840d08fd1fb64dd87ec8ff7319c3fd87488053066c0cc802899532ac45318a6111de066455345b1813213445be881f19b216c46624a3594c2206c4cb409f813e00cc51a4171954605c456a817298df2ab42a28a6118dd27ee4fd84d31952210c4f949fb928621044fd4ca989a61cec6264ca787be28a43474ca3816a1cec5bd4bed84ae2fb264ec6710cce047c6168aa296f7289c3bd89f691b306645528d1516f51cf60f888d88d1f0fcc582868f15411a562118815141d077e0cd85028237046c0ef416d8e7a2ab20a3caa314620cfa080caa10cce2a7434a408b811603fc0808aba80ff37c46fe8933028e05b2037c06f00fe22ea64dc261180d323655884ab1639322e1ff840f157532261b6857e990b107c1af889c8c0f2ac422783550c0d31de15f8aaa981308143e381b297e72d7c3534bcb960a27cc1ef8aae96d7289c4f84b2584ae2ea2464c2dd0855190629e864111912c765588b1d087d2c0e5558571120e1e642988c77114117e655184f9146e17e2569c5a30edf31fc55444bd8a0a12f23a6c74d0ede2a82531ca63155929fe5f98a3d847609e24bac42309e625d2389c7ad0f320772268c4d119da02645be8cc7198a2c0c67745859562122453f44cb955231fc265454f8b0a2aaa28ac7190e2508d611a8aae877f0efc55244e98a1a13a20dac54f03690b6e24d82da8a1b143428a4a3580222f2a497cc09154117f659285fc816b04e405a40e7801e039a417c82f1555091651a82448df71ef4569465b801e24ba210ca2708410da61b4819d16d50b1e558865b11cd0906163824084470954111426d84da28f2258c87b0df5082e43d820a88b712c4399401f8332116a00dc48304c22bba00cc01b0032060a00ec01f003a060a3cac5e90f29320e0cb8a3e990318e455746a5955200e43524c77844232f25c2c64711b52a6663b8aaa8b0f066c2c388e691732ab45308a988d4b0aac4b844bd8d4a12f2447caa703fe2e12168c2d1111d08d61a382350851177e45a88b90bbd) (ReplayFast.packedGroup 6 0x1cec6508ca9052102ee4738b7d198a07b405d800d00221bdc55840bb91ce2df46628aa314a607cc62a8bd70f021e3405d825704ba2a5c52b842f19321b3c3448aad0c7624b205dc1ed17ae028c05d811714f6160455840bb92262ac2035ca9901462f5c54a8a7b04822aac5588aad124a0c6c414806b024615fc321881b0b2e21ca035ca9901462f5c54a8a7b04822aac558831b10521e2445580bb06860b2c035434384ca2204556820b0a6224945588bb9165a10cc4ae85230aa22e2439d881b0c4a165c44a8342953300cc09380ab84c602aa120cab1048224ac1318620952b06645584a9392fe2ac2529cbd708b60664558493183e6207a440c4f511011b5e6628b7c88b7207c22d88e71262331229cca7b01460c6c5eb878f14621eec62a84f910522ab449285e30a720dec2f3842b0c661b5a36ccaa71a56214436c41d580ea006437381d4948b298c2a94a2194f630823acc75901b12766119805e9393002c4938d151a4525de05a877b0e57289c39d89f08ceb08ec3ef4359954619d455187c10bf103ce07983588caf1cac32b4425884a2ab20b6c8d1050a05b23c9c125027d0f9641b8624867f08641f24291843e0a4219dcaa3146e0cfc261842a841b2abc5548aab046e0afc3c94189841a0cec0c4465792ee195a4e0c48718e50c365528aa10f2e185c05f830d0d3126865ed805e93370b642114119823232123eec79f0fb9119e233846e8f471e8c3ee4711955a21e43884999807a00ec348498f8a8a2474284498793822ac2411c4f30f8226aa10fc21f10b116662cc84c4898f03e407980f1109a2a9a15ec839110e0afc5d988fe8027004c00682bd098d177626285dd191e208a294c4a70a5230d454c49818cea308a03bc05b00ee0b5a4b6ca87131e10aa4b4c41f006a317a4abc74315592556130848307ad250612c8129029d168656c85a082af055c554448d8f5a1e5c0f0446b8a1612342354935838a2b72499c2cd087524562a0873a82d705ac25b4783971a2faa3b9caa708c61e0a2cacaab0ee600822c5c58b198e1e94552458b88b607cc2828c55188216542c58ab1122a2a842518aa50f321fe455385e3155924b616d877b16e124563d28aa48bc713e43e385e28ee708ec3b940978636095c04b48438cfa210c2bc437190720dc2473caa319b222643e248d98ae2261a46acb5f185922f611d80d0915f0c9c4f441fb83f6188a25ec4bd100903b60768aa2913b206450745cf903628dc60a444d955a206c5c343f783de11d41fb844c8b2f172c2e78596911b2ac421d894706b62daa42ec933126a323c6fe483f9a2a29b241ac81b18e11fa628287e88bc7151449285e2901f044454a437b955a203c1bd88590e160b343f54651857e1942404c17f0d7d17c62f883c48d37355446c83c486e31a6c518837110b91f5e43b8baa8f8b338c29f476d965a0c6c60b476b91b2141a3adc48515f20b245ec464995461ee4324474783322b82393c1f704062aea308c9250c22094238fcaab10ee1c32371c99916fe265a36ccd391a9911663dc87cf1579115e22c84568da733b467786d30db22af236bc66318211b3e51881ce8d9b18d451086cd0d7d187e0af861e8b4b14c42d246a384ca0964597461f82c61b3a300ca29134105de5138839086903b6076817702e10fa61f48aa28a5b1e74296421f843e218a2edc545123a1802296c671195513a648e88b8898310ac4ff853d0ea5106e487849b16c910465518053154603cc1f4c417096d0c26551863510190bde4428be4858f1ef454f42c39562118c163423d95da2ac2113c22704790abe4928a0a854712c412440d98a5a03620c4c41b08dd06160c285271576062425942679a2a0efa0ecca5b0f8a289436b4057955e00960128ab106c20d8c5b3404995562aa411b8b29106a015c02482d683af289c4ec41d598ea20fc30f40598cf628a44f8402595520164012826503b2075c0ea857d015e02b417b825704c22cb4627843b11ce10cc5558455154a298c1338aad1282082c15187890dd22a9c0628aa1144e148c4a18b6085472e2445e895d1809073e5e88aa283970f7c563405980b22aac0ec81d5189d063e55483250076255a0a7c3df08220f5a09fc3df00420f5a06cc5e511a2223202ccaa503b201640a781d5155a2ac413381cb0162075c3cc81cf0afe2d6c32180d90de204fc27e82af13c503660a781d903aa02c455881d700b2072c55681cf0afe2d9c000820b01461e640c782670afa108c05a8aa907e61fd4116841d050e0c245f880d909b2186a0e7c20b08662d8c169889d154603e4514892d04a21cec35141cb829e02b405881d900b22ac405181d703aa15f4531895504ce239c4778aad154a0b342bf898308aa082c3cc8b63113a2a8c07c87c10cf628a44798b6d14b6296449686bb0e762aa44cd8c0b07e60fa4457855b1146242c486823b09822af20c1c4550fbd053e5538aad14c2028c55287990a622ac402c81d9154e2ab40c18455174603942a2820b031e1ba405881d703aa15f40e5874701f20abc44e8b670afe00042118aa907e61fd40a7881d170230041938c0e830707640ea8183154e1ba405881d903ae07543a380f9113a15fc21d418394c623ba06dc1c302ce07145568a6101c101fe6238aa880b315f40518aa1198a075c0ec81d515620a8c06d8aa319b6))))) (q (q (q (ReplayFast.packedGroup 6 0x86627d8aa906b609841ef8955004209d433885630f7a015c55482610a620d6c102879909f62a9c0cc81e7054e086426688b70b5e2b4a10ccaad00ae0b3455482610396206c1ad83df12aa008411b823b0a620ffc2078a270d6208143cc84fb0afe244407880e506f22e240b980bf195202345ef83030dca230c46688691122273c10c8ca112f10bfe2be8b6f0242330213acaad047608b411b853105fe1b9402b89db060209d445b84ab130e10ec439845507e222b43ef4a9990f20dea54bcaaf06b62aa41ef82cf14d3098446441ab835634b24dfc407137d255e4ab88be8f0f127c3c3421b843629a2332c90b0cc92a5616c842a85ff009417f458b813a2c1a29ac5350b15169668a89dd0b492a4e6968d35154e2f2428381d5151b345420245a58e5207545f74219843608642d248d9807631fc46c45ef929a2bc42f74a7986c6310a534c2190b450d361a688e094af2aac11b844f05bd294e10d8c8687532aac11b844f05ad0e8e1d183a902d5288e1328a2713e127d602b8d5493b32abc5dc8386857b2e7415e49c98f822bea0b4c13b027a05a2137c2c104de10aa3ecc2bf06262c4a03ac10918ea01d43ec403f890600fa2f7ce47171e17ba4dfcd350e511e0e723893d1cb2151c2998782932f08dc141498f855a25c24c0c817043d25d663380e092db289c62245a58f3216924b3c44f1611053e1ad814e926b108c24d8b388013289452d8008925b11d46584913890e1cca464caa9155e2aac22783130419035e007896501ad224e5568925117120866f38820910308143de81da90bb098418d885c90cf2d3c09f46f58dea2ab242ec483182d1a5620b869490a329d45128a5c83cb079458081e0848313e41208afa903f0f9c4aa47d98fb22aa240acaa90852152401b480d8872239c6634037863600da2d8ccd90b61162e578858b191e37e2402c09f083d200655482a513b11ff65548af704f91fb626e861a8f9b2a8c3e0866301651e3610287c103b51dd6242835b07ad1dce0cc8ab0892f0394557844f092d1d36119827e849f265c3f6824e8977251c1aa863c887312ec29f843914461fa23a5caad0a8a0e12399c0ad040e076a0b5c16b15451ca668a8aa517de0f144288d2d08091c5e55083f30e951bee3218aae8def2abc12b82630afe2cb450686d90dee069c37d46f784ae2a8c37b8aac8df707fc2438a27085e0994556881b124a32bc10f8c01093e2f8405a853b0e7628144ca838b11911bde1328b528deb246414846d9955608dc22789f48daf298c231899e8d9f139c05946cb88ba118457b4037806e25c234acaa300a6081c032468f98aa2c8438146798a7e2bf40f94673880a2bf4282465f955a14ec339462b833a1dca2f1caa30cf220320b4cb6f0f3a05a22edc8931539113628a8b42870b2ab44928c00828305044ff4381955a221422640c7870a2c541c0406998fa01a406345d39bba2aa4578858b166637e400e8c751bca101c5cf41f383e614fc21c8a2315e916c64988ce30872239c6638af48b2f2a84662889910cd02560058515124e2d0c04a458f92da2a8a027c931009d162e709858e8ae7384c546424d9c26093229ccbc710b914d65e38dfe8a472e4442e45079a96141a1e2cd4b078913462688d228a3b134469240998132348a28ac0991a49002e04c800a8a1b1d3440045058e9a2012274c74d1a4112ee28287fc8947141440f41f383e61ff220dc6e90835099e286826688b71c5c28a43f78de226020a7c259029d072e1a981ca87cb2c0c55243c1868a1a521dfc57312e90e5628683be82db05b4556437b92860f92049c98f1559023e049808f072a0e1a1a7c5db1559096e2748aac813f096c04f410d87be1a3a079c10d01e50d2e43d851c86470c8c1fb42f7955a247417b41d994ee076205ac13b0169039e09180e68693058c49a4343973213a2120c7750d9502ee6ee806a812b163425d406b80d62a846638b7d0132090455280bb0a263554397806b198e2df404c8aa10dd234546918a6d0db2128c39981f318aa13e404a858b0ac628c433d8b410dea2ac45eb809712fe2ab460d89250bc60dec3d44241954e34b44e4872f154a09046638b7d013234546914241968634e42518d4d09ca14fc6718cd912fe2ac205dc06b198e2df404c800b124e3454691406b80d6026440f84d119b22df46628cdb154a0d0c12086630df602ec55843438b622ac2120c1f3091e14d45498aa70a722ac2035c00b1a2a348c49385130e5e355453682411aaa01ac552424184822ac218fc83d11010906120867106860f042438aa71a5a066469c8aa51a9a35040ea853f063e158c3388b4100ce1bcc378870911661f343bd8947069e0d2c1a48aaf155a313c5348acf012d0c7e5518cdb063e1b5c67143c1890e09841208aad078219c41a143c1954e34b453c8d39154a33146a68b7d03aa239c29f85630cbe04a46718cdb1682019c37986f111661dec40a83c106b62aba1e0c9bf029e2aba1a1c6fb1549090633884870f3a31542b1865f12ce07cc22d83c1154e34ac59a862b1a721ca46a08d4c817725fc553406b97ae028c36c8a5303e6315405d8a5303e631545eb87890f3a028c18d8a95156229ec4148aad124a2abc1208aab0a62082c54c806b06021604166843302460d8c4ae85230ef6174c0728b89027a2f9c05f8455144e) (q (ReplayFast.packedGroup 6 0x1322050c4e915fa101a024c0a11036289c0418aab0f32009455381991552015c0ff8177016a2cf4277873b155e01244bf8aa102660b2c16482cd16be0af43bd83ff0c4a056c11d8ca51942185c05f816104c20d12099c81b144e32bc3f5899f09920b740eb40498f320094553819901062aac0ff8177014202d4277873b167a26a45578ea30d42015c298823505960b245af82cd154e020c5558c4109f2336c59e8b2118aa289c77e85311c5601247308ddd15521e64099826504c2098c769843513062a8466283428267012473080831556211c7158c551262002c27c8cdb19c619e428a89271bba11343978b210e0604cc2918685154e38fc49d8547059a13bc59e8efd15523acc01284fb04322a8466282bd0ef60ffc312815b0476329436f8267098e391c72c8533171a0e241a28ed2846b206c5138caf070a267c26485a905ba167c11a81d6868b0d6c09f42bd9036289c37882d90bea3294066855912fa2814212423584ca276a0bbcaaf154e02840418aab0f320664298881b144e17542e580b509de0e1439d8caf059a12942ac82d90ef60ffc312889505a902865138aa901062aac5578c2910a60af427a873b086a13e466d8855004a187c4d486a1164231547698799154e06647518efd0a6238ac0248e611bba015c05082cb05920b345af81771542331411a8342814332bc05043439262002c67186790a2a249c226872f1c7e211c7598c410e0604cc29186851276151c1c48b8d0a66396472384c704ce33bc44f86870d7a129215ecaa901062aac0248333060e1e6412b853100ae0c742d9859e806f2aa412b82ab006d08e61368982846b07fc0f38aa904ae0c6c496809f017a07ac5f68bb912e20a9c57b417785a625a2099c931089a08545478aa1198a13a454940a184ae14c43cc883b00ae086c4f4882b13b60284372859f170216a40e38c01102620644cd842a81072ac404180491552121c11a4083955a2ac409986f30ad2015c5548049057e121c0bb892b105609943728a271036218c10f8083155d04ce558848702662aa4024823582ee289c15f8313155a206c02b8925125630bc12e8263043e282c2558aaf155a298440d8a27089e2f3c5ae884d05ba0f0c2158bff0a7a255c52b41338ac62ac42438133155d05863c2878913e104ce55682bf0266113c378877b02c1075e1c58ca482c3066c3c28789111904ce0eb881b144e0afc5548313124a015c3f0821f10c62abc041caa90092009402b82bf06261f842a68aa7033207fc40d8a2709f6113c6578bcf0992267c21a80f90d5e0b741e18b05194a10ac22481330a560f0c15f83130f32015c3f08a270a9a2a9c0cc844f179e10d411b892b04c625ac5038c4f0ba229dc1b186f7010606d459f849511c20fb4345859d0bee0582099caa1021e1da444d8173026605ec11a41d7955201240bbc257090e015c4954049809205dc4878aac82ef009402486b10dd22d94109849b016f2ab440c8342809302dc5588487156229ec2b882bd154e2aa4024842f02ee098c2e88aae82ef01240eb867115422ac45538199085e2abc554831312c6188205bcaab059e2ab2024c049059e2ab2024c1d704260094358873b155219c4550883917862ac453d8571057a1e64024826104ae05dc556891917320f0450588ff073a0f5448482388093108c40b8001155220e45138bc3154e2aa41898ab1155e23242278237031e258c05b80490c5a09fc4b28453061623a44768643051e298c14842758a6223620ebca7b0f3200942b887910de21bcc5588aad068a09d455582bf090e075a3afc6db0bd21d7c3d14779816e2aaa3b4c1ff00ae079a395c9431165085620382148d631bc43408b64868b24641a287d6882b105451645739a6a0752012c7790049020615f844f0101131626285728ba32ac42278848804b009455845c984c2288a2d7c399187902de5548313046e083452b8bfd016e09fa012c4870049120e5cb84828afb283437d42159a5a34d45468506841b08dc227805a804b1ef401241d795562aa41898a7b155e113c0eb8bcf14662aa44a38945041a1dec5e54025842a2aac55480250afa17243be85ae8b931e044a3877d1446015c49545af8afa251c01281d68b4b2014038caab064a01c41d4457d954e2abc10a8aab089e0afc58441d597de07543944019803230c229acd2d0b4a2a9a263cde50a69120e615859a842b1ef427d8aad1552085440d8aa7155e2d442d785d10b9213bc1c28483059a260c25282630062156445088911695120e0cc8cae84332afc4c142158f022ab43bf84ef0906085441b884f098e0b342e4825104321292263c26500ae1fac4ed85af1141120e5508aad0ce2009427a820b0e550ffe27a825085ff156421584650aa62b2a172c6f70b01009624187810049086616c8558804b04a413a821915422aa455782e505fe13ec012812085ff260c3de8aa685cb2ab45548aaf04322a84167826106b604fc11d822d046e158c17f82610a620d6c3cc82d316b62174172821b0ab21f7c01289da85ff1ef45534275955e0d6c55483df14d108665548aaf06b60f7c55682050f3213ec54b826112aa072c4648a27004214c411d822d10362a6413a82cd0596086417f8057024212ac5a489830afe046410d8aa701f2131c3d787bf14c21da45cd8a35139e303421584df11f5) (ReplayFast.packedGroup 6 0x34370403180622ab214fc6f30b650a563288ab0841b0834555402f805e2a9213bc7bf053d08fe29a8aa4843b1a54551419d8f820fda0c7c56d0ae500fe01f8ab0818f031c55741258c562a9a06bc0bb0a19027e006809e81a3123c47c40bb887213a2011c023156102de5828998813b0d4c204839a8047121c0114031924a21ca011c65d004625fc550402380462aa401882cb059202742198804813b2ab4557818f004630a4554831b04ae19c41058925144e206c3bd809d12862a645bd823b160a017c156800510c90276105877b124a2aa416d83ff007a263c432403180462aa412b883a8047063c556865d04162abc492881b15520c6c018836306c21bdc04e8277016e00340198b3110fa197c0118b5f116d00c65568aaf031e1974554831b10362494105821d10fa0b2c32f8295017600ec2128031004625c205dc18f0cba2abc556821d10fa249440d865f052a2aa418d8125041602ec1ef80d115522abc1ef82c90636289c55680b50ce21e5c4f589d5187613ec266857f0866035c12880e51532266451e40d181a210cc2bf8b310046133205dc18f0cba2abc556821d10fa249440d865f052a0b241658aa9063619c410582e51da633145be8e3f031e069c32e8aaf155a0484715821d10fa249440d865f052a2aa405d8ddd041602d439d8a270ce204947598efd108e3984751830708661f4c128877b033a336c4c0815b007a338c350842b0dbe3454186853f09a208fa183c18f155e2ab410e887d124a206c32f829505920b2c554831b041602742bf80331662008c5af88b685cb25dc02b8b5f08660b940198b31004622da068c20b016a1cec51389250ce21e5c0ec82510ef62a644c0815b141608ec21580d100be185c099803d10de296434c86db13f90a565568925000a2ea211fcc510af90876557818f155a0874554820b016a1cec40d8a27124a04943218caf10e604cc29d823904ca20ea11cc21f071610aa10ec1990cb9067605a820b0d09049632e812512fe2a82092c487155219745578125033a08e40518aaf0cba2aa4092819d05920b2c12b841706aa0c6c2318bed06220c0c0cc82a7052a2ab40c7865d155e2aa4092846304ae0c6c183819d03321b9443e80f7103a08fc143821d166215fc0ff80e70c5e205214aca11155e0eb4296419d84ae0c6c1aa85030446067460b412595520c6c32e8aad031e082c5578925103619bc43e82c9024a197c345829505a600ec1f689710046162a14ac18f155a1974557866f10fa02d4513829502ba20dc0028610852b02d4459867904a1008e51384fb052a216c011877b10ea2a52345caad041602d439d881b0ce2118c0cc89770cd626440ff874507091a161288ca315322c1445e4679841602d439d881b144e249433887970c260b6433589910bde0a444e888688cdf0d540cc85028bdf26444c9870e8a5b06640ff8b5f149d087633887970f7a15143858c01119e232c52f87350a5a156451d821d0d2628045038a17097e1f722becd2d1be22d0c68f858d1a6a315c291857d0d0a2fbc49d834918ea151c59985ee8cbb063c0d38aa68013248c53b87c30011063e5578aab057e197455486d9031e2a843388aab089e0afc24380a30fd628e4446418f955e2aa411b844f031e0fcc2ea8b2c8cbb123c55582bf062e2ab40518a47143a0c1437280051751109655482d3084a107a027c04f0a7d193614c89608c3f1a1449e45f587e6265a2eecaab057e0974038876c8b6b00f445e416f82de16d407c82050e91155e55380f70aad011e02381728bab29e455740f3834203ca2dbc313057e24ac3778b248b6715a4354434386862ac20c4c4610311048655882bf12cd013602681208ae719bc5c9439b87be326a1b6c36d01ad02862518ce307361c0c0508572836f06dc2a4459986c6317a28dca290a3515f629c83c10d0a1e0a2a6cae50b6e0c9c58f454384ba1092296c79702c607145a34495808e1c02212c03b07e608b406842b7856e2aa2040c4870101106e6f38df90b310fb616986f6869335041a48d3e87833774263439b97f610e21b4c515107e1daa14fca7714b909de18d857f016d077e2ac817683af2aa401d8325046e063c58b827682d710241b2816a837f29842a1838082d7044c40f412586aa049420483df12a902de37b8c168107100404540058ac6001455786f30de21dec5138aad155201243748aa708c6066c05b864307fe250c54c823b03ae0582017c7670c2e1c6a002c005154e069c05b40059552066455781ff0092118c5568057016e14c43cc84fb06aa190c2a9858305960b245a5872109fa2d7c072808306d208f459688b7005e1dbc05e8ad31702086c14f89390ab200143728425037e30743c340b7955a05ac5558aa9154e009402b804903be1ba43588b650836084c05b41df9256097413184ab155e0d54627416b955605ac0248aab057e077c4a3865d0de61bc4513877b02c105ae02482bf03320f040ff804901ee009427d852d16ca2a84355839b02d50f06554805708c60afc495857c81030d54040438996b61fba1a1c9830c850b7665788be857b193439442358bba38ca041c1990ed10126558804901062aac1058aac8093121c02442199a5a26fa024c0830092069c55541d784c20d6c3c94177955a129423287448093158c0248aac8267206c513899f05ba))) (q (q (ReplayFast.packedGroup 6 0x1c1400383dc891b1ea44da848c896b310462a83b70ce512be5b388d4892b158c3ce81b886bb08b41ae813e847304cc31e877b047112362ec87a882f7179c2f0404782f6011a244caa701ee07fc231862e844702c45b3857f04450ec61d88c2508510146087825700a202c455f448183860382233ccaf01c11116242835b128110ee3998c69196510de04c800a80730aac01c44218a76193a20dc32d0605104609781310eb50fd605c87a887a302b43ec406380c60eaa1c1cc4107050b9e62082e6807300e42fa42e798aa0b9a1dbcc410d1d0e0e62a8b2109790d266f8858d18ae0f045788bef06922cca1c0cbcd0fc90dfe20d8e32864b10ac63d853b0ace2efc314431789f2198406642fb8ace16da175c48715dd0b9e590850e8563092c2d142879bba143a136c4f7031d09a605780b10c41096e130892a84ab2ddc32a82eb07a2209a115caa30c7e28dc27c87c70c39089e251880c83e314745a14005800a2ac20ebc17b040e125206ac173096e035421041bf8662120423341bd8ade1f5a0dbc207082106c637e81819da613320b7c44b0e7904ae53882e68173247443b8bf6816f1f2c4908850813f035c5f7406185f610e202dced30e4500162438004806f20e45b54005800a01840cc81ff07ea016c5568aa90a6a21dc48e81bf013e028c18d82570afe26341c1830b03e20cc40b7822f006e00042f988d5093e01b445d8aaf017225c43658af70a9206f40d84037806e06fc554831b04ae0014051809f00c207fc1fa857f06160cb41988199172a043c550848d131a04ac5578617016e01b45af8227177208b41438445134100de0df805b1552018400281990a6a07fc5ca810f1542095c04f83f50afe028c246838303e20c6c185833102de04ac5568877123a00dc544849f0a8208ac09d8adf15862abc400818100da22ec40a80b90bfe06dc4b84181800a01840cc81ff172a2abc5618aa9063606fc12b80a3013e0fd42bf830b16be089c116837e806f06fc554831b04ae0014051809f00c207fc1fa857f06160cb41988199070607c45ca810f154212344c6812b00b62ab429a8877123a300440e8227085e01b401b8613016e2a240018a1915862abc40084290c8611743658181157500de02d8aad000a2aa40308535123a300440e88770d3e06fc12b80a3021e2a84095819914d6027c5ee84d71512114c557803703ae2b0c400842900da18545af422f995e2aba0dbc1bd036d08ae5ee84d68303100c0c083b6816f2aa412b831b08a62abc2a4881512e202dc400422796be185455741d79542185c4f9869714e229d436e82b082df2ab443b881b04b5018602d81a7154d016e5578aab057e01844bf800500c2043c02d8487095d016e0308aad0eba06fc5538a610a8a2aac18b800503462c2c0878aab014609a41368b5915d6016c5dc864c80b700140d18b0b1556113c08780a304d209b45ac8aeb177208bc11388c10536016c4ac816e80c3121c5578aa9000a1344243806081bf2ab44418c6e80c3028c0304071889e231a030c005037e2aa404f8aa1154e0d9c55589c1155e113c03081d7172a220410380df110e01c446341d79556113c0df809f0246152c2868361087501865558237154e0d9c5568a610a8a27040cd81a1034612ac060854b0c0a000403081d717b90186555822f0c0a018426981d7955a12d417b8529086e090a030c255155608ac0008325155a151452b806106c2129c12184b503ae2de206fcaad154e151448e80de83af135c3a140df98de2b9c5568aa714c2037c3a441bf955200140df81a7154e07fc0cc854d037e2ab400281a7154e14d441c819914d6289c05a812b0246049c1c081a7154e14d40cc8aaf024e048c244857f1072069c5538a27155a206c05a8caf0c86075c17b84630a7d0e064f88bc10e7615042ba8381090e15fc2c3454d890e2e5229fc73b026514d60ff8487014614d435383f5024e16020dfc005037e2a9c557848709a306640ff8aab172a0fd4093854b00e217420dfc53f10722aac55689250a8a02d440d8a271416134453081bf1732087c5718883110e27fc12486eb0332181c557453f95560c945568925000a121c05182bf185e287451c8535154e151440d8a2714c2087c45f853f1556028c2438a1d02461774557453f8ff618dc3a18a57155d14d624381ff07ea1bda25ac8850969135e57384d68a5b08a408043f5824606845ca42e7920a1e9c38e42e1817a25c2158caa10b4e1e7c2fd869683af075c55642538eae0ac20ebc8770de902fe1fa842a807f094c17082e71575008e5c180be800b001455682cf00450016002803f15422aac0eb8aae800b2ab4011896d1562121c002450d813e2aac2a585a489d30d5455844d19036224a17dcafd0f8907ce144850a80c32aac19283a8809f07cc57e804e807f2abc555802300c200fc5108aa680c3008c5558ab1057e0c5c557844f0ce229ec5548237041a01c40308aa9144e20e45e58bc11535018613282fb0b922cb44f98061179d13361c58ecb0a161c8c144448f92a20fdc212c6451d650fb675383ec8813377429143ff90663b221fbcb8d129d0fb65c68ebc875b392472d439b9c8e24fa005c00b124d0e2e77e895286a73bf435642899dfa0a22188cbb115450c362e2854c848309045514307913a108a172c73b126905be3a0816e801b) (ReplayFast.packedGroup 6 0x3460c8a4319b2167c68a80270a8e17ac28281c1129a1b4c40580b9046a021a0f1c2c905962e9455483f300fd060655585310ab2156c4538455019e32a41b7407f8b3e01fc3d680dd0bf9045e55483f315561fe40cc8a290a622b44452837d1196037438d87ad0f561e8457085fd073e32bc49487cf132a163c40e867f0022138a067c5310f5210ac2cf871501b1001e5508aa9033200ac5568cc715561fe47308e3f155e0fcc62084a3087214545908c550176002c6aa858d0a2e211c75985311c56179c47982210b4208143e387cf075a37743d687ab0ede078c28780af0162148c08b8ba5098e2ee460c857f165a08b45218b5b1612151c321827d04f214cc452844b08c2033c37e88cb000e06020eecaab145214c43d4855b0b3e168427688f30f5a13541128205075a2b840f180af0cfe2e9435c80010ec9073e26a86c081930fcc0cc8ae1021e0b4c0a48b4d046221c201ac1dd0cfe03da015caab08c62ab4015887d0c722aba015caab0a620664556802b08c6059401a87a50192159c557863905960b2446a86670f4a2aac29881cf18ce137453387cf0f72170c2de840b140227b2064c6670aca159c2b0855f14522aa41d689b300ea07fc12b8c670986156411185ef01922fa43728194844721f42a888af0c76186c34486ba832b16ec25240359556066423181650056159c2b0855f155a2a841d689b303fe00d443c855108e217e201ac199155a00ac2af85610ace2a8403a8aa904ae26cc10181f708c62abc1aa8639054e0fcc0ca88ef0afe112c01a8af70ffa25c41938ad082cb1a742a940f7875a26cc0ff86b680eb249403a402b95562ab423181990a622aa40b287a50372088c12b8aaf06aa18e447785530b060b2c16481cf01ee105c5f984af16be0bb44ae80e701ca0de41bb8ba3005612241d84223955606e43d2866708c6066451485311036069c27c892510b62abc1aa85530b06197c5658a9d085614941118660839f2aac3338a290a622aac27c83170cc20f644c8855b039e1ae4485890d0d8e1052111c02f16ad05965558aad08c60664514853115522a843fc805504ae2abc1aa863907e606542a9858305960b242fe8223047a2e9425787ad075a00d400688f30b8a13ec3db855880ab2aac0d384f9124a01542eb83fb021328a4396816480eb13e451483ad136607fc1e6401d9be22aa46208075003a042222bc7c1116625aa1fdc49f073504965bb8821046a390a07fc7770941021e73085331c7e0fea02acaa708c608143e083ad015e02c44ad843d0a0608f407a8195022e0494604862f16aa015407f81ef08ae021a1d6c2050f8226ca1cdcaa7033207fc5f0432582ea0c92126c4a3009e14545a18d2d08f2153410a84e51791089e62b8a91098a0e6c11385471c5a2534423841283731e940dc4227879609341d682268a93086c3d8423f843208fc2a44451907222221fdc6fd1c8614d45bb8451149a142c76383fa895b27fc21586330ea5093671f824c844f151c11341b1929a06c2113c94d044d06064a881808827290c113c38b0a66142c37e8535051102e61ca86571bce12b200ac167038a02e2008c011002a18520dfc413040606fa0dbcaa3024606da030c4a300c2089a1a9cecd06a5016e766805a8a873b3439245359d96016a25ecea710890fee76983fa87173b4c1c544519da611421cdcbb707350936126839a817702ec4184407880e20c225ac6e90a690fd639d84bc87a3179c1fa407180e22ac2172c6f905c902a624280a8858f29841634383896a0e0a134c48707a1094e5748268801f094c552400d801e003228fca750add06560ca851e8257281c095436d8a862aa213bca2504ed005e00b836c8813145c20441d783ae2a8a2b7ca2f0f91100658e844f155d0d960d081a3165a0baa197c2c50b1509ce2b78b9284e321dc63141bd907216dc0de8b9881530d940544155954a14c44868664813f34546208cc70872347c550809f154903ce5508207021e20b40f781fb06aa0fcc07985c9101e055458e8337065e270c22a8777075e1c5c200843104e209cc57245db8476219a2ecc02d0afe32ca047caaf07e60d5408885c90956238c04787f48b930444079857e89432f7c5da41fd844a07f222dc11d103d0f962a88b6f09410a1e3cc8aab0a621c8427e83e51856116a0c9cced19de2b240c94047808e2a8a03acdf109c201d4143423184ba098c61f403f846200fa20dc257061e106a009c0af0025171653f88a28b6f241c48c88390ad623fa0dec919037916ce26c89a28b4b1b0c36385da809f013c11340a984b22bca026c0a90099007600e860a8b172a8c08781b7129225a22c3cc7517dd15f65508aa3151e336c5908c55198e35546208d150cad093e40e824e8aeb2adc69645059882315459085048ae7289c5ae409f98822c8404f450f9a5a310421c8c5518c202ec287454d817634d22a4ca8f15410b1e37487570c6e0b1a28ec4330aa10e7e55585a70a390dbe1cf836f0e1d0af640584e509c1027e15e889909ca331c04f432582be070c192453594c218fc3dd84c083af043c0eb45299292081c4d943e1823a0f8401087748a3b0a2c452450f9a6a17c2286c7270c462aea268c5670ac628fa1d6c9730759104652d8abc84d709ac20844cd85920b2c5af8912897b108c3bd815a87bb1b941998290800f)) (q (ReplayFast.packedGroup 6 0x38fc7308ddd1aaa31042518b2118aa013c28a800b0a2606e444c88471d6628a4715802717e2032466c83b7080e16342918c190a8e021c01a4107955e041c48388770256312c07f85eb0bd211dc0d48a010c1a0e7a083caaf0f4a199c5148d551552398408380ad035e11dc05c84cd195e20ac1998b53139a04ca0d7caab015a06e43338aa90ab203fc5f88829016a2d4c40d84f9124a1f845e682cd099a1f942e688c4820f2aac62084a30b2e145471f8cc50f4a199c5908c5518c202ec2c68107035e13640d8887d10f632bc39d813283633acc55581b902ea1a8471588471bba310425185970a2a002c289852318321e947518547129a199c0d784d908ee22640e0890b035204cc39d838b06ae142c10c81b083831e9433384771402281c5558a290a622c7c2f585e9073e296c43589cb0265041e55581b90f4a3acc07f890b121a041c43e8caf022e204c37f80670aa1041e7158e3f1556211c6ee8c410946165c28a800b0a2633145908c55017616342918c1918c206e444c8ea30a8e021c08341b18512131c5fc8534835328045038a5b14b211643af8a16822f1ea421583e30a7613643278551116a1bfa083caab037215643d28667145214c43d4842b07c614ec06c844109b2193c3b08929142e191c25987190c261c1c25c89a70e76108c19a89f681ff2aac0dc8531163e25bc07f887d195e027a07fc7a90bd217ac55585590f4a28a429880e10ab62a2c4538a5b14b229441d38ad7142e2e12067c0c905e226ca05cc6611676130a04fc87b145214c458f85b30f52154439d863b1565021e0e180db0d4208644a6807f898e104a01ac7a9085614ec492864e804f2aac0dc85590f4a14c44d18b1f12de156c45386890d1a17ac2f487a9151603845288a4b074e236c208400795522aac5568aa1000e15940cc85670abe158403a841b136607dc1018d5500563acc66387f918aa2abc0068e3f1cc2310425184390a2a2c8405d800b0b1a145c63088471c5637742918c19013e131c52185330a22253475186fd0a6a0e2c0f9400d87e63b0c76283b90e0a0eec07f400795562ab4550802b033228a42988007120e24745578027128e003431a803500fe11545258b5b19520b2c16482f903c6183446a83ad0bd60e8427c86b480ff2aac5568007123a00ac5508027006a21dc0cc87f9120e2abc4a3800d0c6a28a429888a51196233c03f8a5b195e0e8416582c905f223541d6845113c21aea03fc60d155614c44838877114a233c4658635038a0e8403f848d10361b8a03fc943123a28a462587db0f5a1cec2388ae109e61ae201aca710fae273426f400d955621dc483800d02ce0602013caab10ee0664483891d155e03a45148531004e058c0e2884b0c6a0ca409689af05ea045c528803505f2078c1d68107091900d65288a29025a21dc074891d0ff206646578b5b0c1a26541b08363091a20645b387db08e20eb44d981ff0719009e55481991556241c43b8aaf07e614c4006816718d60dc44668181195e095c453836305de08ec5b4400d955621dc074891d120e1fe40cc8a290a621ea42158c4b0b42078c3ed84ed0f5a08940ee803518f22d6a003ce2b00562ab45558aa10ff238fc4238cc71882128c21c85151642315405d800b1aaa163428b80071bba148c60c890d121639840068cc718822a843fc8c6118aa355404f400d898e290c2998511001a3acc75186fd12a20e2c28582890a6a3b0c76289b1136e26e43d4845909f226aa006ceb302c605d43508ea30361001e0158aad15562a843fc8e3f1cc2331c62084a3087214545908c550176002c6aa858d0a2e31844238eb30a6238ac554800710fa2dd443d8879001a251c4a2873b16b61f4c5578ea30fbe095c6ee83f3013e08ec29184c70722306452185470a661bf44a8838b0a160a2429a8ec31d8a0ef44dc89bb039d00365558aad000e21f40158aa10ff238fc7308cc71882128c21c85151642315405d800b1aaa163428b88471d6606647158aa9155e190c230845d001a2d6c751836106c62d9c1d689b3105623cc0ff81a90dca33640848d2d0a1e26a442b89e9083614e435083190326306403f400d83322ab4555800710fa00ac5508b75155e32bc55483f310f221ec2388a290a621f7c11d800d109618d4194837d132a039406e881d0e3600443d68b6715c2009a006cc5d10f221ec2388aa10ff228a429887a90b3e16843d584cf100e12442498a85010e13b426a85df0019021e21584cb0a76084432789f11252161203fc4e10a8e3774410894d098e0f2c5218086804f0eb4543400d8dfe1542003c02b155a2a843fc8e3f1cc2331c6208c551aaa3184759800d128e3a8c003818102ea1a847518cc71882128c21c8515164202ec005858d0a2e2aac4238e2b013e14e460c8547129a0e2c28582890a6a1bf42998a431bba131a006caa1155206640158aad15562abc1f98a290a6200340ba81c5109618d4194812d135e0bd408b8a51004e0b2c1648ba500fe296c099407f891a01fa013c19913c6190a006caa1155206640158aad198e2aac3fc8e611c7e2abc1f98c41094610e428a8b2118aa02ec0058d550b1a145c4238eb30a6238ac75180070ab2156c453845514a2292c11d85d5019e070c63580db0d42296c6578d2d0a1e377416582c90bfa15fc29c84c7165a2d9c5d284af0f5a) (ReplayFast.packedGroup 6 0x2a9c55780cd04ca095c5a9414982422aba067ca291552206c3bd8c5b021a30e2066cab103320afc2438253060103263a88aa281432aa455180a1155a1ffc12b8ab1090e001c15f831315420c8c5538199155e08dc31c825308ba11844d981f715ee09fa050c0a1090e2ac2050c0071552028455680c904ae159c4958ab08193159c554831315462d4c2c986090fc10286050848715610286556800715422a9c55780a11562001c554831304ae004c0cc82bf089e2f12050cab1154606643fc810904a60eb204ac5e5084101861318bd48033208411a400780c22aac00c89070aca16cc0508aab000e2a8c00c80610a62241c2b28b1f0bd617a45588aad0f4a2abc017848710ee186c3b7812b15520664064809514ea0e7c50d8a010832185c36e89af0966236c64e82fd05e21cdc4b840c99556006455688770fa90286553847301be2eea017caad123a21dc29889070aca2c7c0dc83d1005e06ba04ac19903fe121c06740619562121c0038aa3003201845508095154e069c55540958aca2aa402882571562043c55589070a621dcc6168747003e02bc17c82f103de31943b78aaf07e618e44af86cb0505018600c8aab00c221dc556406180322a840038aa3155601840d38aa680c32aac48f8ab1021e241c2988773185a1d1c17c87ad14122ab44b6881b0b5214246578aae803300640d38aaa80332aac55680cd03822ac416688471c563554620800719b601842518095089a16345518d2d01922aa412b8487154e066421d8c551642028429c8ddd098e187c42b8e61155e052431c8e3f198a118c5218eb30a6614446208ea3004e1bf45bb848f1c860e2c1e5850b10420a2427080190a6903365558aad108e38ac6aa8c41000e336c03084a3012a11342c68aa31a5a07040648aa904ae2ac42438aa7033210ec62a8b21014214e46ee84c70c3e215c7308aaf1d4605242a38e3f198a290c299802716ee390c1e5882109c21b7c3738925005e03320a4cab1033207fc2438257021e01441f989b30e8e007c1a180af03de0524365895f04f90326556881b15560324530874a819307045558ddd155a249405a800719b631040648cc50fd22ac4243881b1be2211c73084a300c214540058aa31c5635545538d2d089a16342048c57155e38fc60c802f070a127c29d854107361cec09985d3048e08fc5218a910a6614441e58186805f2a9c0cc81ff090e1e942988a63195e0b3416482cb17e612bc2b3836301e2223c0dc85530366127c017804281932ab440d8aab019229843a540c9955a24940e08aab000e2a8c0878ab1090e206c51387a50a622aa455381990e8e007c35381ef0296159c05780b1155e03241a1895f061e0c9c58c845d08c200c420e8b1f157616a415a885a83832aac0d38aab000e2a8c5508aa903822ac4243805104ae043c2988aa703321a9c3a3801f0ace02bc3d681ef155e0fcc1a1895f0d9610720e0caad03822aac530881b0e95070662084a3000e336c03085150016331c3f48aa315422a3c2038d550b1a10245558aad108e39847158aa704320f0430f8ab1090e1fe42be8107159a14cc2888e3f1c862ddc01341b19d8e10941ff41af96222f8a0d4caaf0fc620645308a290a622aa408686250c0208ec1da8175102106561b389070ad616cc5dd417588aa2abc0b28355072e0e1a03ac53d0a3e2aac43b8a29114e233446588b1149219f433b873b17ba283a02dc07502ea016a0c3ce4316ee009a083cdf106fd009e5578ea3004d03de554890717e2121c4144007800e2ac206cc4f90a4a314c35c40bb8d4a18c43a6865880eb38ac5558b770ee2016e6f88254808b0b04430402b90121aca003c0070eba2ab2013c3ed091e0e2c28582890a6a016c3228eb31499001e2438199145200ac55680070cce009c2af85610ace1cec02280b9185a048c093857f045e04ca022caab155a009c2b0855f0e7600ac0cc804510fa154431d8aaf195e1322022caab0a622ab400387a5004e2abc043861b008a13742df85c7008501165568007155614c43d2802700ce2abc71f8ea31882165c66285651cc215842af873b1bba2264423802b1d662c84715861b09ba15642ad8455008a355462084a30a2a002c2898c55017616342918c190a8e31840cc8a61195e32a4696821905960b241b184c7095e290c66c853309c21bf44108951046a0e2c7218074808b038438880d90fce1c2402240878a621e9403385671216162448680870cce06645148a5b195e29640fc82cb05921ee45f98c67030e0f62043c0cd121a242c29887a500ce15942b3855f0cce299c0488a010c261f9c3e980010e2222bc46782cb08b22fcc63340758a162ddc1448a4d00b5019e2b285670ac2157c333819914520eb44d9807503fe130c6338559010e088c0334087875a199c4d981ff18ce28a4261855901ee0f3c34487110c36296c52c890b121a191a033c5c10329009e00387a50cce2aac556802b033214c40838aab000e199c556819914522aa45578067120e21dc01380b903fe033a033caa91556001c55783f30372199c01581991452019c0ba8635017207fc570810f05a6032411889b3028a2d34176822d06c22304657824f06f9019e0158aad000e2aac3fc8aaf03720664043887d10f621e4657803510261bfc0338422810f00ac556800715561fe45548aaf1d46)))) (q (q (ReplayFast.packedGroup 6 0x2a9c0cc801100720b3455782c905962aa420d85630f8223cc0ec8265155628a43cc806503fe2d7c3b4803f009226ac2f585e900de0c7437280410c4d01be298879915522e04334876f0b3210f201fcaa703322aac2988487155206fc0b2803f197e1b9418e4065800e2aac556820b00ab0d643bd4047800e2ab4555820b033a1dea020c745025a1cfc246403f954e07fc0cc835507362d5c477849f0116193c2528469119e2b5a01cc007155a2a9c0cc8aab0416121c5578639195e118c017c81b0dfe1dea008caab0416158c5148487016a1f4c40d892509f21cec16c828d0c76216c47a8aa1078601540964007944e00e40088aad156200bc5308007155200fc02088831286210440c89950c6e09a453086f480832ac40038aa9007209a40088aad1562001c557844f005e243c0208aa109a61e945dd84d9155208dc02389470a320d9c5ee856b032a00fc530881b0566206c557844f155208dc15f831305ae129c37a88ed0b35011e008802f155a243c0208aa106ce2f745dd856b09a6136423d87a5007e2ac4003803915522d8424c826914ea29c453088971232206c09984eb133e0f0c215852b052e168c47585f70c8101065588007155200e4134800715522abc11b8011155a2ac42278047128e19b41f985d5005e243c39d842d0a96110c07584ff01ca25145ee80931546043c191803f0072081c530896d112e206c27584fb04260acc0328a7d14e229d44e588dd014a240c0a0819b008203e45518aa9096e05cc0828bad030a0354190842700fa01da032caaf15520fcc2278237037a0c4c106806505bd010602080be808f001c5548aaf046e00445568ab1089e0fcc049803f007200bc48782691546043c557820714c225b441c8919103604cc4268897043e09242b980f905a210b41e1804713e210ac53e8449014a0d1c4ec403f802200bc06f8011005e2ab4487800700722ac4049803f15420d9c5ee87a5155e0d542278aa9046e2a8c10384d3177610b426c82730a3213ec1cb8399072612dc091854b088500fe5578355089e2aa411b8aa3040e043c1f9803f0cda16bc4b68393192d00fe5518053155200b40878323040e2c3416281b7065e08740eb83a307d21c0429489490a9601bc214839902f205f423e803e81272ab401780111562243c01c80071552024c39d826900d1024e556802f00222ac4487800715522abc11b809315420d9c5ee8ca700f5024e5548007005e2ab45588aaf046e0fcc03dcaaf0c7e28a453087f10a022b12034c9190b9d00e60038ab1057e00440348a7d005e2ab401c890f01be2eec55480b5085a134c5588007155e113c11b836717ba298403d8499128e2f3c0d081a30956181412188f7012501ee01c8011005e2ab448780df032a2eec0038ab1155e01a453884d90f4a02dc2278aa9046e29842b2831311ee167452b818d0bd2235a034c02f155a004401c890f01be2eec55484d909a606540038aaf06ce2f743d28ab114c202dc2b28313057e27cc52b83a9140e2804253859b1582235c476818c8073001c0178011155a2ac45508aaf121e01a42a2891d14c21594554881b034e0c4c0bd82bf16f2295c10682e90e86114c2148257007101a606f8aa907e6113c11b891d016a20e40d38313057e108c5058a57041a12ec032c2b700d100465588065015a00bc5568a61000e2aa41898365057e121c175826900c20c1413286e51416289c40d821f155e113c5e78011133e04cc1e1842b0a7a06ba032cab1155a001c5548313005e0afc2438061155e08dc22780a104ae2ef44f480130dca2ee400880cd04a61d740d084ab171607340e8824305360a6403280d3096e01dc03d80fa8143001c5548aaf057e0c4c24380611882128c62a8b21009e14540058aad005e15145308e611be2206c49280a101a21a8475180111d66043421786ed0c421744060869b107e0da41238ddd08120702086c81b144e02d4530873b047103462a28a61035e2aa2008c44f090e0afc5548295191a0e9400840a1955213bc17d817a806f1234096402f9562121c0688aad1562028455381cf0a6e001c0cc86a7024e048c43f8037155e06cc2a58caf0266289c6268b050372061c2b2844f155208dc3d28313005e04320e7caa7000e2ac40cc8253155d070671f822680bb07fc09180f100ba196a0dccaa71562066405081ff000e2a844d98253155d061e5588487155e001c55680d115622a9c0cc81b90366113c40d89191072289c15f8caf179e061c47b8b6083732ac424380a11542043c5538ab10332001c3538253155d03460688ab08297159c3d840d1954e001c0688aa90626095c0668aae81a3052c5548007057e0c4c2438aa703322ab4513881b124a2abc2278081195e2f3c099899f04a60344431821f078610ac29d81af980222fc46f8a5682972aa400382bf0626121c5538199144e052c557844f179e2d8413280cc82972aa400382bf0626121c0308aa7033202840ff8aa1136602bc2e88aae824304cc52a89c48143001c5538ab1155e02844a38120821b2aa447882bf04ae18b2050c14b01422dcc0d78007155a2a8c5578aa91452043411b87ff106a0ab412b828083670d5416141af800e0c4c554418782660a42050c007155e2ac455380a1128e0482050caa30142052c33380368243121c090414b800e2aa41898aad1546) (q (ReplayFast.packedGroup 6 0xfc16582c90cbe01042b18aa9043612542f38aa10b4625a401b40418ab210ac4628177093e19ac1cd8aa1009204b44b48c6c807f249455589db044201142ac845508ca10fa01bc22910b500260038aa9090e2ab402b80091256099415f831313d22d4a015cbc10291002e39581608013001c5148487155a015c3cc8aab0a62002c3dd86e90c7e2984258800910fa2dd443c802b0ada1e3c05282170e760b941328ba7155e276c5828065005e2b1425d874f076a1c64039402b9552015c2438aab10fa20ac372827714c218fc37487bb0a6219ec3cc89d314e600ac33d879913a62aac43c8b7510fa12c45308531155209944ef89db17020884108855105ca0b640728aaf096a204c28d860106aa0ed41d38183018d00ae0158ba10082028450581410e9d00ae53088f3012a15140698813095900260038aab001628a4015856d0f1e029451480070cf62ab4258873b13f22c14530863f0dd214c43cc8aa9001220dc0178ac505ca0f4c55780e509d20ed444580c70476115405583f080572ab40038aab001612c431f87bb0a6219ec514848700ae1e645548037007e01fc12b80f719662e0416582c9155e1dbc03e8b5f18be10cc0d0808902d2071c5508bc300561cc203ec07d000d01fe0038799155a2aac298800b006e00fc020867b13a629cc53b863f0dd21eec5148aa900fa01fc1e384f704da252c0a086bf15421dbc0bf8bc3021e0d32039c67500e502ae390875502a9022639d81a9084501fe556881b000e12c453086e90a62121c02b879915521cec21a84c9158a2c145578355076a01cc11d8a9905ca2eec211860f154210cc1ee880e80fb1eec33d84f91425010611080f7008100fe55580370cf61e644e98a770dd21eec2988a29007e01f42588a61090e015c554881b106e20f43bd8bbb08660b6455084b50672203a03ec799145219ec55585310f761ba44e98a77007e277c530863f14261aec40d8ac5109e0c5201fc63f0436088435f86d50da2055201bca610c7e1ba43dd88f3058e036c260400b955a001c55585311452121c02b879915522a9c0cc8037014a022412b841b007e21f41388cb3115e27a4372833111422e041108319012a07642f585e90ede002c0ff807d02d22a845e1810f03ce07a4557863908ba1b2c293850d0ffa054c201805880fb21ec43e8a290aa21cec16c8baf085629cc55788130e7e010a005cc41094602242438aa904ae2aac556803f10fa32cc62a8b21009e1454005844d000e28a401b80a50a621e6402b88af044209c437280950d4227a418c88a10662106c5538199108e38ac71f8e6119b201f40b48ddd1542331c397824d0a4630645578ea30c72151c231845d1d66064c4a6826700fd01f63e0887b10f22dd443e8a290aa20f3c16c85a908562abc40982dc80b30dd421840438dae18e201fcaa90112095c0038037154e2aac2988487007e01f4216804300b203dc65981690afe2a841698aae80b307fc0038aab085a04e409d8aa904ae28a40528199155a19ec2438057104607643e083bf0bce17942f585e915fe13cc3b7859115422f0c08781e703de07a402c8ad104fa02aa021c03f00fa02240038a29006e02945558531155a19ec2438799017e03dc4508221008502fe09c813b000e28a40528aab0a6219ec556882303b21f041df85e70bd617a427983090b22271c13781810516251c1ed843481571b2c1a18aae80b30a2c55786cd1306119a021c5ad0b720c24021403f890e001c55680571552022420d8257145200dc0528aa7155614c433d87990002250c40c86250fe6016421a8161155e08ec53b8a730f022c1415d80ab007e03dc5c082210cd21dbc045848d0dad00fe554825715560aec5538199090e015c3cc88f3091a304c36b86350c7204b4165803f16be1da2055caa904ae0aec5538199090e14c43cc848d182618d4064812d02ea0b8a03ecaa90112095c0038a29006e02945538199155a2aac29880570f3202ac05f8aaf00fa05740a18001128618943f98161194e08ec15d80930c720b2c0378bf1019d01f60448007145200dc0528aab155a030407b807d0b5a2282060caad000e00245558a290f82082c41a892509f2094439d89c90f660b6421a85eb0f620f541458aca817f001c5568aab145200dc05280891552095c33d8aaf0182250c31287f300b2329c11d8781017e03dc5c0876f04fa0ab441a40c1816e2aaa05fc925048101f64598aa904ae0a7c1f2873b00f902de1ac82508157058c0b3822101ee23d2052c56d0ad21cec3c540a1903628a42438057155221f441586e510b213dc032409394c6118c0b6813308550226556803716a5010640d8088806f2a9c55680071556010401b408b833218e421e82cb05922ee45af80aa80fb121c5548433051a1764550406590fa15444a2863b13c63202023c81b154e08040cc8aab0a62121c02b879915520d540b282a7169632fc39084fd0ab20c7407284b90dca0cdc11d88c5093e06d40d681bb07322f6c1be404184ca066424380571552158c1058039008203dc6598b8105960b243b78c5f08661dea020caa9016a1f4c39d828d0c762a844f18aaf02220d0a01cc20b00a900de5538007155a28a40ec85630f8200e4166804714e6277c0208a6308c631ac03280490f6226ac31a80368083011c4ef800714e61e245568057090e) (ReplayFast.packedGroup 6 0x122c55184f9124a28dc40d885b16a60994552875d0a6204745578ea300b62ac40cc835b1c7e004405a883913de35541928e61003a331c3d280b900ce0424021865300ca14745b3401d955a2aac4238aa91a2a31045908c55009e2a8c55b8d2d13ba3774251809914da38ac552875d008e290c2998cd907060f1421b872f0a0e148c60c8547000e0af400e802b104e0fb4290848f097a0d4c23582890362150a02cc0070252122c02c805b800e0d7455440478b1a011a02cc11d190630fc078805280af001c24581131552098405880af18660d7c010822d032e031420f4053816202bc0cb8118805738ac0838e430055007e0858137026a007c02b850c80972aac1eb8c590b29011e1e085870691010e26e8042808b0c7c5dd40438bce168a003c007154900ae715805a8013246c1224007800e2ab4004802b121e010c3408683093620645cc891d1171010e004800714f600ac3cc89bc8057001c0218aa10ce22a9c55884870055010e5568009000e01145538aaf00962aa433d8aa3008e095c1898237156204540ff80ed0085012e555890714f615c44448aab0d021a0c4208250808f2ac44b682cf009202045554045954e2ac4243802a80872aa41f98799008609d413c402b800e002453d8aad144e20e4167802b1555010e63b8778801300245584025867e07f435c40018f322aac2988a271036011c5538aa900020b643788559004a067c053825e8003206c5138aa7008a066c37988b30c8632bc3bd800108c614fc0214045944e2a9c012842f014e1dec022402585a62aa45968024808f086c1108bf115ca099442f822904960f8a022c81b154e2aac298879915520b4c515880f0dca087c42c804906aa155c5ad8b2d13b632fa021caa905a628ac4548caf07ba20aa012caa9022228ac5dc8b5b050d002655680071552015c24380091546009418982bf125601844f4882b04ca097425586e5144e206c42c80490801009655581a700490106258873b144e121c02b8aa900821dec0d081d303920d9c34081a50c7a2a8455780e5101e023c0ab844b088e270a020c81b096229843748531090e015c554883705462eec0798aae806f2a8c0cc8531090e015c3cc8aa90ac61d64163803710fa20ac37284a90092118c3218aae806f1ef42b18a6101b6152407040259552001c5568057090e2aac012887d1056002455385310ac600dc05a841b115e27a41988b8102d20c643b78aa10332121c0038057154607fc08781e703d22aa412b8bc3155e18e422e86cb0622143429387fd15aa01640a94037944e001c55680251556154416c887b0e76076402b848710fa0114553800915462ebc539804113b600dc55740418ac62aac29888a10f2a17ac3d488130e7e010c5574025955a2aa40128257016a001c0228aa9004a095c5138aad04ba098c553819900122aac2988aa3090e002c5578037059615fc5af8bb901e2196c5c4855308c6012461d40379552249431c8b2508c60122012c025154e2aac29880091546121c0038aa9006e011c07b80411965011e00380370d0610b40228aad00ae00245518aa7004a289c05284871552287c0ff8199155614c43cc8aaf008e0b2c164857f14562d7c5dc80f10cb6039c55081e701ca16cc26c818f161e1a6418e84fb00922c14025833700ba12245ab80830c0501060b48aa100822aba023c81b1552120c4928a02806f001c022805700122a8c5538025144e02942438aa9143e07fc0cc8aab0a621e640058037105203dc659805303120c644508b8104420b2c164876f16be317c0f380f102e212dc0468403157611740378aae806f001c556805700122a8c5538025144e011400580a5090e2aa450f8199155614c43cc881b006e2abc5158aa100fa0c74372805110b201241cd8463093e011c0b287ef12860f9203ecaa7155614c43cc8aa911422e0411086690ede022c2318049187500de556881b000e015c0048aa3154e289c022800b014a06645558531090e1e644ed89251142088455788590cd22c740244025808a00245518aa703322aac2988487000e2ab43cc8aa90ac600dc12b82af016a289c0058c3b009200941cd8463093e059415c8acb14a500de5138009154601145538037155a02d40038683027a04ec2438aab0416158c0ec81990a621e64554881b124a13d418f82db10ca1ecc550876f055a2f0c13d841d064e08ec56888a708aa29442d38aaf07aa01045e789f6806f00245518007155a2aac105804500161cec21a8b0500e62aac105873b00ae121c2b18aa703322aa401b825107ea00043128aaf0476304c15d81630126190c165806f17e20c74147828080e72aac105873b154e06642438c3b006e012401283f508c632940b28b4a808b289c02240239542206c55381ff03322aac298879900a2008c4a282d903be19aa011c799155614c440d8051154219c441b88b3154e07fc0cc877b07ca0d2c24f82090092216c0118947139a24bc0324023893e206c5538121140a06d452d83c30ec6008a032c2ff1555014610d885b04520ac2022c0091546001c01f8aac808301444c1403f9556082c2b181d904ca2a9c0cc8531090e015c40d883d0ef61cec16c803710fa2dd44ed88a10f2a1ea42f58aaf0c861b5c4d683a705161f7a01bc2d90866249440d8563154e07fc0cc8aab0a62121c02b87991552))) (q (q (ReplayFast.packedGroup 6 0x1dea007c509181a003c39c84c280232a940088019001a2abc00f8007155a2a843d28aa30cce2aac07b80ad090a2aa412c833304e22abc1ad8a290a6209ac09f823b15a2229c4178a4b1196233454e8021155a23340038485154628a43e68ab480432a9c31f80250d7615643da8476803300445548007001a2aac07b8259154612145528531155a0ccc056827100322ab455580ad000e12145548259066609c408e80f70a62066423f8825115607ec0f780210ae22284557835b07c20a9c0c8823b15ee2f7c28680c306a2229a010c007090a02b408e819903f611fc5548259005a0f9c57c879b191226945ef810280332a9c530863f0032243c55783e104762b445288a4b0f8e01d43a44019955a2aac0568007090a2aa412c833304e200b408e83e701ee2be43cd85d905960b2464481a1186e26940fd840d00422f7c5688aaf0aa6037460f4011954a2aac0068aad015a206c5518007090a14c4554875d00522d4c05a87ff124a13e4351820113ae27bc01c81db0b5607943fc81310afe1eb45508a6708ee0c342ac8380801b2ac4003800d02522aa42428011029e2aba008caad1556004443b8aa9000e241c1308485001a04a45528aaf059e0d6c04e813f00322b445538b5b03320be451f4011801a00440038129155212140a78aae802300345558011155a21ec43e887916ea2a940038aa9016a154439d802f08662ab44928aa9000e09842428129154a14c40cc84d100562a843d28aaf00b60d6c1c48b4c805f2a9c022863d02d62a82015c1990866289c554800704c212140948aa5155a2abc02d8057169a276c40d82d90a621e644508221155e32bc32188bf08c61b5c142804918da10aa008caad103624940088aa9000e0984242800d02522a945558531016a289c557835b013a04fc11d8019154e06640158aab155a001c1ad812915520984242813f04762a6451380b500ae1a9c01b88b3007e01ca015c4d115421e94021801d0ab200ac22a8553195200c448a813280572a9455086170f4a2ab400382d50e36279c4e78a82803b2aac23285531145006655689250eb20d5c08640119552001c242800d025200440a78aae802300345528aad15562d4c55b801110fa21ec0038aad00521d74242846d146e00fc0178a3f14c602c40578a4080232ab4003800d090a2a943ae802909a2249404a8ab709f22ab44928a371036216c5a98007090a1d7401484d115520984555853113ae27bc01f8a3f163602c405787ad06d60144557806500b211da006cab1155e0044552801f000e2abc1ad8aa3002228a45528aad0eba06642428aab001a2a8433380b9003221e443e858316b632bc00e88130dfe15443f38aff09e603fc4f589e507b22434485886b11c900765558aad10fa2a8c05c8aa50f4a2aa400382590a6200744ed85670086045a00ecaab155a21ec43c8b75154602e455287a51552001c55783df04b214c43ef809f0c3608ec26785610fce1dbc26e8a6510061cec31d827d0856083c4ce80c90556112429786c7122d00660068aa115462abc554800700220964514835b090a199c05c8aa5155a1d740cc8aab0a6200640b381c3119a03845318caf0aa60b2c16485db114500665568aab154a0034551875d155e001c2428aa11552004412c8a2906b6199c05c87a9003211545ad8ca905960b245a7813f04760074448881b0e1d007e2b28aad155621dc483800706b62a8c51484850eba14c400f87a50cce010c05c8180803f0664003835b090a2aac55682a708fe159443b890715520f7c12c8531154204741f08191009608ec00f845516b6229c5ef82f305f2234c3898c4b0bda2cdc0f78084803b1e945558531155a1fb44bc40198f4a2aa400383df155a1d745558531003200742b18086803b2aac556804315a6007200ccaad0fda156a006caa5155a2a8c3ae8011000e11fc557835b155209645148199090a2aac298811d07c2064411d801f054e2f7c006887d126631241968776801b003466387a50cce02e400c8aad0ac6019a00cc043003215640e180471145006655680430069003600384851c7e2abc1ad8aab155a00ac22a8ca9001a07140b38480801b001c2428aa515562abc1ad8aad15461d740cc80111c7e00ac2a98aa904b20f841198ea319b2345465680fd1bba39845568aab108e38ac62084a301322c8462a804f14da10dc06b8bc90a2e0e5429c8c190a8e001c242847f033204741ad8aa904b2064400f80a91d66016c00c84c7159a390c2998b770dfa29344a8835308d60a242a18ec707fe0034290841b104e27d402981ab05cd011e52280e08057310462a8b211a2a035c0038485154a2ab4551875d002211fc0cc811d155e0d6c55482590322007c1538bdf01523acc55583e1046608ec7308ea319b2128c04c804f14da211c715843715a212e46ee80bb121a242c46788cd11a21cbc5e480fd0a460e5460c84c70a8e290c29986fd12a200647218b77149a0d4c23582890a863b1c7618ec50d4226ec2768007090a2ab455489b1001a11640a5841a80332c846208c55072a2ab400c8575071d00762ac85c480232a8c51b8aa500222a84557866701722aa400383df155a2d4c1328aa109162ac41ad86670eba06643d28925155614c44f289d714ce15645e687d30c76184c4f186910aa618e43b7887d0b8900460038aad1556) (ReplayFast.packedGroup 6 0x319c22c85a50042126200dc00515462a843338a2900122ab40128aa7006e2aac55480a3156206644c68aaf003204ac43b825714c6296452d8caf05e6006c4a38985054e154c06486490d8e191c2a7845f047600b4554825706362ac40cc80a3040611bc0f0829305c1006e55680051546199c5148aaf033232bc1658a5b14b2298c555887701d224740958aa9063627c424c8ca711e223f400d8559006a154c5a28bb9114e00cc51e403595562ab42ac8aa9006a1c7c219823b0c3215fa01acaad155621dc074891d085615640ad8bcd0e3e16d45404031955a247443b8aa31452199c3068a890d8a032431d80311286262417b84d680632a8c556891d10ee2a2436280c90c76319c3dc8aaf1552126465385a7179a00d2010c9850191007e2e685cb0e8a2fa200dcaa302ce12fc00d864e80132a840128aa7006e2aac5548ab1033211fc018801f155e00641538aad000a2a8c53d80091552199c5148bcb0aaa04ac43b825706362474074820b0af61f3401188ff119a298c52c89010d3e05443a2898503ee2bdc0104031954e0094558847f154200dc555812b155a21dc5548257063606640028aa31452199c051898d123a03a4557801907be0d6c1538af7166225c402f803d045a00c4544816718ce1b14080878d0192273c5a7863b085e0082018c22d06b6095c5518a5914b632bc65482cb0afe0de40188b4f0cb60ff407c87770192117c323403795620afc01b8a6f155d00de0518aa90636095c55882bf06160cc41968199000a1bec0058aaf08ba263411b8019005b00b455d403595522ab4551891d01d2008454486cb02ce135c00d85f280632d3c619402f807a0402016caa907d62b6a015c1eb126d00960028aa3155a2ac40148005154208ac5508ab1005a2aac556881b000a2a8c33380a3005e099441c87d10fd60c0c16686e5005600bc41c826501461f4418186e5155a206c0028aa314622a843338a590062059c0a384f10aee216c012886d140e1162018c02d005e00c441c826501461f4418186e515621fac166883d000a2a845538aab155a1564252849f14b62964531881b154628c433384f907b2197c2a080d910b61f9421587f70fa61b1c20a839d142e2e9c14583f90e1900ae4618a550ab2233446588cf00560cec2788577140e1162018c02f1072099405187d106061b94558802d15562ab440d80051546275c015883904ca028c3e883030fd60b2c1648b4f0dca0b345568005094a20dc41e8aa31462194c27c8541079d00ae5188559119a00aa017c005155a2d4c551402d95622ab40028aa3014630bc5a9402b89e2216c012c15f0a59008e55186630f8225d2010c05f04f608ec01e8579060d006e5518a9d01660324102874480172a8c5148a7b0af625ec00586f3108613cc00d89fa801715ec5148a7b12f6115c420800a803f0d6c557401d89e6006e34389c680330cac1f7847502dd005e55186670f8e28a431f8a6106ce037c0068c67093a03bc5cc834f0981001e6968aa719b22a84662800715ea075200ac355155d004e3bb8ca88023298443b8aa30f8e247400a86ce801f00143ae8aa2801b2a8c3338a290171001e2d88cd915462a84662889915ea0eca000c00709162ac45578aa9000e2a94000844515462ab4007875c80032aa40038261155a00345548007155e0d6c0098129144e20e40088aa5121e00042278ca903962ab440d84db01be0922009c011155a2a940068aaf00022a8c0348aad121e2aa411b800707be1cec03d400d8022001c557835b00022aa411b844f07be0034556801b04b6098418982bf015e2adc6248a5700ee2a8c0658079180e0d04207833c80232a9c007c199155e00043258006801b001c2458ab1000e00440948aa31452001c008811d023e04a45518001154a2aa455084970f4a02440068131025e152c557835b155a113c6548877103624640078a6f000d003e0078aa68023001c5578001155209840038aa9046e0d12006cab100022aa40038261002624ac058836b057e2abc038823703a204fa000cab1155a00045538a611556206c3a540018022001c0948485155200040a78aae800300340088007025212140108007002204a40068199090a2ad40568aa904c20004552801f0f4a2ab440d8aab0a62289c00b890d13b624e443e86e5155e0f7c1ad809d027e1dd4024823b131600741bd883d0082008c44887ef16dd005e0038485001a02b400f8199193a00440948ab500022a943d28aab0a622ab40b4801710fa15443f78aaf06b62d6a00bcaa5155614c40b48aa9000e09843d28011025212145568aaf06b6027409f80490476229c1f8837b195222cc00b8a27155a206c00384dd03fa2ae434989d710bd005e2ac8133139e24ba000c007002204a4242800d00422a9400f8aab000e00440948485001a2ad42988aa904c2158c0268207033220b40a280170afe02b44ed8169144e2ab440d816b0092203c3728859008200640008aae80432aac55682cf1569007e003801102521214006801f155a2aac1678ab4803f2aac5528007090a00445508aa904c200340568129156a158c1038199105a07bc0b5804903f6287c00c801f13b628ac557401f800e007c1ad8aae803f2a840cc8007090a2aac2988aa908b61654645845d0aa500660038a27155a206c5ba887d10f6249442c89e50056)) (q (ReplayFast.packedGroup 5 0x2aa2004c00315622abc0fa800f000e07b4051800515462aa41b6831b0076095c1f9830b12e22ab4196833105521d74014863908ba0034286811d174a002c036800901c6062c0a64011801e00143e08aa2801f003c55680050eba2a8a007c00315622abc00381ed0146066459385fd131a190c006c1f515520c6c01d82570d9625c2004caa9063600ec12b8c90800f2ac400682bf15562ab40028007001220dc41e80b6801b001405187eb155a00265a98aa2800f2ab40078ab1000a000c051819902362c9c2bf87eb155a2d4c5514003800600140068aa080072ab40018a61004a00145518aa10cce028c554831b04ae001c5558ab100122ab455080250006001c55580051546199c5148010801327a418182cd0dca1f1c06984e71429001e00280a3000e005c5564007948e2ac2001caa7156200145508cc516fa239c66c81f11a5a38fc5568025154622640518aa91bba0c6c12b806b002a3984523883b012e2fb420d8303155638ac16682cb05923154372884715ea004c10a85231832000c55680a3004a2ac400a8a471556211c71f8aa9000a2a84553825710760b2416582cd06362fb420d83030dca004c004800704160152003ce6101462ac45238e2b1bba2aa40358005154233145be88e719b207c45518899012e315457a82150a4630647518547155e0064531831b04ae0c0c20d8bed154e06646aa898d000e1c142638a430a660fdc1c5850b051214d437e84f9051e0a8414e8eb317ea2fa45988355075e1e3403185808007139c5448023000635545578ea3000e007c2a384c70cb2345452184050a66202c0928026802b20e4004caa9004a095c18d8aa7156206640028aa3154238fc5568667014600540028aa10012002c00d40159cc2291c41d809717da106c1818aab1c560b3416582c918aa1b944238013155e0064010800515462a845148aad108e1b9471f8a6316da197c00a820b0f9a00744c285e30e7500761058aa30aaa28a421a815b04a200741df402189ce2a240118c67131a005410286cb03c202f44b840159bba2aa40358005154233145be88e719b207c4551889915ea08542918c191d46151c5588aaf0032095c18d8aa70332028c6aa898d000e1c142638a430a660fdc1c5850b051214d437e828f05420a747598b31075e00541d580f50479004e0cc8aad000a2a8c33380a3169e194c0158c6715122abc1ad81910025007e0b3815f1552095c18d8005154620041528b05005e25c200dcaa701462ac40cc898d155200145518aa10cce28a40048aaf0032009401b8aab02562ab443b8257063624740188a6314b2296c00d8201003e12942ac88cd1196) (ReplayFast.packedGroup 2 0x154a000400184871561000e556800515461d745588009001e000c0f682c905962e94051819903ce080c0158011000a2a8c33d800715520c6c01d8257155e07d44b883f315ee1574153836317720dcc04d83c902b213ec3644009800e028c00489e90636))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408900000900000000000a000000000000000084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408900000900000000000a000000000000000084000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408900000900000000000a000000000000000084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 157, 159, 204, 207, 228, 231, 235, 242] 0x408900000900000000000a000000000000000084000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)

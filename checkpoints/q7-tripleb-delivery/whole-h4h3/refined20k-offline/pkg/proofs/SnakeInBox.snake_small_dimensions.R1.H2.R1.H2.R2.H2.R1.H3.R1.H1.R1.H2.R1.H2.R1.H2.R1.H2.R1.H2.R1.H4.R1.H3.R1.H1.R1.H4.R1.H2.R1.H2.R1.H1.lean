import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d232463889)) (.fork (leaf 0xe619c32863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x640a813024043084)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021c436851) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x11e88c)) (leaf 0x1622b45588d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xd219c32829) (leaf 0x134838))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f44087d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12689c)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ee35c69857)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xde19c17827)) (.fork (leaf 0x1762744d88b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1d439865) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd159b244)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1b43584d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb155b2b4)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19623c45883) (leaf 0x1478de))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1298a2)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xde13c1780f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61dc39833) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x120890)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1d61bc3686b) (leaf 0x114621440))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1722dc5a8b3)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x12622c41803) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe3dc024e)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1ce19c31847) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xde19c27847)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xee1cc2b837) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd85a9248)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xde1ac3382f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xda13425845) (leaf 0xb956b236)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf05d9256)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe619431843) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2d44c895) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1e61d439863) (leaf 0x13d84a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x11f88e)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1d21a433849) (leaf 0x11161b434))) (.fork (.fork (leaf 0xca13424845) (leaf 0x14227c4e89b)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x146685508))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe0dba24c)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1ce1a433863) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1b62ec4d893) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf21dc39837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd4da2246)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1b42682d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb5563234)) (leaf 0x1ca2d452825))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xecdd2254)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa34c62855)) (.fork (leaf 0xea1b434865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1101e9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xcd593242)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1be36c6b8d3)) (leaf 0x1141a1))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19224444809) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe65c5388)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b634c6589b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x20238440861)) (.fork (leaf 0x17e2844f88f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023c4778b1)) (.fork (leaf 0x1021e43a869) (leaf 0x1428d4))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xdbdb035e)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1bc2782f) (leaf 0x126645274))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x11d80a)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x6604c)) (.fork (leaf 0x16224446889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xf45e1258)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(bitC h 15 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d636c6588b)) (.fork (leaf 0xe61ac32863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2744a893) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d239c53867)) (.fork (leaf 0xf61d439863) (leaf 0x12c651278))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc3d802fe)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d21c434867) (leaf 0x110619430))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf61ac2d83b) (leaf 0x145683504))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdfdb824c)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x105603262))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xde1ac1782b)) (.fork (leaf 0x17627c4d893) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf21d432855) (leaf 0x140850))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd2d9e33a)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d639c71863)) (.fork (leaf 0xe21b43282d) (leaf 0x138840))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb355f2bc)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15a2744688b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xeadce252)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e636c698c3)) (.fork (leaf 0xd219431845) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x13e25c0f817)) (.fork (leaf 0x10d197) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c54869)) (.fork (leaf 0xe618c29833) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcb58f240)) (leaf 0x1101b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023846f8dd)) (.fork (leaf 0x1d61bc35863) (leaf 0x115623444))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3946a8c5)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3945a875)) (.fork (leaf 0x18624c41803) (leaf 0x14c691520))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x128820)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1ce1dc33827) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb215c2a853)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12581a)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1da39462865)) (.fork (leaf 0xfe1bc3382f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xba14426845) (leaf 0xbc5712e0)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x4e01c)) (.fork (leaf 0x12223c46889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf25dd256)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 18 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b635469893)) (.fork (leaf 0xd619c31823) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xba1340e80d)) (.fork (leaf 0x10e195) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf61dc39853) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc758730c)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21a432829) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da394568a5)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2022043f879) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c6a859)) (.fork (leaf 0xee1bc33863) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xba15426845)) (.fork (leaf 0x1ba2744a88d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1dc39857) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xd65a5348)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xe21bc3384f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11b806)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2444788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xee5d53a8)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 10 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ca1a432825) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x14227c1081f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de3ac658ab)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xcf597242)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d6394718c3)) (.fork (leaf 0xe21b43584d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc728e3)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13623445883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe75c738c)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10de14266))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2844f81f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xdcdb2362)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021c43786d) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc05792f0)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x79072)) (.fork (leaf 0x340580a012223846010) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x12d82a)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 20 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d232462889)) (.fork (leaf 0xce19431823) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xee1d439863) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde14427847) (leaf 0xc357f23c)) (leaf 0x1da2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21a433849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61cc3583b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xdf5b724c)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be35c63897)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x131832))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xea1cc32855) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd1d9c336)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1da1b43584d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb255d2b8)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13a2444688b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe9dcc252)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 13 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b635c69893)) (.fork (leaf 0xe61ac31823) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x13a2540e815)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23a473869)) (.fork (leaf 0x1e61ec39863) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xca58d240)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1141df)) (.fork (leaf 0xf61b43584b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2ec5b8b3)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18622c41803) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe45c124e)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xa213c2684b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1161ed)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd95ab248)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d239462865)) (.fork (leaf 0xde1ac2782f) (leaf 0x13a844))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xba56d236)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7)) (.fork (leaf 0x11018f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf15db256)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b6354698c3)) (.fork (leaf 0xe61ac33863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x19222424809)) (.fork (leaf 0x16a2744a815) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61d439833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1d21c434865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1be36c4f89b)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12789e)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ce1dc34867) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422744d895) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf21dc2b837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd5da4246)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da39471865)) (.fork (leaf 0xe21bc3584f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb6565234)) (leaf 0x10e1a5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023fc778bf)) (.fork (leaf 0x10f18d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xeddd4254)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 10 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 1 6 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba35462855)) (.fork (leaf 0xd219422825) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x13e2744d88b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xce595242)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce39471863)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1d239c728e3)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1922a444809) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe6dc638a)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc611421803) (leaf 0xda1ac32863)) (.fork (leaf 0x14227c4781f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xdc5b1360)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbf57723a)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x72064)) (.fork (leaf 0x16228448889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xf55e3258)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 19 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd619431823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x18620c21803)) (.fork (leaf 0x16a2744c895) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xc4d82302)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21a433829) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17e2dc4f897)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe05b924c)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be35c4b857)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x105e04406))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1622b41882d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ea1d432855) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x123896)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e639c718a3)) (.fork (leaf 0xda1942682d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb4561234)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x110a1f)) (.fork (leaf 0x15a2744680d) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12a824)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b2354698c5)) (.fork (leaf 0xea1b432863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722644a889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d239454869)) (.fork (leaf 0x1e61cc29833) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x121812)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ba36c6a8d3)) (leaf 0x340380600a113c26048020))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13224444809) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe5dc4250)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1be36c698cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x133836))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1be2844f897) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x114a27)) (.fork (leaf 0x106a0b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdb5af24a)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1de1bc3384f) (leaf 0x125643484))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xbd5732e4)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x5702e)) (.fork (leaf 0x16224447889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12c8a8)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 3 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e6354698c3)) (.fork (leaf 0xe619c31843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xda1341680d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239c728c9)) (.fork (leaf 0xee1cc31833) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc8589310)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1d21a432849) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee39c5b8a7)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x2022043f841) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe35bf24e)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646a859)) (.fork (leaf 0xee19c31827) (leaf 0x10960b264))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xea1942a845)) (.fork (leaf 0x1ba2744681d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3ac5686d)) (.fork (leaf 0xee1cc33857) (leaf 0x13be704de))) (.fork (.fork (leaf 0xea15422815) (leaf 0x124898)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da3a4728a5)) (.fork (leaf 0xe21bc2782f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb8569236)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023f460881)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12b826)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ca1d432825) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x15a29416825)) (.fork (leaf 0x1762744d893) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de3ac5586b)) (.fork (leaf 0xf21d439865) (leaf 0x13766727e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x122894)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d639471863)) (.fork (leaf 0xda1ac3284d) (leaf 0x1378be))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc738e3)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13623c45883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe7dc838e)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21a433865) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023c440871)) (.fork (leaf 0x17e27c4b88f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xdd5b3364)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021c437851) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc157b2f4)) (leaf 0x3542e8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x610a212422843084)) (.fork (leaf 0x16626c49883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf75e725a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 4 7 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b232462889)) (.fork (leaf 0xce19431843) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2644a893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de3a473867)) (.fork (leaf 0xf61dc3a873) (leaf 0x13c848))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc2d7e23c)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d21a433865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc4087f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf61cc3585b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xdedb624c)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x620bc1682b)) (.fork (leaf 0x1b62744d88b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d632c5586b)) (.fork (leaf 0xfa1d439855) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd1d9c244)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e63ac738e3)) (.fork (leaf 0xda1ac2682d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb1d5c2b6)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023e47b8f5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe95cb252)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe61ac31843) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xba1540e815)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23a473869)) (.fork (leaf 0xf61cc31853) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc9d8c240)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x10d1df)) (.fork (leaf 0x1d61b435863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14622c41803) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe3dc037e)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1ce19c31827) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xee19c2b847)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x10e1ed)) (.fork (leaf 0xfe1dc33857) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd8daa248)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3a472865)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xb9d6c236)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x85)) (.fork (leaf 0x10d18f) (leaf 0x14a864))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xf0dda256)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 18 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ae35469893)) (.fork (leaf 0xe619431823) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x15222414809)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xea1cc29833) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xc658523e)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1d21a433829) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ba36c4e89b)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021fc3783f) (leaf 0x144858))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe0dba372)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ce1bc34867) (leaf 0x107607262))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf21dc33857) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd55a3246)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e63ac71863)) (.fork (leaf 0x1da1b42682d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb5d64234)) (leaf 0x348390560a814a28842024))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x10e18d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xed5d3254)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 1 5 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xea1a432825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13e2744d893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1de3b4758ab)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc214427811) (leaf 0xcdd94242)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc6b8d3)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19226444809) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe6dc6250)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b634c6585b)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd219c32863)) (.fork (leaf 0x1be2844f88f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023c4768e9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14167b284))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xdc5b124a)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1de1bc2782f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11d88a)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x6704e)) (.fork (leaf 0x1a224446889) (leaf 0x14b866))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf4de2258)) (leaf 0x3883906a0cc19031442044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 19 5 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d636c6584b)) (.fork (leaf 0xd619431843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf61d439853) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xc4581300)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21a433849) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3545a895)) (.fork (leaf 0x14227c4e899) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021f42e83d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdfdb836e)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1b627c4d893) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfa1d432855) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x123816)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1b43284d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11a804)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x10ea1b)) (.fork (leaf 0x15a2744888d) (leaf 0x148860))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xeb5cf252)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e636c69893)) (.fork (leaf 0xd219431825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xee15c1b817)) (.fork (leaf 0x1422644b889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239464869)) (.fork (leaf 0x1e61cc31833) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcbd9031e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023846f8a1)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13683c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee39c6b8c7)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x18628c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1ce19c23827) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xea1cc2a853)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12589a)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da39452865)) (.fork (leaf 0xde19c2782f) (leaf 0x125643274))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbcd722e2)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x5602c)) (.fork (leaf 0x14224447889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12c828)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b635469853)) (.fork (leaf 0x1c61ac33863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e27c4c897) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc7d8830e)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d21e434865) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3945a8a5)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x2022043f861) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235464859)) (.fork (leaf 0x1ce1bc33863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xda19426845)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x13be70280))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x124818)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1da3a4728c5)) (.fork (leaf 0xe21bc3382f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb7d68236)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023fc60881)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xeedd63aa)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 17 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c698c7)) (.fork (leaf 0x1ca1d436865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xda19416825)) (.fork (leaf 0x13e2744d81b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x122814)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1b435865) (leaf 0x13783e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3ac738e3)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15623445883) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe7dc8250)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe21a433865) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xf61cc35863)) (.fork (leaf 0x1be2844f81f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xdd5b324a)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021c437869) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc0d7a2f2)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2102202402803004)) (.fork (leaf 0x1a625449883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12d8aa)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d636c658c3)) (.fork (leaf 0x1c619c32863) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x11620c05803)) (.fork (leaf 0x16a2744a893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ee3a473867)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc357f2fc)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21a433829) (leaf 0x110619268))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1be27c4781f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf61cc2d83b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xdf5b736c)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be35c63857)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1b62744d81b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ea1d439855) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd259d338)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d639c718a3)) (.fork (leaf 0xe21b43284d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb2d5e2ba)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023e4748b9)) (.fork (leaf 0x15a2444688b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xea5cd252)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xea1a432863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xbe15c0f817)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61ec39853) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcad8e240)) (leaf 0x3603c0600b115c2a048030)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x116a2b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee3cc5b8b3)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe45c1380)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1ce1bc33847) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xda1ac2684b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e23bc758e7)) (.fork (leaf 0xee19c2b837) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd9dac248)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xbbd702de)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x87)) (.fork (leaf 0x11318f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf1ddc256)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 5 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 18 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xd619c31843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61dc39863) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc758723e)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21a432849) (leaf 0x1358ba))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x17a2d4568a5)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2022043f87d) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe25bd24e)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ce1a433827) (leaf 0x132834))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x20230440841)) (.fork (leaf 0x1ba2844e81d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfe1dc39867) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd5da4346)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ca38c52865)) (.fork (leaf 0xe21bc3582f) (leaf 0x139842))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb6d66234)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x11518d) (leaf 0x149862))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xee5d5254)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 10 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 1 7 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ca1a432845) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1422741081d)) (.fork (leaf 0x17627c4e89b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3ac658ab)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xced96242)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e63ac728e3)) (.fork (leaf 0xe21b435865) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da3ac728e3)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x11e23445883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe75c7250)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xea1cc32863)) (.fork (leaf 0x1be2fc5089f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xdcdb224a)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x10616f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbfd782ee)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x73066)) (.fork (leaf 0x1a22c448889) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf5de4258)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1c61ac32863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x12222408809)) (.fork (leaf 0x1aa2744c895) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xea1cc31833) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11f80e)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d21e434867) (leaf 0x11161b268))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee35c5b897)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x146685286))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe05b9370)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xd219c31827) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21dc39857) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd45a1246)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1da1b43284d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb4d62234)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12a8a4)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1ca19431825) (leaf 0x130830))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722844c889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x121892)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1d61ec35863) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc6a8d3)) (leaf 0x10e1a1))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15224444809) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe65c5250)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be36c6985b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1b23542c855)) (.fork (leaf 0x14227c4b81f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021e43b869) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xdbdb024a)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1de1bc3382f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xbdd742e6)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x5a034)) (.fork (leaf 0x14224446889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf3de0258)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(bitC h 15 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e635469893)) (.fork (leaf 0xe619c31823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e27c4b893) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61dc39863) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x120810)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d21a432829) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac568ab)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2022043c871) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe35bf37c)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b23544c859)) (.fork (leaf 0xce18c23827) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbe15c27847)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1da3945686d)) (.fork (leaf 0xee1cc33837) (leaf 0x141852))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xd7da8248)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1da3a472865)) (.fork (leaf 0xde1ac3384f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb8d6a236)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c460881)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12b8a6)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ca19422825) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b62744d893) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d638c658ab)) (.fork (leaf 0xf21d439855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd0d9a244)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb0d5a2b2)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15623c45883) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x129822)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xd219c32849) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023e440879)) (.fork (leaf 0x1be27c4b88f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e638c69873)) (.fork (leaf 0xfe1ec3583b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12681c)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021c436869) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11e80c)) (leaf 0x10d1ab))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2402803004003004)) (.fork (leaf 0x1a626c49883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf7de825a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 5 0 (by decide))⟩,(bitC h 20 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8ea23fc66513d111f644a8899140911ee44588871409115633489e888a70b3c153444d824e04a4158444b8ac214ba224c52f088f0d441a782a6888b151c3ab444393e227a422083d9054e0a2417a444193d20f6403f80ec887f27a41ec808301d910f61a48347054d10ee406887e88730c9c19682b0886f39ec745437f86fe338a21ac37f19c110ce1bf8cde88630dfc66e42ff85fe2fda217c2ff17e910b617f8bf288570bfc5f8442985fe2fba187c30f17d1109e1878be688270c3c5f24411861e2f8a207c30f17c10c5e18b8bca881b0c5c5e4440b862e2f1a204c3171789101e18b8bc2880b002c5dd4403868a2d92200c34516c50ffe1a28b6087f70d145af43f986162d0a188c31116650f7e1888b30862b0c54592434b862a2c8a182cb1506960c1458343d586962c0a1e6c9e70bc10f264f385de878b278c2e843c393c6173a1dec09507730fbc08c43b78c9e1eaa1dac9e9007a03b21d9c9f309be0ea6155831887471a6434d8a0487170adc30588190c010e1e67a8cf7055b0ab44f9437f99ae000466c437b839e27b20bbc9e502ea05da1bcc9ed00a227ca1bbc8cf11a20aba013c9f105ea009c17e437593d61c54542871286e32cec59e836f8c2a27ba18bcbbf05722f02187cbdd17be05d64f681750dbe27da186cbcd147a2f3a183cbf917f60c0e0d089ec85ff2fac15e8bec85df2eac5d48b7f146e2e020bfc0fd1729002e0058ba5172a0ba40058341068a2e940bf8b5516ca2ddc005834506162e940bf8ba7171a2e3c5bf8b8116e62d8c1b78b5285d32da451a8b6a82ff2e545a58a291699002e1b8817f068a2d9c1a08b59062e2d241888b3905fe0bbc1818307061a0ba40058e891d0e2b22005c00b15ad0ba61748ae4861b0c345774307860e2bf2181c30316190bbe1778b1c85ff0c3c595417f868a0d041858311062a2dec5be8b6916d62d945aa8b5716962d145998b2506ea0c1417f8b05160e2c0457a817f15e50dd658a810d161d0dc61a2834106162e445c98b7f17020db45bb8b6516ae0dbe5a18b3b144a2cf21b6cb8116fe2da45188b6a86970d2c57882b515e50d2e17f8af4868b2d6c15d8b5c86830c2c18b8b4686170d041a2830b060a0bfc58b8b1916222c145838b0115ea05f45794345862a2c9a1a0c31116690c5e18b8315061e2ca218bc311166d0c5658f800316410c4659682b7165d0c3e177830b16350bbe18182ef16150c0e183830315f50c1e186830715d90c36186830f1d0e3a14563430f80162b52186c2e915c50c2e177830516110bbe18182ef15f10c0e183830315d50c1e183830b1d0a3a0c562430b80162b4a183c2e915c10c1617782ff15ed0bbe18182ef15d10c0e18183051d063a04561430580162b42181c2e915bd0bfe1778ae705fe0c0c73f8e7d157d0c0e0058acc85ff0ba456d42ef85de0bfc7408e7f15810bfe0058ace85df2b74174c9e515b1002e4f08aca80130024541800a85cf0024540800a85cb002453f800a8583002453e800a857f0024538800a800f002452b800a800b001450a8006857b00145098006857700145088006800700145078006800300045068002857300045058002856f00045048002856b000450380028567279c4f18a00856327944f089fe855f278c4f389fc854f27844f289fa8533002c4ef8008852b002c4ee80088527002c4ed800885232754005428d93a6002a145c9c700150a064e2800a84ff270c005427d92e6002a13dc96f001509e6455800a84ef201400342759006001a139c801000d09c63f1800284df1f8400142698fb6002a12dc6eb000d09263748006846f1b9c00342338dca001a116c6e3000d089e3708006843b1ae400142198d6a000a10bc6b3000508563178006841718b400342098c56001a100c5ff000507d62fd800283df17dc00341c78bea001a0e1c5f3000d06d62f88006836717bc00341b18bda001a0d6c5eb000d06ae2f480068353170400141858b7e000a0c1c5bd000506062dd800282ff16e4001417d8b6e000a0bdc0070b6a00120b6c0070b6600120b2c0070b6200120b1c0070b5e00120b0c0070b5a00120afc0030b5600020aec0030b5200020adc0030b4e00020aac0030b4a00020a9c0030b4600020a8c0030b4200020a7c0090b3e002a0a6c0090b3a002a0a5c0090b36002a0a4c0090b32002a0a3c0090b2e002a0a1c5010011050627f8008827f13f4004413d89f2002209cc2c1000904c615e8004823f0aec00240f98572001206bc2b70009035615a8004819f0acc00240cd85620012063c2af0009030e13f8000817b09f400040b984f60002054c2770001029e13a8000814b09c400440a3830a0012050c1830009027e0c08004813b05fc002409b82fa001204cc17b000902260aa800080ef05440004075829e0002039c14d000101c60a5800080df0524000406d814e0012035c0a30009019e04f800480cb0274002406381360012030c0990009017e03b800080bb01d4000405b80e6000202cc0710001015e037800080ab019c002404380ca0012014c0630009009e0308004804b0174002402380b20012010c0270001007e0028023000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x27da33cc2e5139119de48589f68b1b244c4fb42e785ce1632078c0f113d1198633089e88ceb198c4f4428380020a0a2fcc0030bf119be15c815687fb0afc1fe4669857a1bb2333c2b700f103d607a89e881db03b44f440ef81de27a2079c0f313d10bd617a89f08ccb0ad401541d583aa27b2179c2f313e10b0e00282c288df11bc4fb447788ee27da23ac47513ed11ce23989f683a307444f641c1838227aa0ddc1bb13d501a60018068836f06dc4f541bd837a27aa0dfc1bf13d5197e15c86bc86370c6c4f942fd85fa27c217dc2fb13e10bde17b89f08cab23cc4fa464991ea27d231ac71313d518ce38689ea8c631c544f5462f8e1e27aa316c8f713e918ae17389d086470c8c4f94319863227ca314c98713f1002600489d88c4f26044fc46198eae27ba2fac8ed13e916564c489f88a6326144fc448b930627e2242c53113f1102e15b860087ff00242ca4315890a122c501403d807a27c2174c40b05d22ecc5d58ba907fe0ba45d982ef17522eac5da8693172a2e645c2831516d2032c5b543ff825e27a2174c5f507fe2e5417486270bea186418a8b8716da0fec2d6837107be0d2c2e883d515fe286c58046278bea27a45c08b850c320c52174cb7f170a0ba418a461996d202d45b541b9837227aa30bc2d905be0a9a2ccc9f9136e1d0c2cc461593ee159c4fb8173068117fe4f487b30c2611fa2fec9ed033605bc1bd45fb93da05a40ee81d88aff00242bf8594863b27cc18c831d053a010c15845d18ba22c4a1ffc3ff173916e62dc8e4e8bef16e472645f587fe2e7a1b8c371167d16b62d68b4e8be727c401c805505ed17c64f787910eb5136627384d9140517be714896b1c550cbe6a4832f1a9517b6640879519050fd613683f50d12046a2f5c9f105ea035c17b45e9997a09b465d45e1991e320452a8c8285f30be44f840eb93d203b451680ea8bbf0aac23b407193e20bf450c82f880df01c4037837a8bbb27bc36689ef13f2265c45b875d0ece261a0ebc1d713d9174e13689ed09d601441bd45c382e227b22cbc85710aa2812238c4e5031a12d2202c6f10dee0aba200c9cb0ba509b613689ec87f3081c10282a6863f0c7c4f9436d8df21bec157434588e227da1a0c4eb0b2d0cd615a85c2862f27bc3af8a9b0eb50c3e4f78997061b1b143ab430b9032205415742ff823a289c091417f87360e5c50140f79a920cd46a540d190fa2ab443c400b861a177417f830f06222f6c18b840107f2002c1858341068a2eec5d48bbd16d20db407b8b6b16d22eac5d48b3b167a034432a89e881ef2d0c5ab817f16d22ea407b8b4a82ff2d945a98b6316f22e340bf8ba087f30fe45b9840505de2e22200c40505de10045c68ba300162ef22eec30718090c3660c8c170bba301c1868c088bbb0c445eb8427085e10361838c02862310342ee83ff17460c442008b8e8bbb2ee41ff8b9d172a2edc5d58a3917510ffe1888b8b17120db418ac30516dd0c4618283f916e90c161ff85dd0bbe0c4418a85d10609177e1b88b408bbb16b45a845d193e627b45888053161d173e66480071995170668180051a0916fe688880b1a2516f66df83f11b8116ee4f885bb13ea387c4af8e208b7727ac70f84d31c4116e64fa8e4b0b1e39222dbce6b05ce39b2201ce73001239d2200c3f916f2100c2d6834116a90fe620085b706e20fe22dbc5ad16a50dc659d8b3d06e2020c4f445b593de265c2d9c6cd0ead16c60b581dd03ad16be4f681e1008a125225ec9f9097a12b44c045ad9696025c5a641d397522eac35386a10565073e4f681cf0136074a2d5c9f9132e1cc44c345a985460b6414145a793de1b344f789970f8a1d722d2c60d0ec1168e3ae89ee8b431b343ae459f93ea23cc55488f48b3b1d544f7459b811a0ac22ccc9f913022abc4c345358a6a27e2067c389019e0e3a2cbc2ab08d9164e45c88bb055d164638889ea8b1f26a44f7458b8d1a0aca260c4b90982280a2c4c66713d1160605b80bb054d15e62128423054d15de4f983f1064515ce21c82f68ae307944f6456f91de27d22b5c6a30d4a28122b2c91f1236246448e82b30d3a1a7c502455b9c062484702413f800607e409f80688aab251445e89f48aa309840c484988a9b11dc52084708a9720ac32888788a931c8438e8a048a8f1c7c3928a04819b27b44f984fd09ca132418c81cf019a151604d82b0895b20ac2564541947e0752016c02d13e114f646388c5055d14b618e89f28a4f30d462544bf935a12fa291c9ed03b2290424a451b89d60c7a28cc2610245145e36186bc858338cc1608e34873f364c1cf8d948a2b35b46bf45139b960afc6e644fb9caa13ea285c2610239140620a852e89ff29ac29b44fd93e6139418e44c7898e397a27dc4c71cb913e648d891914090fc61f889f289b718e433144d7922227da26ac9ed08c6116c0ea44cf8dea2532266c6330c01132e36482b2899327b42728494898f39641728e5a897f26cc50244bd8e8e1d1415744bb8dea253225bc1ff047507660ec89ec8967085411682b2895b20a41574321864227ca255c2e50ae509161308244895314cc4fc44a585960b14153445385aa114a24fc2b90e761b0435e449d9332260a24dc2b90d821bc435e4499848a294c11f4497873a0e64158449583a627b2241c98713f1120646588cd055d06962c28205034a) (ReplayFast.packedGroup 6 0x18c2460cde91bf122fe2b4855d0a6122f662c8c6085bb098411f42278f0a089c3bf42d789de27b20fec2dd05ae0a9a0fdc1fb03fa0a9a433c6eb0e4a1bb46d586fd085a219a451c78d114522a645489f6916b025c45248ab8d9a27aa454c2a90a99229e11985a289d3098c27483fe914b098408c48a38f262812450cd8b1b3901ee03d8666911f36746d5488199ca0a5c673487584c221c60cf823a896f097c25b41b58c5e06d43184869880a251a433c7011bbe20d442ccdeb10af37ec70548559c5213bc71548358e1e16f426386b9081a13ec2174833849a1542416c7910565209e1318a02903f318463a481d8e4618ca40dc001055d204e303840a848308ec52282408c431884205480593d2184c3e086609007092c12c84988417186410585a2900327a4345860d08fd1fde4fa84c313d61b344af86488fe7222444884f8838f27d4324879f0366071c31947e993e2130c01d82f483db07fc0f647e793d617ac3aa81ba8cc727a42b2879f0b96198a3f2c3e901660f02377c6f30dde0aba3f1c8d313f2108621088c913ed145e37785168fc327a4307868b08fd09de32482770add1f7e45888b3055d1f763d887db8dea1eaa3e5c61b0f221f0e3c48a9d0f0907b605f874e83cf079c0f684968f3f24743ccc91f0565106e20d841513ea265c245478b86de27a22a0c9ed0a8212523bbc6f512b225423b4c28905051d7e154828280e701d4039852e8ebb1f4c3d5475b83ba078424b475982de19ba3abc41f083a0a9a0dbc1b7148606e23aac1dd03c20ac23a9c0c907d20f023a7c25d049a0624123454d8a9a27da2c7c58f13e91d2e4fc8995116e122a3a4c031034619923a2c8bf11820aba394c3db13e11c961cf8d9c8e4327a407a8a2301dd1c7e04080f08e3b353c6b247179a4a34e2208cd251a7d0f7e1ef84108e2b321c64d4713990e3282388c5bb18e11afe62e8c708bcf317463b44298852312a183c307184d17966068c268ba30c1c61045cf981a30822e0c5c10ba232722e0c5bf0b9e32222dfc5bb0b8231ca2ddc5bb0b7e317a2ddc4290b763132214c40f085230da207c307081e308a183c407060e303a015c00f001a0ad402684a5005501e615b80b700fe07f403c45d7914e175a2dcc96d0bcd16de4e689308b5b2734394456d939a17920bcc56d02f10c1618286be86e30c145cc83710b6e2ec2203c305080e16b45cd42c1858216e22f4c5e90b711aee16086ba8e1f17a435d470d9c023842384cdff1c211c0e7008e0e8e0337fc70746ff9bc237c237ecde11bdd1bb66d784308dd736446d046e99b22367a373cd8f1b3d1b966b68d808dc735bc6bf46e19a8a356a36fcd471ab51b666a38d5c8daf0e1c698437f994e0dfa36acca906fd1b4e63f8c928da331f464946cf98fe3252364cc5318d11b0e62a8c6a8017002c62146c18016310235fcb99080d0c1635f830516e11afe5b68b868807398c201442f9cc2100a213ce631ccd10367308e6685d30ba461543d585d230a2005c2e9001630b2188c3d518210ba635f840d085e109c174831117b11afe1ea8c148d7b0f5460944039cca100a263ce57098d16e672385b88d7739142dc45f79c8617da35cce410bed0b0670e82c08bd3386c16044359c3210d22dece17086910ce70a8432886336f4218442d9b7610b2289cdb90a2616f46e245138a2637421c3ccf3070d10ae678842a882733bc209441199d610421bfccb906fd102665b840887f732d41fd43df99620f7a2e8cc850b9f31bc2e0cc5b0b7f31242ddcc330853307c207c3071815101e5d78370860f16dc1838429081e2f445d68406860f0c1c5fe45b7972e16b65b68b8286972c041a5443795fe0d2a201c437080616dc7384403880639e221bc4370b5a16dc73745ad880639da160c2c11c6216ec71342c1858238ea21ac4351c5e16ec7124435858238e2219c4331c5a16ec7114433858238da218c4310b7a3722218c5131ba910b621685bd1b8d10b62898dd2870f10b421883871a0110c62e08d0e885b16fc68e442b885610b41c38cfe885b1704686442b8b7e346a209c41308560e1c67e442b8b82342a209c5bf1a3110462088413070e33ea209c5c11a1110462df8d1686ff0dfc20885e9198d10462e78cd4881310d420485e9198910262e78cd287f710cc1fd85e919850fee2e78cd087bf10c41ef85e919810f7e2e78cce87ab0f5421682e917aa104a1eac30718010dc61b8842b082210245e94371860e2ffa1a5c3fb0b5a0dc41ef834b07aa174235bc6d113dd17362e6803d13d1106e20d89f7116a27d235ac8c10d8a1cec32f444993f21574224460593f215842244601856e181430046b393ee1d9c3b1890a8bbf27dc2ae85de89db253427689f28b5300042d4456b856e02b404780788a2f0ae428b45659232246c2b585648d5f0adc03f833d00f1055e15c819902e2055a266c2b709991aae1c78a630721048e3288737071500a6014802302451aa6035806107191a96031806d07191a8e1c98a270719198e4f486631512115234fc87b152a220a11ec23d148e090229cc9ef0ebe2a2c3ae453393f214e4529853281570aec05545378a6e27e2297c52f13f11a7629c89f888db11b44fb469b8eb627ba34cc75913dd001e00387de8d2f1c5c4f5469180021fa2347c8f113e91a2648689f68d0724544fb4681921e))) (q (ReplayFast.packedGroup 6 0x1edc3d5896b8e821cfc157492784920aca386c9f51bc637a46fe870d0e1e131c49384fb0d7225ac2de49a1934218aa447c88f08591fb63ef87ed0d21299e2c98a638fde1a42530ca0309ba078c24a4a5d900e0db252dc05113d914de4fc848514da14da52bc9ed033e284a527c6530ca214f2463c6f9118e2512471c9eb038228740df464794760abc40388788c471cbc3118812816b02d43238b6b05de2e5434980b116fe101a05ac9e9170202d45b588e2949718fc303872f146d06460c88193054d25de4bb89e894931b344ac856e8b3b2a842ce4a4782620ac2522cc6d0bda31d46454a4193d22e044714a3f8b7a216632088588b6316c44f64a3d91062a4c43c447588da035423a4a3b904220941574a39900e208443d4a37904a188c2054347868e28d614482c511d125c64fa899712e128c6095812d062a11322f0cc910bc231b463a4a2d93e60b241d94a29848628bc11d452d8f3e163218fc9f3063e297c2964a27818a1992512c2a70b021992511c88d10f50be60608a1e85ef27ac12681ba83f327c417c8a5905ed07de0fb81f91405287e0488666815b02b405782a68be717ac2f982b0943719046f54a1985561a8a50ac0951401284e272837a942329641b34a0f8f9a1f543f94a0d892224844fb4a0b8ca619441574a09823228b408d46b793ea1adc2fa4a079372262a500c38f14be0e3214bc29713e127fe1b58a2306c90cce06b8333056127f61f789f289fb014427e49df93be27d24e7c9ed139e27ee4f989ed00921394296805509911e2e3d986130cc1020e041878a93cb27ac26189d893c3244c00182b093bf1a3c54c862c93bb1d0c4db898a93b7217c3cf8003074e0ac24ecc03b037115ce4f882c90ae5275e0b8846c93ab1ffc34849d3932e262a4e8c9ed03aa287c0eb49cf80a203323f4c9f107b21fa22dac5b513dd2736133837a939722bc4da898a939327140de45b58e7216d24e3c11d00c604624e2c6b713e9270e32984ac8c97192c31049b3936e189a077c0ed00ce03ba225c9f903fe112a4d8c3ef012a0e222c5c68b0b1526b64cb89f4935706e404f81ba935327c414782fc933f04ac0968a0293370ce4154876892bf27ac4fa86cd12be18ba4c9c9eb0d9a2564317405380a627ca31dc9e90c7611fa494c033032606e2471c8ff080d21564f882f314ce0bea1b0c36114d20d8a2f7c2bd056510de21b892910aa35646b58d5311c50c462f78c1d13da27ac60488cb0622309461c4867886e24a442a8866906b10dc41a45e9886e17a2376c9290dd910ce21b84328a2724a428946bd8bde1af21efc88107bd104e44084128857220421546d791021b5a1eac5ef07a90d2e2f78310860f0d2c2f7830685d317bc17447118bde0d2c38845bf8bde0d2c2df45d1869617bc2e845c18bde0d2c2e044298bde0d2c214440f8bde0d2c20744078bde0d2c20342ef8bde0d2c17745bb8bde0d2c2dd8c768d93002c36446c380161b0a387c4370e1d0b0621b82c08d7710dc35d4435886e10d22dec4370b791bfe42a86fe8dfb215437e442d925210b2218c9291b6210c24c7c8551bb9190642a8dde8c7b18f432082ae9313192c4158878930f06640ce82a6930b315c630498392a6255c502498193de1cac4bfc791062d25f619483fd140525e64f5824d032a06e24bbc0f3142e03c234bc4e102e20dea2c8c9eb0d2e2a642c8497583a229240ec42d393e20cb401b82fa859b0b3416982a692e727e43a189b90c4d1a4e5d5869317510dc66b8839f06e125c6457879f0c9125be3f788f892db067c12e824292d7382c706855b1bea37e24b1c9eb0b921f04317495d869617bc60e842892b72234321887a86530ca41958a0292ab17642e38334929734d44f98d571ab224e61978d3d1a3e34a249acd531aaa0cbc68f87169267131c35c84fb124d24c63c08aa10efd1cce39989ee925b1e4430d87828927248424989f6924b0fc418c46c18fde15ba005c5ef0d8224b460d892b124a002a496c3d5001524ae4658c0690ab375c3f18dd88bdf2f344fa86b7179d10de2f789f710aa27b21a5c92b0696173421b492b93d627c421b803f0695220644089f0925336d41ed8db2924f39a4201492586220ba230fc64b0c3e102a491c4df0969245612988ab0c310d061a089f6922724b449582b287bb0f4c1ee8a029223067c0d0894690671ca41e5869e8d5302c4419451b93e60aac28d40f58d521a9407a490f936e230c4c5490d87e2226c1c944ef89de13844a7490b85420e6435148ff975604bc5d4427384e6163247dc64b0c9a0aba47bc2af0a7a1b7424d404d809a23ca47ac8b7131523ce017866486df0dbc309836891e32a1c33a48ef89c212d2476c61f099923ae4f6804f13da13ac0b9819d06f508fe3e487c1047e06244f5422d8c3208b434d48e9854a0a0a1edc3db13e1239e019866480f7021c03d427384e619da472c46d08ea0a8405182b091c735a4433cd7d1b16219a198c3310561157e2af853a90e3097443847eb8fd61a4246fcc2f03e630c246bcc1d0b9d0dc66bb8d871b310c164f78699152e1a6a177c30505de0dc246ac0810ea9234e158808106d122ae12688ab13dd23466a988cf9a5234f2466cc2f0e3630c2012c0f101da1a9401282b0919730bc0f28c308757364c1d58d94868b27dc1a28a6108e923264f586c70e36) (q (ReplayFast.packedGroup 6 0x149e58985268b772c4c58185ba8d932c4c364400b9626002c6298c6a898f229c26344fb914e13ea59acac31ad12cce5898c5096632c4c6274b2f958635aa4a1c9430f552cb629e86dd0ced0106020866494a327e434e8a51090920b63c7882c96572234322887a965300cc0154b278c8a1eaa499c8a70d7624ca35bc9c50d1e2adc35b4b25991a316435f4b2386762a12590c9590dea251a4ecc9f10fc225644ec89ea8e97265c4f7456393f2205c3a542d785ae13844a245538aa6158c5534b1f8d7e2c7638983fa8b33230c2cc4a9393f2265c5494b1b94ca0bca523c959129919be2988ab915090fb63e981678e561f72021c06d0086291a051c3ed07fd028605180a1038105660b381590cdd2a664fc88171531229e45389f71ca2270472948a79ca215a472946c39626314436145e198f6178227ec4fd13e507a64fc88c30c51079e0f381e902fd096e12d88a696331d342ff8661036612ca58bc18f13d92c5630c84b30d352c4e6228733188d2c4609d811a89a7134c58541f980720cb40fc4b0f943637ea586c5cd05e92c2e4fa891d0c591c5638a83de8b9b173401f89ea80f3024c19e807894570e445158392961327a404083d912ed103e5818b9511fe103a582c9f307de01445824b07855e28ec3484b0593e613941648318880f2c0c2038a4096072da40658b6a96030c2c34f4aff8f8a350251fca91147d1a4e39a8737055d101e20382ef0d262e52429c62510a52aae1f3885893af27dc3ab82ab13ad055e3ab815690b7135c555858c8bdf0e9c42d85ee95cf27a40948ae695fb0aac2b389b095f70e7404586aa95f30fec6458c9e95ef0ce41534af58676281a579caf30c4d281e24b890b071e022c1584839911a20e22f8c411140d08b62f8822c958b0d8c035836a9073184c41c43fb958a0fea1efcac507bd102656284088dab2b1436a437f958a0dfa579caa30b292bc61588497051e0da2577c6cb0b1517be2f782b08fc31f844f84aed86720a6e14d828295d7026c04c81be91ab0dac1b3828f11a92ba629f8543154d02764fb82ab0bbe027423642e78a860b9a438c58510e12b9e4f480350e410836108820d06f5017e02c805f07112b961c9806507112b8e2ae85690c5121661e3833707811b8e6948d4315c21b646b586e31af61b9c6c586ed1b3a1c04548885910692b866a1894a893b27e440b849c95bf01444524add93f2208c313497993d600ec4bc4adb8c6e1ecc3d54ad991762a0245ecc8f0bc217b445e4a2f80a20bfa506c99713dd25b65068493056121c64b68a2f10e12b5e61787231861278624989e0924f06d44938630898b13144f8433193ee19dc55a868881ef35246a580f70661278650689e095ab027423b4ad384ae1862568c73b0e7a0aba567c9f309d6014418c4acb91ea27d232fcacb0cbd2b3636e865e921f1cc448744a189e612844a64acb82ea1b744f689f709d611b2564c43913e12a1619f86268fc3134c4fa895913d507c64f481f1150a1f82563c24d13d6269c48a4ac5995a095c65542e985d230746124ac39ac20cfc6af44f389e627ca560c63f07152afe2fa8ab50add04c64f9829d072604c419045078b1e141c3144aaf93d61ec44c9404d832e0132075c9e907b200ec0754aa783c6077c5014a9f8c12102a53ec94f153e2512533cc090bca27ac61c8c3b1196306c2e74a238616288a4dec9bd001129564db8731132e23d2116c22d05651f6e3e986370fb5266e1b687d30c6e1eaa2c8c9eb0b961642417c99b06691a2e1bc837a8b2306c42c841f183e227a2307c82f0add07c6307868b0b1107a60f481f1092d28b644d8878940f354c19789f293f70fc4516499b807e27c2440c9950c8110864fb855d08420d02434c95910d11b4e4ce86788d9f1b4c3678c81190631e452a8c6c907720ec41e88788dff20244a346fd93de265c105464193f2122c5538594886310c4320441388621bf21fdc3fb08250f561ea8c3c85d30ba461f46418c821bfa215c6411bd90e1e2158881070e34ca3e4c42b1a5d1f162158d2c885b36b421644f389e627b212bc7c513de1f2412b89e88f8b27ac3e289ee91cb23944fb40cd93f603323f6c7fb0fd9257e0ae8a6691d3057453e48119022281a455c4c312bd0136057804c8d2f066c34b4253849a094c455862e847f1ecc11f41ed8b0e07b23a4c2d50e91057e16c88e882a7057c0a948f3809623ca1a3c41d068d0b3e16784171335192e412864a92eb25d44f649e38e660c0c3d2823a8feb0a5c4f187f48bcb1af42f24aad911a18e443f471f8e3e27a247bc72f11ed2aa627c85650f7a11fa550c809100e0aba519c9b50b2904860908a3302352a664cc8530952f26e42984a95882e10641534a938e72122a474c41711d12a466d5842c951b1cd45404a8b833a2a260278664950f032405880cb087627a2541c9eb0b92264a540c6c50cbd29fe4fb891d0ffa1a0253ec155101e1ffc53344cd8c12133253bc9a50c55281e4cc8731140d29d62c38a3c94e7054c157459d93de167430c491593de1f14366859d1229292652489f494e3171419a48f78c1628da1f5c3eb0781054e0ad81530e5a23da21dc88d087529be06080c5054d1bb637686fc91e702bc0c588f280a7014c4f64a6b911a21fa4c7cd990a27263c6d385128a8f30bc2a38c308a1701442854a698dea) (ReplayFast.packedGroup 6 0x1c44f9860b17120e2c184809701622b7c4f643df8c1227cc10c89eb13d209344f7872b0b8227ac4f4824d162e27b4058826107bd17063d589ed04da062405883de87f70f9c1638b4c87bf27dc4fa88ad043227c44f589e9007627bc39584f30e8227c419789f713ea22b410c8da31a4230241a582e90d862ccc62b8c650d9e229c5338b3118c2178436a86d713d627a401d8b8113de17b437c89ed183a08744658a210bce322c65284090f8a1b7c34c8b95077a23fc2df8c6d0e2617041fd83df1a5217c45708b35165e1b945a747418f562e644a689ed0fa6202c3f08a2f00e226ac09384388d3313cc5c88aa1129e1f845cf43cd80a60f32304c9ef0c2608643d989f90e5627dc4f584f313ea269c18b859d0d3227bc4fa82190f66184c4d3859d0d8a27e44f585870c111a6634c88ad13e6191444689a70c261ecc4f883e7058e2d3458c86610fe20f1c01f84d305e51a664f787b30c26269c2ce86c50e560c5c4fb88ad1656223432289f3100e2a841f7876f0e822a7c04b876b04e62cdc0588a408c131cac595864513e6202c5508b8b0e822a7c04b823915be27b210cc9f713de243c4fc89f1043227cc163858707ce032442c4219843213cc4fc89eb15a634d44f889f3065e27bc3098d2118120d2c17486c31666315c63286cf192e0dfc36b86e113ee27d4456871d129a269c4a28aa10e5e182431f8a9f14ce2cc463085e1194610243e28d411aae2cbc37287bd07f6327c522877d0ee21de42c688dd0d312b4e4f486a913d9219e065863f0c862b4a38ec72d16a50b3669089f113e634d4197871c843327e410c8a53040a081c4f88867059a0fa4064885890cf27dc4fa855b13de378c62b8df31b06219a2f8cd210be227c2433cda31a42325c2f68c0906960ba45998c6513f207fc6368c79191e328c20487c514a638fc36186cf06fe1b5c4f88e1313e634d41978d410dbe355c59786e510ce2cd446883fb193e2914630831116612cde4f7872f0c7e08b434fcb370cc108664f5821913f2161c064824104c227b210ccb6313ee27d44568da31c7e325c4f785ed18ae13cc1888ba504322cc44538c610d3d2d8e5ca8c9718ae0bbc5338b3118c227bc6d18e3f0bda1a7a520cadf13d91ef66d18e3f1c262db44688b348eeb101c3548b7e8d3f3484604834b05d22ccc63285e1194610243e286c30d9e0dfc36b89f11c2627cc69a832f0dc2350410e8d570bce2cbc64586e516c62db210ecc0913d627b460e88cb171908664f789a70c262234520869f043a2a843ba877304321a6210ec9ef134e27dc5568613113a225c5208aa1043208742ce858d0f7a1f1c27c4ba59a42325c2f68c0906960ba45998c6518da31e46478ca308121f1471f86c30d9e0dfc36b8e131b460c445988c61148a327c1fd8d2915c2350c59786d90dca2db44688b34974734f45c74ba1994610225cfc69f13e62e7639482f2973730e459842f385e60bd25ccc949156e25125cbc327135122064fc88b711012e161a88b849727125c1c94b918c162e225c7cd5316690bde01d82f68603099c1de42f386020bca1d1c3a30f3d1e3e645878e971b173c293460985de229c3048b9497170fc4184887f0e522d72511c63f14452e26397861e87171cbc1c54b87864e0b0a5c2c09107111e3e69e8c9f07f634a23a0c7410c1119a63c7866897072c743714b7d8fc2167a5bdc52718c52d3e4fb8e1313ea2db45a78e3e96f3149c35f4b77892e166a2f7cd931b2a0eac2f74b6d9be627dc4fa8de30ab62db22ccc5870b3227e25bac43310bf17dc27d45ef90be17ba5b9cd5316e32cd46bb489f913e2cd25b7c9f3053a0c9c1904b63993e2d8a592cc63164924a649489ea964b31b45228c7516492db66c18d7d16d1166e1c9838f053a166a5b5cc9f07f52da66c586eb0e4a1bb45b3ca910e02286c6fd8e0b0b7a24ca5b2c9f915a212725aecb5d13e10a0e151828287770eec17a4b6387f62d864688b3496bf0ca45aec2fd143a0bea5adc95713ee260c27c89af0b192d662e083de90af1c0450d885710691dde45b877696af35e46c3839f1b312d5612a81ba85cb0b945534b538dba2a023a4c04b015e1d225a7c8ad169d2d462b685d4921f2664487402b806200aa5a7c99513b92d361a683cf017e0f025a5c09514112d2647482ae968f0cbc68f471d8e2e1c725a2c7f111f116ce4f789a70b651fee4fb89b716051fae3fd87ea8fcb0d341e787e48fb71d0c3ed4b4384da28a259ecb3d13dd2d064568776967f267c17f4b3d934e2cee366859c967327b427289f295a727bc15789ed0e5a1b145698550896f191425b4b37836611fa186c613134e0c32468cd3513e627c4690832f11a11d7e4fc855d0ebe2cb61fc852e96272234330476f8f661d9c3b787ab15820db249ac3ab05620e9e6c983a71b29227e69a89f31a5634f449a4009913e0022476c2bb0ea9182630488ec961727d43f88b0a94e30db453882ae80830aec159402d805a0102581c9f7165a0aba561c63f0c45290639788ec8d731ae427d48a796062902371cac3114e1b8a386c8a70e1910de56188a7086d25765898b0312b9219e4538866906b229c41a471d95861c72372cac30dc914565618514860f2c0c183471196062c4c38845bf96062c4c2df45d1960617422e0cb0316261702214cb03162610a2177cb0305dd)))) (q (q (ReplayFast.packedGroup 6 0x271c0664965919a2b5c159482784b2209a2fec2670bf914e64588964846f27bc3638631046e14e24b1c6130b65132e4fa879f0c922c2c26544c192c60aba17ec32909820bf25a4c9270c912ce64fc873909392a5e4fc8743152d2cde0f582b0966b27d44ac88b70add2cce24784891405175e6948ae11a861d7436c8d8b0dca1bac2eb4b31856210e4024832491ef194447b419b8346066a597c17506f52a9608e892b173502764fb855d013913ee028826709f525d60f589748f031e045528782965325541574b1d8ab2280a1d1c91912360e8a46bc559014511c62618470823b179446b873e81af073c08e401393ee157400940c7818e035c18d44fb87de2d2a216cd8316ae1c94289842d09f52c66024832d063d066e0cd82a687830f9c1e049ab98ae31844d589ee8a6314c455e848a8b3b16744f74aed991610223b8c7e10ee2253a569c7910b492a763418a9d09ad2b365a883cc95870db432182ae9557058c365842e9033205440c836d0aa922ce4fb88b30dba16320f4c9f90e8626dc0f4440f93d22e04207484b9bc6360c6c586eb10952aa63218a9f95422e62547cd570dc92a1e0ee88e285ef0bdc4f54437919e10da53bc20701820902538cc6114891e26694861b93e634d41978ba2884f186c3c44403884e100a533c7b3164d20466bb8810949f0fe44684a418bda2c72511c7b3062d234605888d087d702cc1f5456b8f923502101c2030ad5287e2128579088e287a50bc89d1379279e547878892bf104c4af4995932a216a4ebc78b0dca215a01fcb39007d27061fc824d048d167630987b30b3926ae2f386c2934b194c3288a0b0fbe25963f789d4885f1cac4168760881b1034217496193921862425c6ed0e4a212a4afc42d1071170653785c091d329145b5448594f2121246ec2c707d523560c9834707f10c364f787350f660c32468c24d03121702453c2ef0b9d224e6ab875c811f023c33348778e562b6a01fc9f3007e13ac4f644119a3e1042435c33b02fe0e3a42dc8af13b91c5e3c58b688e2736346ce441188221c4c69a8716908b26e447a47ed868e110415347db87b22352009c013001e275a0abc2050026055a36ac7b70fb518260a8860882bb05540ae87ec870f1b541c3437f86fe0e1a36bc6d50dad131e1bf86d6884f131c213440d898e1032372cb2f0dc91e2e5978d7c8ebb2cbc6bd43d587aa2cca174c2e91665102665284088e7f30ec59845698ad227044fb471d8e661d7225bc0cb096d07e60fc89f08cdf19bc4fc46b782aa257a13ec7c704f91a5e40c8b908c8722cc38e402b815e00aa31ec6b713e9188e42d89f6850f0a1c57644a18fc212822f8c69713d9145e39f88b30dba145a1e4c0530791176e02989e70bb5064e0c985f0806b00d409481e1008a01a21dfc7c50d7e2e0a08ec44d02390e2e31e81ad14e100fe4fb803f115a27d210cc18b030e0a9a01fc9f113d613cc4f9803f00760e2c1e782f30fc2253c43b89ef13ee27ac4f8803f007627cc1c583cf05e627d43f083bf043213cc311894e871700fc1df89f704320e2c4fa865109e6211432889eb13e200ec52e83d90c850e2e4fa89eb13e627c401f803b07161e2c4f74845928a1e6e474836c871713cc1c5478b93ee0efc10c862391ee297438e8aa0807f27d44f483bf0c8a27bc10c83bf13ee13cc01f89e911d2188c1b68944807f00fc4f742178f721ebc27c403f807e085a2ebc6ed1b3a2d9a13ec89314ed00fe4f483bf0f66184c4f889f7043227ac43b886b100e198401f827d11ee0db213ec3c70c85085e4f483bf04322cac322843b13de226444a8809100e27a4322888d13e227dc4f584f30c261ecc2ca85ff0d2600fc0d983c30bae259410b864513ee1de447b836c842f085c3cd827d11ee0db213ec94d164e09f44b089a504e61a6a10bc809100e1a4c4fb885b0f16048c5508a5d042e2b323c5c8450f15223e39587aa9093322c58e48119b1a223a3c5c8490d0516563c589e88aa3085422a43bf93ee15444fc88c3043226d44f789990b290eee1df83ba8c8713cc4a2877910160bd22a8c6430aa2161c4f989f1058e2aaa321c0c90aa118fe31f8643055d15464fb82190aa2230c40889ee8aa327ac4f689f90d5208644f589ed13de13cc4f489f913ee229c2a8825713ea2b0c30989a70b3a1b14550895b1691229e4f48ac3111a27dc4df80cb150e28e443d8809108e2c0a42bc6e71b161bb46ce884b952220e66f989f713ea378c2ad88568a4f149c2f347bd934e20e23cdc9e90efa255c3e38a768efb2aa44f444fb943637a46fd8df91c16381c2de84fa8ef31f842508771915a27d23b7c84b108e0cc23b5cae7092d06fe0df8a1703790c461888b308e83299c59847139aaa2cd21fdc58707f51b7e3288aa08d8717b464545f791a22dc209dcbab02762ea210cc21913e513ee1608433098e17dc21384fb0805086610c84eb13d91a661f78b848c13056c51145f1818a2ca22e0c261048d09ce41687670ec609ca2ccc07f143d0f7e0e089c50add0e2e4a7887b0fc22e7210cc9f713de243c10c405780ae03b2184c1df16a908664f8860913d227e410c89f7061216641fd89f2861327bc10c872b13ee13cc18486510f52293c4a28aa10dba2a044fa430987be086430489e913ee1e743cd89f513de13cc456871d173225344058aa10fc2) (q (ReplayFast.packedGroup 6 0x19443298745152627ba25bc7a70f5212dc0ff86530ca227bc4fc89f50e8a265c549848313861dec54044b793ea12dc3d387a913de19444fc86530e8a265c549848313861dec54044b7819606542c2874f096e27a2240c9ef0c1a2602026c4810b0a1e9c3d489f513e6194432986450fbe27a41308051009a2e344f78a4f1502206a5dec9b70c5112064f789f50ca227e43298481132e2eea5dbc58f0a1a18a2542c34d15092ece4f983ef05562b3a551cdf3120637d2129cb1709e62c62079c9f50d9a256413b40f193d203c4079803d04a528ce5e486cd124e2cba41acd771b1a1bac3768701177a20d24dac46306f5189e4da8a331546189a5c6c17514ad2da64fc88b70b5512164fc84850a690e5615583ef07292b2e2c78aca8eff05d40b9877e819f158404a8267019e046c03682b0815704d40554b6386862d8a58ec9e9089a2ecc1584b0d8b9a27c21d9c54f1639042e0c688ee803b042c1d94019803a006419f8497140129364f882c916190f561ea8c2f05d20d2c6048c07149a30c21e1c9f10b9a0f0a1e2c9e9007a0f1217ec2c905f92d6e55b8b5a94c729745314b4f969e27b22dfc5bf13dd269640689a493371d0c4cd402981f600a2214c42916d12e0e0088b8c955710a45db4237846e27aa0bdc17b155521164118844965f2f0c4fa4b19965e27b2391c72313e501c6164807092eb25d44f64471859211c23b8c4c30ee12ace58c89f2942f1f5c50b48778fa621da27ac4f309e913fe4fc84ff0a5d279e4fc86291566122a101c34904051e1e0408b82816f0d4410380b700f5187e415861e8b53279c3c3434f869e16a2026c2df0099055e0078156946728cc4fc4be58df627bc1b686930c0e11125f1c01b0032237a5f0c01f003a237a531c6fb06da1be41858a6297bf20ac40940a98152030c2364bdd8106192a5edc6c5088912f64fc89b709792f6645b8a92836f06dc4f543239bc60c8a4afc0b900ee0a9a392c43906410c8e6c1872506e2257a190c9f30642288419145318a6227e214dc9f3101611c44f84285850a0a6a5d1c1b504b516be14b836285b71ce44cb862882170b6c4f9410980921252083c9ed04c216ba081c9eb13de1b3439882570b4e06d44164029824e041c0858109020600a25a7c54103ae01245a7402383ae008c1bd4949974625225ebca4303a12f561ce836697a725644f5803b13e12f4603f82f8979f27cc275805114ca2b3a5e6c9eb09860bda55cc8b716412a5e4fa86cd132e09da4b9c823152e2ae44b94bcb87f229bc43a4bc993de1ce44f786cd0f621bf2101c07f04052f1e03f8368978b0fbc08d403787b200dc5784bc38d9a265c324404f854e261c02781da876727cc1f383b29783228c39587c2977f363437586ed0e021c3c20186b90b7a2ef67058dfb14362a441cf8d9c95ab0ce4144836894a3005c00884470ac20e222bbc9f307e215dc51083208e8f163c4cb8a5087d30fc41f4887c86eb2b54236424993e210540c68585098623bc16489f28467092411983748053073c24a80290561187e3a3861e977727e439889b7090523262268a3111912ee650889f08d871b0c4f74bb796d22daa4e9c73913a5151605682a700960bfa02ac0550a8926a64f88327053a15dc43e872913512ed64f6818d09c2242c2d789d193da1d54158816b13a12bae5758496976702044bb4bb18eb61f6a5d7c4ad14a9262e4cb87451315166605688f30b320a9a4e5c9971046272a5d6c7d312612e9e4f6818d09ca2cba12dc20b04b60aca2fec9ed09ca01442fe49b18ac226c25d2c9f309e60de418c8a6594ca0c6a5d1cabb128d2e7e4fc855d0eae14ca5cec289094a0a0a2d4c4230b5103be4f483d901dd01ae0358061071d01b60368063071d2c065508b0097230a9c2528b8d930e2a22508ca1106c92a9635e89ed183a309455248bd98c231ec45e4121803a00640458497071d0196032812100da019c1b2406580c201941b24b3b93de1f0459d4b8b93d2184c446847e948f0c0c5234b8986720aa43514b83873a022c09380aa96e30b1c4f847e793d627a44f8803b01de1f9a5b6c08b0d5601b408d4b69880e1af46128b9b18c616ec36189ee86130c244f54b679c1624ce2de893293af378c4eb4b6387960faa520c959128d16fe2df8a40837f06fc4f54601972a23fc2e842098412180259bc9f9095a122a305c9ef0c162cf21f6c3ed031227aa46fcc2f186227b446f8b36936727e43a189b296af026404f89d096a7125c4ff4b2f83c201242a049a1911626822d9c5b3059227c255ac64f111d244e048861691930a7c23b472387de0eca2fcc7230bf1183e46484948b6b09b459740af815e19922d9c9f512b227d44f785b313f21ce43d885b5134e1b3445b860f091516ce37a89f5122625644f7872b13ea27bc4d387e30d9a10544fb89f1084629ec3d885b30416184c5a989e90e92293a489c9f512b22d5c4f7872b122525d60b48974922727d44f789a70d9a1ec4272820b13e2244c2c28470922706d411b82b30fe217d455a89ef134e082c0da89130bbd2d5e4fa895913de1cac4fa89ef134e1b344f882770b3e1ec410589270b0a11c2447c7d3111d2d5632783ec96a706d42654b5181221aba4cac817132912e628a86e6865710e4158829d064901c625c832b00e12d3e0b482b0969b06343aa81da9697) (ReplayFast.packedGroup 6 0x2ebc45e8c610c0e38fc29b87b70dae111418b8a450d9a1d943598409043a2b0449d87c5096e384c2eb485f93ea27bc4cb89eb12b203cc3d88a328f6f27e42258a6d09fd1b6e36d89f68ed30a8c3b446eb8ad21584314463d82d207743bf462d938a06da088c229046a16c410b8107140e125c0888b8906f6170c53746278f6e27bc34986cd0c0e186230dc7cd0fe621f22d4cbd30fc22c6c4f841db809207840ed4565807207840dd44338c4e27e2160cd350f92350436c894b0a2a1d746c586eb0dda1c046ce8a91143637ec70585bd0582103442f84331c0e37e46f485131b32186c6c345458c7a277c31687e1036d0a964f982a5159d0b965a689ec842f27cc2b28bb5045e08e4172854515ba03040628217046a08a44f88347175a0a9a2b2c22f04720b9410b89f5116e27e42ae84fe842f27d44fb88ad042d157e52d8b8c842f157c10b822f04720b942a28235045215942af89f3055a27c41f78ba48acb1a040ba868a8abf02c44f48bb5045e08e41728545042e27dc4fa82350452163434188b302ea1ffc4f689f300a22e342af87a115ce2a8452589ee8abf2f0c4f74217976a032405889e913ee157c4fa82350452032c4b989f713de225444c821713e627b448c8a4b13762a8455888910fe6228c2b287cd000e2f6c2d48a0f13d525ce06480b113d22ed44fa80cb12e627ba507c17503ca1dfa4b9ca4b1376191c55081551562283c5e1455f976a27d45ea855f13ee272c4f7455f97aa08bc11c82e50a8a2ed44fa882312e62b2c19d855e97b71bd45934bd5845e08e417289f90ac213fa240c7b309012f0e525836d14cd2ed639589ee844f1f4c31282268db71b6c5d8c9f7123e22b43404bad93da2d960288b4f93da05c45a6c4eb06f52c6e58d8990968727bc39c85a2963f01dc1bd495f92be1a2a534c7d314d12c762798022962313c41ff4b0b8ada0f2217dc32705f526463f08bd305e91ee64ab87b91122264431542e585ca27ba584c98d13050b9639582e495df014c279837a95cf2514279837a953718b454d86548c3734a430d4ab190fa2ac443d4a9d8d9a1c62172c2e5016227a2518c89b0c96191a172c9f504920304062875713ee15e43f182350452292c4dd8aa105ca0fc45588a3106da00043ff89d514de01dc345869d11b6253a172c0cb0f6627b452589f504920304062875713ee15e406487e3047208d411482211542191c43e86fb15061bfc39488891122299c55487e112a60a443e684f306f227cc51882e7140a12541f283f705c926ee37c86428faf1bec323400993761f5c4b4800894e327d44d38b0b15de167a124c24913f11a2e279868a8c37186c6bb45078ad2141a518c0c1046a08a42aa84f306f20dec03b8a6f004202e418c4021818600841534a21892e2842505c0451621273e3e285d6877f10241df49b983ce2d3a382c09f01321dfa0dcc5cd0e0a06e2447c9ed03c20422325c6070c9506064f4888d0f661654447869703021be4580499f93da11c437a89ea92f7202419a448d9462121c246899e92ef27c426182c903f124c60408bd491e72ec40dd48e784a2091a466c99713e9210e14b89f50f3e22bc347481b905620a437742fb851e0bea3d3c75b11c5175e6b8839f0bad1e8e4f6875b0efd137e4fb84df082a177a280c55d0a01065e0cb82d511cd1e764fa88ad14911b1e5d68b43126119a636386688eeb273c4f940bb85d20f541a586bd18361dd46034031817600c45c1477f93da075c51081d88ef71bd44a4476b8eda10143b5880912911db64628807129d1dae202853d12990106466804111bd1d7e414882b095a101437f47458afa235a0a6c80710122d920a5c14d0296136446b469d953a27da333c1ff13de315c5384249916e09222ccc9e9024e2c2217bc9eb03120bda2bfc9eb13ea1b344ac80f3080a2d222a2c569137213fa25bc9ef18ae11d663685ed163d11362ae833b12150a1e19d848a8493265c4f3408580fa02143334201808a0bfa054c9f907f21212026c9f5049208043d3879d0f52194c05487451386113405489c3104619144f4859904c20cfc02689f70f4e1e744bd89ef0d8a2ed414385a2889b27bc4cb86c50d6a16ac3b685a2850f1e543c340a9819619144f4824d15ce15fc468864f0b32098419f84b7009a27dc27087a70f4606544fc8415040a081c4f78287015205d40b5876b089a242c42088430efd1136158844d0f0e1e542a285a9171102a64fb84e108ea02a22ccc04d13ee15744fc85690402194c3a285ab13dd15fe100804d13ee1e9c06587a904461614115823113f2193c32986451046270c19f874513d22f442bf8a0d15c515fe15c89e913ee1384485857f057202a40ba86b513dd15fe2cc841705522e241ba876a815327dc27080a9054e15140258127169909264fa82490b0a27e432886530e8a2a4c4f7424993ea01344fb84e10f4e1e740658195049227e420a864f0c8a27a413088d113de0814103833b0aba1a74143857f025a0f4c2a289770002020c5ed8a0a8aff01344fb84e104c215742bf864513d223444f7819515d209843d387a90ebe0004054835914151d7e1fc804b092915fe1f9857e86b305d456c428793f20cec2ae869d13d20934573826111e6293c3af85b1050e0d6458e410b8986114c085474f81060c5a124c74f009a09244fb474f93ea))) (q (ReplayFast.packedGroup 6 0x27b411a822913e603045d98051169e185a088c0c9045e08e44fb815b062627d445b8555019608bc11c89f702b60c4c4fa88b713da01642ae833b0222175c4fb41118a9621e455c827113d60db416b81108aab1554415805904e20db419f80cb016227a44fa87b9116e27b43a185d710fa2ae45cc894705ae22244f589530c3e0a4408887cd140a26345714555952627ba0adc9f702b61f8c4fb89ed00b20ab411a82290196032406085d70a9621e4138836d05ae07d20adc9f9083e107453740598aaa27b40ad89f7016227a402c87e313ea032c3a180c9018a030454a85d70a962ae443e887913d6222419f882906da0b5c4a3861f02221f343ea8b0915c5187e53389ee8baf202c5d945bb8f66266c303861e8aab056c4fb805913f2107c20e8a6e88c327bc39c8a2288b726dc2d5438f88b626d200cc08d003107d64f689f307de014418c8b1f0041056e02c87e3042e360c6f189f5046a08a4065815b13f215544f68059071e27d40fa891d052608a411a821700b2056c4fc838f03ea11844fa891d0fc629e4340868302ea1a2a230c9f5123a1f8c230823504521a2a230c68308b6118420a81d707460cec4f5875b0d4515565ca80b10192031406089e916fe15e43ab89f10aaa01dc53780b908c627bc0ba8da30fc627d42dd82950df22a322ddc9f50fc60e8c6908e131c7e360c6f18c57181227ac17786bd05d2002c6f9855b13da30745528c670d9e1a7410e891f123a232c63181d3135617842df863a8aab348417786bd05d2002c6f98e1313da3074552868b18ce0e8c34e86cf13d6302410e891f123a232c63181d30b76178436186d708121f144f588cb181234846d18e3f0ab627bc4dd82950aaa175a31dc4090dae273a231c9fd17490a56068888d10120c2c43f42938fc605d4231868083eb08a40ad89f90d2618ec0fa87cf13ea0a4c14a80590fc608d405880c50182044c4f485790f5e27b40ec868b074627ac0f280070f1a27ba31dc15b13f21a4c1148235071e1a2c02c87e30d06107c20e8a6e83eb02c44fa80c900b2056c1c786930d2a27e448f80cb13d2162c06280c10eae285c19887f30dba21fc43e8aa103ea18ec3d989ee8d2b08d4114868a8d2727d41c7805908c605d4198807713e2045453780b91749186e5908517154117763cf869c8aab315c2df438f81920e3a1ddc9e90f6627d4065888d0b2a184c5c588010d3e17343cf854514e20a5c3f083ba871f056c4fc8059071e10942118a6e871f032c05889e91a4227c405a86bd05d2002c6d1856902b638fc4fc89f50ab6016410b8de3047208d411782211c261774403880914d225ac3a08c670d9e0e3c11a822908c627cc4f6805105c90e3e6f98555067627bc62b85350f6622f42c789ed043a1b5c1c745dd9c26032c69089f1016a1af4174800b1b4615a471f89f913ea156c3f182171bc608e411a822f0442034419d8b2113da2a9410e853518ce318c2c786cf0bc227bc36b872b0f660e3c6f9841f083a29ba2aac18113dd0e3e4f785ed073e27ac6b885691b060efc63687730b46025408a89c50f4e0e3a25dc69713762a8215fc2bf15d10e8e4ac84ba82b726dc0ad4295852a1a541d1415b93da016411a822902b6116c231837b00a227ca0adc9f500b2177430d833102b601642ee861b0452032c06488790a9620a41b689f30abe15520adc0590bba186c4f689f51016201c4048bb30ff6056c5d789ee899f2564267461b819627d405889e90d2620a4415836d12d21d0c06489ef0c86299c550861a80d7125c158806b14211a4e3f189d313dd17762ee80590fc61a4c114823500b217743f189b70d02118c3454693936e245a32cc497051e2e1a2eec0590bba08d411489f302ea27b43f1869d00a20b922eec175046a08a4345405980b227b2280c88910fd12f628089f8877f315c4d583be80b327d411c822f00b222b445b831313ed01664f980c9097a27bc11c80cb0e5621f44f889f5045e0164238899f13d62abc42f87dd0f621b342ee8537088a02c432c89e880b303246d18de3042e360c1cf80cb097a03446b889f313e20cbc69a8d21016a1af4174800b18ae3194367805918da31e44f785ed191e1b5c37085150dce1bb411c872b13ea08bc7098b210e82318452284090f8a35046ab875d1b163674548869313ea2c8470980cb10f20cfc0688d7113de02d46d189970a9620a41b6894509e601ba349c9f91c7e13fc2ae8838862727e42ae84fe80df1af41748c5718ca31b463c89ef0bda323c3a08c61148a10244f5800b0d9e1b5c10b839f1b06378c4fa8239043a12dc03789f71be6156c160406f845208d444782170b622b8c24b8a1880b3085c4f78239019621e419f872b13e227d411a822f045218543db8747115a152c41486eb06da217c2388945128e13cc3f0863d111e125c5bb8a0100b2023415889a9094a0c4c0378758897b032440582171a6a02d435e82e90016315c63286cf13e627c41978d211b46360c11c822f0d261be437a8aa5127e267c10e88bd1c2626ac36b84090dc21f146a08d570d662024403839f13de27d425e8baf1c7e13fc3db855d096e1e244eb46b3976627da349c9ef0192201c4048693101602d435e82e90016315c63286cf1a42368c10b8d831bc627d411c822f01622ecc4f489f71be61ecc533855b115a190c55284bd055e) (q (ReplayFast.packedGroup 6 0x314060857913e2032405887e3002e27dc02c8235044208a40658179026221b440c413193d2223443d89ef100e20244b589e9111a27d42ca89bb134e04c42ff85cd03662a84104879f054a0aca1d3cd71073e26ac20487c5075e145437386ed10722a446ce8d8b0eba355c69a8d40866327ac3828a86848702c412142a58fe21512121c2431c2608e405c89f1065e3484604834b05d2002c0108e3f002e378c10b8d8316fe101c3a08c670d9e0e7c69a821d18c6178436b86e10662005c3f189f113ee088415289ee866335c428a86e7135610243e28d411aae1d746c58d9d082620e454880c91b450c8e4fa8d931b2a0eac49a89db00060e9a152c9f50196269c1dd8180848700844fc8423084a29ba0fac63d00d505e627980c50182257c0fa40b9804227e405c8423084a29ba05cc23913ea005c4fb89590dea145c3f18235045e0884114877b129a2a8427982b703ea1a2c05c80770b8101ae2b0806a822313c446b406b86762dda02fcd831ae234846948ae10eba362c5b08322804715944f54021802e27dc01184f30fc601640bc89f1002e27dc4db89f5044208d411c82290486085c4ca8111004613cc3f1805907e2147c28889ed09ca133c4f5802102ea1dfc3d181e103ba0e4c14e806a804327ac4f687e313ee0fc4198858d055a248400f805f07262b943aa87a311c601dc38280210e4905e64d9882b10da20a405e84e513d902f61b689448047030401180bd017229ba011c7e3002e27dc11a8221045208e40bc8023084a090c5de402382f201dc4f88217017a0a7400b89f5046a016411487e313ee0fc44f6877f004607a44ee89950a3e1444436806b157207744f54179941a27d205ec235045207d200bc01709d627b200bc9ed002e08e411782170a3a00444fa805907e208d411480bd0a3a085c05889e9046a08bc02c82290472004415583f102f21b544f5888f06722e4a05ec2a500a2202c05e82d915722db4485817713d5005e4fa855d0ad22da44f74011802e00444fc841d08911476114823513da2d9453742e78ffe2c1a127c24f0aea134417344758d2e223458043d386760a9c1fc8bd0875f1b6469a8d4083fb07f45b143218aba2bd2061cc571179003e4f9800f018627ac19d820706422e744f8432187f2064c4f841c187de02541518a5082f7101c2e741318f66184c4d3817a81cf039c17f400f801e005c1fc412781020ebc1e98368824b049c0458124822f27b40b989cc8187030c1888475043a101c5bf89f113d627b40c5802b13e5030e0e083210186108c1fc40c393de101c5c087b305de2e5431b8b7f022e155428e85290fc627ac39983f90002030c05c89f513da1c7458b836d0c961a8c112875b0262253c4f883d913210c86188855883831d0410e8474826313cc1bc8494822f159c4f7880b0a3a14a44f5873313da0c4423a83f90ab2087405c82ef080e2e545c087b30c6e27c401d89f30e3a014452e8b170c960fbc190813107122b9421c8755022e086c38281c08acf2dfc2038741043a11d22accc970cce2daa2aac0a707f215545bf84070e82087423a4555801a029c4f5819113e200ac4f9454d984a2e6a2a5c6670811141e54d89f488eb27bc62b89ab03fe11d2035c33b00d513de3ea88a28543265c2b389f7115e1baa08fc9f70562125c150836b023e15320ebc02311ca075a210c9471292108200fc01f00361962221c29d13e5061e4f587e7030e062c22144f5962627a226dc9e90b16136a22ecabf13e911664fa88b10d81090e39987430485112e4fb868115761a22009c9f709d6004a1dfc83d0f790e464488ab0865b27cc06882ab12190c3663c8c8e85af27e42ae833b0a6509c64fc833b173d04364fb89f50fc60314060875713f227b42eb8743021a0b5c37d86f9166e265c4f7410d93ea03140608a950eae1f8c10b8229046a01644f685d7164227ac1f885b1020e043419f8a9313dd043624b8a070d5604340ad41798b621b544f54177820e27420adc45908ba0dea09fc7cd0f550456500850706cd044619f833b0cdd01d62bc847080b304fc03a811113ea27b402c89ef136e22bc08a89d2827f27d408889bb13dd04564f983ef055a09c441589f1160a0db45508ba51289044e1ec89f080832b5c020410f90122cda03ac075016227a203ac07500b227b41568b0513e103f644680fb8c2619aa03ac9f9067627c41868d71042e0e7c22584f313ea04444568e1302b637cc71f89f90ab630741ea800b13da01641568d831bc608e407d83bf089613cc4fa8111115a056c4fc89ed00b20ab410b8235045208841d189eb0226043c07e811507220e243ad85590ac2238c0ec8075013205dc24b8179007204fc03484f7065a13d207dcb95016203241778b7f1b462a941d18c671a4227ac604821d0d9e232c63185e10dae315c4d584090f8a1b8c25b85bf012a15845d480fb07110e9e4f583ab074e17bc3aa803911c606ec4e28b7c861b27d406580c9061a0a52225c3bf00b20ab411a8229018207d21dfc2390896056c71f89f501960efc064854a877f27bc2f6839f18da37cc6b88c1d07aa315c6328c79191e002c36889f5022222b4709855b00b20ab410b8d831bc608e405880c916fe368c2038aa513e2348423186d7074608741df454b861a0a520adc9f9047208bc189841f083a29ba088c11113ee) (ReplayFast.packedGroup 6 0x27e2016c0c505aa069c016421d843a27a200dc01b13f1093e1eb824e803f0a7400f407180e227c229bc80f0a7114b669080ba8a5322bc5dd451f93e602fe16380be816b1b3c05a450197420dfa05ac0b506fd047617786bc8177140405d834b05d2002c4f78c5718ca1b3c36b88bd023a0bbc5ca8b550621147663685ed061911d637d84748a0302ec1a582e9192e131c00586cf18ae319227ac8c3136502ee05d86bd05d2002c62b8c650d9e1b5c55288bc89cf2e5447f830686730ce43b4445b93f21f8c54a89f708b627d205dc4f501760bbc5ca8c090dea101c5c0887713dd02ee05d8c9709ce131a27acc570d9227e4177840717022e546048c1d07aa319436784c70daa325a273c00b0d9e315c632406d811601b408d44e3810a0ac21bcc37909e627b40e88a430d150fde13583f7162111f61ec89ad06c60a5c524447b88f611f444144b78f9a2f0224ec6510ca627bc3a189b713ea262c4dd89c287ff138c1ff430180a20c020a6c9410299122e3df800688ff27b42758173022e099c0288bd688b30cec5a944499b060dc201ec03d007618ba221c9f5134e1162216cb2d13f104fe39587ad027d0dde4fc83770939104e4f786111679102639587d30f950fae46589ec877714b44fb43ab8196191411d43a98b0a105429d42cd913e0b321d3c3cf07d50b36166842c871b0fdc27383fe822f27b402884eb022d00ce153803317210e2e44a850085b326fc42942a5932e1212150c755010f021c1c6428187620eb45534243802e0f0211ac051099108a64f486450b2908864fc8b39157a2a6210ec8f10b110826101857883f7125c1588443072505860b2816102c60a0447e827b13c224ba0f4c9ed00a2295a0dcc9ef0f8216820d9c5290a1e2842047c1fb011d05b65eb837a826334d44f983af0dc22d1c3e240d39bf62d9a017c2a70c2e00bc5c140bf93e60f9c1d440b993e60a8c16c8318816b22f45d0406f93da062431e405f93d2191427a40218bba27da00dc53514f612a200cc18d1425005e4f789f10366005c4fb89f5137608e41178217004205e40f48019000622b409887b313da01641f882350452032c00d89eb03ea090c02f8baf13ba05440aa85c510c20e2c058867480bf30741ea800b016a2a9463386cf0472016410b89f5002e27dc0108131045e05e40d989bb0036087463185e1045208d41f881e90032000c4f689eb03ea2c942048387096e1f241d7839f065e384c3d98d83019634d46a08d570dca1b9c60e83d5016a2a94633821d18c6178459284090f9238fc00586cf1b0602e402f8da3111a184c05f869e803722b459088071012189c550401993ea04c400c860d0f66260200cc9f5002e27dc3cf81b30036348460e83d5001602d45528c670d9e256410e8c630bc21b5c110823513da1f84011821704520cc449a832f115a384c11c822f004205e40988d831a6a1b840698229044208d44f689f50036256419887e10046005c4fb88ad004201641f8822f042e08e44e286cb12520acc00282b100de05e43ac86050e720a840358019091501be110823513da06cc4fa89590fc2008c10b8229066224d46c1832f1a4230741ea800b016a2a9463386cf043a318c2f086d71a6a1b8459284090f8a35046ab86e50dce08e400b89c513b206e47098059019605b44fa81b312b208e4117802102f2005c4fb81e90676090c39586c51a4222b470980b500b226545d789dd1ae205440aa886f017a368c279806e82db38fc05c84b71b46017c432859481a71a3c0698b2508121f146a08d570dca1b9c0b689f50366256400b89f7115a088411a89ed0fc2008c114833101a6085c11c8c1d07aa02d45528c67043a318c2f08b250812348400586cf0dae24d4709855b1be6378c6c1805910de20c46d18d71096e0b020b6c9dd1c7e167415240d3847208bc10b89f5004205e402c83f10f6e01ac39c848b05420cfc5bb401b865e27d400b89f7115a08e41178217004205e460e83d5001602d45528c670d9e27b46c18235044208a469a83a70366005c4fb89f5115a08e4117802102f204c43d982350442016411482bb02da183400d89ed04120cc200dc43907560eec4f6804900360aec065888f0eaa00e42798069129e034c350886308fd0eee10489ea87570aec21c81b3002e27dc4fa88ad13da0164158829d0aee202c231894e874f1e7c69085070c92271436686cb0d8a238c4f5821d06620acc0f08c63126a1fc42f08d710dae1b8428a86e71a4230741ea80b5154a319c10e8c630bc227ac0d9801713ee27d47098239045e085c010817913da01641f88235045207a40fa8b2508121f1412189490df62ebc71f82a5896e017a121c0b5154a08745928c1d07aa319c63185e1036627d400b89f7115a384c11c822f042e00840bc800b0d9e360c02c80c910da368c4ee80b884131b3421741b3847208bc4fa802102f204c43d989ed002e27dc11a84e513e20b244cf8471115a12d44c989eb098a1fdc2e586cd01e6249c306842e82f3163c4cb8536826302c44f440b9881238fc4fa89f71a6a156c6f98de313e2348419786d70dc21f146a08d570dca1c5c25b8b60804327b405c8c0906960ba40058243172a0bbc3a08c670d9e00844fc80c5018215e4709823913e2085c0648da3065e348471f80171bc6360c10e8c630bc21b5c1d3802113f2))))) (q (q (q (ReplayFast.packedGroup 6 0x13cc04c82b1000609ca0dfc05304da08c40c7852313ee018c37a89f5115a125427986f906ce0d8c14b82e30c1a181c3a6875115421a3c3b8879f013206fa171c29700a609b40c7852313ee22b424a86f5030a19143d982e309a21f8450e813d05d6141c4f984f102fe02940a88a2100061af43cf81450aa10b8e029826d031e148c4fb88ad092a13cc37a80991442000c13942559306253a0dfc00314410266136805303b205d424a84f30a4602640df815a8463045403189f504da014c0c481d902ea148c4fb84950ef213cc3d988ad0ae20bdc0ad411593e21e8408a41b981620bfa08ac115031a163c4fa84c30c8a09b43d9805304aa020c11881b884ab04540c6853f04da014c4f984e50dd508c60d68671162a00143aa806100ce0fd402c82fe8373111422a89c50d9a25e2055c08b015506363ad864504da1ecc029836706d61f6c041828f08aa1d54338813500c20fd402c82fe82b727dc13486450f661f543b382730b1a06b43f98674814b09a405282550cc2115444481ad0ce2085435683cd0b721ac208ac26d00a6021c4f9410d835a2c5205fc02315d5018e03189f0810f0634264406380c6056c04380630c8a09b43d9805313ea04340c781850df228ec08a86f9031e19143d985230eb60d9414b83170c0e29742c98b07108e27cc32386bf017d04564fb88ad022a1d6c1b28297062e181c52e89d506d904564fb88ad0c8a12540ec84f302ea188c08a86070816213c4288676821b27d404380630c8a09b43d98053042e093c086818913ea191413687b300a61b5429181b906ca07840ee841d051e0ac410d858f08c104364fb89f3021a1d6c1b2828f0eaa086c2c7853f0b460c5c362860715422e642798745154e0f8443b89c6821b22b40c4849503b213cc0ba894515b20434550415b849227d208ac8ad14ba0db44a788db13a904363038316810f018c4fa824913ea04542c2847113e5018e3d089f100a609b40c4806313ee148c32286d506ca1ecc144828f13ea1d540dc87e302b6043411885f109c2065c0b682a708be021a118c21b0b1e11844fc82db08d612fa10dc74f06cd06e6029826d0312148c32286d506ca0a3c3aa89f505121a6437189f50d32014c13681890a460a3c3aa82890f6617c44558a6f032e0a9c03e82f90b4606e4118821b138a1a5417181b68dc711844fc88b705b611ac25fc7b9116e191413680531732251c57789530b861f4c3e684bf14de271c44483e888c3014c13681890a4607740f087b3062e168c04189c51442055c53787d3138e0fcc1f18ae880c7018c23089f90fc627d44db82da88c327c403187e304da014c4fa811513e61ecc18b80830c0e1184303808303120e6c3d186eb02ea13cc5408a9e88c30d9c2c7853f0b461bac36284f3153d04563d98053084a108c18b808314de065c1fc8a1e80c71c5c37180530e321b8c4f889f304da014c4fa846b049e230c0c4894509e6073c24a888f0e8a118424b81e303be020c1b3811515e22ba429f80630dc91c6629989f104da1ecc4fa831713e6020c30386eb09e62e6455086dd15b11c5e4fc88c313ea265c5dd46eb802e093c0c481cf092a223c3a28af1154e0f8443b89c68ae309b41d186cd12b213cc38c8571092911ae3d9846b08c21b143038aa08dcb0f844be46e38dc627c42c2847113e51b8e4fc89f5132e22bc5dd446b968626b2233c46708d605b236ccae914411b564f681890eb6148a1b2c7b306ca0dbc2c7869a8d97025c45246c9858e27ca097c343078e237207ec12f01f917be44989390bdd1b0e6c18d8686cb0dac4ff836513d2020c1ed87b30cc11afe27589ec8d7b078402480688a67153c29f85328a17005c28545bf9a5216fa07dc7b301f5120624089ee8d67098451746ab8aea239a34cc58f132e0b5a34ac19f11dd11ce12c8a28867b27dc2378a7908e506f60b8833d15ed026e04d809903790bee17d89f08d2713ac31d468992d226f216ec0b105b90a962c782a481ef03dc4f945e58cd61792337c5ef0cd734d469e466980620a9a333c7ef11f519663cf82b30e3619a218ec7850b6a1e02100c6cd13e904a60948200860713cc0e7831c83ab0c0c0ea4407880e1cfc60e817a8ca71e5418b416d82da27b2328c9ef0bda2be2325c23704160acc3cf8b448c6f18dc4f6463d892e0d9a31dc9ed00a209840e7442b88561c3231bc39d073226e2313c4f309ca253204fcbcd013e279230fc9f30c2e2eca1d2c9f305562c121d0c75507420e9455346058aba0aac34c43b980a20ee202ec9ef0c26269c59d405780ba015a177c2ef0e7e307445343eb8aee2dec1f58c06816b1b2405a45018b3a1684367851d0a0107d60fa89ec8bff23244fb4307823a0c1a2f7cd590eb9179e6ac878a8bcb356437245dd9aae1e2a1d7c7c9075d173e3e48d428b8b1f141d745bf8f8a350a1eac3d518cd002e1ea800a85d30ba463245a185d2319a2cec2e9001516564ae85e68b13257435f457792ba318a203c4070bc9159e20386bc85df0bbc2f242fd85fa27c22b2c72b1785023e006808e866300545ce4151866227b20a5c1510c4d051e0a3814a885310a42df455592c627ba22dc57908b514e640b890e803300644f64235846a27b21d3c2c7074d0b6e16d89f8899f2e5c4f842cb916e133a018c2cb006113d65ec89f885ab13d44fc41a795e6) (q (ReplayFast.packedGroup 6 0xf1c4f8401980ce014c4f8801913e6202c13687d307de2dbc3aa8017138d006600c802713e20f5c1e880670eb6077c0f183db0c8a09b40298ab110fa0fc434280d913ee01844fc83b3072601b43aa829d13e50186322887d07e2018423189f3053a1d5400b80be803300644fc85850f66191401383db00ce27c41e883d70032035440589f9098629640ee826d00a61f4c4f9806502222ba206ac1df03c627e41d9875b03ba07841368053156221f41f88685072601b43aa80d5022a15ec5538ae913ea0434510411583be078c4fc83b30eb607740f083ff13ea2a9c5748a21021b12ac0418652803327c40138a5900ce07743e98019021a16142eb89f7136e01644fa410d901627c426180530536175c4fb89b713ea016428880648033009c4f883d707a2019c1ed864515620fa400c858501b227dc4db805913e9039e0d5806281b307740f08553140d0066322802707b61f4c1f48067148609b402989f3160a0b2400c847105461dd403b8a6f017f022c56f40a5909210da04cc0d901cd019e4fa802713e20f641e383db0c8a09b43d9805300ce09b4029808713e5019e0c484950a46076427989f702ea22b41d187d30f9a1f544dd806703522a842ed86070bc61a7c052866080cf27dc4568b9910fa253c0c28b5b0bb609e42f18675080206ac1e1406593e60fbc4f881f916de01941584061918621ec4a288c7030a12b2013c02713e101664fc88af05b5009e01381ab02fa016403384f3017e026403381dd03c2009c0d587b300c2163c08a826d00a61f4c0868ae909e227ca08ac75515e20014041822c817f27e44fa82cb078601f658585d480cf0264521802702fa014c2da806713f227d427a8829105612b41b686b480cf02640ee81e1004e06ac3d980610b1e019c3aa8af1000a020c11640678a8609b402981df03c61f4c0868ae907660fcc0908217138d018604c875b04da014c1b3836b051e1d5403080670fa62f144f9405980b213944f94059813202fc147875505761d6c03e89f51486009c0d587b300a616d402c89f70f3e04542c7821b0ece22b40554115813202fc14787550576009c0d5875b00fa27e44fa805913ee1e7c14b817d022a04cc30387df13be0f0c2ea856d079104ce0d5817d0f66111438387d3079a02942f14115813202fc14787550576009c0d5875b00fa27d4521805913ee1e7c02985b50f66086c3b388ad01550436045813307c6046a02cc9f900b227ca05fc0990eb6009c1b5836906de1ecc2c7869b035609b402987d3105a00143aa806100ce2f144f940ab8d020ab4582407d81321d6c01381ab02fa1ecc4fa899700fa0e944fb8531095a1b14055828f11da210a055c36f061d01f601380990eb627d40be899700a601f44fb81ab01560a3c3aa82bb10861b14256885a815716141b5851108e227ca052c401078501f62c28a4303ba078413685f109c210540858845089a2744190807d07c60fcc36c4099804e06ac0be826d00a602640c48523092a27dc27989f5115a0e8c1e185d50ada0f2204cc26d00a6021c4f94063959a0f0a013c02713f2018c46689f513f222dc3b38482804f27c43d0802680b315740458394804f009c0c689f50a7e150c3ad81df022a09b402c809906ba029445680df13ed02963f084a1128e27cc40580be8133014c1b482eb05c20294456851b13ed0166013818d13ea018c32287b300a602ac04184450d9a02640d68671096600143aa806100ce0fd402c85188157009c0c689f50eb6290c0f281dd03c20454031864504da1ecc578836915aa1e5414b80ab021a1f8c45688b711762adc4fb8a9d0aba0264303859315420ad45cc83f9085a2bbc11c85c3010a0a9a086c75b0f2a02ac4fa858f148609a4322826d0f66014c2b880990c0e1d342b7868f0516043413687b300a604f43228291130622243c38674827b2e644f98aa106b20b92086c9f713e62aa44fa84f312d21d1415f898281bf27cc15583ef179d02fe3a28b5e814b128418f4099888a11544e2803b049a06da013c06304da1ecc0298231031e1bd4291849503b227dc2798175004e27d44568099010611144e288e301d2056a04cc063022a08c401380bf00a609b40c7852313ee1254279853f0a861bd40c286450f660d4c04c87e10ee21db44058a5d17ca27cc5ae8607138a13c419480a511c502661a9805304da148c4fb89f5115a125437a8099092e00e417989f2817f014c136818f0a4627dc4fa88ad0a7e150c2c784950dea061432287b306d20a5c05f87e1143a04f4269856f07be27cc3a680a509e2280c1f0897d01ca037a05fc05304da063c29189f713ea22b429f854303b205d424a84f30dea27cc27884dd02b600ec18481bb14060ca407280be81bf043422a40bf87c20ff2013c26d00a608c40c781d902ea1254279852313ee045437a818500c619143d989f5115a06fc06f808300a609b429189f7092a13cc32287b3073a0e6c1aa802709a21dc440589f316ba13c421c8329014a0542013c3550106014c136852313ee125427988ad03b205d413486450f6602fc04c80e9092e198422a80030072009c444821507762584405828d04fe095206fc36b052e0a3c06f89f7115a24c40ad40df84e61f8450e82eb0a0e27cc1718083000601a43cf80df0aa10b8e158815101d2056a139c05304da148c4fb88ad092a) (ReplayFast.packedGroup 6 0x27a41f6824d03761d5404080ea83b31cac30e8791063906fe6368b79183a17420b6c20f042605b2003c7ad0f9a1e340034183830a060c3d541b98f621bd454e41b78fc622dc27f41a993d61ec4366820b031b27d44f586f512b21b340798b4882b7157419d8073049e005c1a382ab006600342168451071e135400f826303ce0a82039c07302ad053612e824d002e07fc123414b8a4e1942099c63b09c5048e0f28540822b17744254101905a0452004c009020227e44f889f30b0e0f1c1a182c7048504064fb8101136e01644fa4101801227cc00b89f1058e161c1f3885880131ecc099800913f21ce432287ab030a27dc4fc8135095a0b5207dc4ad132e216a06ac7490411018639c89ca801717b45764009801227cc4f88585033e005c16484e50c8a04cc029872b02ce299c4f5899f032e108c212845b087a0c7c193826107f2295c264808500a900264fb8133026a00244fc873914ce061425682d4801327cc03089f113e6384c099813502021cac53381851b460e7c0048d83065e35c46908d350bda19140b38311183a0f5428e8c6d027a31d45768aff1126362c6ce8a9100161b4436b86e10a2a1b9c21880d280c304cc09a80fb002e052c359806101a903ee3228295111a19cc33f80fb024605f4580414b826619140b340d39be6034c4fb413d98ae3182069c9f51bc6156c5d78a1b0e0238fc069410184ba27dc4f889f30266002408089eb027a0adc00b81890ac20cec50a87a302de0704019413d826627dc4f9800913e204044f58135154227d409e87b3031201bc43b87a50ac20cec4d88a15055a27dc45689eb0eb61e8c24b81750006094c01c84d7129e1dc44e4891d11b2096a09ec0170601040609a86450fba1cdc550877b12b227d2004c9f3026604d432289f7020227cc099864513ee002409a86450fba1cdc550877b12b227d2004c9eb13ea002439b8607104a188410b8300801327dc45687b30266191409a826700a62a84558814b113600243238a3d030a176441f8841173206242798aef092a05d40f28a7f08962ec42c587f3027a1e7a0a5c217060104063958a4b0aca059c55082171472231441089eb072221e444483f11132226c426850b15be1f0c080878d01b227d209ec797000d04d639a86f914cd04ce395801882431cac00c411b857a07ac39341158b4a0aca086cb8f0bcd03f6283858f0b5d039e4cb884481b327dc4df84f90ffe1a0c067c44b02ea0de205fc56b0bdd009e694802681331194234837a812b2dec293408793d61bbc260406d836206ac3194067812a17ec50580ce80cb148c0f0832080c7205c487406182fa039a013c5cf0cdd00661368053003227ac603802703521f4c4f889f3065e191400b8d351a42201c4058c1d00162e541de83b90bae0fbc45382ef18da025c04589f716de0f542f68a731496237c367830d17be204c5608d8316f61b5c71f88731ae231d43708da3073e2bb428a86e715fe224c6c58d9d152210c40308e130856144c2248b611092315c5bc4061833e1dd202fcd711069009e00c89eb004e27e402f8ab913e9017e00c802700a6067c4fa89eb0dea27e43d98a8309ea1ddc25684f30b6a1ad2013c019004e16144fa89eb0dea1ecc5418ab90d9a256459089490fc6164c4fb8607088a0b5a013c01913e201843e9801913d608040cf87b30dea09b402989f513261644586805f004e0cec25e82cf0be2081c11783f908a61992013c9f71682118c4f98a5f004d01864fa89eb0dea1ecc5418959164225243f18593117227dc34c814a80bf27ac4fa89590dea1ecc4cb88b7165e2a5c217860d124d009e00b82c91695006600c888d0c8a009c19f805f0ce219f426680fb02fa0cec1bb405f804e27c400c805300be03640a6833f0c8a09b43d9834d13e62c14535808707de0a7407e405f804e0cfc00c83371655009e3e980610c8a0064446806d0c2609b43d980530132017c0be83cd0bc610041e1802701b216cc4f940278f660064309805304da018404c805f02fa1914446806d079a178c20083c300c627c401387b30032184c029826d00c2026402f817d0c8a223403683cd0bc6100403283c2804f1dec4fb83e9004d01962d989f280c31f4c033801901b204344f8806100ca0b1c4f9406580ce191400c888d00da09b4029860900ca2cac4fb881506da2524031822901aa06e2030c0610b0e1d4a030c019111a191403383e903121ecc30989f100c209b4029860900ca034459589f7017e20541b689490fc217ac3aa849509e62aa44fa410d8ac627d207ec0bf0ea903660c4864500322234036826d00a6202c0d485d7079a27dc4f985e307de100406c83c313ea005c35988ad138e0c0c1d140d993e60fbc06a850a80c705f4385806281ab223432287b301fa08a2033c7d300cd01b60d681ab01f5019e033880b13e2130c3d980190c260184322826d00a601b41f789f280db03540ee806d0be503561368053010e27ca036c08b141201b408d406793e2006403389f70442035416885830ea5035600c888d0c8a0fa44f884c30f66184c030805301a203540ee80bf0ae627ca06ac26d00a6021c4f940bf84da022c50483f500db04d45c540678032223432283e9004e27c2032c88d0c8a0fa401389f080c300ec2e6805e8033006419d833f09ea27d2013c9f305562f3a00cc0270032))) (q (ReplayFast.packedGroup 6 0x21dc37d87d3026a1ecc327872b0d2e2e2c185888d14ba0db429e868d110a1fac416866d0f85029633585e681370fbc0288105025604b4530814f0a9e21aa031c9eb014a00644fc89f3002e27c40318587025d018e6d18c09069616742f68c6d0da22e5417785a10a3a27cc4f583ef04c2026c00c89f913ea348436b855b1bc60e7c6b88189119638fc7098d83183a018c4538df316f631d457685c50a2a1b9c37687011266382c6fd8a1b152236746c580271092315c5bc40a593ee00644fc89f304c206241f78062813727cc4f58c0906962e5417785a10a3a16742f68c6d0da2232c00c8e3f13f2384c4f8832f183a229c5bd8c7500160e1c04d8c0906962e5417785a10a3a16742f68c6d0da227ac46589f5115a27cc60e88a716f631d4005838713e20cbc2ad8de304c2062400c8e3f13f2384c6c185870446368c0a88d350262037c1918df31a422bfc54786e70dda1c044998e0b1bf6286c5488d9d1b1617745b0884918ae2de204dcc5716f221241d78d211a52173c2f2809b002e04ba04dcda301be2d8408a408d97561a9c5d44089813a2cc2040c41f02b10116022852280cb02341ce8a0080472c6425080228033006403288c3136e054c4fa89590ebe274a032c9f701be27c2031c05109d616c403240198e72020403180190fa62b6c09a86fb175e27d200cc9f3002e018c4f587390312191404088c3136e2c8c00c805107de098445286cb138e2f7c4fa89bb01f62a844f881550df620bc05e894915ce13cc5d287e10136041c1c181fa810327cc4fb89eb0e7206244fa8997116e014c57184eb12160222031c7390102230c4db8063164627a44f589f30032005c0c4824d13ea26ec5d7849d0df6202419a86ff13e21f841ec83b5030e0d742d4408987de2bec0bb408193ee037c4f84053867e0a1a00cc9f1011200240408053014a1ecc39c80190306002402980c313e227cc27582ab037216ec4038a3c811327c4077817d0111061e4f5803b11e505f64618739136e2a144f483cf0d9202cc4f983c10b0e01644fa40ef93ee022402989f1014b27cc275851e811302045aa80810c9e0fb40be881713d203bc4fa80891056001419f805313e227cc39c89eb049a230c4db8aa9176e08ac2798151111e029424a417d811229544fa40ef81121be437d84ad14aa27d2052c4970fb5022639c808113d627a4044824d067e27dc327805307da02c44fa8997116e0014571822b13e2148c01d81e103ba03bc48582b08113020432789f70d0e175c43c4081810202240be80810e72029400c87b30306030a0bec8c31056186c4fa40c3826a12b2052c9eb011202044f4817d01660f2c43980a512921f844f989f516e22f4c061417d972a047460482ef0b4227ac465840f16f617844f488ff1702167436780890102384c6c18da3102e35c41cf89f309f631b42f68c7515da0e1c09885150dce27d46f18c1d0ab61bb438889f11a42212406f80271be6315c6c5870116b20b32061c24d030d029637c86fb095902264fb80df13e102060408a5513e902064fb80df13e101f657889f0800b001402c89f701be27c203ac9f90e72092202cc9f9136e016202fcde31b060e7c42b405788b20a3c46f40298a2e03ea002c00513d62d540be400f8052035a002c07d03fe27c44f489f30412017c4f4803b13e601f4029864f07da093400284710592022421183d900ae2892002cb810ace01f402f8b551812101c061873313d2193c126803b035a26ec4f9807507b2015c007889b000a17643238bdd01d5003e7098da3073e2d54007852d1ae2360c01d855b1a42378c1608df3068e08141178b9080eb06b44f4808103c9017e4f989e900be0b1c3f2405f80fa27a44f9802b00be081c03a405f80fa368c4f981ad00be06b41078da313e606b403e80df1be6360c19789e90a5a2e042b385ed1196139c5cd80c3026234d46908aff151e018c71f8e1318da156c60e860116f631d4690832f18ae378c5bc80a480bf31b44658b8113d2159c2738b9b18ae318463a852d0bda030c0988d710a2a384c69a802b11fe2e54197855b0e66348457f88930426272c71f81bf1bc621245b0805f1be60d1c1fc42139bc604c428a8e13137622b42ad8d8301be0e7c6c58df30dce0b046ce86ed001e2a444ac86f50dfe034a107c80d035626ec45689bf11ee06145508947128a26944a98969027e165c23d891b0f261b4a061c5a10186152a0fcc33b092e28020d8c791084d06b64f880df13ed062e1a386688057062c01541ab8f6a255c4d0417d93d61ec436689590dea06d40be4081836206ac04089eb0c9e17640d689a7000e26ec34b81f9097609343f7820f07f627ca107c8ad13d600ec58080d1110e222c44e84f90a8907e634b8ac283cb27cc327803b07da2d5425d824d03ca034444b889d0cfe05343e9872b115a269c20487c30f3e20b43c9878d0fe2134c4c1862d11f107961fd89f2837327cc1f88a65124900fe01f8318830b29743cd417d83ca18ba03ec9e900fa06ac0d8808111a227aa040c959037101f604089eb0d9a1ec44f589590dea18bc0be807d0789020646889e8800b26fc4dd872b115a27a401d840916aa226c113879f056600143fe80810fc2130c0c281f884130d0c1d341f98a0e28ec13a82d883d7105423841e582fa2b341e24185830a1bfa040c9eb0c9e) (q (ReplayFast.packedGroup 6 0xa6211842514de09840cf84e505920ee41f78051011602442bc802d0c760caa00bc9f913e2005c4f9801913d6067c126809f00762f340028423084a160453d84e5059219a45448351040e01ec4e08439038a0c7a00bc9f1005227cc4f487b3003227ac26187d3009a1cac00289f90846109453d819f09ca005c164894300660cec10380c312ee26a40994029803227ac00289f9084610941308a6f13e2017c4f94005814a2d5400c819f000a021c058826100c900164fa80cb13ee22bc01a8005132e1ce405286cd0f6200644db8029093a1bcc3d589f117922d0c3b180ab0f3e171c4bd40cb93e627e406580350626081c11282d70a86157419d80730a66034c04380b1014a00640cf84df0c2e248c0a3814116aa2cfc35980ff0771034e4fa872b006a27e4065869906760c4c10380d3006a27e4065855d00e6006408589f0819727d44fc8087006a006439580cb13e203bc0bc8205040e114c07689f281df27d44fb80d281db0ce433440d3915a06a2065c035003227c423889f2810f021c4fa89970e72032c00c803513e211c44f940cb916e06a2043c9f113f227a44fa80a50d9a1ec401a801906761cac0438699059e157418980730c320fe41038607056a042c2c981a8810f00d44fa89f9067627c4065808702f208bc102820701a5021e06580a513ea27dc28b872b13d21b343d886190c0e256404388b10351034e05289f50dea2abc58689f306622e42065c03513e2006423889f2817b1ec455a86f30051029601a89eb003227c423889f2806b27c400c89f5006a0e944fb40a18096065a04dc6a50e3d024e0da864a80cf27cc021861e80cb27cc5d98bad12260ee2031c3ef00a2049202fc3b9012200ca021c091077100160048004806b161402c40279a42233a011c17108f10066011801913e6009c4fa895913f227dc2ae82ab09d6004c00b86f516aa1acc02883ef0bae2e1419d8421072605ac4f88043094a0c92013c035004627cc4fa89590ef6202c45683a313e2005c5aa861b0d660adc02883ef04c204940138462806b27cc01189e90c8a005c37a887702ce1acc136805107de271c1dc809113ea2564456877b0c4e0e8c4058319004f0c0c1518986804727ac0c4802704ba00644fc856113e601bc01189f70c2a13ac47587571632024c0fc4023804e27ac00c89f9004627cc0c4833b0ac2019412e806f13e210e41f7803503e9008e00c89f913d627c4127802713e6062412e833b0ac2008c27582ab0e8a18dc35140238046009c4f9801913f227c46f1801700be368c1cf8d831ae230241a5859d0622168436789eb119630745bf817b16f6178469086d70bda27a40318c0902f627ac4658c570a4d018e57685c50a2a1b9c376830110ee1bec4fa89bb06761584032825d00de03dc70980d3152236746c588931a6a2bfa02fc5870185008e00c89f90676019c01389eb003227e44f9805f03da03bc327824d04ba005c1f685610136019c32789f30046028425d89f4804727c400c89f913e6009c4f580670c9e0fb402f814d0afa07fc00b825d0d5609340f686970ac227d445681ab09760344037889d112e018c1568a63027e2aa44a4802309f2259c4c1859b1146029204dc9f70c2a004c27582ab02e610740ed833d13e200ec334809b01ea024c1588139140102964d7885d0da5018e515838915ca08441d0877e80bf27e402f806281430fc41f380d080cf27cc01384fb13d21ecc18080cb1716099c1f7805113d600644fc81890676019a04dc9f702d6028419e402793d6062400c89f9004e27dc2ae89f3055613ac19d86a3073a0e640bb406393d2005c07780c313e1017e32785870301009e0318d71003227e401389f313e20fec6d1852d065e348404d8c09069638fc70983111a6a04f42d086e10bc2145407d8aff1126037c02f4063803227e401389f313e20fec296832f1a42026c03189eb002e17b46368c090696232c70980ef1a6a2e043708c1d062205ec2d08b7b0a3a31d407d8aff151e27e44f883fb1b4600ec690824d119638fc1ec844101da315c018835f16f209c4424805f16c234a4052409b93d6378c4f985ed18da30241a588cb003238fc4fc8e131b06161c6d189f11a420cbc296809b1ae20e7c05e89f1013600644fc839f1ae214b44f9832f1a42161c6d1806313ea26ec6f187d30e5617b46368c090696384c6c18a6706221bec09e85a10bc231d457685c50a2a1b9c3768d3515fe224c6c58d9d1522037c06940bd9702101c69a8c570b421b8445e8c610a2a31d43738aed0dda2bfc4498d8b1b3a2a4450d870d0a260dc45b0884916f230740bd409b804e27c44f9801913f2161c11585750afa018c07789eb0312093401d801713f2026c390402798120d2c5bf84070b42147403189eb13e616742f68c6d0da2232c00c80bd183a35c40bd8b7b18ea2bb41c3810518120d2c5bf84070b4214742ce85ed18da1b444f588cb00c630740bd8b7b18ea2bb41c380bd073e35c46f1801913f2360c2c38da31a42171428a86e70dda009c4248c5716f1009e6908019073e35c46f18e3f1c26360c0138d8b1b3a2a4450d870d0a262d841b8410593e234842e28515020a212462b8b78820b005c0618da31ae227ac0c48e3f13f2384c013805f00a2056a07dc9eb0a962342077c7d310ee04d423a40c387ce0b1c42c40bd93d2) (ReplayFast.packedGroup 6 0x16140588875001214ac13089f30a420fdc028819f0932094401782fe801301f400380b104c206942c28875040e067c24c89f30c2e014427282510b0a067c13080b1145e04441f780e1001228942bc82a3096a019c1928143167d00660e1801880fb001c35489eb13ea01f44cb88b701e622dc4cb80070d5227ac4ac8261016201d4398812901a612642d381030f2a1bdc3788787175e1d7c4fb88bf0bae113427782b102d6073c5ab81d70096055c20e83d280fb01f427d89f281af2a8443440d3916e06640ce8a4707a627c44f982a308c501f600386a913d627d44ac86cd1bc6384c6b88b95023a301c17785a104c202c447f8c9718da147428085ed1742034c2ad88ad13e60e7c094833b145e0ee403e8007016209841dc809113ea22b435489eb148e261c151846313e101f624c80dd01c6039462b802d170231842c488e90e2a0ebc69585150b9e19bc374807d0b0e368c44f86ed1aee1c4c54880af0152100c04f85bd1c162c3c6f98aa30bae29f203ec26101620244031833b00a2156c7098a29040a07f46d186ed00fa08141cf8d7111421c4c6c18d77070210440d9808a80fb2a4405780a9081a027c2de8e0b161e37cc27581cf00f9035615b807f0ed62a8c01640d3800e098405889f713e6014427580d50afa15d419d855d01a60fbc517802f09320374071850906c20d9c07c80d68197032c5c340d593ee27cc275800704c202c400581290676157415580d3145e126451480dd01c60944246802f08de143c0b5863c81a706740cc89f704c202c42ae83d3002a107415482711152150c06982ff091a0fcc2be84e881a707240e5846c81970eb41d88a0281671c046bb80a90e2602ca061c92b0a9902fe04f8402817b027c2064007800e27d201dc2ef125600ea059c403147e027a057ca1b0e0502b62ce86d08157167436740a99c7e1c3a052ce3f0d75027e71f86b8811f0304099408b894a03b2016c59f0059021e17382ae80e701cc4fc407b823627b203ac73101cd019e19d853280cb1a4c4f6405f8182023a02dc149028d016601e859480630b1419c400d801a00c2026c0bf13e500f6203857680770c1c5cd4035915a254c4b3894e805f27dc24684eb0bfe05ac1a2402b966617d2014c5150dd1005e0938b32800f001c00280750b0e001c002807506860f2c4f980b311ba27c2007c1b5041608dc159400b8aae09ac1c6400980a2068c16f80ae800f003c465802913e20014004818f0df21bec51d800701be27c2003c9f7115a0f64005864513e6292c00b838b14ba0db4323839115620b9c1f8889900a2195c14b8261042e16a406c86cb129e0a6400384b709e6048a005c6f90e56002c52e86df146e020c015400b93ee00d42ad8df30df21bec51d86f50e56039c71f8e13001500ae4f8824d01d5002e47f89f113e60cbc69080bb1a6a1b84604834b0622168460e8b8102f62dec2f08da31ae2145462b8de30a4e002c57f8893177e35dc5b084290f5228b45ca4009801e1cac01480050012003c3958029000a00ac32287b31496299c0c4813f049a04843ea802f154227cc0268ad8801327dc4dd803b0c8a1ecc0048a4b14ce062409f824d15421f54017403b93ee26ec4f8800f0e56001401d8aa10dbe28dc126808301d500ee4fb8029129222b452089f3001e27c43f0803b000a0f6401e85a9051e0a243aa824d037603ac03f8218809b05d42e9402f94960e44558865d1112196c4bd8593128e254c4ec8983114627144ce8760805727c4017800f0076001403a89f3068e00ac130824d175a02b43f6403d842e1662017c189001f00a44f58b55000a1cac3d886f5042e27c43668959007a27cc028800f01be27c2007c9f7115a26ec4a486270c36202c36f8a4b146e0984041843f07b20bec078821f001d00a64f8802913ee27cc02882c90e4500a6002806113f227cc014802f13e216140f5402f93e601444f88749005222b4272800500c227e44f587b10d9a0f641a3802f137e1bd44ac8aaf036a067c0ec818d0f3e163c2838297149a129c13081e9037a02a2017c00500c227e44f883470406066c08b4029800a01844fc89f3005227c43a482c90fd20a24017403591ee0612017c585149d00a64f889f30592139400289eb0f621b341ec8051033e26fc4ac86f5007a18c417d802f057607641338029094e25d42b940298e92001403089f901aa00a2017c9eb0f62256436686f5036a22b400289bf00a21394130855f0c1e29fc159402d81fa1922014c8ad000a01844fc89eb0f621b344ac86f50c62099c02884e50bfa073c2a0843d03e61d1c15882bb031900660f78632802f226c32287d310ee292c09a87d6800b00640028017005200b43e987b1082a27e439c83b71036106a016c9f3005a00640028017082a27e439c87e30162105c20c89eb005e00d40cf89f5132e2b8c20d804d05560cfc126824700b60fbc1c4404d816208945a84035803212bc002402d800a006400b841513f21ce401489e9083620a42dd40298032001400b8419082e29bc1308066802f27d401680050fc6005c4cb89f713e200645dd80bd005227ca016c02d13ee01644fa402d93d600b400b8005003214ac2c288d0805b27a43d9801713ea265c4fb885b105620a44cd80050032108c21289eb04c229bc4f8805f13e5005e00b8b55000a00644fc89f113e6)))) (q (q (ReplayFast.packedGroup 6 0x14742a68ba118c22bfc474889316c21ba46bb86ed0e262a4405780a90806027c2de8e0b161e37cc27582ab0045019e6b889f11a4202ec69a86e10a2a0e7c16b80571be615342d0851d17422bfc44986e90dda1c040548403013e16f47058b0f15221c4c6bb8b61130a23a202ac007001e27d4456805500e2003c4fa8959115a1b3402a81790c922484079833b0a5e15a41898df30ab6378c00380eb18ae0ba428e8c6d0bda02b464b8ba1070e27cc1cf8d710012240469a8131183a14544f88d21065e0fec00f8aff1126368c02086e90a9a1bb4630870111d22d846bb871315222c3c7058067012216f47038e131bf2067c6f486c7131e18943614071802e0984514402b93e20ca41ec807105fa2154015817f07c2036c1fe405593e60814103808b13e1013e3c88603060901263ec889d0d110076480892c802f067c52340138a9a1562007c9f30026005c024899901ce27dc00480070e621a5c00e87e3083a14944fa80f31492160436689590fde08f4202800e803b012400e804f116e27d2027c0490012005c34b858513e627dc2ae834102ea1cc44cc849b1542013a00ec049003a22dc4fa401d93e627dc2ae834102ea005c004869700921cc44cc80e7000e126c5508055033e28a40e6801d13e227ec4fa8a490cce034202ac01700121a5c4f989f70aba0d040ba80490e62126c5508999009f27d452487ef10d101264fb855d01ce005c19d80490b0e16144fa8959134e1b3405e80090d2e013c3f188bb095223ec55083570659013e00b89f512b2269c36680bd00121a5c20289f70b3e035c43484ed13e20ae4396849b101627cc0ba8ab30556062c07b833c8093001c4fa89a7002201cc0db8581149208f441b8ac6802f039c4fb80070676005c3f1841f083a160402485250a2208f44fa8997122a020c23e89f08093001c4fb855d01ce0cec03189f309d6005c4fa89590d9a107c20e85810fc6015422780a313ee005c003855d01ce0cec03189f3055613ac4fa89590d9a107c20e85810fc6163c152857d016e27dc00b87e3082a107c20e89f50d9a27cc2ae80e70676018c22782a50afa13ac4ac81e70092079c1cd839709d627d419d84870926209c027807f01c1012624b804903aa251c40580ec816f27fc14b8655091e124c24480b7130e01fc5dc40b790062ccc1ee83e1126225b419980490635028e3248a49091e124c244829701460e5c24b882700921d140f381d0814727fc284823d013a092c0514055800e27dc2ae80e70676018c4f982ab09d6005c4fa8959083a1f8c19e816b016e0154524829704c2031a051c0a3122903b655989f0818f13ac19d8a290e8a03b428489fe80c715d42a1853480ab09844fb8017083e10742c087e313ea25644f984eb05560cf405b80e706760a942ba857d0b1e05ac07689ff055613ac02883ef00c6148c18d80c700a903b627581e70212125a05bc16b1222261c0e4880b016e2b2428d40a3810600aa04ec263014500ae0bf83dd06d1005e4fa89f70aba00ac4f98013068205d43988017116e126c07d4017805627cc30a873113ee15741a0817509d6177c00386990676039c004809d033e16141d489591452150c136826304b206c445b86cd0ade005c597409d805627cc39889f70aba0d040ba84eb0bbe02741558699067600244ac88b709361d7c41980ed0b0e15f42ba850d1262047c02480ef037227c2077c959116e001c48880130d9a27dc004898910d22cd4597848901dd03b64ac802b000e22dc48889f313ee13ac2ef855d0d321b3419d80e70a7628a459a8b2f0a86098c07a4017852e005a015c9f3002603e445d80fb0012039c19d89f70aba14bc07c88b9117623ec4f984eb0bbe027400985870aea15f434c86cd13e20aac2758959067628d404583d90b020adc05b86af00fe101421c8af1009206e418d887d07c20dcc076836901e20a5c0a2802a81f72a844f882b7011503e64f989f709d6177c2ae801301ce0cec297858512b215d42be86990d9a2924324829701ea202c14189f10cd22acc07bc0b712d903d64fb84890026256400480071222251c0778405056e062c4f840ef852e0cec000826f0b0227c441988030cd205fc5e340ed8cb62cea02bc33b07b224c45f18be100ad003e12b824d001d039e103820513ee039c20e89f30cd227c2075c34b0d52301a061c0c3080d039e4f98205040e022c4f840e584ae09345d140e39c2616f2017c1531542101401740e193e20f6401640dd833e06844a440d993ea1b340cf8199130e291c21e807f120600b200bc01713c1034e3e887d9140902f64fa88b90d81024621a8067814a02f2017c8fb165100264f889f3000e02c413083b90122019c00486a913d600bc2c280930932095c4fa86cd134e256445684130c16110c2bf4093930e0a8c4fa8463115a291a017c00713e602c413083b90122019c00486a913d6022433489f500020a8c36689a712b222b4231845d052e0d3c523894d0932278c12b802e811306641028a28805f27ac3058405005d01f64f587c1046606d4080406793e227cc00689f709d6098405883ef00c60ee415580130122111c3348757094a0a14044402f93d61b344d388ad12b2024a004c0070d520984058807d033e161424c887504ae1ccc004802f118627d44f586cd132e295437e882b105215fa017c00700fa) (q (ReplayFast.packedGroup 6 0x203453a895b055e1fbc1df86b680e327cc1a389ed002200cc130818909d601441a480c1010a0194047849508720a3c14f828103be0b0c5e783e50629015e02b89e880cf27dc4f880df13d9018e14780ca80a727ac3e0805280af1724402403b807627b202ac0c5014100ce4f68189001229bc01940538dee2a0a027c8b517810116306897e8007000c41689f7137e27b40c48261020e0784279877f02ea1e0c30e83ba806337cc0188df48087360c1cf88a08083033c34e403793da099c1068118806327b4028826107de062403280110132281a017c261075500ae4fc89970a51009662b88bc80230624008402394de0984120401f873e1c4a00ec29306f5005e13080c100850036064812e800300044fc800d118627d44cb8bba801b27cc4fb800113f21cc4006839d13ea265c45b824915c6014c50c400d801a27cc4fb89f5000227e445b87310492265c5718053121627dc275818902ed00460f082610089003e4fc88b7002d0036006800113f226dc5b489f4801b27d4006800113f2205c440400d93ee175c00089f913ea265c4f586cd166a00443f1864104de256413b87f50ff216dc2d689f107b227cc00689f70e62279c15585ab0ad20cfc14b86491056003c20284b10832128c20b8a4d152a039403e89510c6a264c17a858100fe026c13d81610f7601ec01b400f93f2003c00bca410dee27e44cb8a410de22cda008c9f5002200044fc88b7132e2eea008c9eb13ea1b3400089f9132e256445b864904ee2cd4008826f1056101439880e513ee2b8c03e8823067e0a5c4f982ab09d60d0432f847706ea05c459b875f09220ad40af8581054e01fc0898024802300044fc89f5132e22dc320400f8e7a21a2004c2611759001e4fc8823118610ca000c00700021aa44f54001801e0004004800713ea22b436689a712b202f434b802f099618445638011033e161416e40118d2e054c45680d68003003c003801d0fc6004412e81ff10e201e400f8525145206844c3800113ea1d2c3668959002e192437f890111fa2b4435a804e803f001c19d801d002201e40ff88711c26158412e800f01d6018c4f989f51bc6156c60e801f0b0e15f42848da313e20f6402b800d0a9a168401189f103fe21c403c89f30125008e0118d7113e2348405d8d3513e60cbc370851500f200341388df3073e325c0f387db1422301c62b88bd18c22e8457f88930dd21bb438080a90806027c2de8e0b161e2a443898d7716c2052c0bd8b81016203a412240238efe05bc0b482a7094a029c1698458803f003c003801100f207fc438825d13e628a404989f0802300743f1833b001e054c008851113e211f403f89f3001a15e44fa801392b21d7c52a4011803a1f8c19d839f1ae2003c00380eb192e27cc69a89f51bc6156c366895913e2348419783fb07b202ec3708da30a2a00442c285091c26015c60e854d0b4214745d08aff11261ba437680131ae21c4c6bb8b6111d2315c6304013952202bc0548403013e16f47058b0f1be6107c06a818a802335c44f88d21017634d44f9832f0dc2145400383fb1b460f6400689f512b21b34007855b1bc600743f1833b073e03ac64b80130b1e143c282853f0a861e74079864918ae015414b892105d2007c28e804117422bfc44986e90dda00ac2878011083e1604011402b9be61c04018819f08e600aa018c55b1c2602a460e840d0a9a019a009c00713e627c41fd8da3065e00346f189f5003a0cec00780eb0026108c21283f9006214d2009c9f100ae35c469080bb1a6a1b8428a855b06760e7c64b8e1300e2348469a839f1ae2325c103827118ae37cc174851d17422bfc44986e90dda1c04054840d013e16f47058b0f15221c4c6bb8b61183a004a038c4851be630742a685a10a3a2e8457f88930dd21bb438080a9081a027c2de8e0b18ae2c3c6308a9111d217dc3894067813e31842de88e91c162d844088b0e80ab13c404e40238a12143c4fa86cd0fc6003c00480d9004500c61ec85810cd21abc03f837d06cd008e4fa87e306760a943ab86490d5e242448380970d8d00760078007003a09740ff887100f227d445686cd0046265c59a829713e6015401189f5000e00740ff89f30d9a265c59a829700f209744f880310116261c0b7875901122c74382850d08b1015600b8a7d13e228a440583d90116143416987590e0a1162027c75f11e9008e4fa89590d9a003c4568007003a01e40ff88710ac2097419d87b70952018c2be858f0f3a192414b892113e6008c00789f512b222b400e81ff0f6e27cc366833b0ac212a42c7864912421e7414b857d00c601e412e84f313e20f64018801f0116261c0b787590c6e2c7438288d2804729f400b880b13e20f6400f808b05a605bc3ac877f0e0a079c469401d801e00240a98023118626dc39889f50d9a25645978baf0c9a202437b895512a200744b84023873e35c4007800701d6325c4f980550b0a161c7098da313ea378c2ad88ad0d9a256460e8d350046003c00389f313ea256402a8585115a34d460e86cd0ab6378c2c38da31c260e7c6b880eb192e27c4690832f01761b8428a80670b1e03cc3248c5712422a8c174801f0a3a01045d0854d15fe318444988e90dd22d8437680b280471dac4f88d21056e1cbc19780bb01161b8403385150b1e140c079864918ae013c49082e912ca) (ReplayFast.packedGroup 6 0x27c44f48c57117a02d45d089f3065e00346d180091be6004441088070ffe14dc4ea815d1a421b6c0208d7111b617140e9801314ea226c69a8b9515fe016c012401380ce003c00389f313e227b40c9807504c229dc009801706f1004e03388ad129d0046033800f000e378c4f980091be627c400689ed03260cbc64b8b7f0ace307404885a118ae22f45d080b50312232c03a855b13d2292c2f6801114a60224604817b012a2be41d7801309e6041c69a856b003e0ae421e8022803f368c0398d71004e007a009cc9716fe159c60e80910b42315c45e8ba1016a17b44f688cb00ce27a40078a4b011230240bd809515f20ebc00389f3001237cc4f8800d1b460cbc03a855b1a4216fc00986dd1a6a233c00f8d710ede184c4d388670875004e64b85ed18ae2dfc60e809113da232c03389e9001e292c0448c0902f6025457c85670b4222f45d080b5075e2a8469a80128023019c007800713e627c44f6819300ea098453b8011002e0de2008c067001e001c4f6826114ee378c4f9800913e2064c64b8b7f0ace307404885a118ae22f45d080b5119627a452585ed002234d40988b99080a30240bd809515f2004a012c78f003d008e27989f108c60a8c14e808f054d005e4f8846305460e141fc82a700ee13fa009cc9716fe159c60e80910b42315c45e8ba10ad6019c007800713e600246f989f1001a368c19780750ab627a469088cf003e35c4309888d134e219c55840119be627c4033800f000e00346d189ed00a20cbc64b8b7f0ace307404885a1117a2e8405a80750ab627a452589bf0bda202c4048aa11a42022469a813116060ae457f8c09055a0a9c0bd8289012a2be4467801f1ae220fc1f7803e801327b402889f103260624127826100ce23541a3800900660194008846705ca148c0118a6f087a0214158845703be078c2be8062801f019c014800f00ce004c45689f4802727d400989f3004a27b400b8c970bda2be45ca8c5716fe307404889ed07de0cec4f4881f00b631b45d58ba9011a04ec57e81c1136201ac3508987055a020c31d401393ea0e7c6c1802913d201746b88c9716fe159c62b82e9183a024405a88bd17420ebc25c89ed002627c44f9800d1b46378c376806713e234d406f804d1be601fa009c067005227d40a98012805300a4033802b13e900a601285ed192e27cc0148af918ae27ac1f7833b16fe30242038b9500b2207c09d8c6d04be15840378b768053325c5bf85671812101c2d08c57016a22f45d083af13e227cc0068da3065e00a44f5839f1b06019c6f18d35007215ac6f980690dda01f45488043021a34844674029992e27ac03389ed11962dfc60484070ace168460e817b00be2e84055838713e60cec0188de313e200346d1832f0a7235c41cf8d830bda00f457c83af09721bb469a804d00862a445878029131e361c5b98d21119d00964f889f3065e27a402387c100ce01241cf8d83192e2dfc2b389f51bc6003c45689590d9a015c03c833b001a27b460e802d1ae2368c04880810b4202ac69a80df1be6022c5bf8567183a02442d080251741022e1bf813109721bb403e8a910086224c6908afe810713cc010407f808601fa023c06713ea00ac6f18b7f0ace302420385a1015627ac1cf8d83192e27c4041808b1ae227cc69a832f001a368c01c8df313da232c60e817b00be2e841c3813109721bb403e8a910086224c6908afe807315744f9824f0676235402380388117019c4fa802b115a01244f4863913e2184c44689a7011627d44d3869713d222343098067005622b4024863913e22a844f986430d8a003449b845d04fa167c418877d112e2ab2045c9f3001a034443d88970cf627b44188b8b043a095c3e38b0d0efa1512041c06713ea00ac6f18b7f0ace302420385a1015627ac1cf8d830bda325c4f885391ae227b460e88cb02f6017c5d08387010637cc4f9832f001a368c69a81311a4212e457f86ed1126010c5488b0f0052263c6c38b73119e00f457c408393da037c4f8403d9196315c04a403b8ace00ec2d0805f125600f202bc9e90f8201e4366895900ce22b40248639111a269c34b805703e2198c4b7402d93ea1b344f487c10c72019c0b181650b961a3426d845511121ca4041802d1232246c27c80d3114615242454089915a054c06b408193ea019c4f48731132e2b4c4b8407f952201f2007c9f9118627d44ac8997165e003c4fc88c313ea2564597873b0e7a1d7c3b588fd034d003e0078629021e2414378849e80fb27d46f1855b015e2c3c03e8081013e100a014c9f51bc6156c014405780ce054c4f4888d0c7e015c53940299182381c014407b919e007a014c709011601ea00fc10d16e600a400f808880f3268c03c407b80fe01ec2014029873e00a2044c6ed15222c3c0578089010202fa004c9ed03320022048c567018627b2045ce0d01c5022670580a48103382c071407f9c262dd203ece13015101ee70985e880d32a3c373403d807a178202fcb7b0bc1011e2be8046808b01144f7400d8b0e003200ac01500bd016e01d8c1d0ba20fac4f6852712560162023c26500b5004600889ec807327cc0c98347089a181450c83ef05560644153839d072e0e6c0408439056207dc023803900d20c6c09b84d8801727cc46a824f13da002c0384033868e00ca03cc89112ae18aa039c5871542))) (q (q (ReplayFast.packedGroup 5 0x3e004800b08461094537800500ce26fc20a87e313e627d44f789e903fe097c2af8a7f13da067c43a823f090200644f789f500160024211842514de27b400881ff001e27cc02884e5033e097c11a8ba702da06bc00a401993d608044ac8235002e196200ac00913da13940cf8a6f03fe27c41648a8b172210f400a808f00360d6c17d400b93e227cc00289e913de292c03389bf00120b244fa88ad13da067c272847104c212d411a89eb00a613143e0820102a629cc51d801715421ffc348801911c21a64005401d87760acc49e860e802f27ac2e5881c802727b40048425084610543f1800500ce26fc4f48bcb10ea012c399804500421e7c279801c80230014004806700c214ac43a400580ce00144f7802b13e9003e0cf85c0800b00244f789ed13ea005c0cf89f312b20fbc02884e513e209844f487c1000a1ccc0228555040e081422980130676003c2c784fd01720fe451382ed05e22b14066400f80ce27d445689ef0d9a27a43e0801100110016009801713de27d436689e90f8200244f68005033e16140338261001e21d4062857902f22cec30689f312b222b4008c019038e004411a401980ce27d445689ef0d9a27a459d80f30c9218343cc401393de00244f680050b0a27c4009847113e5005e4f889eb13da00244f780050b0a004c23889f28027002421284230b0a27c402a8bca801300244f7400b8d3a1a040ba868a801327d44f480090f6601e40338645002627b44f9872b149626ec550803500a2005c558888900161bec518864707e2226400c89e913da0024395801304c2292c03389bb002e191400586fb0c8e0fc41b687ff146222b4550808713e6014459089eb031226fc23f804111b6085c3b684f3006d006610b87a1009d002e4f480131496019c00489bb1542191400b8ab1111227cc4f680510e5622b459089eb031200d44df87b300f2001c4f88261173204fc5938ae7049e25a43f98a0509ee05d44ce867910761a0400588d50afa01c200bc9f30026019c003800d13e1004e004800513d9002600489f4801f081c060823a801327b460e8067001e001c4f48a4b137e325c4f88075001227ac60380530f82054c5398079154228ec69087ff0a6e05746b8801313e6003400b89f101be27b200bc6db03a637cc6d189f100ce27cc1978b7f0ace02442d080ab098e34d4370896902f62564456855b04c227a406e8a3d0d16226c44a8175172a1a0401d891b1742151c6f18aff155601ea009c9e9001e292c033800913d6014c53989590ed900464f5801900da172c2fc40099bc6003c03a8067115a156c5bf8567183a02442d089ed04c2001c4df85ed192e) (ReplayFast.packedGroup 2 0x1444ac855f046a005c0028067137e1f8c004841514fe27bc4f489eb0f82014c00e8153055e12043ff80128007003c004800b0846109453789f113e6003400289e913de292c03389bf082a1f8c16489f5098606540c9857907f210f44f684e504c200bc43a855f0e5626ec5508a7f00062ac40478729099d)) (q (ReplayFast.packedGroup 1 0x2403389ef00061614003400380ce000c4f780070009000e4f78005001227a44fa89f30016108c2128a4b14de000c4f587c1040227b40cf84e504c2) (ReplayFast.packedGroup 0 0x9ef000600044f64003800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800500000804000000000000000001000a000000810000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800500000804000000000000000001000a000000810000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800500000804000000000000000001000a000000810000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 59, 85, 87, 100, 174, 183, 204, 206, 219, 235, 250] 0x40008000800500000804000000000000000001000a000000810000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j11.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j8.mp hpred)

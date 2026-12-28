import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15deb4294)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xf21642b819) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f43683d) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21a433829) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1857032aa)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d6394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1101f7)) (.fork (leaf 0x10f1a5) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x16c6d129c)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15a2444688b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xfa1b43284d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3b4758cb)) (.fork (leaf 0x13e2744d893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1cc2b837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023f470881)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 49 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14c8e8)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1b616c2984b) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1b634c6585b)) (.fork (leaf 0x18622c41803) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a631461883)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2bd)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c31823) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1d22e454889) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1776e75cc)) (leaf 0x17a2d459895)) (.fork (leaf 0xbe16c2b81f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15e27c4780f) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d63346588b)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16629451883) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11b806))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1ec3583b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2102202402803004)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 56 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x160eba296)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1b61742d853) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1101d9)) (.fork (leaf 0x2022043f861) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x18bf102ae)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xd619431823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da39471865)) (.fork (leaf 0x16a2744a815) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233464851)) (.fork (leaf 0x1e61ec39833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15229c52889) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1508f0)) (leaf 0x1e62d459893)) (.fork (leaf 0xfa1742681d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3384f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844f891) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xde1a433827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43a869) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x5a034)) (.fork (leaf 0x17a2c45682d) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 50 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 62 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1686c929a)) (leaf 0x1822c456831)) (.fork (leaf 0xc21742d84d) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19226444809) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ca354628c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1be27c4781f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822e45a839)) (.fork (leaf 0xda1a432845) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23a472869)) (.fork (leaf 0x1b22644b889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc39837) (leaf 0x128820))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x10ea1b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e6f52a6)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1181df)) (.fork (leaf 0x16228448889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12581a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1d21a433865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17a2744d81d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61cc3583b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45788f) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 52 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 58 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15eeb6294)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1b21642a849) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3783f) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1887092ac)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xce19431823) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61cc31853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x16f6d729e)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xfa1742a84d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2b44688b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ae31c61847)) (.fork (leaf 0xfa1b42682d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13e2744d81b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee19c2b837) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 49 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 61 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1656c3584)) (leaf 0x1e22c457891)) (.fork (leaf 0x1b616c2581b) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13224444809) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21b435865) (leaf 0x120890))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1722dc5a839)) (.fork (leaf 0xda19431845) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x117197) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x15e2b45588b) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17aeee2a4)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xfe17c2b84f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a224447889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a2334658c5)) (.fork (leaf 0x1021c437869) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21a433865) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc558a7) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 51 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 57 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x161ebc576)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1b617c2d84b) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c698cb)) (.fork (leaf 0x2022043c841) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d61bc3584b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4b81f) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2b5)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xd619c31843) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da394628a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e234466851)) (.fork (leaf 0x1e61cc29833) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1722a452889) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x151872)) (leaf 0x1e62dc59893)) (.fork (leaf 0xc217c2b84f) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3746689d)) (.fork (leaf 0x13e2444788b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227448821) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xde19c31827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17627c4d893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be3646b897)) (.fork (leaf 0x1021e42c839) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x6704e)) (.fork (leaf 0x1da2f45682d) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 50 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(start h 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1696cb594)) (leaf 0x1121b1)) (.fork (leaf 0xba16c2a81d) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19623445883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1ac2682d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f22e45a839)) (.fork (leaf 0xd219422825) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x10e1e9)) (.fork (leaf 0x1722844c889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc39857) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d62b45588b) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x181efc2a8)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842e851) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x202384688a1)) (.fork (leaf 0x12e25449883) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3746688d)) (.fork (leaf 0x1e61d439863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16a2b452825) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf21a433849) (leaf 0x11d80a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17a2844e81d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x15222414809)) (.fork (leaf 0x1de2c45782f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 52 7 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 59 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15e6b5294)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1b21642b819) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b235464859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21a432849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x15687c)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xe619c32863) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61dc39863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1181f7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14f86e)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21742a81d) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15a2744688b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x10f1c5)) (.fork (leaf 0xda1942682d) (leaf 0x122894))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e891) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac718cb)) (.fork (leaf 0x17627c4e89b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235462895)) (.fork (leaf 0xfe1dc33837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 49 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x164ec2582)) (leaf 0x1622bc54831)) (.fork (leaf 0x1b616c2981b) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f636c6585b)) (.fork (leaf 0x18624c41803) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ac2582b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1be27c4b88f) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x63e)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac31823) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16e27c4b817) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc32855) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1528f4)) (leaf 0x1722d452895)) (.fork (leaf 0xbe16c2781f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14224447889) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x124898))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1822f45a89d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb8569236))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12b826))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2402803004003004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(finish h)⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1616bb574)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba36c6589b)) (.fork (leaf 0x2022043e841) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc35863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4d897) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x18ff1862e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe619431823) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239462865)) (.fork (leaf 0x16e2644b893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c234466851)) (.fork (leaf 0x1e61cc31853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1722a453889) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1736df2a0)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xc217c2d857) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2744680d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3384f) (leaf 0x123896))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844e899) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xee1bc33863) (leaf 0xb4561234))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1762744d81b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021e43a839) (leaf 0x12a824))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x5d03a)) (.fork (leaf 0x1da2c45682d) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 50 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x168eca592)) (leaf 0x1e22c456831)) (.fork (leaf 0xba16c2a84d) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x11e23445883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1b43584d) (leaf 0x121812))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1722d454839)) (.fork (leaf 0xea1a432845) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1d239454869)) (.fork (leaf 0x1722644a889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc33837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb215422815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1548f8)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x10aa13) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1a22c448889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3346284d)) (.fork (leaf 0xf61d439853) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe21a433829) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2844e88d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12222408809)) (.fork (leaf 0x17e2c45782f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 52 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14b866)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1b617c2e85b) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x104131) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x2022043f87d) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61b435863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x15787e)) (leaf 0x16e29c4b837)) (.fork (leaf 0xe61ac32863) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61ec39863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023e47b8b9)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1706d929e)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc35867) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822844f899) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xee1bc34867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b62744d893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x4f01e)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x165ec4586)) (leaf 0x1e22c457831)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19224444809) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21b43582d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xca18c22825) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23a472869)) (.fork (leaf 0x1422644b889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b635469853)) (.fork (leaf 0xf21dc39867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x15e2b45582b) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1538f6)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x1be17c2b84f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x10d1df)) (.fork (leaf 0x16224446889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3346588d)) (.fork (leaf 0x1021c434831) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17a2d45683d)) (.fork (leaf 0xd219c32849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1422744d81d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee35c63897)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc5388f) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 51 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1626bd578)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1b617c2d81b) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be36c6585b)) (.fork (leaf 0x12622c41803) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x18e31461883)) (.fork (leaf 0x1d61ec35863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2b9)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1c61ac33863) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e27c4b893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c234448851)) (.fork (leaf 0xf21d439865) (leaf 0x12789e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722c454889) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x176ee65ca)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc217c2781f) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15e27c4888f) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844e821) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb6565234))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63ac7186b)) (.fork (leaf 0x17627c4d88b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1ec3983b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x72064)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 50 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(start h 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [112, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 56 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14e8ec)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xba16c2681d) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ca33462845)) (.fork (leaf 0xe21b43282d) (leaf 0xce595242))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1cc33857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1558fa)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1021842c851) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3344684d)) (.fork (leaf 0x1e61d439833) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ca2d452825) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d21e434867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235c64859)) (.fork (leaf 0x104a07) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15deb4566)) (leaf 0x1de2fc5788f)) (.fork (leaf 0x1b21e42c857) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23646a859)) (.fork (leaf 0x1021f42e83d) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf21a432849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2744681d) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x185703604)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xd619c32863) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d639471863)) (.fork (leaf 0x16a2744a893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1cc31833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x112a23)) (.fork (leaf 0x15e2a4538a3) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x16ced229c)) (leaf 0x16e2d459833)) (.fork (leaf 0xc21742a84d) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19a2444688b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xfa1b43282d) (leaf 0x122814))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e899) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3b47586b)) (.fork (leaf 0x13e2744d88b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1dc33857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x20238460881)) (.fork (leaf 0x1762bc5582b) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 49 5 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 60 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x164ec2298)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x14624c41803) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c631461883)) (.fork (leaf 0x1d61ec3584b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c4778b1)) (.fork (leaf 0x13e26c4781f) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2bf)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe61ac31843) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x152874)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x12223c46889) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d636c658c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x124818))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1662ac51883) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822f45a8ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1616bb296)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1b61742d84b) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6985b)) (.fork (leaf 0x2022043f841) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61b43584b) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x18c7112ae)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xe619431843) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e2644b893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c234466891)) (.fork (leaf 0xe618c29833) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622a453889) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x172ede2a0)) (leaf 0x1762dc59893)) (.fork (leaf 0x1ba1742681d) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2744680d) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d234464889)) (.fork (leaf 0xfe1bc35867) (leaf 0x123816))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1c22844f891) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xee1a433847) (leaf 0x11a804))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43a859) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x5b036)) (.fork (leaf 0x1da2c45688d) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 50 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x168eca29a)) (leaf 0x1622b448831)) (.fork (leaf 0xc21742d81d) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1922a444809) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ca1b434865) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1d239464869)) (.fork (leaf 0x1422644a889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc33857) (leaf 0x1288a0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x110a1f)) (.fork (leaf 0x1762b45588b) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x154878)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x1be17c2781f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1a228448889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3346288d)) (.fork (leaf 0xf61d439863) (leaf 0x12589a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21a433849) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2744d81d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12c828))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x18620c21803)) (.fork (leaf 0x1de2fc588af) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 52 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x15eeb656a)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xf21642a819) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1b23544c859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf61b435863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x188f0a2ac)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1c619c32863) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61cc31833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023e47b8d9)) (.fork (leaf 0x16e2bc53827) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x16fed829e)) (leaf 0x1762d459833)) (.fork (leaf 0xba1542681d) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15a2744888d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b42682d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e821) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xde1a433863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1762744d893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x87)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 49 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 61 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x165ec4298)) (leaf 0x1622bc48831)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15224444809) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21b43584d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1722dc54839)) (.fork (leaf 0xea19431825) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13225c4a889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x153876)) (leaf 0x1ea2d452895)) (.fork (leaf 0xbe15c2781f) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x14224446889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021c437851) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xf21a433865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x103145) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422744d895) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 51 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1626bd296)) (leaf 0x1622bc56891)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be36c6985b)) (.fork (leaf 0x20220430841) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4781f) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2b7)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xd619c31823) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da39462865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233448851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12781e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x176ee62a2)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc217c2b81f) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15e2444788b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844e821) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee1bc33827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1ec3985b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(start h 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14e86c)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xfa1742d84d) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1c23746d89d)) (.fork (leaf 0x1962ac45883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1aa33462845)) (.fork (leaf 0xe21b43284d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e638c59873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1ca1a432845) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1101e9)) (.fork (leaf 0x1b22844c889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc39837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc558a3) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15587a)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1021842e821) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16626c49883) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3746684d)) (.fork (leaf 0x1e61d439853) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2b452825) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1822fc5b8af)) (.fork (leaf 0xf21a433829) (leaf 0x11d88a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ba2844e81d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c6a859)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x19222424809)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15e6b5568)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xc21642a819) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3d86f) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d21a432829) (leaf 0x11e80c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1568fc)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xce19431843) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e61dc39833) (leaf 0x12681c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x14f8ee)) (leaf 0x1762d459893)) (.fork (leaf 0xc21742681d) (leaf 0xda19426845))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2744688b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ae324638c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f89d) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0x129822))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x85)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 49 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1656c3298)) (leaf 0x1822c457891)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xda19416825))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1b632c4d85b)) (.fork (leaf 0x18628c41803) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19a324628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x120810))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xea1b432863) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21d432855) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1762bc568ab) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a6ed2a4)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xfe17c2d81f) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x16224447889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d636c6584b)) (.fork (leaf 0x1021c43786d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1822f45689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 57 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x161ebc296)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1b61742d81b) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x2022043c861) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x118a2f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11f80e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3945686d)) (.fork (leaf 0x1be2844f897) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2b3)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe61ac33863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3b472865)) (.fork (leaf 0x16e27c4c897) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e234466891)) (.fork (leaf 0x1e61cc31833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622a452889) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x173ee02a0)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc217c2d81f) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2b44680d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3382f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422744c821) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1822f45d89d)) (.fork (leaf 0xde19c31847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b62744d81b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021e434839) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x6604c)) (.fork (leaf 0x1da2b45282d) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(start h 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 55 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1696cb29a)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0xfa1742d855) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13623445883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1b43582d) (leaf 0x121892))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1f63cc71873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1722d44c839)) (.fork (leaf 0xea1a432825) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1b22644a889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc2b837) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1762b45582b) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1816fb2a8)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1021842e859) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023846f8a1)) (.fork (leaf 0x340580a012223846010) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19a3144684d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21c434867) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422744681d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c45788f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 52 7 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 59 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14b8e6)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xf61742d853) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x10e1d9)) (.fork (leaf 0x2022043f879) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x17e2dc5783f)) (.fork (leaf 0xf61b43584b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1578fe)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xd619431843) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d2394718a5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1111a7) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x150870)) (leaf 0x16a2cc51833)) (.fork (leaf 0xfa1742a81d) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844f899) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xde1a433847) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1762744d88b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x5602c)) (.fork (leaf 0x1622b45282d) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14d86a)) (leaf 0x1622b454831)) (.fork (leaf 0xc21742d855) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15226444809) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1b435865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822e45a899)) (.fork (leaf 0xea1b434865) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1722644b889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc39857) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1762b4558a3) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17def42a6)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xfe17c2b81f) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1101df)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x19a32c4684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd219c32829) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61cc3585b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12620c09803)) (.fork (leaf 0x1de2c4578a7) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 58 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14c868)) (leaf 0x1622bc56831)) (.fork (leaf 0xf616c2984b) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14622c41803) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19631461883)) (.fork (leaf 0x1d61ac3184b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1be2844f81f) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2bb)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe619c31843) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22c454889) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1776e72a2)) (leaf 0x17a2e45a8b3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c2782f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14e29451883) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1ec3585b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(start h 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 56 7 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16bed029c)) (leaf 0x16e2d459893)) (.fork (leaf 0xfa1742d81d) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13a2444688b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ca35462845)) (.fork (leaf 0xe21b42682d) (leaf 0xced96242))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e636c69893)) (.fork (leaf 0xee1cc33837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762bc5588b) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x184f022aa)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x10218428821) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d6394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3344684d)) (.fork (leaf 0xf61dc39863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10d1f7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d21a433849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43d86d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 53 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6fa1a8cb9316aa2c645da434f91c623ac5f5434b96b62d7c1e14343968a32fc5a04341890a166a19fca5d14c22faa19dc9f506750cf60c289cd067727e40e04339874a0e8c0dd433397a608ec6168236830b2f6c4e4818513990c4e1ca839103750c461cc839703750c3e4cf8a2e861b0db41b981be86174254852426784ce3bb2184c2671dd50c1e1338ee8860b099c773430384ce3b9210bc2171bfd0c0610b8dfc85ff085c6fd42eb842e37e2174c2171bed08961128df085cb08946f742e3844a37b216cc2251bd50b361128de8847f08fc6e942cb847e3742164c23f1b9d0b1e11f8dcc858b08fc6e542c38016370a15fc24f1ad90af61278d6a8577093c6b442b9849e359a15bc2331a95090e1218d3a856b090c69c4247848e34b2129c2471a55088668e82530442343a159c2531a150ac65e5878c855f2d6c3478878855b1b845d288d085570e7c0dd429b97b2155414cc2fd06bd09d640b87710fc509c60ed8687135619f2137ceff1e0209ae17f8bd884cf3b840008ee284c737543bc8dd684c3228445188a5114e07044c9899717d5097e5448a8b037909765e787e50fc625fa12ccb9f15d1095e5e787e318de1f82125cd431a8a09063488bd0814f1a940538bd2847f371c0ef8dc8844b37946f381718f162f4c0b88bde843337546148dd68333380470181990f5a2f3a10bcdf303c637d2105cdb31b62308c6c340ff9b3603fa005c00b1b5a366c106800b049a093c6d6820b1aba35b46bf800b049e08cc6d6820b1b5e364c6ca8d871af635ac12b8d5a841b35c460f8d728417366c6a98c131aa9002e12c8217049e35bc1268d61049635441218d410482083410c8225047e082c00590a321423342005c00b19bd082e1058cec847f08fc67b4225844a341210cc2191a2908361068d24848309046994217849e09341198243048e360c6c28d731ada35746af8d551a9a34ec696825d0442085c6868d0f1a1233f40898cfa84bb347468c872084b3093c12682331b2e36646c382551afe35b46af82579a96350c6068d4484ab361c6b88c1b1ae5094e1298cf903a233ea129c21719f9093e6b181e11ac90936119824b1a9d08ce126824f0466088410b8d1f1a4234646868d0f1a1233f40868cfa849f091c697424d848634f2125c24b048e0904698424b848634fa123cd27000634a2121cd3503b634da120c20d0466348a106c219041a344a10cc2250432340a112c23f044a33d211fc23f0482428484f8cce8483002c66e423f841633aa119c20d04423442106c219041a340210cc225043233ca112c2250466427c84e8ccc8467002c66d4225841633a2110c20d042e33fa106c219041a33c210cc2190442427484d8cca8443002c66c42198416339a10bc20d19de085c10c9099212e331a10cc00b19a9085e1058ce2841b083410b909b2132332210bc00b19ad0836672820b97923382005cbc519a500260048c6d001508160048c6b001507ee0048c69001507b60048c67001507ae0048c610015001e0048c43001500160028bfb000d078e0028bf9000d07860028bf7000d000e0028bf5000d00060008bf30005077e0008bf10005076e0008bef000507460008bed000507065e58bc717cd06fe5e48bc517c906f65e38bcb17c506ee5e28bc917c106e65dc800a836f2e3400541b59716002a0d9cb89001506c65c3800a835f29dc00541ad92a6001a0d5c951000d06264a78006830b253400341839296001a0c0c923000505fe490800282fb247c001417b923a000a0bcc7a1000d05de3cf800682eb1e7400341738f36001a0aec799000d054e3cb800682a31e54003414f8f26001a0a6c791000d052e3b0800282931d7c00141478d7a001a0a2c6bb000d04ee35c800682731adc00341358d6a001a099c6b3000d04c63588006825f1ab4003412d8d56001a095c675000d048e3398006824319c4003411f8cde001a08ec66d000d046e3358006823319a400341178cca001a08ac663000d044e31b8002821b18d4001410b800e18cc0024109800e18c40024107800e18bc0024105800e18b40024103800e18ac00241018006189c00040fd8006189400040f98006188c00040f78006188400040f58006187c00040f38006187400040f18012185c00540ef8012185400540ed8012184c00540eb8012184400540e98012183c00540e78012183400540e18c12002206ec5d30011036623e8008819311dc00440c386260012060c311000902fe1878004817b0c3400240bb8616001205cc309000902de1668000816b0adc00440b3830a0012058c183000902be0c08004815b05fc00240ab82fa0012054c17b000902960bc8004813b05dc002408582ea0012041c173000902060a7800080ff02fc002407d8172001203cc0b7000901de059800480eb02c40024073815e0012038c0ad000901be042800080db020c000406b81020002034c0790009019e03b800480cb01d4002406380e60012030c0710009014e0378004809701b4002404980d60012016c069000900ae0338004805300b4000402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x91c6c68d750572183c12582b504a6187c1598d0718023422106cd871b16083412340cb9ae2032c6b946a797aa231c64b88ca8d4b2f443478b5b0ef221ba0e2c1c5179d1a56195833103751a465ef85c917be05bc127467f91b61a3c386467b945232bc51746799c6a207c71b43db87b62f72248c491037517ae00485eb0c150d8e5ec835f06c60bc403381be8cef2bc46588ae88c3f187c68d42bb8576369201ac03520d119d601a90668ce70aec6d3424b8496351a307c60f1aad19c65ed893914a62722337cbd1114a21ca336caf715fa10a2335d045208e15845ef46698aba15445f4444197b6110449c89d086eb3d4c1ba8f548ccf3a244548e8a8ccb3e8c4fd8fa48cc7291c2088a2b12be06f20beca2b02fa154a329c82b0412070431fc005037d18f676382a31d8918ee74b8e991d123a2c73e8c3f1ce918e64498bd28c6f241446246358dc22312319c2fd09cd18c65aa8b4f17d518be5ec831908ca171a316c9f713e62faa315cbdd05c2169426043ad97a61a8c1d646298ab6063c29346278c92260a312c7b10f7206f2151c90917aa0a8c5e989128c472f5414484f484f32f5414482790c43087410d81ba89c31a8c39a43658cc20b0e1b28bd8857b1f243e581bc856f2f742468531098109562708bde849f157c2db424d83a218f211fc7c50f7a06f2119c9ab134e06f2112caff1506173210cc3f107da2fa210bcf53070a3d5207fca2d196e28a2005c2190c42085c11282431bc608fc15e82b7001608cc126824f1b8636c46e28d7104aa03fc6b98db30dd6351207fcd4b1abe03fc6b98db31aaa1c5207fcd6d1ab635ac6c08d9301fe36a215bc2b71af60b0c1058d8e857b0b0c10582bd1b2636ac0058dc48c43066470642199c42387c3108e0f04323842310c2431bbe0b9418082cb8332382a121c2cb0c420aec6d58243057a3652310cdc1057636946cd8dbf1b6630946d842bb848636446c78255048f08846bb424384420adc6be4221857618843118243048e187c110462384963522310c60f1ab1187e68c86611a2d187676980071da9186e78680051e1d186678d89671e39185e7eb846d1fb1185681d8b09207900d601a90650b26418a01ac03517b9184e8428205210d0afe8468009211d0af615b8d81057e183c1268d5c856f0af4309824b056d184e3078d5a833338040cc8bd50f9a380a118c23117a518465e88b590eee21ba307cd53014e3552306c95f148e191c4c1460996b221045a2460785ee0cac167460380020c7c16a82ce8c032f443bb8bd116b223b443a45ff8d1221e22fec87517a117a65778b3715d9179636186450c79177e36086c3037917665e88151029a21c22ebcbdb0baa32e44e745d5938e2f6a2e9c86d17a1053e405814f101d174604d81be8563202c4078171029e0ac2155c39b055508ee11d8bd28b9b2bac64c8af28b8f2f6418681bf00aa0f4a2dbc2fd09b916d653f8a81037916be3ef8bce8b272da45e845678e72159c2c5c7450381160e0b682308af713b427781be8a6f033406781ba894b129425181ba8a5b14b429b8be88aeb2f6423683688ae726444cd81c08adb2f6c49c8a3d135215ae5ab85528ad32f6c4e68cad139d159e39c812f0e69154e4e48bda8a9f1694246859a8a8f2a7c5ee454186760f845028a0b038114fe0af83dc8a772f74277815f098d14d65ea82a50a57062c1ab45298faa072461881c28a4b0bf45ec451397be0bd4276851189ce30ac270445d85ea0ffc1f043d5937e0f52226c959037910464de8959145510263638a34806f1b344df8a2a806b418c832844d16ba2f6a019c95b15122baa018c033179e00d4018803700060744583841108ba10245e8450f92b6260a283c36317b1141671d8e508a0724cc0e0414982922f4a27dc9d117b510a65b7842889eb09e45ea44cb8eda1d9225ed04f03da414225dcc3b04f110765ea829d083912767d183f51f49122e0e0893313a110265238689081111fe3d58aee88fb3ddc7c5447b9fc607ac7f24477a0de11da23cc89d17a5111e223907888ef111c83b445b88b62f6a236c46d17b111d6363870a88e711cc39d44098d061022239cc750e79087e5e9821f08ea2f42173c2e708e511d6451889c88e724f45ee4153979e1f7c0a987dc88e32f642aa836488df1b0433e44678be617d4217445d948e1044205445b878e31241e4445795de33145764453903220745f54451a03e13c4810444da0c616ac8324447a0e607ec83a442f948e1b1c533842e88872e7c217c95d145910564dd841488571cd4640873688532dd45f5442590b2215c0de414b8d9a1c220a4c14b0292227220ecbd5042609da20bc7ab15e910564dc81bc88272f4c44e8ca5112910464748bd0827704ec0ae81c0881b202c649880c88171c246408706828b05140e04409979e10043b58771037a07044ac8927130510065e787dd19261f6a1eec4c51892131a1edc93916ae2a7a13dc27b17a90cf619e8bda84ef09dc5ea43d9937e2164366867c87af138c62784e487ab26f40de43d397b20d9c626836287a32eac4ae8aec86cf0d9c5ec428185022f521e7c92d13050ed618e831703750ebe5ee84c1099202b427681be875b2f4c5bb88928757077c426876b0ec90e560b784dc86f321341adcb5b167d0d660ef876b0f621d921abc281187a09ea1aac3f307de) (ReplayFast.packedGroup 6 0x151a288c51117bd164e2c985ab17b91f4e5ab8a7d167d069601d81a50d811f4624d87648f9f1b6433e478f950a2a1c0de47819f623ecc24e8f971ef23e0a3b9cbdb147a154a1a8cbdf09d616cc2b74205948a081447583508ecb2f7c2e4816d09b91d8e7ff9010860b3fcc7e783048ec33dfc7cc475f9efe3e4a3aecf591edd1d6e7978f428c3b3cbc7a446198c3a18623acce8f1d491d5e3298e788c7b398c73c461b9cc639fa174c2e91ca106660cc8e2c8607385471642d98332389a15ace151c4d09be13787731f7909be13787651f5509be13787631f2909be13787611f0109be137875f1ee109be137863d1eb509be137861b1e8909be13782b505b20c0c77b426f84de3cc215ac757056a1d7475e47578ea61d6c75347538ea21d6474847518ca61d5c73d46538ca61d4c732465385d21d4472942e9859a0ba471e42cd83320b347144199858a066470b402f801e00340e8805b076a00ba043c1db019a023410880868c2b209410086528c272f543df89050dba2312237c9bb0d06076c428869f08dd12f65c1878e844308843c042538442368412986151b710b1611082c50c26368a01ac4bd0069187e30f80348efb187c3be47cda03a40b23e5d01b20591f0e80e902a8f6f406c81547b59ff2402a3d9cff920111ebe7e383088f5b3e7c7db47a39f423ed23d0cf9f1f691e7e7bb8f8c8f3b3d3c7b2479b9ea23d9a3ccc2ff1e75099e75882668f2f3acc13347959d0e3a6a3c9ce851d351e467438e9c8f1b3964737400b801639223c5c00b1c8d1e066d082c484431e041108d788f0335d46c642bfa0fa0afa180d07b057d0b9683e9080859741ec84040cb819638c2159c0cb1c5d002e065800b1c65090e1598e1881971e04165830105ca032c1218de08f030acc70e477f8566386a15fd07f057d111e8388446806b418401a477da0be00d233ad05d0ce91dee82d8674897b40e425e461fa06e12f230bd0330c3d183e818860e86133f5418443079fa60c1a23dcfd108f6185c7ee447b88f63fa23b9cfa70ecb3e443b1cf7d0ec33db43afcf570c7b3d0430dc26f1e590bfe77e82fe85d73bec17542e39df20b8a30ccef505b109be18186190c363bcc1378f028c37186c78846198c323c7a133cec304cd0b1e76082c685733afc15c461d9d760ad2181c75d0606187475c863d1d91187630e8ed68ebb3a8c3adce8d0eb339dc3abce610ea7393c3a8ce3905d33894166c1991c250b166db8252833318540cc82e9059a37646da82c48333066470246159b3e184e6ba8d8884973424125430b9a0e092a15fc30b057e184c84542bf857e424a185c30b0c2a184c8444615857e424225ec4bd209a185482144bd897a415a30fc61f20961854820461f897a4152307c60f2092185481f460f897a414a184c3090c2e3f82184c47b1fd90c1e18386171fbd0c1e23d8fea860b0c1430b8fda860b11ec7f342ff85fe0c141378f0a860b186c78c42ff8c323c9a175c2eb05fe09bc78442ff8c363c5a175c6191e490b8e17182eb04de3c1a175c61b1e290b8e30c8f2285b30b64171826f1e090b8e30d8f1285b31864790426784ce0b6431e8ed085b3187476f42c786120b1c31e8ece858f187476e42b9860e0ae431e8ecc8573187476d42b5860a0ad431e8eca856b187476c42b385660bfc0658ddd05c50ace0cc8e0884a7094c17582d9058e376a129c1991c0d092e15c860f04960ad412982b30c3d1d3e3be8bd08e9b2a1c3b7884d0d751cf65ea81970c45110621c84408c6b2f5448286348e672f7c2de86328c0f0004303415583be12240ad81548bcb07442f244e797be2c7c29284e68997077c265473183b60284043453f97ba13bc29f472f83b611ba1ecc1db07b1087e109821e84eb09d45e7472b96b22a1459f47279b661d2c6d8472187ca313c1f3471d87d230441f1471b8e1631e4388471594563224519427d97aa13d4619827c898b2f4443b8c7b10e902e65ee80b9018213121eec3dd17b9137626e8bde8e27226c5e94705912e2f4a381c87317a11c064388bd08dff22645e946fb912a2f4a1e1c3c317b51be600089248def2a845ee41fb83f62e3a302c2050c091bce4658bd48de3231c5ea46bf83c21afa376c9cf17b51bae4e58bda859f000416746e3939a2f6a260c4c117b912060ef815487830f045ed43c5878a2f6a1e3c3c717b50f2e1e58bda83d707ac24043c987922f6a36ac1db010d1b060e8802e862b001418a44c989922f7225fc4bf17b91af62628bdc8987130c5ee44c7898e2f7226fc4df17bd15be2738bde89cb13945ef44e389c62f7a0c3c1e3030d07b60f6856e839b07345e741c7838e2f3a03dc00300f5070e0e18bce839307245e741cb83962f3a35dc1df0ec908d611a8bd2846f08dc5e942c1800e0b0211cc23917a50d861b08bd88d732a945ee46b78fc22f3a35ac7e3179d1ace3ee8bce8d632a9c5ee46af840a2ed21b4c36917b10d7e1af8bd8801300245df46ad919a2f52355c86f17a11aa613e8bd484ff09fc5ea435786ae2f5233ec1db0cf919ce4678bd48caf23245ea460b918a2f5227cc0090c1513ce27984f917d10b265e988a308250aee5e787ab160e1f82123c1df109e084c3b2878917a5011e0238657179d032e16480cb1b7636c46d9874a841b35c43728d72819719cc15d8d9b041a0aec6cd86730196))) (q (ReplayFast.packedGroup 6 0x36cc3a58db092332f6c7bd849d123129d65ea81a114e70a7413f4a7191d21aca537c24b04c60b3433c850494db29043688a2a94d72f541448197050129a651e8a2a8c831964320824c94cf21044248bd3042a0a741404a5786ea3d1c52acf291e65294e7ae8f5f06ea3ca43ad46fb8df6327431c484390862f42527cb07113528ee45286970e09289e2fd8ba117a928962808bde9443117c1c383de943b11b41af4a1595fe2bca460c8d917a11e2e49885468017098c3c588c11c4619ac50a800a91830acc005466b83f2383a32acfef151a3fc2131cdd50caa37546eb866b04c62f42335c161179d19565ee874f1bad0c2e3358bd88497092c32a830a917f22fc5ed88c0942f3f3452d8fca942b090c0654a138db61a7433e4a1197aa031c15288c2941f065c506c5550a4d281e36f865f0ff9280633c8e1093ff2f7c17e89fd8aaa1372409c825102527de5cf871493e70a3c45c86aa932f06544cb49f197b61a344f6ca0b0ba9014602880310d81093e1278bde93d72ad455981c0834706840d18aea8fc307c43f0445588aa10b24f2ca4908721c5229acbd5018e14d24efc909100e06fa4ecc0a70d460f8a4e8c1bd047e27324e7c46d14c60fa24e6c6df0cbe09322b1c5630aae2bca4e5c2f507de1c72123c1bd0ede08fc5e881bd0b6a091a4e4c4390859271e5ee8775138324bc2a340d581aa034c51549bb85fa117c1f449b98db61b7c0de4895973a225215dcbcf10361eac15d483390662f4a4d0c05b132d26765cf8a7d1691266e4da8990932f00e436041138226043439a473b8e76045c39a499397ba07043f98935035a262a4c8cb77114d26065bb85cb07d125f63a2864d10ba25be63b870a90ef2f4c34b88768e931d1c3a48bea92d32f6c49d89578d1e154a4a8cc7909f51fc64a88c770fe1013e018804f0d8125562ab852692a71a7439747f197a2228c3f8495197a2228c3ba85fc929f2c1c20b494d979e2c4c3bb840092970b5c4a44183930a060c4c147838caa19443608195179d1d9e0de823f0f061d9a0aec6ab02ba1c0a43acbd111d221d24a4c2f9059d2516351842a928715ec1eb4089812a02224a0c8a904a524fe2ce859a927b2f54144819704f524a605881be86f70dec0df49278b7e166a049c093011122ae5ea829d1155205e40b81c0924b409c8148451201a404a491c5c917bd24868099022923f2f7c0b384ef07ad24765e888a50d1a094a48dc5a90c0924667c189179f2e3eb2129cbd10e02322c38142218d3a18e2105c2210416094a45cc28911722f42489cf331e8d243e5e7818b11fd0abe3b888e9055d24265ed808f07e6116a0fcce3503f238da483cfa3080a3e9247fcbcf037e1f6401f881091f7172417e83df18be0faa3b3c25f0ecd21fe5ef8255189a1392095c64f025621fa47bd0012025226644c86b691eb0b2c18048e39c6a20ac71b48e18b9616f445348df9cbe399a46bcb31165a2ba2465cbdf1ea6085c1a3857b0add0b261648bd2828f00e440841319512232a096c131025a1b8a09ac147026a1b8a46ac0471021233e27d81390aa5233617d84dc85931e1c16448cb925a1be2464cbdf0b6613ac12a48c7865e0ca40dd48c5841e08440dd4297852e09ea461cbd50512062c13d48b397a2228c45948c19dde0b9c77848bf9dde24ec778489389d6224a45ecbdd14fa2bfc3ba83da91770a341438be8914f2d0c6628b409143228445348b98eee2f3a459cbd1051e0a242fe8771179d22c635d81bc915f05cc2fe4767837a1d9c35d48a7914e2faa456cf9b1f61022604486d49157068413b40d180ba034244ec6b3023a1ad244dc62515d50aee15d8899991616ba44bd005202e409a29ac53517a9225658e8008912713a45f44535851214d2447c8a50381223645286be91170a9c5f44889865e0ca431048878f4a1ea40de48859cce39f243fc64f10fd220e583898490ff2c1c43dc9851952261a43bc8a50dfd21d63b886aa9067229434d86fe824719344c28833024631dc38748738d0619f2438c54702e61ac2436cbd504ee30c4354486b8c9e2614095c12b0b5d190e321824c90c72f4c3c388a30e25218657f885f9272047e4c1811f1315122e5ed833d06761a34245485d8c9a1d14387421f8426087c5e946298a6618a242dcbdb12722d9c2a9469f8d3e19f2427ca510ca2213a429c7450275213e34788e90e1121163d587c70c462f3a41bcbd5050e0a4c354421f8f0e087a3d3c8df0f4d20d65e78003041220da2c9cb6b0b262f6a419c123023e1c2a418c6ab026a17f2417c7430d121c32338cbdb16ce19c2416c5bd0b962cf2414ca8904be0af4126482789ba0f7c0b88823814e104a410c8d90f4f1e9c468481f83662faa3f2c5a50fc920465e781c7184e0732403cbdb05be0fbc1e54805834e06a415548038c8e09323ffc7bf0f7606f23fec64904991fee244848703751fde5ed868716ce2f6c49c87728feb1a2c3a1870c8fe72f7435886b9126a1dd40e041898d7206242a347f18eea1c023f6cbdb0d1a1c0c0a386e28fd7164c2d28b428fd32d6459f423b97a608e460a823a8fcb164c59f4491891e12420c6c2d3059d034601c80d1031a1b023f1c2fb059d1f860af81ca8fbf0b5c16747dd8942127c0dd47db838630bc0e247d983e207d40df47d781be118421647d58b4a166a2d5c97112f6) (q (ReplayFast.packedGroup 6 0x32c72242ff92761ed2137c93b200d098e23d8fa91f81092e18288bf0496098c13742eb85d622fc17f8f3c97770bac79c4a5985d63cda23dc47b14b10c1e7e283069733038c5cc4bad97be15862b08bd891e323c45e84bab8b6a2eb25c1c01517552c9e34a81bb09222c9a54dc6c515351fb63f68bd09297117c2368bd68d3f267c343869e87230ca41c8894a947729445dd4a0793462e0a36bc0e50dad064e0ab81928c3f2f54482861e8f531ea450347e18fc22f3a4d0ca3b17a5159e0818566917303144d0484597be2f6417e856109b90a3e144828f11721aca3f8c7f117a104c64ad81308f9f1f044224327908e1a1c3e741a5864e06923efc48705f61f7a5d9c32b17651b0e4b086c2862f127c18b43218642126455945e58cbe17924dbc9b70d3d123e247838905ae181a595cb2b17a929ee53d8bda932f033c4cb4be38422038c1cf87308c07121c1cd82fb0c050c0e3bf830297c30a8c481835687b31a141ec46a1870e117c17e83e687b31a841ec4bd794821b1c5174bcd973e2cfa5e5c38713752e1e5c38bd28df71bec5e94bc992ca258c0de4bc7960e060a5e2c93915fe260a123c24717a12f0e01b825e97832d6c5a14bbf8932126c0dd4bbd90922cfa5ddc68f177324e45b389d2976f1dac35547a78da6240442a87a6976b125c5ef4bb3893225225d8cfc3060d0de65458378833f067c5d7c05d0d812eb60de823f0f1220f45c54bab8fba25225d1cb070ca2260a5cdc9a316b621044c84b8593462e125ccc0e503752e4e0c181c0971f034c07d4b8d979e19145544b8b8ede1aea361c65f0d852e26342872e970f0a7c1994b6596ca1aba40ac121022e20525c2c25f1705249e109892697072d6c5c0c84116152dfe2fa85f3167527ce24984950375174e5e885d30d5523b65e888ed0eee174c4f94b5396a62f72232c46508590c3e520830e8cab19543d94b7d85fa2f7a1bfc37f07062fa25bcc2cd05d214140fc8e2296e729045174b719f5a29647df847a902f206c40b4b6b88a22f7a1c1cf5307063d521bfcf551ea60dfc5ec438387062f625b4c9ad07162f6a226c95f089917d62fa8baf17a92d865208a348d5b2f543058c830d591c1637f8c910e09164e2c98bd096bf2f7c277816910fd0e5e3668683107e0e5a5aec191032a06ea5a9c7771602151a2e9cc9d0ba504fe449813f028615ea5a8c0bf037d2d365e98e730cce2b1e73e8e9294e32f3c3288a708dd32f7c2ab84e3189e1ba244bc93b112d1b5e36b8ac6968300fc0fa81ce967728cc6428a28864b2d6c1924b37864a2f6a59ac25f12c61be24d9c9b3136e06f21cbc9b70d4219f218bc39705a60c5c4a4463b9d3218ec7398e7c965b0e2c2e0854e965709fc60c8276965326d4531867a8a0f2f641618c4b0a0d2c9e17b83890fbd29a64d48a68964b06ec29b86c0964726a4590ca41145517963d485e48b072f4c2e48582916b3a2445a8e8a8ef32f3c14481c6840f080c1038be882c305843bc8bce963f24ec802471d85fa1c7258cc8dd161e1aba58bcc45078d1ba65ef855709c913fe27f8bde8dcf1ba437381bc962b2f6c16f8ae69623292451e83c696172ddc5a44afb87ca312c1f14ae797b60f2c60583c495c70b7c0df4ad995b22f72564cac9037d2b5e5e7853915ad2b764f58003037d2b6637b8c8d0d612b5e02281c4959b05ac26e4acb940a0702564c003038108d65e98239181e08d2563ca4714552b1610182070431253e4ae894e95872bfc4c949c197ba06f43c789c090870f545a4474f97a22124308419382ca064c240416182c21d3c5ee45cf8b7e173c5a241ab9316047c0d581c08d3f1b6c34f4215908608545e94ac197aa17dc069893c93930e1c069845f1391080671a8e37040208240df4abf88d62af605183de8b171d0c2c54abb85c22f7255cc1c50152071a55bca4714592ad60b8825495670e2417d818c9563030c0df4aa9979e1ddc58086b2904324144104aa78bf217c459f4aa5832a07121e0cbdb0782315c1e14aa383c6070250bcbdb16b625a24a8cbdb12a21baa3d7cbd50da62e94353461f8d8a19ca185c30b0c3d195650b87ae860b195450b83048c1f0c2c307447b942e11ea3bfc2630efd186645f861885c722fc17142eb917e0baa3ccc8bf0f310ace13182b28487098c12141998496098c0cc40cb84c6032a3abc26304961d5a3a8c26304961d4216cc24b04c60b623a9c24b04c61d4c75242e984c6092c17442cd84c6092c16642c584c6092c162420b84c6092c105465384c6092c3298e7e8f1b002c3c6477d86161df201ac30b0069185e18586168f6b19543da47b38caa1eca183ca17060d0c2650b8fc90611296632a8ff4927719547fb46cf94b21aba173c93b05ce2f6a365c6cb0d9e097a550c16d09012a7e36d89bf14512a760dd82ab05f60f7a54dc8db1505184e5ea8613120a1f040de86d90c1501860e28061039506760ce819f037518de31b8bd495332f740df857b05ba130a54bcbd504fe30841404a9597b606f453c892d0aa51b0e36187c510052a4e0d381a903752a4631d8e5d1ccd159e082865d0acd22d645b88b503812a3e2368a6317b20bf41ef4a85979e0a240cb81c4950724143e088d094f71bac65486e294f326bc4d881bc92af2f6c1c3835508b50c965208956863f0c7c19281ba94ef2f6c21c845a8e97) (ReplayFast.packedGroup 6 0xb623a9c20d15221d4a174c20d15220ba2166c20d0599082e106820a8a0b2a44282465395220834329478d95221e32005ca91001639647384447915e111a23bc8af08ed33de6118f7299eb2a4472b4cf39522395242dcc231ee91b06528885a809b01343604cd3830a334a678c9050cbe2fea447c8a3111d33be5208ba90da628aa676c03d005d12060ad848099d70584355416382c61202674cba90da62342673ca8d12aa2f7a672c4ff03c227aa671c17113fd30a61c58c2899c30d545ed4cdf89fe137a3e9c9a90fa519663b789988c8719643214cd9979e011466c4cdd96b22ef266dc46d14c60f8266ccbcf02b615140e24cd795fe29f45754cd588d213e20b2c64f0381055e0b281570901243e4d48bc08fc31f8448748af97be41ac2e5906c8c773a0c31d47ff8ffe241446847118e1a31c4388417982f222ba432c8a904922f4a09dc8650cfe1c2408d813a99a71aac09d870299a32f6c4cf8a410dc52a4672581f71c991ce65e98e751d022a4237ac7390dea0932667cb1f202d11fe583847e8083112c02042b797ba0b8415b4ccd973210b2665ca4113a51d663ac8618982b2f741708c14810f02841c68086982b1694264423b814a02cc11d404180820d121f3c3e7182a0fa2664c84917aa034c0c5828914cd331e1248e5d1d16399c5634cc397aa0a7c06f886c912b299444a46f9837a26cc37c4cbf841a366c3a582cc858b0b1410642159cd239f462f41f7842a07dc5ea4cb984661c5265aca591e9532c64ad8961037932be0dd86eb81420f7a358cbdd15fe1ac22eacbdb0baa32dc37542c5858a1d2a656c16115ad32ae5ed8a3d09f51ea64af87a899532e6422f8b8a994f2bc46598aee959b2f7c3ee82fd15991f263e486ba99470b9c1708324887710c421d4bc394da2f0a552cbcf00722a92551c3ff140a2a8a4c4c047008a262255ec5c91579200e368880295c72b8c1aa8ca3037d2afe17e85c9157d32961f980990e411a9e5ea88db0d4d328e2bd8314993b028c62b4c9985723a4c7544c97871206ea62bc3df18ae0f8264acbd5053e0a241ab828117a208541ad4b47968e2cf2315cbdd090a18aa646ca411919324e1428810897f2f740af84ef097d0c961928bda9923056c2604c8f878601f41e54c8d8d1e274a182cbdb0d1e321a0aac16d02a90ae618282b884970c141254619860a1862163c305058d1e5e182879684cf0c141334c8b97ba169424284c89913231c5924c8797b62d6c2a94c858836108c1ef4b4799422d1a641cbdb037e0d5416d83c898f31b1c5238a3498ef160c1078bd298eb2f740dd815b18e52a8e55181be98e72f743fd857b07b931be3e08905101d31b6042808303952ede5e8868f176d31ae5ea829d04ed31a65ef82fd0e66029426e4c31998a291c01b8c3114552c2e2d18604871f0e3c4d68bda80df26d4585406b80d601bc1ef4c6787d201dc1ef4c618b7a172c5a24b8b886a0e1c2164a85945a32fc5184a8194a21944384435b93520d6a512cbcf008a2a124e2c6c511b623424e1ca811715237e74b863b0cce237a09cc139138a270c0d544ff89fe28940df4c19949210f42258a2b13522f6a455cbd514ea30644554c5f9d2a397431e4237944a08da10bcf531eaa085c1bd4be591e22f920b0c16117a1316e40c881d067d2b7640b877704ad20865d28849104108de27f8adc813b2f4c14f8237013a08c262acbdf13fa1554627c0a50add31365ee82b70a622fde05684c893eb2f6c4fa8bf693fb27f45ef4c4b97be05c44fe4c4981ea03e43d2876d0f1222c2622c95d147a27da138c85104e1301e5ec8369180e0b0a621caf916362bd2620c84d10a206f261fcf530ae63d5261ccbd90abe017c1af4c33933a2f72618c6d104bd30be3c486ba94d32e7c4ae8a68872b2f7c2af839498532fe459e4bf58b2616945a246ad97aa2e8435647f597ea31bc3fa4bf194fa2e7c5f843059d6e23c475a40cb860a032c6128e2a8197032c7214c259c6a38dc61c8e2298473dac7b4838f135a2f6a60fcbd116b21aaa458c78f116130765e8884916b61a3c0b088db0d55306e36682708ae3164c2b88b44982f1f043564c13885a10fc2198be8982332cc51740c3818602f41e442ef85de0b3a1cacbdf0b7e0e52425c95f0c85066e0cd88b88def2f7437b8cab0d7107de4258bd083e707dc0f98be8981f1a1433e4c0d95e63254574425397a22d6c420825298172f7c127855f05fa301663184de976f2f445ad88e9109a2eda601ce1106062f3c71f8e4103f2388c15a4c0197aa034c14484bb97aa12ec13d4a4397b6290c3714b2184662c825b4c38b16d22c845ed4bff925a08cc37c4bfb847e202a15ecba1057a240c36288d08ccb3eb47d786651f1e1d7a3a3c8fd0e8e1cfa5fcc38f13522f6a5fbc93712a110ee21d8be8972704cc5c94bf58d161d0c3874bf38932126c5cc4bf19352226a5f7c9b514c628a25f6c46d14c60d543904be792c625942124be597aa13d460e827e91372d5c3d947959602226a3c8c7950f223a247458e811cea30fc739499997ba2d642a3493b947a26a451a48bf92ca2baa099c70b02661c2240fc1b9103d1ed6008801705560bdc22f83de8f672cfc6528b468dbb1b6436e825e88f7366c106820a86133d4c7aa899885ff0c2417f42e386121eca15cc2b905c50ace1598e42860b)))) (q (q (ReplayFast.packedGroup 6 0x2bfc53e86c107b60e1c513816109ae2a8217dcbd501ca038c5e885c917320aac17d83e9191a2f743fd867517b1038643684bb01c223c414587ed08be2f623f6cbd116b61a3c52886c3081619340908bd902bb0bf42a88d7282432f440c28d0302ba1fb2064cbd117be2f540648c23024119d62e482fd08be19d46a84a2794a21a3c5ad83df07d2029c62e89d3125a06f46208b888ceb0ca46574121988a2f642118a2714a21a3c2e48b5b05fa26ec64280a70d86306c0908d251a0624b433a4c1b9512097c6208c1a998f10943d94c2381922f445e98841173e0d6c6b74b9197222c0c47786ce95472f3c144818b0a2623fa521c30d068911ee17e8c2287f711ec1628a111b0d03265ef8bd1179e311406483fb073a16f424287e317b90fee5ec82fd07f51f8e64689bb17b103265e78bdf188a2f641ce85bd175a0bf42a8855d08be26ec63383df014e2f445e98c8d17ba1a3c663890b08be2f542f9839d0b7a1b1c67e8889043608746c1821f0fc62e645ae8051085a15ec06483b109922de42c982971486309c551858b1aa933f64ae868f19fa1b0c5288b5b0faa35bc12c87bd1529363e5bc84c89aab197439f4cc7890a2f74646c6c118ba28ea002c505000a331c100467598ba323223bc0350c1e111c33a82e508ee0afa397c46b1aa918fe4b2896317550fee2de839d17aa17cc5ad89270aa2157422f89bb0dd60f7c05383bb17aa17cc109868f14a21b043618a7b17ba340c1fd872f16f22a5413f81df0c7d309e4998a05195518fe463863e899313245ee4b2181f22c82264c4c9184e130a676c0db19d935863468a0b14f50a462a185a1087e0a443024c9b8d3a0c9a379c5930b4a334a339c6730de5203646d8d610ce7326c33945fb97422ef2090c5fb0be62d6c59f41178242045c4064d8d83c6085a6c5c7490e2136263338e749b0320446bf8b6717b935fe40881cd02c2151a45ac26b07cd18fe0c881951b022d72124ce751d26317c6bf88b4848b3a2474588b50492091431f4d8584de405a338c45f063219c2141c2850505360e10e821b0c4227cc6c045158d9a1b4428a4d81867233ea6bfc8e30a09046e08d8708992b2f540638c949afb2f5429b86229af72f5406986229af33d1c6a6455394a21a142a989d318ba2f2a6bbcba1175a29f43e086769aeb28f44ae8a2a9a7b118469e4721870e08643904d73870e08641f44d71828204fa6b7c6c3084b2a24212895304bd202e55a880a9adb097c6b5c23f0ced35a60fe8be89acf13bc5584d659d5a0b1a6b1c195032232ba6b0c83b11b61bca6afc4051545357655c830c96a301a45a84d5b9c7e33ca660caed19822ba26acc19102a932be1558cae913729f444d4d57876a2e0a6aac3a51a79354e04c840507c1354617e82ab129232ba6a7c6151c6d1bae1d286ea907f1a1c41f4b8386722e0c0dd4d4d9eba33da6a5cb5b10a22cfa6a4c0450ef1351e3728a689a8b0ad42824d43947a1c524c1c047008a260a590c6cd164135067c18f96907f20fc5094d3f86da0c5269ec09f07bd2bbe5778c9b15e51ab642a86ac9a7714147344d39942a2bcc58484c09a6f366c3a586529a6b141431e4995870e17461aa85d086133d4c7aa8309132a2faa699c60f1a6319d423b4aa394162a8a697c68b141615a2696cf5d19ee3e0a529ca5319ed343e5ab8d0e9a571d0c096873e9a5324e435848259c6a38dc10081e11049305e4808c168ba30fa41f282f10ba10ae675482b89a4f14147348e7c95630fa46338ab0813b028c04e4d2598820d6a67dc2f7059d308e633830c930b10ec21646658c9a26120d2cf851f2e199467d8fac80b3016406281a49097308c0dd402f807600ba338c39d087a034c216465b8cb6212a220ca3d12ba28d209cc43d15fe2d9c33884410d0e32c409c4637920a18dc64f86569a472f7449c8aff16ce151a690c3751e511d763ad875c9a3f20f441f81bc9a3b2e7c1ad4bbd96b62ef268dc95d15e9219674488651d1534660b0889c90eb2f4447488750fdb1fb40e04d17973e2f24591471b8c961d1438d4d158f121aea0a9cbcf0ca22c1c0a94ceb89921af42c98cea96d30e745b44d138eee174a28dcbcf1036192c2d7451597562f42284cbd90a36145c28a85190a1228345ef49079c46241a08dc11b0e19270e3de8789138534465208708920f0b6468846c18d1e1b02353cbd517421a9a47ac0350cea23d21ffc907037e3e8c1ff8fa49a231414500820c94a73cfc5ec8f351e8e294a4a9c68512a5343e49c855293db1a2c4f64c7d9262154a415c17119e12096412882b0381159e2c585670cba31f439f4d0d94c628d2407ce891d250476685870f022a04744074d0b822e04844074d0996b62f42683c185026a0702682ca511529340e4268851152933fe67f8bd484ff09fc5ea404d8b6224fa018c031009909fe142829304fd340636886470e111fc65b387f099ff0a1414a827e99fb20fc4a94b3792622cda14bcbd5050a0a5a67dc49d1ef123d6223847711e9308e19c86068ef71dec23b4a6f94de32cc6114cf9850a2a5a611ca41133e2a425bcc59d0b422fa2548c6c714c628c2537c99f14c62f5a106ca91041a2de2125cc23041a2a4412548af95220834537475d98461d723cfcc230f3d11f6611847c833308340cc4757841a2a443ab4751841a2a443a842d9841a) (q (ReplayFast.packedGroup 6 0x2d41ae87e301e2304a266cbdd090a322c26687d48e471a8c531865d0e821cdc391868f028f24b43b940b597aa034c5e7828904f6256405a814693872f4c5e887c1107624044d7c8db19d125e65e9890110761dd24accbd50c4235ea070c04501c1233e0fe81be8357233c0d584fa820b040c08249179f5a0c1a0d2c1a5060d183e284860e90972eec7a5480f9b1a30fa3bacbd30f0e228c48b44a5894a212a180c0a718ad03763b7854681b3036406e41458eea0512165c2cb06011ebe5ea884911b61eba375c5c10dd50016002880e922f11e463f8862922b2d3415c44658632119247ac553062e188230fc8db0c3d225610582b48ec73d8440946a797aa062c539460f973e03245d68a7d142a19dc4ad823f17a211ba28bc5170d4d00d680190132052185c01a82e5057e34c43079023204a11447fd876290eb3ca443e47e38fc62f7241acf9d1f611a9e5e888750d4e20d243ec61d0e123cfc3ad4477a04611da353c5f5175a1f0433b85f310921b2c3534875906a17d43698d748ddb20ec60b4249947a32ac63d86ec800b39d45e98249000a317a42dcd4f1c6920d60648bd117aa2eb42f985f51aea1b443668835125a35b241ac5f30bea35d436886cd12ba2d6c6b6883501f90d5e5ae83568e47242c39186db13721e245fd483f96ee26723b3ca07170a25943b34839973e2f9c037483596fe1a3c4ea8cca874f0e9c4a440138026003c566482b92b204045ff40fd81ee03f459a482981e62c823cbc10110ae3122175c79705d5099e13382ea8f331e5c3cc444784ce1e62172c44705c90b2e22382ca8f3f216c3cf482190b63e22409c85b1f0d0ace1598cf48197032c67a42c79d5e0b1a406ce4119e5172e2e58bde9007061443a47df863232a23b3ccc517851d4e6508d028e032f244e846f398821d9a36eca2717a91b066b08bda8d33309c5ed46739a1e2f6a282c50517a918de31b8bd48c871b84410463587e617241c3845f01360bf41f545db935620fa148c5db0521186e3398bd4818b20f44e1402f818a00ba30cc6c117b5184e48a88948bb3257c4014391890e0e421ebc3d717bd064e24d8192826326bc098456787121f7a0d2c1a51231154e0ca8cec864f0c9c30c4541920219ca176c2ed059d14a63a986188473240441d88d0842b08c403a823882bb057410a4105820a159a282c83b1019133e5ee8aff1272151a25ec6cd0da206f222eca630881102634c86be857b294458182bc87b7141430d43279cba1d4a15ec8ef16c908265cf895d14c610220e2c6170c1e23d209dcc11146103265ef80c90abe2f62064cbad17be032409d82bd17a217ec6bb8bdd07b6082462c8387073e0e6c0e242b18d1e29ea0e2c7c115162a245468bd110922d6c4708ba1179e184c482828916ba07143438c9b064e29ec5e980a705620bf45ec42b188ba0f8420282b10af606fc0b4825485632f3c001803f0a8220442ec8812838b1b743e08a8b17422f3c658825f15da074432f8b09037620a40ad8047038908265ef82090abe2f62104cbdf01920af46bb8bd10bf62a345d08bad0f8225745768b090412133c60e86bc84132f7c06482bd1aee2eb43e08ba1027625745768bdd07b625745ec8bd1174221242fd86dd1506234c5e78a891516184c4828af916121f045ad88a7151a23845d6845f18ce0f7c053832704be33c432f8553049a31bc0a7857b008e20d410485291072058425e82b110fa1a3c38044b7922e0c1a15ec0c917a2212415e44af979e12bc25b85e983962ff40e442bd97a22f7c06483db0de618d4415868f120a2f741ce895d057a16f45e88bad0c862d6c5d085e90cee2c0c57c8b310dba2a0c31b88d304261f5453d8bd9073a16f44dd8a03141222545f5497388be23ea321c90512ba16f45e88bd319362d6c5d085e90cee097c59886dd0cbe0934321886310ee25e44b981c1190e274c5028bcb17b121766018cf290571f04064463587b617d441585f30c6920ae3e080c88e133d7c67b46f381922ea45d6895d0f8233022a9cbad0abe20ac43f42bd975a2a342428bdd15fe2574577413b87b603245ef8bd10d1e236c528813b17a2032442483db073a2f445ef80c91aee2f7426b8a5111b61a3c15e86c510ba154c38885f30de6249a2a9cbd111b61b144828672857b2f7c5e880c91aee2f7426b8bad17a60af209dc5fb16b6212447086cb0d561c0c384813b0c8e24cc12f855317b10af65288bd111b61a3c362840b10ba326c38886470de62ea460e82bd084a256c69c4a278d8a18da338c5f30ce11fb612f85fa8fc7224c6c744d7951a12142fd43db81922ea43698d7485f72f3c144819119b10a167998d7882bb362474940e1887a0d1206ec0dd17d103265ef8c2317aa2f3c5d68c4501c207dc108820f019206545ae800102ba117c5ec415d8b921b0c54e80a717122e7c6b640c9988a032422f8bd881931b0c5e88bdf17aa308c62280c9179e30045ad8a510d1e17240ae86c317aa308c070820f042207dc5ef8c450b922eb40728b99153a00040538b89173e35b20aec4bb11e20a2c142840b0c9a04845ec855d02b9038662280e108be2f62070cbd5179e2f7c61180c901c22f446228bd90322065415585c905fa19d46b187e3090e2f72070cbd5188a1724600827f01c2311417d845f17b10bee36185c917a20bec0ef815517ba) (ReplayFast.packedGroup 6 0xca419788c50652231c5ae81548c172c1c3d58456884329f463f441999e61f045d48525083210844b38cd717ba2f7c2e48bd906522d7c17e88c711a2077c0b68bad10fe03c433b8b09160e2a245e786e702b624141048ab10c1621245e848d1918e0cb43e0832f0ca62f743b287fb17bd182e5e788d10c1623c45ae80608a4b33d42928bde99eb106421080a117be17241ef820899e72ea420c842112ce08945ee8bd917be0cbc3fd85c905fa02841ef820880970da4025835e99a729f466e47db8236334a2b5c7db179d0b4e17382d30ad62f6a60fcbd10eee31044748c1e99e32f6423d82fd06d1313e5d68af0920f241c6274c0997b20d9c604836891e723cc3574ced97422a6a616cbdf0ade30b42714ce991d22f4265bcbcf0c4a2c1c65b4cd985be1322665c84916b22d124aac1a10bee2fcc4aa466f865a2f6209fc66f17a104f609f8d71027a15ea65ccbcf17a21ddc42088f10c0222744474aa9979e23a455446ad8d5a2f5265bc76b14e1224e5ee848311260f725c4c4830bee0cb45c44c9f97b610e404683c28e1731c44c3466f8d1219ba367c6cf0e1519960e085730cc927464e88bd48caf195c64f860a878f0fcc1e34cab97b2157c02f898f187122e65e785391171323e236845f0cf52d466478b51079532a65ee877716b206223a7c2410e9d32863bb8b590d71326e5ec845f0535324618d8bd8991b005c00883390b820f7a645c46d08c228b25dbcbd117b62d6c427868f176e1b443668a9498ff2bfc2e64c7b9ab619e442e4c4f9c462f3c70786791a8905de62784dc82e705dc0b98256942721645094c6f948e25f25bdcbdf16f606fa16ecbdd037e0b741d7415d82ba0ae2626cbdd05c231325f3c9a917b60b7c5f34c6998d22f425ebc9a917ad2c5e3bb899880f301e458b419b8d2a066a192cbdb13520c92634c5f10f5d317e5ee853318bb32445ee4c5982c21ddc0e54179906205e40e0498f98a20d824c6c2d318b109864c7898d04c131661da8cfa8947128c3034c49979232e2295cbd5051214aa611c1bb076a2eba41ec83d1a292ebe0ce8bae962f2f6c03f8b171845237e73387391d06237a55bc95d156d0d5e5ea828906ad0f1600f801901320d541f2407780e201dc1e24c2797a223a4689470d8d1e29043864c2380fe01e41e247fd837a26e43fe4c1d8cc20a6a60dc68f14a2274a60bc5c907d52af61558abc98272c2458381ca8ed303d43b44c1188be300e17e8c6697ff34a45ee465392ce335a0aec2c50efe38ac6ad8e690ca605745e84847908e19f25fecb0115d52fee5e781f5007e35fa385c7490e1514a673a85288bd317a45e747f797b626ac3fb41ed870207b25fbc3d5173e2cfa100c2010cf22f3a1c7c38f070e1c52104ca47136a08225f3cbf907de2b9a5e1c35515cd246e2a1891a8c63178c2f68be883f718c40fd4bc18a72283a5c4c533141d18be00c801b003a18ba4c7c8a1131e09825bdc57b05e615ba5a6ca510ca21c1a59ac45f00ae01741558ab0950311ac14d46858d0a2a022d7c6510b5d0dee1c2837a9643267c6864a5d97ee13022ddc4630b7617aa3b3c39b0ecd08c6050823086db0db452e4a4d88fa1e820cdc19b03750d8e1b1812491170a5444545038a062932579c8a10e2529761788368949b29740d544c5949a114a0bacbd10ee21ad40ba84c495df21245d2835a95db06842fb8526959b2f7427ecb0114fa151a27bc4fd09ee2fa2563c8491781189e4af8626954306fc186805706d524865ef900f08a224820fdc1fb17d512d625a856e94e72f7c2de8c688c8319040de4a6197be16f44ff4a5d996e26ac119844d0c4d16e62dc8cd484632f4c2df816f046128c67338ac70571289e18186791ab5004e5ef85bd002528565ef816709de21fa283c05706e6141a216c45f08591bc646d86d30de1282674982c68f0b2a3457447698f0a1da445849d58c9a1d1438549d18d8a14124e1c6a30dfd25665d2890e816b02d45ef855f17b1251600d8019003a23fa49ecf610f3d24363ac866717a11d5e5e887570cce1d62461cbd501a6230a45ccd49179d0c26184800706fd1f8e47882890d1e34023b3c32919f51c8e063893c8c5b07f40c3456180da0f7a266c43311250ea67338b4c816b26a405a8bde857b2f6479f83751af102d6284895d17a615841d480b516122e7c1ec8412816b14245e9860f0e46158426683a9016a0af21d3c9010f8226ba004ca6116f62434004433f86520e9a15ecbdd17a20e5c347895d147a2ddc5cf8d09170a0af420986d11a022be422088e514ba298419f862d114229ec0fd84f119151c8e5e983a917362f42266c3a917a62f445cf83d914821d9a23ccb0908272bcc22b87c504bd0ea628480c886bb23c413d430594a20c12172c69708f10afe17282be81e325745d48aec816b270c5ea80d3179e0a24307850917be2f445e980c90a2e2f6405a8bd501a60a245e88bd3111210845ad87cf0d520a8c26680f110821dd2078c2a3147a2f445d6848b1a161c8a05ac0b517ba12141d38bd501a60a241d48b5d04f6256415188b9132e19845318944816b02d435484cd054603c445187870d46104a078c50917be28f45ea80d3179e0a243078bd1175a032428b8b5b091602d43e786a90546342c39140b597ba12141d385510aba2f540698bcf052208743108b5d132e))) (q (q (ReplayFast.packedGroup 6 0x17dc4e4496f92de1c3a521c53106362f3c512804502be290a52ec1f70c3e2f421d7c30d180d01065ee82e10a62120c52e83af061a01024a0c789075508f6050894104792cf64da8b3b186227a459e4ce793462b1a12bcbcf1602095a4e1cf3f17b21e6c3ce8d2114b1201e463804a802314dc0dd86950072004214ccbd908be0a623f0cbcf144e0b146c382430b262d641e38bdd100e08046ad8e2b1c46062c3f042d596ee270a0c7c18f19ce14cc53e8bdc85a70b541698bdc939b1f144b289cc81770fbc05d80c917b502661628d87041602646cd4d97832e12ea33cce230cf23362635c8df1ac9143e57f892f0a1d06760ce8c6a826b061409a88169b2b259c20c8b229b27291c01b4681937e1a02015c02b0092071a457c8af0c793426558856e8cb319645ee4b0b936a2fe455f4549851617742a48b0a8f371e6c79f8f4a991b11ac05182f719190ad616282b48de32ea43784407896212e42f4412597b6023c20384450791026609380990249001600282b896c3267c5b04cd99c56356a04ec09d17a51b5604686d487972f6c5ef81bf06aa0bd41e580bd0a210b6e011801d05b52f1e0108023003a2f742d28cd88d4f084c35344cd890a249a23ac58b08e90a4e14982a117d110fe21f84cc89f72f6c4cf84fa928f19445e3461b97aa240c30d401397be157c009402992ba2f3c583802891f30c6c47c492b81ee242c3808a631a111be64a3892b0df136463c486fa97273a0474b48d380962ac22d7cb070b5d21ae4ae8846804f2f6417e85bd00d6009a270c95d18fd0d7e48584e08053291c328815310d62e4a013c4a10fba00a4013835e85372f6424d8bbf0d2a009c14d436797b20d9c1b08bad11a5233e1f78ac5119d363e22c83ed07cd28be5248a2f082226fc6ba43e5870e0f926c6c96517ed362634184a29b07026c6704d3f81fe29044b2823302750b6e1aa82db1a7d346e025857099af2f745ab8bfe99772bfc68d48d392ce0c6c660416391a6058a0c6c2f703191c2e2e585c11689072e4d58952815f015c0fa81ee815702ac05781ca835b06b43854ca7926a1c2a345c05506c110263458408978b2c6c57b8ca6932b2f6479f82170f39211e5168cbb14551c5e3bb87e68ae3117c4ca40b78b9615c2014c0b7005206ea33dc8db174a26fc34188470e2e19ea1e7ca51079d2b0e65b8bd093f316941a048f98a62283245bc5310ab6149a432c2d70ecd0bb6284852685a30b4417644098e8627e4204424d8c8e2f120b1c8f9055905660ac816282a32594126414d829a054230ace371c6a3a247458865116e18523bccac317b90f1e5ed808f078d17f60df87d9007e1de20a8c1510bf908c61188bd28f9b257466b40358f9a00d2466c8cd17bd35e60b886e89aef221c68a4abb97b6164c5ac8abb0781016610582c51b3601646c34b7d96fa315a54ec5c9153915365ef854d09d230b26bac9b9089a28b26b8cbdf0aaa125c39949f393e606ec19c82d519f50d062de834085e700840118bd906360c341798555180d35be0b583d6969b213c474868f19022d322ddcbcf0ca225322acc2a10ab216ea0b2cbcf02ca226201dc0cf007600422dcc5e70b7135864b189651a4903ae07680eb0cd216e21d4cbd11cba0ea2302c28d0c0935465ea819518011af65ee815b09121af2048ca7d012122665e787ab102e22626a7c2f507de0f8a6a4cbdb0872255a6a2c5bd17bd272e2de838b139534e61c58b3e9a63029c37d409196b2284a045c08b01221b52694c53f18652bb61918aec9a272c4c58b4c3997b211ac17e8c3892872f7c24189428deb197c37a4d0f97ba1ddc58081889a1b2f7c2df848516bd342e5ea8b5d0c4510765ea819d08392c5e58b8bdc9a131a8c0894d0394fa182266ccbdd090a30ca1f5c2fd08d60faa619cbdd037e15ec66c498b8b26169461947db8b9232ba33fcbdb0da6290446d868f0fb619fa385c70b1315326e2c985a517ed1a4e53c8bbc8d031a04349867c920f2f7c17e87648cdf19bc64d48af858a241a106c8af041a2f3a679c2fd19e5338600f801917f226a46708afa981b2eb42aa8c0c99db2f3c01e8ab8986f1b1c5318472975f31a42a747fd91e2236c27a42b3856638d406582431c22383c61b8e36827304e45ed4235889a1ff2008c011175d02ce5ef8bd302d208d4059887e85d3236c5e8415d85d205720bac175179d21ae4358bce8fc728f43f1445d933e117241fc9b5107d32de4248cec9183040465b474f91821d3a650cca117b932f64da8bf913520f145ed4653865a194a1b6c36d17b12a065408bd88de31bc45ea461f8c3e2f52283c50717b10c161828bda874f20ec1d34035806a2f7a376c6ed17a9284e5a28cbd167d1c163828bd28caf195c5ea4089874a08740668088894726fc50943a38746128a068c32f01a12e465aa8b90867f127c19f482b81ee20aa07ec9bd01f9289e513885c99fb2f54109827e99ef007400c820099eb008c00f820099e717241f0494184822d6c4208940877302841dc86d490e726fc43945258fb217a220cc419065a2f621f2c35507cd09261248bda87730ee41f2441992ce149420c8bd5173e10845ee8cf312ce2e7c20c8bd508422f742928bdf19ea2f7c54689670c162f645d682fd0eca231a67acbcf11a22f62679c5cd160e2f3c5ec88d117bd1c5e38b871091a3) (ReplayFast.packedGroup 6 0xc7401d4267936a3382128c96708ad066e4d88858831b11242a4414785e20b6a094cb05172a292c479412781f2230207eca63136628d2070cbdb0f5208cc0a381bc819b205c3b887e6818f28e422140599742334a023cb9f12ba291c1ea8714807b2f6418c8298805f1ebc0178d9b041600f43bf80cb0ea239747358b9305d635941638ea10752190c42e403d97b200bc6cd820b0efe032c01e885d1b4639b40238b9f10922a6a023cea104ce359472e88de807b016401e8b9f008e00bc6cd820b0fc2190c4a7831b018e2eb45ef80cf019a2efc55989070a6d016601e895d173e011c0178d9b04162f6c4d48a3d0e2a035402c8b9f17b628f44ae89a90d1e0a3c2b6897517ba17345c48bde80b32f3c3f08643018d00f64ae8b9f008e03840238c350a4614740cd8bdb04a22fe44de89bf010e2f640c680fd03be00bc0cd8bdb04a2021c5fc851d0a46011c6cd820b0efe032c0c68537024e016401e8ea11c4638ac63d8da31cda099c6b28e5d11bd03f61ea870103a21ea44bf897703762f3c144812881c317344ba8bd907ba1f845cf84e117ba0bec5e78289008a25742e6897b0a96112c1708363173e25742e6897f139a1f842708bdd12ea2f3c2a584270be6106c211892301c20e445ef40e1979e0b8407080d305f62e7c1b9826b069a03f44cb8d25118a06ec64f820907710dce17d8bcf05120b84070837304122f3c6578d6319da15c21b1c9f717f226a4043890917be0ed42b3836306890f765ed8b5b13521a3c3b9436396ba3572147cbdb0d1e321a128c5f712ba2e7c5238714833717dc4d48c4482b31e4460c412995ae0bec0b08998824f17e42f888490c8624145778bdb08962f644e287bf0f760f545e68cdd15762f7404782e11485031e02c80b98512365a02ccea10efe032c7078a271b4639b41338d651cba237a023cbd9198a2a340178d9b04161dfc065800b0d22388c72e8e2b1cd631ec3c888df05d635947508849153500be017819b12ba1b1c3d48651198a2a2c544867d0e0100be0cd80590fc200bc02380b9024e031c0d082a5142209ec47885ba824f19e40cd802f008e0fec75087e1018e090c7078289032e368425d82671aca32e45c940b987f63a846d18e6d04ce359472e88de808f066c321402f83361f8402c8b1316b21ddc06385f9186a17c405c8bf9135226f44df8bdb110e112c0ac8b450b9600bc46c825104da1d3c02380fb024e04a43d3809d190500be0cd80590fc230d45ac80b9137a26fc4438159051e066c3f085f900b22d642f88c35017226f44df888702b22d144d48bdb018e0a7c017836311022f7c3008321118a0a021b1c19b0fc230d4017805916b202e405189a917b6021c14f8bdf0642160c0dd428f97a635dc3d441599626031c0fb8841109231045e98649053e0a3c14040b98be230d42fc80c7154e1ecc66e81f717a60a7c535828111e216ea04ccd6504cd01660cd8e5d01321f845ee86430f1a3a841fd8e6b0f22099c6b28b9311be0a7c3918e0f0486289c33c88ab00b2084424888b717b102660cd8ba70fc217dc04c8851109a1b1c3d48c6a8133066c72e8ac10fc230d42fb802f0be22e9c04c895d167902665ec8bdd06b62f6c170844b08d60264046809f078202dc5be409997b211ac5ee848f06363a840638491164e02642358bdd091e0c6c170844b0a620114144890d02b60d143f280b707ba02e40e78373197a24a204cce0f0486032c6d08e6b04ce35945c988df053e028c4628159144e19e402f855b01320d8a635c3d50cc500be0178bd8983331ac13347e18f561f82560c19b0c851f86583870b973e2574575419b9c22090c0658cb71d4236cc6d78cb70d8e066c3618b9f12ba2a2c5448db08337291c14f8bcf018e2e7c4ae870b032e2b0453587230a3a32544fb820f04222f6c5ec8bf9131a066a385ca4712ba2e7c36382091916028c60c86c3179e0a2470884e10b9a2f742a5897517b20bec1928553010e0e3c0dd8001191a0bdc6208d2518ae1f843854db38ea2099c6b28b931cba39aa6d8c25f0cfb0f5462086830cfa1cb463c4daf996e3a8470882430196368c73682671aca397446f4dad83b6097a6d5c20b0efd36a60b78c0a97272f4c73986671725102645284089b4f26a442c83791a2d36960ef83b49b47002c736879087130e240c64da1801632e43c849d184be35da481cbd51206274265cce5d1cd51d467398bd300161e4c3c886671cbe39aa14dcbc915e901ae035829a8a5307cc2f445198ea214a222bcbad0a32115a62fcbd1179e2f746548cb88d5b2404356490d98be066a294c90d0a512c565ee8aff133117165ed83ef162913e62e284f88d3f310434f4bc395c2358248ccbdb07162f0a359cf8f1231011e02380450d6516de2de85b6896b0e741a042cf896a0b3a6cfc25f1a392cb66348b2c910732c44414d9d90e206aa2c1c20f0b0535de0de876b1aed1d6e63484970b351c263848f3f0eb536662ae84f89a43084c3d78bd09847157c14c42d785ce0b5c32c495397a6242c3c483ac872b2f7c17c839486bf298c1af403d837600f4611485990b2254a56cc08d14ed1db65ee876d15b224bc0de43e3812a0f8a1fdc0cb0566090c3bf8e2307f6383a45bc31b034222da5dac17114c32ed4530425597be05a4277825482ab23140aa81ba93ff2f7c5df89fe980f)) (q (ReplayFast.packedGroup 6 0xe261c484428e77000c55883cb08da029c39d460597b626a430c452f8a5e16a4227860493f3188417849f38a622bb24efc00b0f22397415949d3837e0bd468449d182d6093a4e2c2e7094926ce34a804a81bb2f743fb8bdb12722d9c51e8aff0b6a03746ce42db972e0b6a31bc7c1175218da4d2ca5f147228b23c0cf8f0f01263e236845f01fd158659a8560931b11b455b4525895a12a4292498788be0c645c547818f0213d47cd47239f1e1eb43d08f9b093a3de42a644f589ea1c8a3abce7317a6294c3ab874a82af12840ab409b81360fcc57d4977814e2882486c5f3121925d65ef84891add08e63e08238929f10845ee494397be1214399494197f234e2494cbd90abe00f20b1c84902c5031e52f80c6804729cc18640218046008410b41098212042c61f42db948a0b6a2b0cbd917be16f41ce892108be004c17e8561118d0f2e1c5835515f50b9645282e4878f0f1c1e5492797b211b44c78a1c8b6316c42cd41198dce24ea08ac119022924964f587f292471a1c4d28a7a89cb339427241798dee06240bc492198462f62486c485121922e65ad89a313a51c263848f828f7f38ac3df45ff9cea22e2249c88f0bfd05360a688310381005e1638667141100561c5801709260052163cd3b058d24361c985a5124d17fe2ff81c081fb291c4ae80fc8faf28545bd4285850a3e0a163ce751cfa1f5c163483f96b220fa1e1cbdb089602341e1474f90961d3a2a6cf330a9922e669d88b88ee72f7c2e4877290cb124c432454d8db2153247dcad903751f5e72e8d34850b24541424435864610d43eb40dd97ba2d9c4d582330b6a037224ac49518b91ace5ec82fd08d632aa183c6b3060d0f0e5ed82e10b4a0f0a479c21d04361a52290ca8d0f8e148457448df961214cc2e64859830a34ac0e042d99c46193416c885891b3193446048cf93522d22460ce231b36361c3a582d90e4d11961c9843508c91d3e3b18a570e9d22e673e82b88577193c15d448b933e122a45bc2e106890af615e88749157108c55f463797aa1b8431b488797be155c4a148819726397c46f485d8d8e2ca2429c38b175d14ee29d81be825f1c1c0978704838b248449281c490430874549461f97aa212430f48179626270230ecf350c39045608a8986806b09bc80b80349027112c1a6470397be137c63284e2871b0e3464b46ab841a1d2a189c7030d56214c38842ef83760c4c17747279b361c9c42c48058b7a300a10bc21717b11be627a86f88ed32f7c27787688cf30a9433c8e108ed305a426f465785fa17242358c9c8c9b388c3b4454d8e9e13d679f8f4685870b0c6298360888700ec0dd412197a22f6c3478b5b0c9a191c09043fd91e2236427a43cf889a0f3c0de407d97be0bf42aa854d09060ff403e857b0886117c02544438a9a2f7c24182fd00fa15541fe857b0d8e291c025846d0885190e0d480508a9b259c196854d08da17aa2a6cbdf0b920bf42aa8483120e0cb434a80a112ce1b1c523854d14d22f6a2f5c6c7148e2a122a6cc57136a2a421fcc05506d501f632b882117be117c04d880510422f7c2aa8483120e0bf41fe85f7083201f429384b10ece2e644098a3d17122f3c40b83f9176e2f7c2e4855505fa120c1a8854d17a217ac32184ba900b33cc104407d902620845ef89a908be205c04d85550906241c17e88050352305c47d807d17c606ec3b382e704922f4242ccd3b14020c0a410c8131352311232bcbd517521f0448286e10cae2f422f5c28d11760a4c23485ea902f204c04d801917be120c2e482fd04aa0d5431a881717be18d44098a6e902f33cc2368b9f17ad204e5ef8bdb0c6a120c2e482fd04aa00641aa809b19b6099c5cf895d16752036236845f146512362f8848d0a4d0dbe5ec836f08b20da2162c1f7042634745e842b782c21ddc5ee85a5056d0a961628d5b101a309415a427797aa037c1528276857339745e88c990572199c73a8d348fcf366c3a582d88f7f356c335820a8f77297c51c8a348f4f34d4335820c8f4b2f6c1c389de8f3f126417c89fc87fb2f7c2aa8c2c815322e40548ad687ef1f641fb83fd03e51cbe2de82fd0e5d1e6e34087388b7723a42dd478d8d9a303a263cbd10d1e2d9c61344c3898e311c261477f9cfa28223b9cda917bd1db66828bda8417082c6ad880d184a22523b4cdab1c56203433c8e11112905663c68158813318f43408791172602623a8c63d0d021e4439c8098833336ac0cc474f9ec6204a391cf6310411be67b1879e8de32eec3cd46d997763d32356ca590f350b1e74a82c685733a5415c42b3856639aa353c2b31cd9002e159800a8197032c7354681819639b231ec0cb00150836106863c8607083473442c5858a0c0a33fc2c50efd082e1058302827310e409c40cd820e033233ecc4113a1010618d80408cf71be40de4601887228ba2fec18b0bf917e66158bd9053205ac463419d833a2f520aacb5d02a916de68f8d768b071db437b4015802a2632076c0ed119d03ae36c867a81cf039c075456d8cfe2f422b3c3b513e5156e42b87688a932e943d345238f821ab2248ccb31785115e2db8bde88931e944a0441b865a301a1fdcbd301462e1a1eec21314b90ee63788bd487531b6c34043738d4e2f521b1c9b51b050d365ad8aba85e30e2c4fc42db96c62c62147ccb31ac109ae6898bdc8077) (ReplayFast.packedGroup 6 0x17cc2fa8bdb0716067457f84ef00060f1c48c8a4905ce047a0f3c945080e24620cecbdf05fa157c49388ea831f25745ef85bd17b60e2c65b8bd5009e2f3c0c5823103ce2f6400982fd049e35c462a8171048e013c5e78cb717aa062c17e828906e62f4c42085bd17b60e2c29a8b5915fe063c5ac8bdb196e2f5420d838b009e2f3c144818b043a00445cf8a7d106200041d182e705ae2fec4dc819c831f2cac31188531afa0a8c372832b075a0b9439d818f09dd091e5ee8629043a1f5211ec53704f108c62cb84a1093e35f20f3cbdf0b7a2f6412781710abe1ccc53982fd17b632dc5ea804f179e0a241b98bd310820e2c0c58535046232dc0278bcf17b62f640098bd5173e2f7c2af873314e616f412782fd05120e2c0c5821d1256079c3728b29033d079e65b804f179e079c29542319656188c178859b05461b945ee8593075a0b9439d8a7d15fe13ba0cfc19d128a253a0cec98d156105d636d82708257333c81386170f462dc432a900104de404c23b4125972a124a06cc0cf0662067a06ac565048d013e06a8bd9002604940278bdf196e2f5414e8691072a163429b819d083903565ec8013024a2d6c0278bdf196e2f545e988410bb603545468485093e16345ee8d0f16a614dc3bb8b01126209f4312817481ab04945e985db173e26a465b8bd501aa17cc06c8a8b04be2f2453640d9824a26a465b8bd50be6176c5cf8bd917be16f4127817110820d645e48a410e2903565ec8bdf0b7a093c0b8812517a6176c4208b9f16b626a40278cb717aa036453e8a8916622a2c5ee862513422f241788a3d188a0354338812b04f903665ec8bdf0b7a093c09289a9009e32dc5ea80d903422cac0f2866f188903660928bd30bb62f645ef85bd049e05c4420835917922e7c5ad8231024a2f4c2ed8bd917be16f4127817110820d645e48b9f140e157c3998a7305fa004c0278cb717aa0d4406c80d31a8d03662748cb717aa16f42af8247173e26a413e828d050e22ec22c823d09d20bf42af85bd073a26ec59a84b501b20d8211eca410e2908c65ee8b5312621e520cec16f0b7a08c41d2823d0e6104960278bdf196e2f545ed8125151a1214250849f0a6e16342bc827d033a0a245ee8b01162e0b9c5cf8b5917b6317c47687b90f6209041ea83c112ba27920cecbd3010e0672123c2a719a904965ed804f17be32dc5ea812517ba0bc42f9895d048e2ce4618424797b62f7c2de804f024a2f7442987e0824b25745ec869117a621045ef85bd049e05c42af8733196e2f545ac8bdb0716013c12381a10be22ebc3ad8b011656168c15182a7052a0b9453e87770a8e04946504247960229f45cf85cc824b0b9c092404f996e2f5410e821b17be16f41238bdd090a013c5ec855f05fa093c539894302e22e7c59c8a89151626e422a8c4508ba2cd42fc4455996e2f5461e85bd173e2ce45448a8b13722cc42cc895d04262f4c10e821b17b624ac5148a8f014e242c37d404f996e2f541098bd3009e176c5ef824717ba121410d81f70b7a2f642af82fd049e29cc4a1817106b22f2451e89a9173e2d6c5c0856113ed04ae51e8b0711e20a24459812b0a050c7e18f8454809f1eac5ef824717ba12145cf8bdb0b4a32dc5ea821d043630f45ec855f14e625744a18b070e16068c34a848f164e283429b804f096312c448c42478f5629f465b8bd504262f4c4e98b670eee176c580821d17be12cc24287dd0f16074412344b383ee32dc5ea821317a6274c5b3891d0bb612cc580877717be2f642af8733185e13c44f5878b0c81274e53e8bdb071612cc5808777196e2f5410e821b17be165c5cf857d16b22f642af873314e625742788aeb159a1a541738cfb170624644c9c5370c8505d6478828902e912ce5808cb717aa087410d8bdf173e29f46508bd90abe250c4ae84b315d6068c34a848c9257231c4e4434585ce0d12492d02f0c2d19065e4864092232f542f98d7a91fb33645184125824a08da475c6c7156d227647e891117d51e2e5ee8a7f0f150b3e17c82ce8c531a54314464193721902249ca3f11d62d920b9cbcf11d205cc44e849291332c1c44c47cb8caa264a292c525179d19ae3db892a84171df44924199841619ac0cc42cb8f960b2a3e1cccf0f85264e45687b7176224ae3be8ccf124b0afc3e1d0270f85248e4568655176223e63db8ccf05971df481382cb0f87185c3bd42639f5a098a137c26f0f8522de137901890ff2c7c3e147ad9f3a3eca3c9cf9b0f5918f631e87928017002c3c947918c7a1e423bed0590ef91dee82c877a87130ed41c4487393a62f7a277c92517b903f636380fc8987172c66f408397ba13bc261808310fd21c63638da6824331c409040cd821603322fec5fd179d20fe4918bda9063210441f42e585ca2f4a2f0c6cd10e503be07980f5125503b607780ec81d3120c47c40e781d2039a2adc1010ab514be2f0852e8c6f18dc5ea46438662190a3c6c9ab0f191e7e3cf8bde8a47148c5ea43a990a20ea201dc00d00751d3e3a78bd886070a9418145af8b5e2f3a3ebc4830aae27ca095cb0702550b7600182dd15322c2468c477f97be157c3eb452585be14920ccc1991ab514f64388992872b2f7c24f839489ef151445b4125824a13da0bac89d106205d40e040c3811a030a24ac49517b9110e5e98e730cce1dfa0f6c53d03d9))))) (q (q (q (ReplayFast.packedGroup 6 0x29f45e988410fd22d64630801b12ba2bfc4de89bf05fa06fc001890b047e2eac57a87a9100217f4172850d09de144202ecb9f00ae2f7453e84e08037004c5e9884100ae2f7453e8b9f16b22f7c6308d0317b20bf42af8cb717aa00ec144818b003607c40b3817709862bfc35c8c590a1a138202bc05712ba017405f8b2f186102fe5ec805d007625745cf80bf17be172c605816702d62f6c17e8bd3108232dc5ea8289031600742898ae309060ddc068848307de0bf45fc89bf137a2f9c4c08a4f0b4e16a425384ab08d214a2068c7e50b8a0e3401c87e103aa204205fcbdf17b201742e58c0b02ce05c401d805717a6210465b8bd50512062c47f83590f52011a02ecbd300262e7c6818bd900762f6c5ef82fd0abe210465b8bd50512062c02e8a8d15122a2c48f8351017e00742898c3315c6170c2d487eb06ee26fc1ea81f30f52235438040bf97b22f7c2af805d151a247c02b803b17b632dc5ea8289031623fc0df803f017e14cc06c8b4102b62c9c3d48dac817f2a2c54489b9018e08144ae8bd31082242c309860b10022c6c579405d80762f6c4ae8b9f00262f4c4208cb717aa0a240c58b4717ea26fc4de8be70fb201745ef801b02ce221c05f405d91fe1ea42db405797b200ec5ed8b9f17be004c5e98841196e2f54144818b01a610e40688b89070e257402e838708be2f7c1c880d108720bf42af85cb1302302c1f7816b02ce06ec0df808d007e015c0f780fa80bb340c02e8a8d0ff62d145a381db011a0d2c4de8a4f0a4907be03382c280bb2f7c2af891f00b902fe0af8c130b9901765ef82fd17b6017405f834900ae2b8a05fcbdb17ba2f7c1c880d10872157c65b8bd50512062c16180bf03ea00fc1be838100ce2e3c04681bb02d6056c27181ef168213ac2a1888a817f2f745ed8bdf0af606fc61984e3017e1fac0b58bf911f50b7e5ee8b590cb21dbc17386f709fe0c52165c46f054f1b0c12f419d9f1e12740ce422596ee10545a341a389561e920bfcbdb011e0fcc1e4403b80762a34009817f051e32dc5ea82a717ba2e7c0bf8013179e26a444d8bd3053a2d6401d8a8d167e2c043bb878b03460b2a0bfc95d054e004c5ee8b59179e1ddc566892f17be05fc0b78cb717aa0a745ed803b151a2c0435c8bd90abe2e7c0d182cb14261fa45a285cf17f20bf404d84c300ae07bc11280690a3e11c2165ca8d03ee2144595851d0f2905fe5cf8013054e2f745ac803b151a2f4c5e78777159a1ecc0bf8b01137e189453842a780762f7c2418a8d179e1f82146c4630bda13e20b9c1d117c61fea01dc03b17a61a445ec403b979e00ec5ee877716b22c0453e86b903122b34146817f137e18944208172851b2e7c01d801317ba2d645e7877714fa2c043f48851109a2f243d584170ff21adc32489c0807700ec09382798d86011a01dc01304f22f643488bd3173621045ef855f123e0bf422f8b5b179e00ec58389a912ba2384127856f02d62cd42fc836103b60e7c6cf8ab10c920e1443d4287a05e0b2a13ccbdb196e2f545ec841b12ba2f3c3d5860b0ff2091e13c8bce80bb2f7c2af891f05fa117c5ed8439048e012c490857b037e352402e897505be0234177427991d216ba044c7a31a9a1954044427196ee076201dccb717aa004c13c8cc517be09c45ad8bd908be00ec18c869105fa157c5e9891f10822e6c14380130d222f4c42085130b96243a143caa1050230444d488e085032f7c1d082ab11c22742138c43d17b6091c5ec845f063209c2044c7b71f061df441a808884fb0bd4571427980262f6413c827d0d222f4a13ec8411a3909e618c845f087a2f6c123827197be0bf42af891f154213b40a3424797b60e1c484423d8da22d82118c1711341079e5838cb10b9907665cf89b5168d075e17382e117ba1ddc5ac84fc839b172c41341c7937211720cfc9b917dd06763d087ca831f3e5c41a80ff922e0b8c47c4089857e2ec43e1404f8ef60afa009c95d00260674546818f196e2f540278bcf0512062c51e808917ba348c5b38aff1272217c0b08bff17f614f44c18ce503c207343ec8bd517be128424f82f50a6e14ac0ec81d30e0502260ce848517bd004e0ce80130b1215fc65b8bd50bba179c2fa8bd90076075c0c7804f179e2f7c17e87dd0112067c1fb89cf0d8e03fa0cfc04f179e011465b8bd50512062c0ce80130be217d454681c70a961732009ccb7009e2f3c5ea819d17b200ec5ea818b17be004c24f819e83af32dc5ea867117b106764ae8cb717aa06742f9818f135229044fb419d833a25720cfc23d17a9067665b804f179e2f54144818f031626a45ad8c451186244410d821d0b0e28f45cf8bdf033a063c65b804f179e2f54144837317a6062c4d48c4501a62f84420839d17be24442c3894517b2302c22f877f02e20eb4402419d97ba24e457f8a7d1306158c66b8bfb033a35fc43081d309c906765ee8aff031e24e40278bcf008a32dc5ea82890316360426781d903ae074c0b088cd0ad60cd4592418f92ba32dc5ea818f17be06742428bdd0be217d4112419d996e2f540c785f30be217d45ef85bd17b60e2c0278bcf0512062c5ec855f05fa29cc399819d0dca2fbc0cf419d996e2f540c7804f179e062c1448bdf17b2157c53987330aee16f41278c3d0502074c0f38bdd14fa2d64348817117a621045f082e503ca) (q (ReplayFast.packedGroup 6 0xd040cb827f04120df46c782fd17bd0df61be8bde86ff2cb45ee437d892e283c296859f0b6104be5e98689114a04ba1acc0d917b62f445e9884112162ed417286c718de0d645e788e906ef1eac014435997a60d645ee81f317bd0d662f78a7d16b22bfc1a8cbdf1ae20bc427743418b762f3a06cc0d9179e0d041a88bd517b617cc1ac8bd101b22f3c32888e912990d665ee82f117bd0d0602e87e082971a0c0a540d986820d44750902f17a23ca41ac8fb906ee0df402e87e11c22361c33f82a50d021e442238f3f17b60e2c2e0809b1ffa2f7424e8f8f1ef62f7c80787731a1a2f1c22886571c4623044ca8217040232fc69b863b08fa005c15c8f330a9a03621bec35906822f445ed8bdf0b7a0bf41bd405d92ba01721bdcbd312ba291c361842f13ee242c0238c5716661e24698437792ba10821accbdb06a22f542f9835917ba0bc45ef435994fa13821a0c2ef06a22f542f98bdb07260d645ee85a506822f7a1b9c1c10d12102a1acca7d09c10d465e88cb6857b361c15e874b064d0d2e2b98ca70cc90d264f68bda806b3e0c7cb87ad122e0bfc3af826300690936658824c866b1d2c6cd8d871cce066446c432b8a1e06f20b3c7a11ffa2f745b58c3f02cd03664568f471762353406c42d585aa2f4a029c05310210c565ec82fd12960da20f7c1ef17a50bd63638a6885df298c47542df8e360702130c3b504c10b5e545825f0da2345a14ac0cb0f2109f65d68c05108909be361804715161f82133c9a91861098602d83d281eb03d407986d10cc5092e4d48cc515c220a4536825e84171b3434240d19f1e3e0c3c080d083eb120c2998b89141e259c5cf86c7164507ce5c4852283e339cc07f41ef90ae254a0eac0df08c9073e3d588e7103216ba0cfc75508a503fe6c380fe82d7361c3f34035849600d2078c7c115f22c6c07841678ec6248a095c93d0df20dd452a41158d8604c40de40c381c6039406140ff9b361d2c45740d99a8204aa068cf9701fd030e30181548183361c35540bf870e17dc21a40bd9602105a04ac26f041501de58087ab15e101d63a1871080bb2ce4618403b8cfe19e200fc27d037d006e4de872a80272ddc00d40118076004c5cf801f17ba00443e98cc9196e2f54144818b14ce351a02bc6a70e71004665b8bd500222f6c0438bd900762f7c348816f0b9201743cf805680bb007c5ee8a7d173e257463f401f97b21dcc008401d88fa067200dc9a3168500460098bd3002200745cf8bd900262f4c0088b9b1082006c68e8a891516176c4dc8d9f1792263c43881d1196e2f545ef8c0b02ce2a3417e8511151605ac2af82ab166a319c5518649147a0b0c494837b110500765f88bdc80372e7c0098bd3002221042e5890e80232f6c00d83f300262f4c4208b9f003a2f740488bdf14fa2d646308bd912820bf41f18cb717aa00ec00f80110932015a008ccb7002600ec5cf8bdb003600745ee8bd517b22f7c53e8bd3108202443f48b5918c225041f9871d05fa340c00f895d15fe26f44e789d907c62dbc0f0855f0a221374277816b00220e2430382e705ae1ac408f811513722ab451c8a45113a1cd202bc49b0021007e53e84e0803b32dc5ea8bd90036007c5ed801917be0bf45cf855f00760a244ae805d151a29f45448a8b06a226e400e85c300ae40bc299852f00ee2fe41ea890903a2111430081f317da01cc04a8075164e056c4498295058101de5ed801b0032007c0478d4912ba30c402e401d97b60fcc5ef82fd003a2fe448489cf0c01015e65b8bd517b2006c00f801300ba2a2400c8bdb011e352454589b9173e00ec4ae819f14fa3ff45ef82fd0abe2a341a88fb908a23cfc7bd900f17a6199c73982891d42170c03b8bf91212112c22784450c023ca40f9846d17da329403980751b3636ac31e8447017a0e0c02b837e817b1e7423e819d0ec632d46b28b931cba032a03bc01b0032007c5ed808f1a9201744ae8c3080bb2f6401d8bdb0036257465b8bd5173e2f7c02e848f00ee2f645ef82fd0abe0174241835117b632dc5ea852f007614cc00d8019003e023c6a4895d07e62e7c5e988410512062c2e585c3105a318405b8c29137e26f44098ae716222424173844503e602f41738bdf090600ec299895d196e2f54144818b160e189c4c183d5039e0d6425c8d78817b101c40885e912ea1ba401c898302c22c9c0b88ad10d7602545f68d7480ef302c0b5801d00220254133405d80262f4c00d827117b200ec4ae8cb717aa2f7c17e8b9f0abe21040c5805d06a21f8403b803b17b6023c4ae85cd16062f4c65b8bd512161f841f988410512062c2e585c3105a02dc6148613137e26f45738b11121235ac173844f088a20040f98713102209844c44077981614440ea801d080e12bc5fc807704cd017600c801f17b6023c6a4895d07e632dc5ea803b031600745fc89bf137a2424527844f088a01742d985c3016e07cc57384a9095a17a202ec42f07d1015e44582c0803b006400f8bdb011e352452387148037004c02b8bdd14fa2f4c4208b9f0fd232dc5ea803b17b22f7c5ed809116b231844a089bd1a060bf457f805d00360fbc6a7898108da007424c851d0936004429b806d0e79007600e8bdb17be157c65b8bd50a22137406080bd02d60b7c5d989b900221804061401b80ba32dc5ea8bd917be2e7c02b8bdd0026) (ReplayFast.packedGroup 6 0x111c3408b931aca1ab423e8f8f093a1e8423582fd12ba2e7c2108ffd205e291c48586c3071e0e840f28f3f194a203c7088cb510b61d8c15a88ad1a760b8c48a87b71e661df47a382bf1a9a1dec7c186170416225a0d7cb9112ba2e7c4208a470d1e26a448781af1082178434e41af9b3e191c3688d010e1e110447281af08522be458d841285031b0c0e5424f92ba1eac30581e510121762060c07517be114480780d912ba2e7c2108ffd205e3a847948e731b0e19fc5e986670c7a111c6cd874b0d8607947088303122a3ccc12786c303ca2f7c06c807517a6018c5ed8ea11e5239cc6c3867f0cce18f42238d9b0e9606643408b931aca1ab47bd847d1f1e12743d08451201e25745cf84211ffa40bc7088303122a3ccc2a688ad05c61edc3be82bf0ef6185c8138ccf04163e0c43e87591cba0302127c2a51c461a041be8b931aca1ab436c86f90f021c8c17187b70efa0afc3bd8617204e333c18381cb9082072c6cf41e5948e23a432887e10296097a031cb4d00c5074e3638c6f148e25741b94063973e2f540c5884113522d6c68e82f5121e252c2128a8d17be172c0e887e305fa157c1278a1505022a5c6338b7b03a6079440880630585101e5ed8f7b0ec60c021fbcbdb16b62944347845f17be2a245458a8d0d86177c12f8c4114f225f460781db14f6285c05388d10ece19d46798b5d00a2357a1becf3f06f9001673a8d87054a366c65f830300090fae1a9801e81132f7c228900f175a1da479f82171e8e02221f1c84116ee1a8c485822514261ef43c4883d10ce227a149c38708be2f5461085e317be0bf46ac85c917960e446c783f1195e0cbc0ca80510ae21da42a882930cd10df67a3837c87b333dc67a83e486b32f6c528868f0ffa26a41ac43b18bae27c456543818892079a180cbdf201e11440ce41e997be2f6460581e9124107261c88154835b0ec445a811480eb01d41044193973e138203acbdd14fa01d2058cbdf0b922f6417e86c7015a257c22683d5188217846478300815b2f7c2e48bd905fa31542aa8a470e2a17ac1c7836308da2a3c43980a10246012a03ac075032600965ea8b9f17ba13842fb8341032e25745ef8b9f0bd6291c5ee8605071e364c2708b590b922a3c0508bd90aaa0bf42368123143a012c2e8816918aa137c4ff850b0a0202b405881d1004a160c0e4419397ba29f406c8bd500ea2f745e98bdf10822d645e68b9f0c122dbc5ba8b9f17ba13842fb89bf16b22f4c4208c610c0a250452386c712162f6417e8193161e2c343a4896f0c8e25b41ea89a5145a1e244508823151d064e3638c6f148e2f745ac8193070211343f9876f0cb206244b581c112de2aac3a488ef0d9d064e5e9890b0d8e2f745ac884118c218144a08a47145a11b454783a1014e0b240d6407597b22f541ec86c700e9048e2e483310d2a05b44ff407597ba0d0406c8605148e2d645cf895d17222bfc53e84e102461b0c1f18bdf0b920bf42aa845f065a346c0cb8bdf17ba2d640f18169032606b43cf8b9900e90f8e55b84111b26031c0238c410de60e9411f876f168a2394621881f0ded0f665ee80d9079f2f4c53e86c3079321045ac80c517ed05464208b59173e29f40628bf70c8e1f1465d880902a10f1e21788d285270a4c67c40898ec602221e0cbdd16b22bfc36189c70de50eb65ef82fd0abe137a03ac7fd00e90e965ee8aff105e27543bc81c119621dbc0c443a38d121d0c44643a197a6210434487430d2e229443b86bf07ea2602126c24d14f1054e5728152826704cc09181c081b32e7c06c41c5916e07121cac5bd013e0faa090cbdb14a21a3c3648c810ffa048438340758d1201d20d6cbdd0fe6070449a81ac823f047c29e43738ca223a44a38372864f1d6430a8326871310dc145891a81b303645ec438597a61a6c4528704870717940de437f8b3e16b43ad43598242102a19dcbcf11d21944523814b0d1e34041ac420b9f1e127425b40d981b22f4465b40d981b229445e8868f06762f3c474820b1a020d6219dc20901b20bd45ea8bd101b2294419d89a912960dfc5ee8b4d073a17044d48bdf00fa34344868485100a0bf450b86eb0ece03240aa88d116ba2dec072805086ff26a44a58a510d1e19cc5dc838b07ea0f9c17e8bde86772f4419d83a717a50cee5e98bd110820364528868f06fe281c5bb8a8912161dd441983d9170a08fc368865b0676070449988b886ff03644d4894b17aa2f445ad8bd314a21a3c5ef85bd05fa25741bf84850d8e29a44278b690be630441788185142e02d40bb8b7b0006223c485882686ff21045ad89a917ba19cc5dc899d07160fd44c0437d9a9a04246c387571a9a00844124359979e049c3288b07079d08c66c382d90e95036606c823106b22f6c363837f06f90e0652383a90e8611344b7876f12da25ac4cc437d87162f7c24b837d085d0dfe523895d108d03ae42488db148e104407587fe800b39f4002437d8b82026c5ef8a610aaa0bf40b4816d10e61bac4d94351979e19444a3889884632f7c1188bdd06fa2f545ed80d90be20bc2118c95d06b22f445ed837d01b22d6453e8aff046100a65e78625005108c65e9884117aa17c452386c718de1c545998a6104620d421becbd3074e2f42141c29305062fa21acc35901b22f6c1bf835901b22f4465b8bd50ab20cb45ed83930bde))) (q (q (ReplayFast.packedGroup 6 0x3f405280291d4200045e8810917aa00140528bdb005203dc5ef410997be022417e819e81fb04cc5e740f78712117c1c3820f0422231c61d83910392172431a82fd17322d740288c57137617446cc8d8f0af6089c11183f102be061c0ff8d68814b08247508f291ce6361c33f8bd117a6199c31e8447005200048178f7b17b602947dc8b9f032604cc7fe8bdf201e384417e82a50d0222046b286ad08fa0c042a6891501b611ac4ae8a47173e00dc7dc849d1f1e2f4c5e88f290d86242c4fb838f07423cfc4de8cb50de6059a06dcd87054a32fc39340a59ef63a847948e731b0e19fc5e88bd30cce18f4223800102663844152868111023594356847d17be0bf45ed80a508be0e1c652802908a2403c0c98ffd093a3e3c817890b07423cfc4078cb50ec6397408440a58e96366c5ed849d1f1e3a847948e731b0e19fc5e88bd30cce18f42238029000240bc7bd819302663ff45ef900f1e7e384422882a506061a04440891508863ccc3568cb51cba11f40c787a10eb221d4068402997ba00040c9402597ba064a000cbd1000200145ea81f70f820ee2000c001004a0294002821317a62f440938bcf11d20e5c36381d30052054c07b80fc80030094002821b043a1a5461e800101d62f7a000c0250002125c5ef4001804a0014109821b043a1a540528bdd035a2f445e9839717b62bfc52380c50002074402d80db0f060caa000c3110376000467d815d175506b65e88bd3072e00140fb86a3121630dc3ba895d0d8603142c585b50cf50576173860c814b00945e88a47014a05745e7865111d22c1c0a584010ee21dac226818308e90576002821d043630f434a80eb17bd02965ed802517ba0e2c002821b043a1a541098bd317a2161c4ae8aff02ba291c5ef8a611ae2155417e80a5173e03141ea880d11a505760e889c50c1900960ae8025173e2172075c5330906283a012c02500fa2f7c17e8025090615540ae81af17a102c619881ad0d2900961048bdf02ba03ac5e88bdd17b600140fb81e303e62e7c012801b016107ce0f182fd173e05745ee8bdb17a200140fb801b016200145e8815d0f5e30ec07586c717ba0d040cb8b59148e2f6c0fb87e9137e0f041d2806b06b902c65468a87016103ae3638bd1174a03aa0f1cbd117ba0f3a0d2cf8f093a22b2084ce67050a04220aec1a517ba078c03e8bd30a9205745e741e3834a2f745ef8bd5148e2f445c48bcf0ca22c1c474814b08021dc43b5844d030611d20d2cbdb17be069417e845f070e15545238bd116b20cb400281f7173e2bfc4ae8a7d18c22cfc1ef8a231436029c1e7865702420da423981e30e860d2a0d6c08113fd06965e8800503ee02465cf8090832729f40c9418f9b0e366c3a5820c800b00145e88cb682bb07cc5ef40758eba01d2090c5c90aaa0bf402585d080eb3e147c7854d115a01d2084c7a1031d01d60d2875f0ec20bfc03a40e3860624541ec815c800b00145e8407584c601d2056cbdf17e61a42035cbdf0b922574217806b015903664ae851d015902561fa8bca80eb36145cf809480c70ddc5e7400584122f6403a8063000a2f3c03e813280431d8c2a68021021220942ff400580c601d475080d917be2e7c4ae80e302422f7c03180051156330a002c0630832117c7508f291b0e19fc03a877300761a043c8844701b2038c3cd8d650d5a39d403e895d173e10847fe81331c222f545ef8d59148e366c3a586c3000a3cfc7998cb50df21c8c116868f13520de413b88510ea60e441498387035a333213bc45f12ba2e7c5ef85c905fa2f546ac89a91b3e076c2f080a7153a288464286d7032a0d62116c45f0ee6388c03e902f17be0bf4228900f1d422f6c7bd849d07b20a4c15e80d0824302245858657186203d45ed8325125a3492044c07d173e25746c98fb91e52361c33f877300761a043c884470f36359435684211ffa04cc708902f17be172417e8a470e961b1c38a86c305ea00142088f3f06c6097c5ed8f7b1e6635ac65a849d08fa0222071cbdf05fa01f40cf8bdf01c60a4c5ed828081c72f5436182fd08be048436480e501c607240aa87fb17b6291c000876707361a3c5ad819b12fa1bcc17383b107cd048642085c905fa117c5ea886d045a1ed41ef8a2117f20e7c5ed830516ba1a3c5ad89330ffa0484189419f973e25746c98bdf0b92291c363842f0e2a1b0c2088bf904be35ac1ef822f04f9018e0318bcf040a19444748bd31082291c4ae83510f561a2409782470e0e2dbc5ba819e80c72f645ea806300ea2f7c17e84830aaa2e240d7424b849634720d7cb9f12ba364c5c88bd31082291c363890b0d8610bc06385eb13ee1044023825f14ca2fe411f80c18f12310c45081cd0e25018e5ec80c11d42361c5e980d902663844152807517be403c0d780c101b22f4c03a8bd50316018c7bd8bdb08d62f7c17e80d912ba2e7c2108ffd205e3a847948e731b0e19fc5e986670c7a111c523807512161b0c1c783a103ca3294708880f054a1a045c98d650d5a11f479f8c39196a101c7dc842704ed06be22881af1c462f6c7bd82b48267257452388e90ca21eac583894703ca0334368813284633ca47398d870cfe2f4c333863d088e00ec3408b931aca1ab423e8f8f093a1e847118231122a3ccc2a6837d115a3e0c171820b0cd50ad67948e731b0e19fc5e986670c7a) (ReplayFast.packedGroup 6 0x7206acbdf05fa2f74241855500fa06ba066c00117be2f6c5ea806b17ba02248178b9f08be0bf42288bd11ffa361c33f801700761a046cd874b05b218ec3c88ea11aca0bac711849d1ef63e3c80786671e7e270c23e87a1015e38440718e5d0e9e069417187b70efa0afc3bd8617204e333c1058f8314a614643ac83d903e102be5ed800117be2f540358bdd01122f44052c6c303c9022618c86030a62120c2aa85f70a4e069c3ef406b83262e7c5ec8bd1068202940448bd317b62f540cb8b5900fa2f7c17e86c714fa31bc57f895d148e036436184111b2601ac0238c41047e12ec3b7874d11e206240a640ad9cea39f45e985ff19322f4467b88e3048902960c9800117b62f540448bd317b202462fb8bdf06420bf42aa87d10fbd02265e88a7d07921b0a00bcb9f002d009679f874e802f02245ee80a517b612747c78f7b01222f3c0fc8d870cfe1d2c6cd81990d02384406d863b059a02245e88bdf000239741ed80171d42056415c86f108fa1e845ea818b0cce2f742288ffd004a40bc8078bd91e7e0dd417e855f0ee6212c7398407031e3ee43ac89290632117c79a8a5303ba0dbc0f4836901a216cc1b88337192618c2052cbd30ee62f62048cbd1004a093a044c193004b02240528091179e2f540d0800117b62f7c1908557015a2f4c2e4816f053a2f445ec82fd06361a4405783ad06de147406a80cd03ee23140e88bd90ee62d645ef85c914fa155c5ed834312822fdc012876f0ded033610a823b19fe29d40df828b09e502960528bd0815b1b1c5e881508123022405687ab17be155c0008a7d16022f6417e831b0a0e03340488bd0819b2f4c2e4816f0ee6137c6748bd11942025467240ad97a202965ef8bdd0906155c5ec82fd0ee606ba04ac81b0c961c5a048c79714fa2d6442083c91b1a1792044cbd500022f6c5ef83230bee02245ef800117aa17dc5ed809100022f543eb8bdd14fa25745e885e5079102465e98bd9015a261a044cbcf0a7225544c38bd880eb1ee45c6406591d21a3c3638d110c8a072a012c2fd02de026c261400180022f62002c69707450006002800106762f42002c0250da600145e888db03ee2ea4541402597aa0014012800117a201941098b5b03ee268c4538bdf0052084434782c512ba2e7c0488a8915162f7425e893b13ae279c668878d039207446cf4065800a2f54012820f03ee2f4400082130052294416289a9151a29f45ee8bdf00a6285c33a80e507ed014e5ef805301ed00961048bdf0002009417a405f809629cc439402597aa00140fb8bd100022f4c0128bdd171226a44ae8b9f17a22e445ad868f000a07dc3618c790d8e10945328a5f169217345b78af900be2faa031cb5d00a1017e4728d8a806319444748b070f560332012cb5b018a00944708619012a28ea014cd1d12ba099a012ca5113620932000cbd100620014000826d03ee1f041dc4001841200045e8802502662f3a012c025006200145ea8c3d1d4200045ed8bd117be195c17e802900a6067c044405397be0bf42e48211041e099413485e3070e117c31a81c9118e2f2c5108d8f00a20fc4113822307ca15ec26f815f0c5a19a2012cbdf0002009422881931ffa403c5ef8d8700a600ec7118031000a2f5461e8b9f1d4200048178f7b17b62f4409982b51c22366c118405380a61dcc014405397a600c40028bd5187a2e7c5e880651d423ca47398d870cfe2f445e986670c7a111c018800517aa30f45cf8001205e3dec5ed807517b6117c5ef8f7b000200c417e805317ba018c02f8427124101d67dc8193026600947fe8e11054a1a044408d650d5a11f4180854d122a397473340658d860b2c1f1406397be11441c3900f093a3e3c7508f291ce6361c33f8bd117a6199c31e8447000a2f5461e902f03ee366c3a5890b0742066434088811aca1ab423e87a100c6366c6c3874b033239747334063922a3ccc09984271e7e07a47088f470b9632fc72e88630f4e30fc3ac8d4d00e9014e0008192806b0194029403180621f045e8800503ee24144d74031800200145ea80a5042600c45e78bd10f56091c40e88e90ca2073c0938bd3000a07dc523895d00c6052c1a88ba3097a1a24097813f03021c1c0d8847f03ce1d5458e8b9517d500c61048bdb17aa00140528035148e2f4410980fd17a21b1c637800504262f4c485895d08d62f6c1c5821d1112037c0188001032500c65ee88650c422d7402d80310f0625bc3a18719043e35140e083c503062c245ee85a50b2e34a45ef40fd97be032e2de82fd01f900d67508bd1000a2f5405282131b0e19fc72e80cb172635947bd8f29066a2454799854d17be00145ea80a504262f6c5e885bd05fa03f417e80a50b7a2f6c0d2800517aa084c5e9890b1ef63a847948d870cfe397414a844717a2032c5c98d650d5a11f47c7849d0f420e2c3338e73000240bc444845f1796304451083ef07ea029c10083a3043e203c79f81d31e8e38446a6818f1f061d641058f970eba0bfc3af8263021200141098bd31e7e3ca45e886671cba39cc485821f03a638440c787590eba2574523874b1b36361c33f8295088e032c5c98d650d5a11f47c7849d0f4240bc57f834b07a630243308e23201e10ac50f803482132f747fe8451200221fc0e240fd973e0dea052c0a501fa08245ed865717bd03f6104800117a2)) (q (ReplayFast.packedGroup 6 0x272c397871d08d60bf45ae81bb07e60fb41f88157061a06fc1038055008601ec1b081370cd102fe5a58b6d1691002658e8008815f1ebc5e840a594962bf435740a3948e21aa04ccbdb16ce31f2044cbdb01a218fc5368baa80ff2f6c5e8868f17be00045ec807f001e0264044848509422f742638b67179e154c3ee83390e5e0e544fd8cd081132f4403f8089072e2f6c3478b5b19a2276c5cf8b8512ca08f204ccbd512021b4c2824089973e01fc5e88bdf0002003c0518bdb14822f6434782fd08d616f4052807f17a22f7c000800f0112028c1d38bdb14822f64397868f098e03140688b67179e12f42a9801d01322f7c2de89ad135618fc11f80da814b2f740528bcf0f5623a44d48b5b1946210437188031aa6000c28d857b161233aa052cbdd17b600040078a4117a21a3c5ec8bdf05fa11ac2de80af0a8a086c0c8848116b626a40ab89690dc61af46a9857b09a20c3434540998ad206140718099043606445f2408997a22f7c0008bd900fe2f6c00785f50dda17cc044848517ba131c07a80bf179d022603f8bd1001e17d43768bdb0be602244cf8397014902fe39785530fb902965ad80f681132f7c000807f17a2003c2fa86ed17b629043478bd908d616f404480a50f5623a406f8bd1000201fc00785f50dda02240528bdd17b629042a280be81bf26a42bb858f16b6094c0418805030a0b7444740a597ba2f7c000800f17a22f645ed8bcf015e15144d4857719461252044c07f17a22f7c000800f0bea1bb45ed8a410be617c43478bd905fa11ac2de84c7018a03445b384bd1a7e02244d5823f01bd0226052856912d2259c04440f785ae2e0207acbdb0d1e03140688b6719a212f44ed830e81c706ec1698d568113145c0bb836d0111037e5ef85bd135a286406dccc117be2f6417e846b175a139c06c817718a22ac402a836681b32f7c0bb8cf081ab125c00e40d197b62d9c4d38b36819b236c3658238817f2f444748bdb098e26a44208577142e1a9426040a597b62f445b38a41014a28aa057c72f0aa6159a052cb370a29028e5ea883b11b61b4c2a0409d97b629042ea8349159502665208bd10d1e174c386811b028901fe0078bdf00022f4c2df809917aa0a7c10980a501460fec04e8c7701462f64057846b00fe33ca057cbd9157e1cbc235830d04c20ce2052c0a517a102b653e87ab160222fc60f40a597b629bc5ed8bd914821a3c5e9800f17be268c5ad86e301460e744b9409981322f6c5ec8bd1001e2f7c5e98abf135a0e746778cb30da62dcc46d870d0e3d02665ed8bd116b6268c424856c812b2bdc58d829a81230c3427b407596a213da032cbdb098a04d202bc68310dd014e42088a3055d00ee474809480532a4c074401396b621040094025979e23a403a401795162a242378bc908de0e0a007c209001e2f443478bdf002e26a45208b9f17b2009401489a9173e2d6c42087b305ae178434e402997a6195c01480f50ea5009600789a9173e2f644a58bdf05fa014c5e8837914822d6c3478bdd17ae21c436389f717a6345c1478ad30b921dcc0ba8adf014e1c94394811d18ae053c42c4017802e2f3c5e8800f1699005e5e88cb7004a2f7c0008bd517b20bf400b855300c9005e0008bd906ea3cfc0128d870cfe3a845e9805317ba1dcc01d87510f3a388c02b8d6508be0c645ef82fd0122172473a845117a23ff400b902f001e3e3c8078d9b118205ac3a580ad109604ac5a68e111cba03fc1938f3514a613d43c98ca30192012c3b48cf107fe15c42118f7901a102464d4800e81130bf46a9830d07f206fa012c00f0336009412f86c2804b0094007406b9362352a032c46117a6028c14f8c771579014e0c98017802e1ebc5e8403d85fa117c3ed4025973e26a43d98b5b17a1005e5e8800f007a005c5ee802517b100f64d48a41092227da012c5f7001e2f7c03e81f517a601945e74017802e181200ec31b1781005e5e8803d17be00745ee8bd1001e009400b8bd2807b32dc5ea402590820004125808917b100765e8801d196e2f5200ec00f17e22f4c00bc00f00022e7c363849117b20244591400f97b22e7c5ef8bdb001e005c5e88657074e2f4a00bcbd1002e40bc7508bdf17b6003c32b800106ea3dec6c3867f003a2f7c5ed800f0cae2f4c420801717aa11ac17e8001070e32946c4862f004a005c0524025979e154c012865717a6210423582fd16b2006c53e863f18c208fc6608c57175a043c01e402597ba0b84301857b0a8a051c63a81bf1a7a1b0c25f825f016d00767dc8f3f0d6600ec3408881013235943ce847d003a195c5e98d890d8e2104485846b05fa00045ac801b14fa340c062863f0e0208fc5d58c6115d217345ba8b6f021a2f1462b8bad15fa1d24053810f124e1d0200ecbdd1ffa101c42589151cba399a00bcbd10002003c5ed8bd5017e0c6c5ef865717a611ac17e8a81021e315c2e58d0301a9003e0078ba1001e2f444248a9a801f2f645ef806b17ba11445e88ffd1b0e19fc00b803b0d02366c3a582d90c761e447508d6505d6388c0b58f7b17b6403c00e8bdf05fa01ac5ee8bd517b6000430180cd17a6172451080a1015e2f3c0aa8053001e0a4c3ef401d9f722e7c00e8b9f1f722f7c17e8bdd08a23ff45ed8f7b201e3cfc4e1847d01aa40bc0ce874f122a067a00ecbd3015a01f43788025205e) (ReplayFast.packedGroup 6 0x29f40128b010eee01dc5fe800704ae2c744b187ef18820eac45883d507521a0c4ce801710f232a40db82f100c901ee5ed8b5b0d1e2e7c5208b61067a25944b186f280a7243430f4017979e2c043d58adc801b23a438d400796c6020a002c00f17be000400b800518d216f41908bd10f5e001c0008bdf001e003400b8053000a08245e8838b0b7a125c04c8bd908da155418d82fd01b1001e5ee8853043a00a45ec400580a600145cf86c717de2572002c09d00f6014c00b800f17be0e2c5ec80cb17be003c00686c717b20bf44858017071616f403d8b9f000229f406d8a6514be2a3c4e780a707e20fb41fa8bd110822d646c480c5000a18fc2e68afd16022bdc5e788a1031a001c49386610e7e1d1c3a287490cda07ec55780e881972f745e885a5099a032a06dc053001a2f4404cc90b173e1b1c6c480c50c7e0264514409d8412003c2c08053002e02745ee8bd101af2f7c5ec82fd173e067c1bd409d801e01ec2ee858f0b1a16040298b9f002e00345ef8a7d17b20bf44858bd110822d646c480c50c7e173457e8af7013a11b45328a5f151e273c45083f107da001c22b822f104d02765cf86c701322dfa003cb9f14fa173457b8afd175a19a466080070f8a10a44214099945a26f41ea823f0de901ee4818bd080a70004029832317be0034363807b06be2f643308555053101ee00080530646003c5ef8497002e0e4c2de8bd90aaa0bf422f80d880a700045ec800f00f6005c5ef819300a62f7203dc90317a1014e18b85f3130e03944fc401797b626a46228bd1001a2f6c0cd807b002e2f740298bdb0113003c1ce8bdf0b7a0004191848513522e7c284831517b229cc608830c80a700345ed819b17a2014c03dcb9f01de2e12029c00117b20c640078bdf0b7a0e7417e86c708be26ec5ef800f0b7a2f6c00b8bd10d1e2d6c5ee8485135200045208ca30dc6061406c8a0b00a6032200bcbdb0336003c5ef800101be005c24b8c6900f61b1c5ec801d179e1e5c68b407b97b601ec5ab8a7d01c501ee00080170646003c5ef84970b7a0e745ec855505fa117c06c401797b62d5c006819b001e26a45ef8bd900f616142ca801714fa2f6c5ab80e70111005e5378b9f0d8e29044a58d1705fa0f7c1f480a701ae036c48587bd002e162c6aa81c081132f645ed800f00f616545ef8a410b0a29f45ab800d033626a44dd82fd0d8e117c1ef8b9f014e2f44420868f018a034431f899d0dc61c0411f8bab15d6280c08687470cd901ee5ed819b13520224006890b17b62d5c4d48bd110821a3c062807b0d462ddc4fa8409013203a203dcbdb17a21a3c420800f00022f6418c800d12162d5c4d48bdf0b7a0bf4363839d08be131c03d89bb07be035c053858b01b21cfc064865d05ce0272044cb9f01122f42074c88f03821e1c44f40d781ae2f6a04cc1050bbe290404c405391d2014c16f40e3973e1b1c07140e78d8e2e7c071ca4110722c8206fcbd510aa1b14174861a81b734bc5ed40d7926e28144a840d584fa2f7a05fc55d05420a32059c64d1b561efa057d027124902968178d32814740bc3be4097a05e0c2a045c431063d020e5ca80a480ff17c406a407b8fe22f4203cc12317bd00265ce800880df178c1c4405b841e356202bcb050249010e42885e080770fcc076401781f2156a006c00f17be00345e985bf0086125c5ec807f00023484059831b1616195c18b801700ae075406a8bcf05e62f4415b805b179e2f4447487ab173e29f45808b59004a2aa413a803b0252095c0378a7d000221344288bc90cf611ac0e081e10b8d01be30880bf0dfa1bbc62d813a80b72f7401483990a9d015e3d78bd08087003c5ef800d17a6005c03f819317ba3484178400d802e01fc0078bdf00022f6418b8523001a125c18d855500ae0004007807f17b20034021883117a1015e5ee85a501d214c40148c4d104230541cc80d70a9e134c04583ae80872f7c2aa831b092e16f41c5846b05fa0362006c00f00022f6403f80170a4607545ef831717a2210402189b516ee20c44c58bdd05c2003402b8bcf00a9015e5ee85530a8a12540dd400d97be0004007807f002e2f645e8804310622f742918317001a27e202ac05d0fc1010e5e888410002003c03f801717b22e7c2918bdf062e16f41c5846b05fa315c05385e100aa015c1c585bd173e29f431f85cd16022f3c47a818d0085015e5ee85a5090a0bc44fc808312ba23d40e8831d00b611ec5e7825f181a0daa02ac2a901cd005e03f800f17be15dc2c7859117b202bc2f98bd100f62f3c0378bd30cae005c5e9829f0cae000404b833314de01e200bc01712ba2f64000800f0aee16042c68bdf00ae020c186807b179e2f742fa846b181a2dec02a82fd06c101be0078bd1015e17cc2fa80a3072e01bc5448a8b097a2f244238a4680df01ec5e7800f18d21eac05785f317a2028c1cb89b51082015c474807f000217d45ef806f08922d545a78bc91676173462d8b090c56058412e40a397be015c000800f0aee2f642c0858d010601ec5e78c690b1e01fc4e5871d08d60bf41f9835508f6171c02a896706c22eb4305405797a201ec5e788e9001e31a42fa8a7d16b2009458087770f5601dc2e6825712c61fbc6208057116101ee00780af0be6179c2ee807f17be00042c885810b1e17d402180a30d8d010e5ec8553062e)))) (q (q (ReplayFast.packedGroup 6 0x12747c78fb907161694686809b0b8a085c1008079058e008c65b8ea080471ab42ff8a4d0a9a19540d287b700450086228865712ba010c7bd8d9b201e3cfc0108cb71d4100860c98ffd1c46277c007864d0e721e6424e8f8f1f7235943568cb5149a19540038bb1034a008403cce23112a09bc708404f84de2f3a00bcbd9173e00dc0438bdf00f2009400b807b00fa2f745ac8a7d12ba2f7c2e487c10dc2058c16d884919ba332c65d8c43134a250458e8beb03661bdc358876f05ce0f545d981d1009e27fa03dc55505fa172404480cf13fe2efc0b4816d00f60e341e34089973e00dc0128bdf05fa021c03c895d0b9202e428e8c55148e10bc1c78120809f05b40dd402797be021c03c8025002e01f45ee8b5914fa2bfc2aa82fd0b921eac650801d03be0eac42681711282137c3cf89ff0136264c27f4017832e084c1c584970be2009c1bf8089141e005c296402597be01f45ee8b5914fa2bfc2aa82fd0b92021c5e787ab0f5232845a982e7125e31044a0809b1766013c0438a93179e2f7c5ee8b590426125c2f88765004a14dc1fe404f97ee2d140ef84cb0a6e06ec0b886430985006e5ec801b006e2f7c17e8193033e2f72023cbcf05122f7c5af815f151a011c3fd40239762333c0578097057e029481188f716e23e5c6968f3f1225006e5ec803717be21044ae85c9010e2e7c03e865717ba2bfc4858a7d16b2010c4a0801b176a022c01188a50d2e1f0416d86e102c6227c62189a50851008e5ef855505fa17240438213092e29842f8875b0eca08ac1178b2b15f606a41d984a48037242c03e8bdd018a2f7c2e48d0300360f2401188910e02074408989ff045e2a3a01bcbd917a60e9c5ef804f08d60bf401b404791be2a9201bcb9f0132172c5e9895d1216210462b80a7148e2e4436386c311d600dc0638411008e299412f823f1a2a310c450814881332f4c48586c311d6011c3968d90809f3a844ae8bd3173e2f7c04c8aff018a064c4208a7d00862d644a08c61009e1b0c5fb404f97a6242c24b8bb5009e022e24b82fd002235c462a808b09de000c32e8ab1079611b40538737022e2b6c40a40999e5200447118bd30cce39cc00584471b36003c32688811aca1ab44ae849d1f1e2e7c7dc8bdd1ffa11440218f7b149a195404c900f013a2e7c5ee8bd310820bf4485895d0aaa120c5238b910d8e1b0c475842f006e011c1c780c714ca097c3de80c0813b001c5d881a50a9a326472e888481332f4c4ae8b9f17ba010c2de80d70117169424285bd07160bf42f88d710aaa123c3ad8c5513f2087441080b1019e123402884b0809f0b94027887681130bf46c740838216041c081890b01d101ee5ef85550c6501de51e848a80cb2f4c485822080bf2d6c34683a901c1017615d8bce80a725745238350809f172c671404d97ba2d644b885ab04d632b2021c9a91a8500765ac87770f522c4c1ea801d138100965ee8777129a2c4c3278178804703cc4288bf6803b21443f4401799fa2b0a007c0b30d4d003630e8708800f333c43f80a3015e013a002cf3f122500065e8800f000e00042f886368003000465b8bd08003001c0068bdf001e125c0028bd317aa084c2df800110a62f445ee8bd9003a0d02006cbd100462f3c5ed89a916b61a3c0068a41030a1b1c474870d0b16001c3d58275159e27da006c023179e2f6c4d4801708de1b1c531800d00f5005e0038bdb16b61a3c0118bcf13521b1c52080890fea061400b8bdc80472f440038bdf000214e4007849718d232443d7819705d9001e00080070f821eac5e7800f0046082400287bd0f8a2f4c0128046804f1574013402597aa17cc0328bd880472e7c5e880070f8a2f6c3de8a790f5608245ef800f000a2f4c2df80010d1e2d6c0118007000a2f4c00787c117aa084c3d58bcf0f8e2f7c000839d0be609fc0128007000a2f4c0078209073a2f7c2df8bd905fa117c1ef80a701a2010c11f402597ba1214061804d10da0a845ec82fd0632117c012898480472f5c3638a411b2a2f6468b8a170dc60bf402180c9014e15d45478cdb0b2a1014011400797a208240298007001e163c2fa8bdf000a2f4c2df86dd17b2026c5ef8209001e17cc5ec82fd0d8e16342c785f5000a2f4c2df800100ba119c361895d148e364c20886eb008e36946b58bad00bd014e5e8800f17b626a4003858d0b1e17d41048bdf000a2f4c2df80010dba1a3c5ad85f317ae1b1c1928a4117b211b45478d9502fa2c8c17382fd014e03644b280430a2e312462086f311d200343b58d0710f1009e15085b8804b2f642a8837106d1001e0028bd10c3e003c5e983dd04122f7c2df800117b20bf4012839d0632117c05f86eb00a6003c000800517a608245e88cb70c3e2f64012800700ca2f6c4d4868f17be0bf422f86eb0b7e0e744dd80bf06322e7c1928a4105ce15a419f840316ba33f4013800f04122f640028bd3004a001c5e8861f000232dc03280d1173e2f6c34780ac804f183c06c8315004e0dc421d842c80a72f7424284b50c06014c02680d90b422f6c2a880770186016c5ae808b050501de5e78b4c80cb2f7c17e845f0dd616fc1ce89bb062e06346c787df07e22d74250876519fa19a2003cbd1001e00145e983dd000e2f7a012cbdf001e00145e983dd004a2e7c3e6402597ba0bc45ed82f4800f2f3c4748b9f16b2) (q (ReplayFast.packedGroup 6 0x30fc72e8763110a069464c82e31226015202bc0290022388c0028bf9009e001c4d48bdb08722f644de89bf047e2e7c4e4865317ba2424046845b07de080420d80530fc238441218cd90d4e2e4c6b28f3f1ad62f4c4858bdf05fa21043338e731a7a03546cd8171112a0b9461f8056804b231c0ef83d50d8500160148bd3074e00a40028bd310822f6c68e8b9f06f22a245ed8bd30bb61c04323825e801f2f6c51e8b5b17a6005c4c08699038100165ec804f002200a45e9800708362f7c0138b9f08422f7403789c906520cbc750845f1082199c739828901a6388c002802917a600444858bd9009e001c20d8bdf05fa2e7c2108bdd070e21043338e7301a6388c0ed808d00a61f844168f3f1c22288469e824300da366c3e7800f112a09645c980d51aca05c41728c3f1a3a015a002cb5d1a16231c3fd827b010239741598b931aca016402e8d9b000a34742ed8052800b001c0698bd9130e3ca40088e230016111c356849d1f1e3dec526838708722f744848bdf05fa2324013806f1ffa27243268885193215340d282e3004a00142e588e10b86184c5aa8b4f061234b479f8912800b232c0028d2c80bb0a5c08882a90e4101665ef855109d20f5a02bc0d3130e3ca400584470d5a3ff45ee849d070e10e47c78f7b1212116c1f7820119b2349c64c874f122629340d282e300ab34b401240538d86097a027c029000e2f644da8bd3108226441388a891516009c5ac8bdd17be2e24004cbd300122e7c5aa8841121626e416a87bb114221a458d8af9136e104a014c02917b626a402a804f00522f64013805917ba2f7c02d8bdb17422ef4544805917ba01f41bc8ac710921f045ad800701e2014c37381d102c6110454187bb0fda06e446e868717d606d453d405580522f6c4d48007009e009c60081911aa2034c05c802917b2014e155845f17b62d6c0c9841917ba2f7c17e85c9007a319c1f484870d321b0412a82d11591013e0148bdb173e26d41bc81c700632f6c51e8b5b02622a2449681d913ba13ea014cbd9009a001a013cbcf004e00c2012c20b08360092013cbd9000e2f7c013839d0b7a00a45ed8bcf160e01745ad89a900860152014c0070836272444482f103262f72013c02910822f3c5cf804f06b62a243d48026809f2f3c0278b9f12ba00a45838bd917be0bf4003845f0f562f6c20d89c9070e1f84019860b04a22a345458b1b163a015c5ec800717b6034c4c3804f005221045bb838500a5015e1028b9f12ba210448587a913720f5433e87bb0d3a22840e686fe809f2f64003804d009d00a65ef8bd9179e001c5e985c9160e00a40268bdb16b6015c4d4839d00a9015e5ec8bd3000e0134027405593761b0434c8164809f2f6c5ad8bcf160e2e7c4d487a9147a0de402f807502ca01f40c287e10d0e097a026c419139100a65e98bd9000e10644e4802880832d7c3b48a8d189d00a65e78bdb16b6013a012d00f17be2f747fe8451199e0a1a00ecb7710821a8c041401797b62d6c42088a50d8204b44c08704802b1e3c32c81bc800f2b0c00e800717ba064a003cbd9000e005c01280151352311200ac01517b5009e2ed867c804b001c02a801d803a26a4622401d802e001c5ef8bd9003a2f7453e807f179e2c046508b5916a62f6c0eb844b0f56155418d8497071629846b882fd14e605fc0b88237061a1d341d48365125e08d200ecbdb062e17c401483990785001e003801d17ba064a00ec01d1352124452089f6803b2f6c00e800717ba29f403d8bd900822f7c00b831b0896065c29c804505122f7453e8b9f0b922574026802713ee2894054836302c20c34012404197a60f243614025868a2c5200ec00717ba064c0038bdd14fa2f3c5808ca1173e00744d48379092201ac02b8b4713ee02f40d98a37163a114c044401d800e2f745e78bd914fa01ec5cf8bdb003a00943cb8bd2800f001c4d48c44805f05c406a4007800e2a2c13c4007808200445ec8bdb011e064c7fe895d1c46005c03d8e5d056612742258f7b06ea3e3c5cf8ea1005e3ee43f085cd1e7e384417d897f12f61e7412189cd13ee0e3c52689bf137a0f5448486551ada31045ef900f175a11440038bb1034a01dc5e98e731726199c48587891aca0b943a7885b11f901de5ef82fd008a112c04385c90ed201da047c041179e09ba045cbdf201e11440034041808226a42488a4113ed010600b853117b20c6c5cf8bdb0896022c00b8bdb17b21ea40478ae100fa2f4c0208bde811f00445ec801717b6112c3d4831b173e023c03e8bd8811f2f4c420890b17be120c17e804115162b5412f83d5153e128c2368241183a0d3420688e11895022e5e78a25008a13dc0af895d061a291c1c7890880831124420844b17ee326c1e4834d011e0102044cbcf0f562c043bb8095069e1ad203dcb9f05dd01e634f81bc80eb2f743d4877717b62d6c3fb8816802b2f3c2a2804505120bec2d282e108960e2c00a83c316ba0ed44088ab900e901de1da8090809f2c1c02e804380ee2f6a01bc0ab030d005e00b8bdb13523112011c95d0fc2182c54684e680432d7c5bd4017802e2e7c42e401b8be203ac479873c802f2f6401b80170022064c5ee8bdf1e522e7c00d804f00422f7c00b801103262f7422880370cae25745cf80431ef63ff47948e230036277c6cd800f0c9a1ce43cc85c9201e) (ReplayFast.packedGroup 6 0x24240178bd31216210401285cb17be00242bd83d702e2019437d80a70d420d5429f805311bd01061218cd90d4e2e4c6b28cb71d41009e003800517b2117c5ef82fd084e012a012c00717b2008c5e78bdb000a2e7c2fb843908be0e1c4ae842117ba24240178bd300120a245ef82fd0bda178c0bb856f1376209c5bd84e9027a086456288a9007e009416040098012009c5d6800717b60e1c21c80050be62e7c2fb8bd912ba10845ee890917be0e440118bcf01a62a3426a87850a421f143de822517a6021c0aa804711a20102004c027000e2f6c1c38439000a17cc5cf85f717b225742108bdd1212008c5e78009009b2f7c1c882fd01a61724043815504aa23445ae8041932e01441f5403397ba2f3c0dd815b00c231d2013c007000a17cc5cf85f717b225742108bdd00462f3c0138a8d11be00c40044027800e2f6c1c38439000a17cc5cf85f717b225742108bdd1212008c5e7802f17a607bc013403197b62f7c1c88439179e0a2417e80d30b92021c0aa876911a22d745528051034500be5ef839101a6172402d808702aa008446380628047001c00285f70f562c1c0118bad07a1008e0028b9f000e17cc2fb804d00462f4c0188bdf00aa2f6417e8a8d08be1eac5838b5b1082004c211842713520f4402588e11ace139a011c04d00aa001c00285f7173e1eac2f98b0717b22f7c17e85c9008200bc54585c90bee2e7c3d58b070066117c17e8423084e0f440118bad11a6071a026cb07000e00142fb8b9f17b610e45ec845f070e25742e6860b00aa01344848bdf0f5600cc17e8056806301ac1c0402f8f5600c433b802f075501365838bdf0c6a257430585cd175a2a34026405797a621045458a8d163a2c6c5d68b9f084e1ea44dc82050096097c1ea87bb0af61a7445084e70b961c1202ac007000a17dc0c98bdc809b117c5ef82fd0b92021c48388070041010e4d1837916b611bc36182cb022a06f45a3817b13ba306a018c06b03cd009e36182cb044900264da895d17a607bc420827113362a24004402584b6204200ec6c3198d006e171820b0115005e20283e100e601c407d400f800e00142f98b9f121d0016002800f0f8221244d7400f920a001600380d317b200141ce801d111210b452d89c917b6084c012867112ba117c0138bdf00360bf42de803113760f7c0538043043e01343d587c50f7a08cc09c8bdf0b7a0bf41ef80a7100a12140fb857d001e000c2bd8943099202ec1738016809b0074002801117be16f4003839d17b2117c17e803107be029c021821f13762014012848501a622242168a5b1392084c0fb804d001d005e5ed81f70afa26a40c98b5b001e06ac0018b090a75003e5ed8bd313522d6c00b800f0d3203a2026c0030cba15ec273880a8087001c5ef8005073a2f64012848501a6009c00e8889085a296c4e4821d05460d5c4a48bdb1352285a018cbd9000a001c00e821317a622244e48bdb00a900760218031003a001c069802705121aa4151873d0f9e00940028bd912ba2f7c5ed839d08be0bf424285bd100a2d6c4dd83df13521b0434c80a705920704001857b09ce2ad446b86fa8087009400282f117bd00c600380d3004e0a243548d7b032a00140128bd9106e0a841ce80d3083200c4216401d800a009400e804317b62f4c02a404385e22f7a00ec00701a6009c6bd81950e7a0094002839d17b201345ed805716b6010c001801c804b001c002839d17b219c44ae845f01a62f7402c81f7042622244e4842d01ba2f6c52d81d116ce24e4430862105ee00945e9804309f6228c4f089e30e0900960128bde80b3001c5ee802701a61cf40c9402597ba2f6c5b385bd07d229f40124057800e2f640268b5b173e28f422e86df0db61bcc080868f152900c6219829117be00c4266843f0b3a2de4334820703d901565cf8a0715122a2c0e3403188660a4410980d317be16fc242843f127e19a4010856f01260be40aa401d81a6084c3e789b5173e298c22086df0db62f7c12f85bf099a121433b8bad0042024c46882cf02a90016018801d17a62e845ec800517be0bf44bc88411202218c2e580070592029c5108bdb08be0f7c5fc80cd0bf50076002801d00622f4c5cd8841000e2f6422f802701a600444858bdf10c60b2417e85cb014e1a743da83df073e342c68e8d9f151a07443e2865f0556053c0408844803b0014018800717b22f6c5ef82fd17a62104485801d10c60b242e589768063001c5ec8027009a2f6c00288bd006201f45ef805b00aa24143e08ba117be21245ed8b5b13522574370816312b203c415684d712761eec0dc88dd17d606d453d82490d0e0b9c3f681d10ce901560038bd9009a2f6c0188ba110922d6c4da8ce714260de44f489e1151220fc65881188063001c0138bd9000a01345ed88bd0062354406982890976064415589a9147a10645ef803d090e285c67d4031800e2f644da804d00532f6c5cf803106f2071a002c95d005200141d38bd2809f232402c8be8804b2f6c5ee8aff127227c408f40059d4200140038bd913522f6c4e48025000a2fe4027800713522f6c21c8bd9137a00444df823f173e27243298bdd1212023422d83ef04023ff4711802917a6199c739800b01a6261c7948447083612747bd8f8f1082242c02987e11e7e38441218cd90d4e2e4c6b286ad196a293402b85cb10ee))) (q (q (ReplayFast.packedGroup 5 0x23407d802d00ce0d82008c023179e002c01f8019000e00142f98b9f0bee10e45ec845f070e25742108bdd00122d6c1448bdf05fa17b42f180d3005e2f4c420801117be172c4c0856f077a04f407d40119352229a005c00b000e00145cf85f717b20e1c4ae842117ba00240118bcf17be007c54684d511be004400d89ba803f002c5d68007000a17cc5cf85f717b225742108bdd00122d6c0118bcf17be003c5e980b51082004c1db8bcb18c2238454489b10d8635b2007cbdf0c6a0132005c007000a2e7c2fb8bd908be0e1c4ae842117ba00245ad8023179e2f7c17e800b151a237c008800f17be0bf42e487690ae1003e5e98841119e006c4c0400b800e00142f98b9f0bee2f641c3895d08422f740048b5b17be002c5e988410026003c6088c6111c22a2c3618a78801f001c5ec8005173e17dc4ae842117ba002c5e9884117be0bf4004857b0ade172c007401b87760edc25f835480232f645ef8007000a17cc5cf85f712ba10845ee83910012008c5e789a317360de45a38bd313de021c0aa882b03a201e2005cbdf0b9218d4010400980162eb40048bd917b62f7c0038005173e17dc21c895d08422f741c88023179e0a242f685e3003600fc006801116ba076c153401b97b22f7c0058551175a00240038bdb070e10e40028b9f0bee117c4ae842117ba24240118bcf05120bf42f685e30af6006c54684d509b2148446f89bb1ae60d5401d815f006d006e00380050be62e7c2fb8bdb08722f6422f838712ba10845ee890917be002c5d6839100462f3c14482fd009a2f4c420801b000e2f640118bcf17b600145cf85f708720e1c4ae842117ba2424005804d17a62f7c5d6853f1612104c34184a2803730cc4ab8355003e164c046898106a60d1c4538b5d132e00cc4df847880232f3c22f803510222b141018069179607ac2d98668801b2f3c01f84390512034c46f86770f8e00d4030802b01f6056c0468c888017009c003800517b2008c5cf85f717b610e44ae842117ba00945e78a8d11be00c45e9884100122f7c028800717b2008c00285f300222e7c2fb8bdb0872117c1c3895d08422f740128bcf151a237c0188bd31c46199c739800b0b9a2f7c631800912123ff424e8f7b1c22090c14482fd19ea057c66c8041154a31cc353808d172629dc1758047013e0f346cd889519ea388c708824319b2349c5e7815f1f1e0a245cf84df18da021413981c31cba3a840228d351932270c79487590a9a293400681a5003501463d28355016e2f2a023c15f051217b42f180d30daa099460981fd03fe1c82012c027000e2f640118bcf17b600145cf85f708720e1c4ae842117ba) (ReplayFast.packedGroup 4 0x5620f839b073e018c155400f801e2574008c007000a17cc0048b9f151a01ac5ef85f7001a12240058b5b00222fe4155837903a21a3c3b64011951a001c00285f7173e17cc0118bcf0012003446f801517be00145cf80070be617dc004800d0912318c2438a8d0016008c5e7828917b2117c17e85c909be05c4008803d07be07440ca8aa5044e08a40b08a9710921f24349401597a6210468e4011951a2d6c4d18a13168e27844f78a7b026209040b98c40801f00145cf80070be600245ad800f0022103c5fc839b073e005c00e8bd28023001c00285f3001e2e7c2fb8009001a2f645ef82fd08be00445e98841002a30442e5890e802f00145cf80070be617dc004800d00162d6c0118bcf05122f6422f8bdf05fa034c2e48155004200e400b82b0802b2f4c00380050be621045cf85f7001200345ec8bdf05fa15ec2b785cb121d00465ef85c904aa3422007c005173e001c2f98043001100365ee8aff084229f449c896112b601ac00a400b8012008c5e78289000e2f645ef82fd000a17cc2f685e30bee2e7c069843912ba10845ee8391001600fc0088bad001a2a340078bd3016a004c1db83bf179603ec26d81410286013a008c023179e002c01f8bd917be001c0028b9f0bee10e422f895d08422f7414482fd01a60044244804b118e)) (q (ReplayFast.packedGroup 3 0xb9c182400d934600a2001c00717b2117c5ef82fd001e000c00889670095000e003800517b22f7c17e8023179e0a245cf85f30bee0024006800f007e000c5e7845f083e0e6c1cf8b5d10220124034836a8007005400b8009000a2e7c00385f3002a2f4c009800f0006002c5ec845f17be0bf44dd801912160f7c05384dd02e22f4c4208b5b104e18e44478b2f126628144a84019800e002400285f3002a2f4c4208d1c802f001c00285f317a6210400485cb173e243a00ac005173e001c2f985f7001200345ec8bdf001e008c5e780d300b600540038005173e17cc0048042802b00542e4845f05fa0f7c05088d10095) (ReplayFast.packedGroup 1 0x17a21ebc00080090006001c00285f30012002c00640039352008c001800b000e001400485f70192))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808400800600000008000a000000000000000008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808400800600000008000a000000000000000008000000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808400800600000008000a000000000000000008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 157, 159, 175, 205, 206, 219, 230, 235, 243] 0x808400800600000008000a000000000000000008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

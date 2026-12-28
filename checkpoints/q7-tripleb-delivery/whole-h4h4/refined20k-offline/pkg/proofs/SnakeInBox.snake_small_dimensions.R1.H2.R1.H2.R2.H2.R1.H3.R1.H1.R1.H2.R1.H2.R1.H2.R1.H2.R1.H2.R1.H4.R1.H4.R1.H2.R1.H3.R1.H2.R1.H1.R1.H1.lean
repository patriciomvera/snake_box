import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2bd)) (leaf 0x1b62ec4d88b)) (.fork (leaf 0xb613c2580b) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd219c32849) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b61742d84b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1762b4558a3)) (.fork (leaf 0x1a616c2b853) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021c437869) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ae324638c3)) (.fork (leaf 0xd619431823) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xbe15c0f817)) (.fork (leaf 0x15623c45883) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3785f0a013e2684b01e)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xda1ac3282d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ba1742a84d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x5702e)) (.fork (leaf 0x1021fc3d877) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xbe15c23817) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x114a27)) (.fork (leaf 0xfa1d439855) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c64851)) (.fork (leaf 0x1ca1b432845) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xce12423843) (leaf 0xda19426845)) (.fork (leaf 0x1aa2744a815) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 6 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2f05009d1342504601c)) (.fork (leaf 0x3303605009a1282200c) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235464859)) (.fork (leaf 0x1d61b43582b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f22e45b839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xb215c29847) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61ec39853) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ca1d432863) (leaf 0x103e00260))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xde19c17827)) (.fork (leaf 0x11018f) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x14227448821)) (.fork (leaf 0xe214426811) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21bc3382f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xbe15c2781f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x12222408809)) (.fork (leaf 0x14622c41803) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea2d452835)) (.fork (leaf 0xb215c2a819) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc39857) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635c69893)) (.fork (leaf 0xee1a433827) (leaf 0x134838))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd219c32863)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 80 [78, 72, 16] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba2744a81d)) (.fork (leaf 0xba1342580d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d21e434867) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1722dc5a899)) (.fork (leaf 0xf616c2984b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1021e434859) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17a2b45582d)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1da3ac718cb)) (.fork (leaf 0xf61d439853) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b633c6588b)) (.fork (leaf 0x1c61cc33863) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xf616c1d81b)) (.fork (leaf 0x10e18d) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x14227c4e821)) (.fork (leaf 0xe21442784d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xfa1b43282d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2781f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2402803004003004)) (.fork (leaf 0x2022043f879) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1762dc59893)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3cc71873)) (.fork (leaf 0xf21d42a835) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b6354698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 78 [74, 110, 14] (by decide))⟩,⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 86 [85, 94, 22] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 80 [79, 78, 16] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be27c4b88f)) (.fork (leaf 0x19e1bc2884f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1762cc5583b)) (.fork (leaf 0xba16c2681d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023c470881)) (.fork (leaf 0xf61cc2d83b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822c456831)) (.fork (leaf 0xee1642b817) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de37c6784f)) (.fork (leaf 0xea1a432825) (leaf 0x106e06262))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1aa2644a893) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x16a2b4548a5)) (.fork (leaf 0xb615429843) (leaf 0xc658523e))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023846e8a1)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1aa324628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15226444809) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1b21e42c857) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xee1cc33837) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17627c4d893) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 79 [75, 71, 111] (by decide))⟩,⟨(up h 39 [40, 55, 103] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba2844e88d)) (.fork (leaf 0xba1442684b) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21a433829) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b617c2d853) (leaf 0x128820))) (.fork (.fork (leaf 0x105139) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1021e43b839) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d62b45588b)) (.fork (leaf 0xe616c29813) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021c434831) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31843) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x10b13f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15a2744888d) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x14227c4e899)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b43284d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc217c2d84f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x73066)) (.fork (leaf 0x1021fc3b83f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1762d459833)) (.fork (leaf 0x1ae15c23817) (leaf 0x12589a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ea1d439865) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ca19422825) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xee19c2b847)) (.fork (leaf 0x1ae27c4c897) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 78 [80, 70, 110] (by decide))⟩,⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 80 [79, 78, 76] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be2844f88f)) (.fork (leaf 0xbe14427847) (leaf 0x11a804))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1101d9)) (.fork (leaf 0x1d61bc3582b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xba16c2a84d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xee17c2c857) (leaf 0x123816))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e61cc29833) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be33c6388f)) (.fork (leaf 0xda1a432845) (leaf 0x105603262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde1ac1782b)) (.fork (leaf 0x14224446889) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca2a4528a3)) (.fork (leaf 0xae15429843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac3382f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023045e8a1)) (.fork (leaf 0xfe17c2781f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x18628c41803) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17e2e45b897)) (.fork (leaf 0x1b21842c857) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf21dc2b837) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e636c69893)) (.fork (leaf 0xee19c31827) (leaf 0x110619430))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023e440879)) (.fork (leaf 0x1762744d88b) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 79 [80, 71, 111] (by decide))⟩,⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 82 [81, 84, 114] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3705e09d1342504601c)) (.fork (leaf 0xda1442680d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21a432829) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1822e45b839)) (.fork (leaf 0xf616c2581b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1101f7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da2c45682d)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1d638c658ab)) (.fork (leaf 0x1e61ec3b873) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d636c6588b)) (.fork (leaf 0xda19431825) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xda19416825)) (.fork (leaf 0x19e27c4780f) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x14227c48821)) (.fork (leaf 0xe214426849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1da1b42682d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x11620c05803)) (.fork (leaf 0x2022043c871) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e638c69873)) (.fork (leaf 0xea1942a835) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1a433863) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbe16c2b853)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 86 [88, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 80 [79, 72, 16] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be2fc4f81f)) (.fork (leaf 0x19e1bc2784b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe21b43584d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc21742a81d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x87)) (.fork (leaf 0x1021f43a86d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x10e1b1)) (.fork (leaf 0xee17c2b853) (leaf 0x124818))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xf21d439865) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ca1a432825) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1722d41c835)) (.fork (leaf 0x16a25449815) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x34c3985b0ae15029c43026)) (.fork (leaf 0xe615429813) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xce19431823) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xba1540e815)) (.fork (leaf 0x13623445883) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1dc33837) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea35462855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 79 [95, 111, 15] (by decide))⟩,⟨(up h 39 [37, 55, 103] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(bitC h 23 1 0 (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x63e)) (leaf 0x17a2744d81d)) (.fork (leaf 0xd616c25843) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21a433865) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b61742d81b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x106a0b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1762b45588b)) (.fork (leaf 0xe615c29813) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021c436869) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe619431823) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xee15c1b817)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2f85009f1342584701e)) (.fork (leaf 0x3383705009e1282300e) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742681d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x6704e)) (.fork (leaf 0x1021fc3d85f) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1762d459893)) (.fork (leaf 0x1ae17c2b817) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023c4778b1)) (.fork (leaf 0xea1cc32855) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e234467851)) (.fork (leaf 0x1ca1d432845) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbe15c27847)) (.fork (leaf 0x16e2644b893) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(finish h)⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x14227c4d897)) (.fork (leaf 0x3303605c0a013425044) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742d84d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x110a1f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xb215c29817) (leaf 0xd259d338))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e61cc31853) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ca19431825) (leaf 0x131832))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x620bc1682b)) (.fork (leaf 0x14224447889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c22844e821)) (.fork (leaf 0x1a214426811) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1bc35867) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x15222414809)) (.fork (leaf 0x14624c41803) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1722dc59897)) (.fork (leaf 0xc21642b849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf21dc33857) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e635c69893)) (.fork (leaf 0xee1bc33863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd216424809) (leaf 0xee1cc33863)) (.fork (leaf 0x1762744d893) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 79 [80, 77, 75] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba2f44e81d)) (.fork (leaf 0xba14426845) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21a432829) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da2f4588ad)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xced96242))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1e61d439863) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d633c6584b)) (.fork (leaf 0xe61ac31823) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x14227c1081f)) (.fork (leaf 0x19e27c4888f) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c22844f899)) (.fork (leaf 0x1a21442784d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1da1b43284d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2d857) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2022043f841) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfa1d432835) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b635469893)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb215c2a853)) (.fork (leaf 0x16e27c4b817) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 78 [94, 110, 14] (by decide))⟩,⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 86 [88, 94, 118] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 80 [79, 76, 112] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be2fc4f88f)) (.fork (leaf 0xbe13c25847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ba1742d81d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x85)) (.fork (leaf 0x1021f43d875) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e22c456831)) (.fork (leaf 0x1ae1642b817) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd219422825) (leaf 0x10760740c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1aa2744a893) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca2d4568a5)) (.fork (leaf 0xb615429813) (leaf 0xc758723e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c32863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xde13c1780f)) (.fork (leaf 0x1922a444809) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xc21642a849) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xee1cc2b837) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ea3746a895)) (.fork (leaf 0x398370680ce18823026) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17627c4d88b) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 79 [71, 95, 111] (by decide))⟩,⟨(up h 39 [37, 35, 47] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x13a2544681d)) (.fork (leaf 0x9a12c2280d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21a433849) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021e43a859) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1aa1742c855) (leaf 0x121892))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea39462865)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d633c658c3)) (.fork (leaf 0xe619c31843) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822844f89d)) (.fork (leaf 0xa213c26849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21b42682d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1822f45689d)) (.fork (leaf 0xc217c2b84f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2102202402803004)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e62d459893)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ee3d479873)) (.fork (leaf 0xf21d432855) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1338b6))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xba16c2684b)) (.fork (leaf 0x16e27c4b893) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 78 [74, 70, 14] (by decide))⟩,⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 80 [79, 78, 96] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x13e26c4b88f)) (.fork (leaf 0xa213c2380f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be36c6585b)) (.fork (leaf 0x1d61ac3184b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba16c2a81d) (leaf 0x12a824))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xf61cc3585b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xb215c23817) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ca1b434865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1622b41882d)) (.fork (leaf 0x1a626c49883) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca2b4528a3)) (.fork (leaf 0xae15429813) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023846f8dd)) (.fork (leaf 0xde1ac2782f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x19631461883)) (.fork (leaf 0x1021842c821) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x13a2340e80d)) (.fork (leaf 0x15224444809) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2dc59837)) (.fork (leaf 0x1b21642b849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xfe1dc39857) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xee1bc33847) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 79 [77, 75, 71] (by decide))⟩,⟨(up h 39 [40, 35, 7] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3705e0a013a2684a01c)) (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c23646a899)) (.fork (leaf 0x1d61b435863) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1722dc54839)) (.fork (leaf 0x1b616c2581b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023e47b8f5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1da2f45682d)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1d638c5586b)) (.fork (leaf 0xf61cc31853) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1a233c6588f)) (.fork (leaf 0xea19431845) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa611421803) (leaf 0xea1941a825)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c22844f821)) (.fork (leaf 0xc214426811) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21bc3582f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x14620c11803)) (.fork (leaf 0x20220438841) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xb215c2a849) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ea1d432835) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b635c698c3)) (.fork (leaf 0xde1a433847) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf61cc2d853)) (.fork (leaf 0x13e2744d88b) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 86 [94, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 80 [79, 112, 16] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x3785f0a013e2584701e)) (.fork (leaf 0x19e1bc2f84f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1b435865) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1742a84d) (leaf 0x12b826))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x4f01e)) (.fork (leaf 0x1021f43685d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x16e2d4598a3)) (.fork (leaf 0xee15c29817) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x10d1ef)) (.fork (leaf 0xf21d439835) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ca1d436865) (leaf 0x10960b414))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x20230440841)) (.fork (leaf 0x1aa2744c895) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1622a453889)) (.fork (leaf 0xe616c2b853) (leaf 0x120810))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e6394718c3)) (.fork (leaf 0x10c16f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x10f1c5)) (.fork (leaf 0xe61ac32863) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xea1541a815)) (.fork (leaf 0x19623445883) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23d4728b5)) (.fork (leaf 0xee19c2b837) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21a433865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 39 [47, 55, 103] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2bf)) (leaf 0x1422744d895)) (.fork (leaf 0xd613c2580b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xd219c32829) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d62b4558a3)) (.fork (leaf 0xe615c29843) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021c437831) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe619431843) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x13e25c0f817)) (.fork (leaf 0x19623c45883) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3785009f1342584701e)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1b43584d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfa1742a81d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x5b036)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1762d4598a3)) (.fork (leaf 0x1ae17c2b847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023c4778d1)) (.fork (leaf 0xfa1d439835) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c234467851)) (.fork (leaf 0x1ca1b432825) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xea1942a845)) (.fork (leaf 0x1aa2d44a815) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3705e0a013a2684a08c)) (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23646a859)) (.fork (leaf 0x1d61bc35863) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1722d454839)) (.fork (leaf 0xc21742d855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x10ea1b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xee1642b853) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1e61ec39833) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3446788f)) (.fork (leaf 0xca18c22825) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xee19c1b827)) (.fork (leaf 0x12223c46889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1822844e821)) (.fork (leaf 0x1a21c42884d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21bc2782f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1322240c809)) (.fork (leaf 0x18622c41803) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b21642b855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21dc39837) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e635c698c3)) (.fork (leaf 0xd219c23827) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1cc32863)) (.fork (leaf 0x13e2744d81b) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba2744681d)) (.fork (leaf 0xda1342580d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21a432849) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b616c2984b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1021e42c839) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x15a2ac4682d)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xce595242))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d633c6588b)) (.fork (leaf 0xe61ac31843) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1422741081d)) (.fork (leaf 0x10f18d) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822844f899)) (.fork (leaf 0xa213c26811) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1141dd)) (.fork (leaf 0xda1942682d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa2f45689d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x640a813024043084)) (.fork (leaf 0x2022043f861) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xfa1d432855) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 78 [70, 110, 14] (by decide))⟩,⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 86 [85, 70, 22] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 80 [79, 76, 96] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e27c4b81f)) (.fork (leaf 0x19e1442780f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfa1742d81d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1622b448831)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de33c4784f)) (.fork (leaf 0x1ca1d434865) (leaf 0x107607262))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1cc1a833)) (.fork (leaf 0x16a2744a893) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca2b4548a5)) (.fork (leaf 0xe616c2a853) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023846c8a1)) (.fork (leaf 0xde19c2782f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c32863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbe13c0f80f)) (.fork (leaf 0x19226444809) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b21642b819) (leaf 0x12781e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ee1dc39867) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ba35462895)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1b627c4d893) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 79 [75, 95, 15] (by decide))⟩,⟨(up h 39 [40, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1422744681d)) (.fork (leaf 0xda1442684b) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d21c434867) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1021e43a869) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d62ec558a3)) (.fork (leaf 0x1a61cc2d853) (leaf 0x121812))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ca38c52865)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b633c658c3)) (.fork (leaf 0xd619c31823) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x10ca17) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2744680d) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x14227c4e891)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21b43282d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc217c2d81f) (leaf 0x12c828))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x79072)) (.fork (leaf 0x1021fc3783f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee3d4798e3)) (.fork (leaf 0xea1cc2a835) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x133836))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 78 [80, 70, 14] (by decide))⟩,⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 80 [79, 78, 72] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2844f81f)) (.fork (leaf 0xde14427847) (leaf 0xb4561234))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1be36c6985b)) (.fork (leaf 0x1d61ec35863) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfa1742d855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023fc778bf)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xbe1642b817) (leaf 0x123896))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de33c6388f)) (.fork (leaf 0xda1a432825) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16224446889) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x16a2b4528a3)) (.fork (leaf 0xe615c2a853) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1021842f859) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xba1340e80d)) (.fork (leaf 0x13224444809) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xf21642b849) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1dc39867) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e636c69853)) (.fork (leaf 0xce18c23827) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023f44087d)) (.fork (leaf 0x1b62744d88b) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 79 [80, 95, 15] (by decide))⟩,⟨(up h 39 [40, 35, 55] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3705e0a013a2684601c)) (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x112a23)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da2b45288d)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x122894))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d638c6586b)) (.fork (leaf 0x1e61dc39863) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ca1b432863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9611421803) (leaf 0x15a29416825)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822844f821)) (.fork (leaf 0x1a214426849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c237c6b89f)) (.fork (leaf 0xe21bc3584f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1822fc5b89f)) (.fork (leaf 0xbe16c2781f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12620c09803)) (.fork (leaf 0x2022043c841) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21642b855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ea1d432855) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e635469893)) (.fork (leaf 0xee1bc34867) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa212422809) (leaf 0xee1cc2b853)) (.fork (leaf 0x13e2744d893) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 86 [82, 70, 118] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 80 [79, 96, 16] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3785f09f1342584701e)) (.fork (leaf 0xbe13c2380f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21b43582d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21742681d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x4e01c)) (.fork (leaf 0x1021f43a83d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ae15c29847) (leaf 0x124898))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0xf21d439855) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea1b432825) (leaf 0x10960b264))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2744c895) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1111a7)) (.fork (leaf 0xb615c29843) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d6394718a3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1c619c32863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x13a2540e815)) (.fork (leaf 0x15623445883) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x16e29c4b837)) (.fork (leaf 0x105159) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x14227c4e89b)) (.fork (leaf 0x17627c4d81b) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 39 [35, 47, 7] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(bitC h 18 1 2 (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba2844e895)) (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21a433849) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf617c2d853) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1021e43b859) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d62ec568ab)) (.fork (leaf 0xe616c29843) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1da39471865)) (.fork (leaf 0x1021c434851) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac33863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x10613f) (leaf 0x4207c0e81b)) (.fork (leaf 0x15a2744688b) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3785f0a013e2684b08e)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc217c2d857) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x6a054)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x12581a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023c4768d1)) (.fork (leaf 0xea1cc32835) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca1d432825) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xde19c27847)) (.fork (leaf 0x16e27c4c897) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 78 [80, 74, 110] (by decide))⟩,⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17e2844f88f)) (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1d61bc3584b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x17a2ec5983b)) (.fork (leaf 0xc21742d81d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x2023f46e8bd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xbe1642b847) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1e61cc31833) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de37c678c7)) (.fork (leaf 0xea1b434865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16224447889) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x388590aa14c29051822)) (.fork (leaf 0xb615c2a853) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xde1ac3384f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023045f8b1)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x19222424809)) (.fork (leaf 0x18624c41803) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xc21642b819) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf21dc33837) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e636c698c3)) (.fork (leaf 0xde19c31847) (leaf 0x110619268))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c440871)) (.fork (leaf 0x1b62744d893) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 79 [80, 71, 95] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3705e0a013a2504601c)) (.fork (leaf 0xba1442680d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d21a432849) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b616c2981b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da2c45688d)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1e61d439853) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d636c658c3)) (.fork (leaf 0xea1b432863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7a0d416825)) (.fork (leaf 0x19e27c4788b) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x14227c4c821)) (.fork (leaf 0xc214426849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1b42682d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2022043e879) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e62dc59893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfa1d42a835) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b635469853)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb212423809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1b22844c889) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 86 [88, 70, 118] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 80 [79, 76, 16] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be27c4781f)) (.fork (leaf 0xde13c25847) (leaf 0x11b806))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe21b435865) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc21742a84d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7)) (.fork (leaf 0x1021f43d86d) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0xbe15c29847) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ca1a432845) (leaf 0x1328b4))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf61cc1d833)) (.fork (leaf 0x1aa2d44a893) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x16e2a4538a3)) (.fork (leaf 0xe615429843) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ca354648c5)) (.fork (leaf 0xce19431843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x7a0d40e815)) (.fork (leaf 0x11e23445883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x17e2dc4b837)) (.fork (leaf 0xf21642a849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1dc33857) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3746a855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1b627c4d88b) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 79 [71, 111, 15] (by decide))⟩,⟨(up h 39 [37, 35, 55] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2744a81d)) (.fork (leaf 0xda1742684b) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21a433829) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b617c2d81b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021e43a839) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a2c4568ab)) (.fork (leaf 0xea1642a815) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61d439863) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d636c678cb)) (.fork (leaf 0xe619c31823) (leaf 0x130830))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c22844f89d)) (.fork (leaf 0xc21442784d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1b43284d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17a2d45689d)) (.fork (leaf 0xc217c2b81f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x610a212422843084)) (.fork (leaf 0x2022043f87d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1762dc598a3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xf21d432835) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae35469893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10c611266))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 78 [74, 94, 14] (by decide))⟩,⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 86 [85, 88, 94] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 80 [79, 78, 112] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e27c4b88f)) (.fork (leaf 0x19e17c2884f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfa1742d84d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023f47c881)) (.fork (leaf 0xf61cc3583b) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1622b454831)) (.fork (leaf 0x1ae1642b847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de37c6788f)) (.fork (leaf 0xea1a432845) (leaf 0x106605262))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x720dc1a833)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca2d4528a3)) (.fork (leaf 0x1a615c2a853) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x10218428821) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xda1341680d)) (.fork (leaf 0x19224444809) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x16e2cc4b837)) (.fork (leaf 0xf21642b819) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xee1cc33857) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11161b268))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b62744d81b) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 79 [75, 71, 95] (by decide))⟩,⟨(up h 39 [40, 47, 103] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3705009d1342504601c)) (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23646a859)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023e47b8d9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da2b44682d)) (.fork (leaf 0xbe1642b853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e61ec39863) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de344678c7)) (.fork (leaf 0xea19431825) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7e0dc17827)) (.fork (leaf 0x10d18f) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1422744c821)) (.fork (leaf 0x1a21842884d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3384f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x18620c21803)) (.fork (leaf 0x12622c41803) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea2e45a895)) (.fork (leaf 0xf21642b855) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc39867) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1a433827) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd212422809) (leaf 0x20238440861)) (.fork (leaf 0x17627c4e89b) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 80 [78, 76, 16] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3785f0a013e2684701e)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xda1ac3284d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba1542681d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x5602c)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x16e2d459893)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1121ef)) (.fork (leaf 0xfa1d439865) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda19422825) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xae12423843) (leaf 0xba15426845)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1622a452889)) (.fork (leaf 0xb615c29813) (leaf 0x120890))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021c43786d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1131c5)) (.fork (leaf 0xd619431843) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13623c45883) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1b61742d853) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21a433865) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17ba202cb4b1196100e57b8adc87fb0704435888310cd0f9612f833e87c70cfc5db833887c3138426e81b887bf08dc5a043dd95ee2bec24943db95c22d2a1ecc5750d6d0f5e40e8b3a87ab121c24481b487a7208459d43ab87e606d21d3c0b705ad0e965a186f501760b5a1d1cbb911c50e864e589cf036d0e7e355839d890a120c0da4175968e27fc0ba8a02873711d423881b4872f11e423b81b4872b272451d4393889a114c0dc43919fea4012143c2871c850e3e1438e40871b0a1c71f4383850e38f21bfc2871c7504ce0998d5686d704cc6aa43658266354a1b1c1331aa10d860998d4e843308646a4435d8432351a1adc2191a890d6610c8d4286af08646a0421d843a34aa1a9c21d1a510d3e10e8d26869708746924347843a348a193c23119850c8e1188cc0863708c465f4319846232f2189c21b194108861108c90861f088464742238446320a12cc2231901084e639825904263192185c25918c10c2659a897a860f2cd44bc42f596721e72168cb350f19030e59b80c2859f28dc6068a3a859b2bdc3df88e2858f2cf405e82b98ac2050a159c9df14ba28d2151c7f9126d0a7e23f81b4852b2d143338293879e10fa148c1bf0f6e27543d7428b828e2cf2143ce37000238e2142c233168109c659e8143005e052212ec05f1689096e5408a83036d094e20e80410849089e59f88a917de229a10fcc99193602a63e080a9168d03063ea80c11685087668f81c11a41086669e8d3f03672d040d98b48840734b45cd8d2e83fb35646ad81f783ce2d02099cd4b038a3532098ccf3026233d2005c00b1a0a33cc67a81f5001608ac1188d05026632cc6618cd50016341c6758cdc83eb331c5c78cc8826733d46798ca9170632aa005c25b026608c4662822b196e089c6538221192e07f40fb8203043208740fa800b20064004613400b801630d20fac1f51885087610e8c4c8433086462d4203840631aa0fbc1f718f507f610f8c88826708c4115821b0442088c66c8cdb198e33246618cb3196a32a46558ca31922320c129821303fa318c6328c5f18a604cc628425398e631b4637813904a5096e6778cdc84b3096462781bd18a109660fe8c5284a720b459e42319972070c65d422b8436089c652421b845608c410d821303fa31d463b8c6f18c6319462f8c5302563142118c223190908ae1108c92844f089c111821f190d089e1108c94844731f40018c7e8443322c0df8c8c843f07dc10d8c7883ef080c0fb8c68840708641018c588433087410c8c4a843b087410f90011ffe309210fc00b186508760fa8c40843707dc1098c6683ef080c0fb8c56840708641018c488433086410d8fff1ffa308a10dc00b186108660fa8c3e842707dc0fe8c5483ef080c0fb8c468407080c1098ffd1ff63082109c00b185d080e0fa8c3c83fb07dc62281fd04063fe47fb8c1c8407002c61541fd83ea30e20fbc1f703fa3fec7fc8c1e83fb002c61641f7987607d659b8c3680172ccc614400980122fb400541f380122fac00541f180122fa400541ef80122f9c00541c780122f7c005400780122ef40054005800a2d9c00341c5800a2d9400341c3800a2d8c0034003800a2d84003400180022d7c00141c180022d7400141bf80022d6c00141bd80022d6400141bb96722cd45a941b9966e2ccc5a841b7966a2ce45a741b596662cdc5a641899656002a0c2cb1f0015060e58e800a83032b24005417f958a002a0bdca73001505de536800a82eb2624003417392da000a0b8c967001505be43f800682db21f4003416b8fae001a0b4c7a9000d05663d2800682af1e8c00341558f06000a0a9c781000505463bf8002826f1df400141358ef6000a099c779000504ae3bb80028253001c3ba8004824f001c3b98004824b001c3b780048247001c3b680048243001c3b58004823f000c3b48000823b000c3b380008237000c3b280008233000c3b18000822f000c3b08000822b000c3af8000822700243ae800a82231d2c004410f8e7a0022086c73b0011042e388800882131c3c00441078e160022082c6890011040e342800881e31a0c00440ef8d020022076c67f001103ae2b7800881d315b400440e787ca0012072c3e30009038e1f0800481c30f7c00240df87ba001206ec3db000903661ec800481af0f5c00240d587aa0012069c3d3000903461d38000819f0e9400040cd873e0002065c397001103261c88008818f0e3c00440a7838e0012052c1c50009028e0e18004813f0704002409d837e001204cc1bd0009025e0dd8004812306e4002408d836e0012045c1b5000902260c08000810f05fc000408581b20012041c0d70009020606a800480ff034c002407d81a2001203dc0cf000901de066800480eb032c002407381920012038c0c7000901be045800080db0224000406b810a0002034c0830001019e03e800080cb01ec000404f80ee0012023c075000901160398004808301c4002403f80de001201cc06d000900de0358004806301a4002402f80ce0012016c065000900ae0178000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc6e18d8cfc897712ec7e4475f89763f1a3aec31b19fd087e10f8c9c8d531aa4656475b8086013c20f4759968602f41be82d68eaf2ab455984ac8eab0b045ce82c488ab3aa422a8eaa8ea706fc23a86908ea3378448a8de28e9f3be450d8efa8e970c8c2b38839028905ce51b81730b7d1d2613881b881bb107406e841e8e8f00140dc47459c3a0c8c70d47439bde37c46f08de31baa2eec6e64741943e2d5a39ec3cf0bf102260d885f6810f022404382848e770eec249473996861bf405a82d68e6f2d0c16f82d70bee01d42e2406180c21e6459e4735956219fa391cb4707c21c665a384670a52126a38bc0fb0e620d0211dc23b16811c56191895d16822cf4339805f05091c4e0d68b408e232bc45758b568e1f2bdc57d8b4707761732386cb4b095a2d5c5758ade80a72d141f5855b00a51c2e1dd86d90b9918ce1db86010ba117ce1dd86c50b9914c65a180bd088b1bf416b437b910622240db437396461e42191c37306f62d0c4b28b3c86270a0413f81b4846314c45a5422b888a2d1210ec88b111a06da10dc5f3169108663398632840706f43c2414d93aa27440db4133967a0a2c5c0814c8263137c26d8b54825b28e46088a348017080c38581330432088469d821d06460c4c005821b045608c468d8d091a3a331c66e812d1992342c64d8803167504b66508cb5026233246638d0b1a1232a4655812d104a2cf2098ccc31962330466b8ceb02623402189c31319a23374673432399ba0c8c6758d0300163472385c1fd1ac9080e6bc8d770e16359c1018d688e17088469b835d06d60d4e0fe8d6284430d4c385831b1a0608841918cec8e17346418d8cfd19e633d468b8d0b172a342218dc22119ce3372111c21319990886109831319a5084e18d870b0e1a0884111870904251c3610f8c9e8e171aa465747098e161c2459e8c6d0f3231ba385cb45168231bc0318c6c8e1331b40308c6e8e0f38a40038e2a8de7398c0028e648ddb39c44cd8e728dd31ba459e8f350ace3cca374cf330a6a3cd2364cf990caa3e6a25dc4bb1f8a1b247e144bb89762d2a371cfe503e63f9a193cfed00123fba191c31319ae0c9c354822b19650c4e19186e3043e0c4a371c6a91961087e10f8b3a8dbf395c5a483d11ca91b0e0508b4714922cea16bc2d716851b0622381b7131628d235fc57308591af65a086690d620f8435dc1a7048208ea358cb41048a01441ef43059bc20c146f146a9995202fc655469d9a12342c430885f03751a5e7518eb71d723aa47558e9d17a63a4a348c09b011d1a2e5a38469075e126a11bcb4b15c22b8c4f384aa84672d04119808d046d1a260dd81c303711a1e5a58af511822b82342c00107e21a02341cab315411a061d883a88cff2a946078aa08cbf1f743c387848cb7276c3da87ae8caf1f6c3ee81b68c173dfc3058f808ca32d1c3288c13140919464fe8b4685e7119422d81b885df2d0c16f82d7016a06e417982ef16a9192e5a186fd0c9619365a182dd016a06e2325cb43035216f2322cef91df615445118b468c7b2d2c56d8c1315c10a7e23d829e85c30b845a1463b8d622d2a029cb45072606e4029843a8c6f133406b84d28c670f3c2f7462f967e076c32382088c3f29e453d81b68c33229459f4617909606ea30ac26104c606d2309c42504a617542e680e5013e06e2307c81f167518265be82c28c0f0b9c0ca82c48bdb06bc16b45c984c6023a2e3c98d132606da030c0611681171630086030371170e5a2844508922dcc29a8b3c8b832d2404880a70be916fe4ff8b468b7b0b9c16f42dd85ae0b7404885bb85d206e22dbcab5077610722bdcb490af62a7a245c197091516d630181970ba116c630181970ba50c265a3817513fe0ef418445af86ea07341f145ad879e2d122d5cb49078e18042d4c5f9174217ca287c46b0a1d169e52b8a6116ad16964f487ff1469168e431886516ad167e45888b516ad111e4f484468b3b1f9c4f48a3689773f0c7e284bb15f22d1a2cdc6d90925165e5cf82388887110c5a245959b2a36aa2c9cde105da378a2b7ca63148115b65f888448297052c59e456b940e2d1a299c5750a6512b658484ac8ad32d0411e8ba107bd158e33984448aab21b443341ef9f5a07bc7d745519df2138c77d454988d61aba060c7e1167902fe05f80c1167915167668ee08a873d040e38f428a733f3c29c4147967a0dd40a3453f8b0e1aaa29dcbd70d6512e625c8fd88a7312e47eb44cb89962d1a29aca6b0ac62d12299c6c50d6914c635a8bb30d550ce619c8bb1066914b659d89450fbe206a0b7cb3f114a05bc4514527910e2a9228cc7db0f5d143e36286ae8a131b2c35844fd8fda28ea265c49717861262263cb410cda0f7a261cf7f0c0a3e0225dcfc30db63f1225ccfd303e23f52257c4af167912de46d88d9036d12964f284a4895f20ec5fd883c895b2c3c5ab44ab91ae23540db449f893e2cea252c9e3036d08f611e8b4089471f845318a38894309ac19b449f90322fec40b448d960e2c345ab448b8ba22f0c2e9448993d2235c3f387ae890f17d45e485f688c7277c52e8a3e888f279c0db443b968a10e45e384428873111c5a2443583e21c52218c375067d10be3578b4a87df0fbc1f481b4885b17342ea809f0c0206e2214cb41036219a414243ab87f20eaa206c1c1119621ac43344078362) (ReplayFast.packedGroup 6 0xc3e36f830f06b20dfc72646df8dbe3a12187c6e3061e205470946e38d92204c6fe46c98d1220446f4468986c2203c6e9436186c21e2c6de436186ae1d046d6435783fa0d846cb41fd80b60d5c6c1405b868e07f46b74033801e00340de805b07de00ca22dc4651382271c22d86888a3327943d981bf119a1f3c28c44fb963621ea25dcb2514510e2e59287a087130e2c1c442598e0a13ea062c7050189084e1098cf904b21b8c688434784260d1c3648cfa83df07bc25d481d903a12ea410c1ef1041223e40e882090ff3df47c5487d9ef63e2a43ccf7d1f1121de7bd8f8890d33d747b648679eba3daa432cf1f071d218e77b8f0c90bb3bd4786485b9dee3c2a42ccef51e15215e7668ee290ab3a9475d48539d4e3aea423cea51d7921167538ebc90870d9474742879c0e0a1a420ce09050d20fe6ef8df2907b37746f9483b9bbe37d241bcdb31b8d002e0058da2905b002c6d04213905a084c667482d99963392193cfdd064d0dae7ed832686bb3f747f043539fb63f820fac1f51b150c2e0fa8d88801707d40058d8c84430c2c6b841f5905a0d4c1b5835d03ea088469c482d861635d2412c30b1ae50c9e7ef832689733f4425c44bb9f8212ea410cfbf09751d7e7de875e903f3eec3af41ef9f2e07ba40ecf9503dd1c267c987088dd33e4438446a99f1e1aa21c7cf31071d0e36797838c8a873cb42a186e91e75150e2a18f4890373b4c40ccec3102f3ab43a2ce970de71b7c74043659ca60d921b1ce5106c50d6e727835a8ddb392c1ac46df86fe1bb43798e490dbe3962379c6f31ccd1bb63768e74850f3864143434b9c2e0d2a18cce1506311c1e708830e86ff20541bf87071c1e1d1470f47078e0e38b240acdf910273794408cdcf101f36e43c5cda90e83364c1b0cd7f06af07f46b543479a1e09620fec6e303fa0d841ab8d311a1a0d1a0fec1fd1ab91b8e67b86c99996338210fcc5f043d0e4662e821e864f0e4419386e31fd50c9e1938ff287230e4436486e31fd11b261938ff083df07bc7d586c91f4107be0f78fb48e131c247d486c91f3d1c260f78fb28d531aa47d386c91f391aa60f78fb0871f0e3c3748f3e871f150c7a6438d871a1ba479e438d8a863d2a1c1c3830dd23ce21c1c5431e8d0d961b283830dbe39821c1c6f31cdd0d963768e7c86c70d8c1b286df1cbd0d963798e6c86c71bb473d435b86b60d8c36f8e5c86c71bcc735435b8dda39e21acc35906b61b7c72d435b8de639a21acc6ed1ced0a1e14383590e8a389a1acc7071c690d2e1c7834b0e8a38921a5c7071c650c661c683190e8a388a18cc7071c610c3e1c1830f0e8a3882187c7071c5d0c2e185836503ea34d41ad430b83fa358212cc25906c60d641a58d3284b307f46af421f86321aa410f830f04b20c2c38446818f162cea2b3cf251e46159c79185411e49159e5258b468a6b14d42b38b3c8cbf0dec2e381b70f2e197a2e4c001132a1a0216ec2dd16850e7e5a586ef073d14b60df80b70b9100f601d803d0a59061e0e081e10356061a39ec34903360b0a322cef91df619143a0470f96921bbc39e46758cfe2a9433a8b448d6b07042bc8191030d196e57a870e8c1306fc32d460785ce065430486068a1f2d2c23586c50a1e2edc35a480d8a1e2d2a405c1bd0cbd15560e08554811f06fc05d808e8917180c24545bd968606942de43a980020ec42bb83a8900b07040ef81ad030d00260048b2c900706fc28c4489837e12221c2c32307091fbe5a58af514fa2b723eec4d317921352348c0f3037e02e423682690d211cfe3ff88c505211c7626b8b8109a11ace59d881b17e60f4a321ca37180228fa105c337174e0cea0f9c52f03e6190c38e873e8393071430181a70482065c0e44209967e08245cb820a8d5f2d2c3598bdd0d5d1f6e5a586b5176e1aba06dc1c301b51f663598b4a8d571aac5a547d78d6a2d2a2f7c5ef16911f564828b428f8b241c5a147c392062d0a3e0c00712d51ee64558b3e8927124c5a347b1800225ba0f8c1f116411ebe0f9873e8f5b206459d47ab902e2cea3d4c81b16751e9e0e187d88f4b28045a340c3817e030a3d1c00107511e765018b468f3726ec5a245718382061a248c491168d125624a8b46892f125c5a3449b89362d1a0e3c1c70ae1126624c8b468f3306fc0474795837a00ca11cc23916810f9e00283e68f2317c45a445f98bf22d222fbc5f7169117d62fa8b488f1f07140e44235846a2d02107c20f167d01e61048b3e8007000c03c4205840a2cfa106c20d167d1e360d98b3910f11e160e0886685b70b6c5a142d985b22d0a1ccc00707310b7e16f8b42888311045a2478391522cfa3c0c8a3167d1dfe0f98b28889311245a2443f887e2d123becae116951dee56d8b4a8ef32b8c5a5477795be2d2a3bacadd169505160a28b3c8287050c59e46ad8d5a2d2a3b9c84116791dc60df87ae8edf211459e475d90762cf23a6c84316790d3e41f8b3c844700243a641f5869e2cec0fa8d1319ba34246858d1510a22cf467a8cf919c6088c66380fd19910c6e66387fd199107d63ae831b19ea33cc66e8ce303ea088a103c207167d1db652487ed059d1dae5a486fd169206c410c476981f203d40da4767967624fc3df83d68a5b14b459f4765967a0df402c81428ec716040da476180121ca43a6414982922cf2384c70918e1))) (q (q (ReplayFast.packedGroup 6 0x26d44d283591d891b8e10f89b50dc52d6e10f89b50d9237ea1abc9b5043e0d5a0fec9b5043e07f21a3c9b5043e0d1a109c9b5043e084a1b0c9b5043e0d846eb4837801620da447c391111d07be1c881ee90430e44410470987221c22374c3910dd121a656d886890cf2b6c433438d8ace0e321c7c5671e420e3a393cadb1eb1199656d8f5a8abb1f943f481b687031be4332855d07021c9c1114b598fca1fa412d46218c42195455147f38fe627a451a4b53836a0a7c5a8c3cd09992d3e103803f04192d360ef81e303692ce60dc85c5076e173a59bcb49166b06c416f4b33867a2e4419f41eb83d607b40da4279918e23045a1836f04f22e4419e449f967e194c1038049093d2cc62c98dee965f2aac5578b56965b263c5a24b2b9602071c5aa43d187a22d22594c9d913b606da593c669035a0a12592c235175208f222dcea908b63aaa54bca49152d13be6f083031bc5139e27384ef16a92c8e1f883f703692c865a588d316221dea58fc96b0dfa2c764698b429637342c4288d0894572d1c768855114552c665a186fd03620b6258bc36f06792c5659f8787129e1e02589c21f136a35f41ab4b0b94921fac51b4b0394ee1de2580c44f08a22d5257fca5d14812bf61c983c508912bee5a0836f036208ea13cc8c1118e2d0c13c836f067d2be65a284551d6d2b8e22a8eb295c312e440f853915a92b7e398863c95a7154c23384cc905b14d4531843e801726d44168adf1af62b74569800a95bf0c2c0054add8492359a56dcf4f0b223d424dacd2d033a34ba1c8cb49136a2d0210fcadb043e1a041c84adb967e0e44024821e95af150459d4ad59fc60c9a569c22103e92b3e3f987cd0ee12b363338634843308645a4453396961bbc29946778cee19a4551405784ae015c2b44acb83ca079c55048df8482237a2b1cb45079e158a564c6770cd22a9a563c3c709ba1c72562c05900ba2cf45318b4495870f3c2a984d695832d2c4ef8abd96962c443bb4ab596221bfc26b4a9d909a213c5ab4a99968e0ef454bc7bf0b7d2a565f9856a809b00d40268794952719a431a410f8b9e17340878912951f1f344014a8b83ca2a161ba833894ff194c32a8b3f06f62a8a53ec3b3149d29d65a0805d168219cc0d881e30509293e1e587a28a8315045278b4694e700ec3ca4a71967a1f4c25744358dca10d2537c375167929b62f785f7078e02940dc4a6b8de21ada4dec36f13790026586800894cb12a425385a894a70fdc1f889f492e325c43d8446588ca106a528cf731f05292e6c782571b21291e5a481a70c06121a519cde1123a378a518cd7d0dbd1ebe32786d30f5d28ae76c8eed1e05084e66e821294530fdc1f889f294473acc50ece871d39286e6c788af1b2121c643882cd929e0b32124cd8f0492364250bcef909e63bea509c7010de21dda10dcb4904362f1c2fb4a079ec63dca502cb3d017a050a501c6ff0dde1dda500cdb71b7d27fe36386b6923f378448f8de280132ae400449fd879a17ba4fdc677168127de20083fb036927d61398275036927ce1338269036926b65a48f71098621dc7bb8f8513591c063808b48934b39141de8e46922717fc4d2490d921a244a4f6c9ed169127c63c281b693db0f342d449eb967a0dd40a1491392262d5a4e2cef11e0d26fe7838f1a937b079419a49bb81de2d524dccaad15662d5a4dbc37b154126d67d186771f4926b644786e90972207c1a9853906d526962fe8b54933f24443d34987930e2d224cac37716a926263db8770930f17f433085f693071ecc3b8497f8ede2fdc1a7497b96861bf40d8875892f32cf407d8371028525be49e8943126d25b655b8aab154d25ae37786ff0ef525a6540825b043a080a47fc6c511fd259e59f80791732083a4b2cb470772137424d495183d607b414f494b96860b9c0d28900928f0dbc1a04943910a22040db49418af215dc0da493b836a18544924591950a2d2c2c88b48926b29dc11886ef169124ce0c78929835a15c2492c18f039615c2491c41f1782108a490cb4305d202d416d48a58ed2229248dcb3b0f7a21241eb4919927a245e44389368db71b6c362877684a3092c12883e0922b09cc0c3490b836a18540c3490995ea1dd2483c69511fd02a60548b3a920b2cfc12280430411240e5be849892032d0c16f8b8505c1165e5a0859707bd23fe36d87748ec7221c5588aa88aff15fc3b148fd8336194c1dd870b17c2172a47dc3af0f45239e1e687a28a6714cc5a548df832e083246ecb470d96026c24948cf926e09dc4ae8b42917b2d2c363826f0d5922e601d88a2916f0ecc3d148b1848209141f041ab835615c2456c58f0b1a06d2455cb3f0ca6066c102c205174a081a454c241048a06e2453c0fb114b155c29048a38776194c20e48a18d8a1ada2d4c5a9169122764438734912f2d2c5798a770ee9225653e8a7f036d21ee4c287b09037266451a4819949615045a348179e0e3c242a88eed1d9e3b621c1cf551e520e0a40aceff1e25204e76a8eee90233b54774480f9d5e3b123e7ce831d311c1e7418e9e8ddb1c1c37647a19bce37ea3c5cde71c011d161b08dd08e8336ec6e847059b76375a1abc3571b55016e02d8d868de735b46c346e380b6360236fcd6d1b010dfe1bf881b1dd50dfe1bf88191dad0dfe1ac88171d8d0d6618787451d610c3e18786f31d35) (ReplayFast.packedGroup 6 0x251a48bc95d0fbe245a653c21d12ba32963ef893699473c0c782874f1dca20425eccc9b0a6a2f645fd4ca180ba20b264fc2c31806028c1c94c9d8092080a64dc46f13a62d1a64cc9770f49323e08c8c8e8c1f2cec3de88490c1d325e2c4858b12a932564e98bba9927071430b425581f62a2a126c24d04aa0f82648c9df14be28d2647c37b10152df65a3849916fa126a646c53514be322e1f087dc98c3265c4cc84aa971b0cdc5c6833c97772bcc43449b796961b1c3ec483f956226da41dc83f107637846f18dd91b9a2eec6e54c0b93322a824d2c26b068121a65a5877518161de2433c19310091d2659e829f0aae18dc3a447378ba20834103803f0b89199639b8b48871f0e3c332435b871e219a18cc31906b50c2e1858d9c83eb07d46cf46658cca21a22a1c6651ed10d962a18eff1e310d8e1b189a506ca3a42536c3631d191c9e1b18e8a8a87150c393438d9e3a0e324aac0ff18c11f8e07e87e316791ff607e87fd16790d7e1af8b3f12aa2cea3fdc0fd0ff62cf2467ca6d169123264648887127a233a634c01518d12f4e08e8bd28743046c1d0411f823e2a042e383bd0f6129fe31f8a7e926b164449a4c0f8aa614d42b08c85167929f61fd847114f92cde23e8c0e8e032c445a18701166d237e46f8b3e96072c0c5a54b2783c22c9a644c7df12b221341a74bb38c7e194c32a8b3f110e19fa499c1cb126522de2bb83cd116d02265a486f1011111de2c68476964b0fcc2c48b6a8c23270417989c710c9182e7bf8f810c161842533c58b17651ebe5928b408013299c00445f18a7a1eba072c57708f60f3434240d59692035407285f09103230c43588810f090c1e1de83068de71bb43794c878f6a1f442444c8594921f8451d4c8388ce2b0a640c999132e06da63fc59d04b531f6327864916a931ee57b877698f32c443bb4c778b12162c0da4c75918e1dd2639cf1b071910165a58a83080931c60f18c6f80ba1e52636c34d06862d52635cb4b1332096c3bd4c69915a293a632cc651695319e53b8af30ef131964e68af711822af2631c94114fa06d2630c1010369317e340841c98bb21bc3c248038f6a200a62dc5cf0baa067432a878098b323045cf4c578e622fea62ac5830b0a06d2629c55b0a41314607f8798872b29241ca4c4f81e603dc0da4b71967a05245b8814a8acf159c4334c4d9cfe3a1a030c0611681312e5248b469893292451d4c4780e201d41604c459e06310e3938f170a8531066c7859f1b2130fe0af8851167930f659e805f028d30ee03f8085058130e603d8081058130de010801916860dc416e4c3596760f5c5f7860e9867257449b4c31903229245a383bb092130be6858d0902be2cec58d8b3c985b263c5318a34937f3bc44df838c9857263c5fd4c299d2a26c47494bd38c3e25d43d8445f9d56117c75448159d522f4c7554383902a0e0a613c9d708d62d1a5edc99704391f665a586ad17b61f625e8cb4103ca2f42612cb3d14c61d72611ca6318432924520420f967e083c5b7820c983f2d3407e8a8490bf217c59d4c1d93ba06dc4cb8a34982722fc3e8898298232cf41b8814897eb1f9c3d988bf17e926260ea81d903690e861d08988981f11ac5a389d70ed9038e07181b898070af403e82c298032d0c6e587511baa37aa57cc5a714711a5e34b8af88d771aec5a04bfd81061f72231c2b317fa118a5ffc24504212fee51f8bfd14692a5e57b8a9697f32c445a14bf784b6265c3d845bb85ce16ea4f0c6cb0d6d17de2f780d90bed27764ee89e1036d2fd64f087d10ee111de23b8bf3875e0fa45274bf18db20ee435f47439be21d0c6e58dd4978b2d141158bc508852fb607b879497d71e1c1014be98a6a298c1384be79466247c0dd46118c222d525f2c9d317bf292451b4adb90322b6a2f6cb430dfa17b25dfc0f30eb5107e2108bbf083d1cee40c8a490e762d1a3adc0b90f31037606e875b03712f763328f6697af0f0c26b4bd18cda0a125d4c0a917512f1e1da81b8977b2efc24b4bb9969219a42f74801969219a42fb47ff90021ffc0db4bb383c224a25d4c0bf0ee12e9e4698b9f96222b925cdc4d3178a13425cac98b13692e4e1dc81b8971f24fc3df87ac96ff06b42f742db96860b7c5bf82da97172d0411c8b710475206e51a881b132e12da5c4c02d02652e1e1be82849707065c30185d697030a2c039814296f73a4c75a8e7f0f9d2de605e84cc920711a41d789030d15185e424861696ef2cf41a78bf50e992db61da84248317062c0d1c1a30ae12dae23483cd11f52da607381b896cf2cfc43a8ab10f01018e4c789b480c3018c0308b4496cb18fc3854ad59ee221dc44784b91eee3e14374881f0a722b525b1c3b70b952d86040807b05752d7e59f819b16bb00ec0ec820694d71b1c5354adb88362f3c2114a99968e12445ea8492952b2d1c23586cb092526d653187f9146926b65a081a7048208e2432c1c5037520965a38af715311e965a38a950f490e461c889ac903b0e4440e45678ace21921c1cadb0ace0e0a354c3910d51150e2b385428ddb26d441246c9934a1bb21adc9a506b5087e4da821f0d9238021b1c9a506c5210e4d28842861726d41854221936a088202dc21f136a016a0fac9b503e90c3e4da89a5043e0c3a3a2c9b5043e1d12344c9b5043e1a221bfc21f134a26d41bf4359843e)) (q (ReplayFast.packedGroup 6 0x1d0c56a40fd9aaa03f458943918e860e42407ccc1101d087e07e8d55043d215e66088568a8b33042a2405b81fa016a3a2c0fd1aaa1d12344c0fd1aaa1a221bfccc11aaa03f4661837e8dc703f43714b5b81fa35545ad435781fa35541ab41fd81fa07f2109c0fd042516566aa859486c3355407e8360906f355441b400b9aaa002c6d98dc889731d0c25c45398e8614e26d5ccc11d9136a66aa8db09b4f35546d74da599823b2a6d0c0af0126314239bc5d11b421cda6d1c6dd0d8e1dd26d0c5df12410d561aa8243041926ee4c789ba8adb15b43b946b996961ae437087d68097012c3ca4d9f949236763f68a36806700ec0194d97832215c26cac03b01f12bfe0cd86c70b9906860d08570937729243f68afe86b31fb449b41078ba226ec2e681070ba10c3e6aa8cc101fa0c3c4078d5f06b12b863a1882115c1364e5498b489b1b164c6e54d8b969608c4137839c800f001c5aa4d899bda36dc3a04d879562221c5504d8387c22d1a6c0cb4b13a6225a175c6fd05d527ee4fd8669153d35fe531898f14710bee17d8b549af71b9437b8c468f171e2c18c4d7996861dac5a04d778e7217126bacb4b15ea31d26b9c061050935c659f81910ca6081a6b7c0e7014f029c0dc4d6d92ba35ae45d8918805f00bc0228568808f020c02380e28abf157c1114d65968606c44804d638ca6106a6b0cb4b13a631ea673c19b19cd2c7637786fd163a2d2a6afce93102a3a523a1cb491f961bfc7e642519bb61d0a126c251049a04c2181c30305fe06e26aec26b136d356e0e98b409ab306440d54d57968e2724524879c9aab36941368da696632d0c6e68dd91661354e5a5847d0dea18ee5a5863b0d552e762ea8b9d0ba1354602281b89a9f010c229841e93172f747bb480d931626440db460796961bd440642c58c0e0b123d0c7a10d911a061dd8d4e80931a040248b3e86a30d442f84d4f8d8a17526a6c35102610e0e4088382858b16ec0dc80a10589135626a8b8509ad352e1dd85ca998f2d142b0805f198d33260db89dd0f611d6637a8758998f2d1433683ed087d061e0c98186868f03f459e8cf3163607f2170c5bb05c10c6e07e8347167503f66638cc9063603f459e4ce19b8237546704d49829a190a66cc0bd19b1351e3938ea097c706d405d84cc8c772f8c31d42f987260be45804347868e084c58d8cf49a8b25542a98d009a8707944a34d41895612dc6868b4296ff2d2445683cf16fd34fe4458784952f0ef41dd8a9698ff2c2c63f4d33816634ca432c4ed1442219269ec6fd140612ac5a14489817e02f42448b429a7306e41dc842c96f31bf45bc4b9397260f8469c81b89a77138405987dc9a7317141f34d379d520bcc7554d35863237ac6ff46119d5218447554d3389e61f72698c469036934be05181b89a5b11ac6924d2b84d61cc45c64bd597aa1332694c48b1a492f565ea84ce87cb0d241f24c07980e1dea693ca2b188534961f08ac709a602cc0dc4d2386e2348612f8b32832f065c30185ca8e7b2cfc1a4819b0e7a2d3c1068c03014617145b181b8952f2a5c5a34d1f8322173268ec49300fe126a2dfcb470f7e16fa0d7c1af0d690c6666183188d93330c364434b99860d2a420ccc310810a1e6618286861f330c187435999860d6268dcb3d0aae119c05e87dd04e20f8268cc6d90336172c5f085cc9a2f1b142ba85d49a2b2c44460877a8b7f2d1c57b85be980f301c3bc4d1395ce2a72611c7e1184517b62f682731685344637e80b509a1219643281b8877f0efc3d14d0f9032263c2518b3a811b0234045820c9a1b0dbc19a40f981f201643ca4c1196920f3c38780970bdd2e7e59e80bd182111be23789d7168d17ee4ef8b9e80db01a403682d685a706c42fd42c985a60b243aa4d0780d201bc2664bb983662ee45a04d0589ae01dc2664d038dde1bfc3be4d018a52119c2904cff8692251a34bcea30d2d33f6233846f059d100e5a589d3080533ee59e805f13d533e60cd834913e6026c15e4cf79696277c3bd4cf18fbe24fc49b4c5d94f63172677c1990c06174a500cdef0e861d445004ced94f62272675cb3d00be04ca674c6c70dde11f413586b699cf1b6415e4a878caa2a1c2c885cc99cb274c5a34ce39b1e22cc6c849c79d52271c7554ce18b2637aa66fc0050375336e04b85f8993302a43d6409f813e175250acb47142a326266cc37105ad30de0588c3685d72d240d88bb885cb0bac1728b5499a7266466942db96860b9c0d482da96e72d142248b730455335e46588cd036d33565a2867300be10fa669c7f71921334665f861b1549333e0d98b41169219cc2f74ccd9696326c3bd4bef8dba1b143be491b96820dbc0f284288c1f2cec3078bef1235332e05e8557099933165a58a771929330e706835f1c1507d60fa8d7d1b0933067608ebf08de275c5a34cbf93f62d224f8c89513e10a463f382908cb3012409b84210cb2191c550468d8dba1a343be4cbd83662f4206bc0d301ae126265dc0e701c2126265cc3c10f4532de5738b028feb2d2437884068fe31fc43fa81b6988f091c1218b5498771ed43b84c39837216ec0508c391876311c06d4c05954e301454f4cb5967a155c1384cb39692086433983cf19632f843c84caf805e011411a4cad862631542b84bdf829a2f7a655c46b184e2f7c5a34ca98ffa111c51a494784be) (ReplayFast.packedGroup 6 0x2cea077cb3d0aae10f454f8aa30b222a1c5ce85dd0bbe03bc5a18ccb08fe0a2430a8b408513176414482d481df2cfc59e8591173a17742da80e517760c7459f85570b220d245ce80ef03362d3c5a0867106aa0e2218ecb3d0aae262418e832f08fe02e465a8b68887b2cfc0cd8d5b168219845d08671120a0d541c4897b04da10f21c4c19b17762d2c4698c69071216d45ce85cd0372177436a80b309ce133a2eccb9d1776177c49085c5120a2d0221ecb3f03362eec21e83890b2216d42e682d503720a24490454783aa03145a48547167a2d043398b4518462cea0eac5d1018a2d2c1c280c316922cfc0ea8b3d0aae17640628b4b0186225c46d88d919011766072867b01ca2cfc0cd8bbb16762d2c4698c69087a2e745418b590bba177c2ec8673168117665a285c7037e182405f85d9099919ee5a1867b0ce62d0233dcb45131a264c25b843d0b22096c5ce8349037e177c33d82d48bb32d7c4c48d2a83ab2cfc1c285d1018a2d2c0618b490bb203940ea8b430e6e2d243398b408e6f2d144c68993096e10f41a4859104b62e740df85df05aa19ee5a08615839e24ea16acb43167e066c5dd82070e6e00ec30a41d581ca066c5dd8b3b1696234c63482d50b6a2e740de89930bba177c5a289f30aa638540ea8db48bb3030c0628b4b112e236446d8c808ba3030c5a48b3b0eda2d143398b408a8f225c1c3826d12f62d0221ec19b16961dd46d18daf0bb2172a1c4c6330c0216446d185ca85ab225c5a58e1318d2096c6d78774818b2cec2e88b49168219cc5a280c50aae36b459e40c58ba2030c65f8b3f16920e1416a8547018e22346ad8b41174219cc37780c51b5a2d12062cb3d071200045e983d1018a19ec6ca843d101e06d21c4c8d11116356c5d0821d0aba06fc33d838890cb13cc43248d1968609944bd467b97420fdc591843d101d174606185471b3e2cea2a3cb49168219cc4c78b44887b1bbc2f380c511590e260df86ef1c26234459e8c3b1b2a02fc456880f16a50e163298b3e82231bbc0da839d16a1041e68280e3809e038a076cd991b4d031e5518c19153d030e59f80c3039a2d02061cb3b1c3e2cfc1a480c3197e031c6918dad1679031e4c78a491b5a2c2c51b8b3d0ffa1f9c1b883e51ab62a7c2bd8aa30c3e31fc32a8aff1695030e70f8b3f16922d0c07680c716922cfc65f847d0e62194c16a89350186356c4c78a9e818f0e1c0cd865318d2031c0e68b4081db2d0c70f8b3b16922cfc4c78a4901da2cec70f8b3f069236245a040ed96960e1c63f88690336194c71040c7967e194c0cd85d10bbe17742e686d50b6a2d7c07289f317760d245998b4f041e34ac0888b69018e151c08340c38e6211f41358b43167e0d2465f8b33066e044407f8101115a03b41358b3f06922ccc0888673087a030a076ce23031e20140768385071219ea711c0ff12aa239e59188e69c4331a46d74be3853e2f8a70fcb45169219cc5a04b6d889a2db270ac3eb053e10845b44d2b81ca0a7c4f98db498d316442ec88690dba172a5ddc5e50bb62e721c3cb4b14ee2eea16ac57515fd03162428e14818709ac37783cf167e0d2423e873107d62ccc69584cd1a0a0cdc16a8d070202030c63480c5031e0e1c1c245498d96152245fc0b505c51ede3db88be98d30e7463481b49c3b3acc6d5445788ae0b9270dc7e717bd386676c8eec917f22fc5674e17889a0f9a70ac0b90999384e4688a8e972f2ebc16c475b8ed21d6a160c2bf172e0b02708c5951b81383e2ca87409c1b3be477d8a1710c92896354875f0a712196512886481e33acc6d58ed881db03b4078820c95c72b8c6d54e0b967e0d240e6820e9c132d141e1844d0871381e181800517cd36265248dad059e2cf43f185ae870b2e3419e820f018e0e1233ecdc11b110e261c4867c96bf2cfc1a48b5e9c03001434e4b5d96ba2cfa6c4cdcb180237546c44dff9bfe0c62049c0930f312da626b8d0516d110860218453084137f6639887717ba3ddc7c28ae18dd22b826fdcb4b19ae100a6fcc0bd0ec902be04980af0f311e8e1e487a28dc31b8408584d69beb34141c94a23944636aa5b7c42516de108a6f9c0f50172050a6e8c34904d63742542c0fb150934ae1a48d2a998329dc3b14ca39db63bb46518cc11e051fc63f881b70f2e080a492c27b1ab1203e13789248f270e2c3c947ff8ffe28da3e7c7cf101d31d65a58af718e937c612d863c95ab067456a4de9967a29a43e987729bcf252c3264de5816206e266ccc8117c9212e66c8b428c532ba43bb462590da3202311c78910961aca30dcb410c36188c31386290c4a2a4c5a44ddf8cbe06da48bc8d3122d197e0de865e9bbb185c35947d191a21f42655c47d195528f65318a3c82d305a41eb4a239d2a2d1473f84551445375e18986aa9ba729243d647d18fa230ea6e8c3750e2d21ee4ba887a9b9f1c245704dc9820227ca6e3ca17037213b677c84ed1df52b8e74a8b451d123a7457149bb939226ea6dec5a714812a3e3da8a8e8e071c0c3788778860737841818de29b7732046dcca5f148136d60c785709b6711f41184db1838606ea6d7c19b15a936b64c78c22809700d402544e99df213a477d4ac5917e2a3a060cac500b2030451e4d55938206ea661c9c914ba28f2660c5511d9d207e40f85389627272452f8c8495ab1b7457985cc8e87)))) (q (q (ReplayFast.packedGroup 6 0xa5272ec8871cba15cc5a44e5d9cb62d2c3b58b431cae2cea721c66d1c8618fc6914e27929637747134445968606c42224db9939236e272dc1e50afa19b4397863f0c69027e04f85cc92670c8c4994ce992ba33a26b6c7f91ad91de65a587750ef209b43804e5980ba06d20f9c6d703e5395e4ae88d31949395605c82d69ca711ec1fd4e518dce0b7a727c0bb1c5937762268ddc9c9b151442c42dd889a114c16e4e4b878a11342254e49878a1e42723cc470475265650d8ce303750c061b3899485bb0c0416e4ddd878611220b7cb3b0fbe25140b78ddc9c8b1f4c5a14ddd967625146ee4e438ae62d22720cb4b118e100a130c6fd1c81061e13081869c830f3c1694ca5928a329271fc11d167538f61be8b4298f32d2c4698c789c772d240d888009a4707946914e3983c206d402e84289a471ccc31a4c7b849e06e2633c0e118cd0e9e1be83a6888701542214c6781a61e42431cb4b118e31ea34bce870d2e3a8c6c488451de2215c4318d22922f319c5a5419f831a067c48b4e3783720e4c02a844a9c6b0df42144a5196923dc42618a5083e307c45ab41e183d2078204bc097014a2e2a499c1b305090c0618082fd037106960d282e284df09bc4994c1194622b740764c0996921bbc60847d5834e20023e1c7c30faa30245a14e3399022902718c06100be1d72717c0bb173538b65a186f11c5706c416b4b3596861bc459a4a318de628c46b74b7f96921bbc5bf4e299692069c301821a9c4f2f143264deb80aa16ea5e2c05508a62f120f0c1e10369271e2a9852093831fe46bf48479d262d1442a88471d523aac4e38ea113821c9c5f388e79bd60d2a22fc8e703690bee22f82fa9b4f1c9c6d347938f260bd2712c2f70f1d388e59e83751ac538864e889d5043a15ea70fc9d113aa1b5610e86d49c372b6454f4e159d6e215a702c7a10ea21172701cb4b0aea1bbc2174dfd88ba1d143a887a089e31cbc4e98b4a87f70fec3d1406b80d61332003cefb09e2001a6facb451d2a11541c44093812606d26f9c7eb11293746320819b0db2175a1aec0b90fb90c9e1ae83269b7724fc1ac4db58dea0e7435b49258f16249410f456f8ff215ba1c6cf03071931a61b78c689b67328c1c64a3394661a726d7ca6d1d41075e0eb8db4947b342c2d18d088a131f8451e436b84d614221a9c35306d536ae25d8a26868309ac1a48c4f0681142623585088bf72bcc2fd4d8b8dde362c1cf4c01980237fa43dca7910f536a610986de9b4f3a846d2ceb71b11366623e8d98962f073458b4d9b917633c26ccc6ef0d551d960e6876499f307346e843559b6e36fc382835495c33bcc78347d1817a2dc20f7cf8303dd11766db86890f42363436443198ca6107217cc2e508ba0c6216ec2f905ee2c02058c02101620b72182c7e50fa10bee6f08de3060a0bea43fc5431eee130c7c2887f15c132b663085fa97ef313c59e8b1316752dfe009800f16fd245e00b80131959219e00a800d19f104764a289168237046408e8bf6822b045408d48418af2099c433436390820d8a143c28706c5210e420884289730a1c421435d89720d721a9c4b906a5215e6d288569b2b369476f4d899b4a3b72185c30b1b5107d60fa8da8869738141a54d6f9b36369a37fc6ff169135161f58d448cb304d432c4c5b950e316a13dc27b168535061368d409ac737cc59e45498a922d2a311c6231675272e4e98dac90f7272c43d42eb85d62d2221ec5750879323e08a8c8e9abb138437e84670aa602d41e784d897a704645e943a1822a0e8264acc951695047e08e811e97e3008400e8bf09207240c5a3427984da09e2483c57303a2190454948158b22241a3dbc9d50f6d16162c28814958b1ecc5624cd18caa334253ec57714f9121e2438b48964f2c9c5a04c8999122cf245bc469116d115e22b867c9947328c51541d9810a35ba019c1d90065356602880029aab1b1c35641cf87ee073a296c09b0a5911960218464812702ac0494b5b839a33fa364cb5b0d91073e0e78d949a57028406d4d238ace3c1c6fe4d21931e2a7a674c8bb126d338616b807505bd2dee6f5878a88af2dec670431988ae16ea10fc21f06312e3e5c78b3a98ff297c51d4c6986923482615c7e70fd606da5a9c6c50fb11e9e52e8c2a8ecb0d24135833c8eb31f243d346458b2a1c12274ca490fc236ea13ec32106560b5a003c4e9000e191213dc6ef08fa2cf466583cd0aae02f43ac827b04fa1da43b28b5298332d2c12d8c7497772f741c84b99915215a25bdc9251bd52d465a580ef10d1041e08384d695ff2c8c539475f878e1c72354c3cf1be914e668581651a1107be0f786a909721d7c1ae8539064d046e08d8e1a950f17545cc85ce806703dc0194a439486295c51f434186ea0d024e1c1cb1ab124963a88dcc91a3010c6b1481583962492407c37d02851cde5a582770e6218ea36ac98f018d19ee2a18f7685eb018417a4615868a0d022efcea913863aaa2ecce7f168a3a5422a87ce8ba33aa475589c71aa905a60b487ac8a8f36ac40a8b7a887b1cc467443899d3a38721c2c9f306810d5633e85931bd50c76623896685ff2d2c2ba82d59aba2d2a144cb4b0dde36ca0eac2ff0f1d03be54084ab151e096a062ce030695030e5a48b3f197e030c1c280c50ba207542a38bbb033603940778b4903aa2d043398b451846) (q (ReplayFast.packedGroup 6 0x37764ef8c9b13a63a0c5a34d9b9c6a2d022cbc597168109863398260833f37745a2400f801e067a5e2cbc516890dae1b58b4a9b3336645a54c1792ba366a5fbc95517ed2aee65f8aba8a772d2c29d86aa959f2d2c3be8c170ee9273e1f48eb2906727a45674581864620ca0c3c581030d0c164e783048237279c08d4eff8a5222e2740c0a11779354e00e80191495352e011801f1495024628d809104be354a5bccb41039a2bea3e8c32312ba0b5a2fdcb47076a13745be4091812214745a0825f07d62d145a487d1017617ea3e8c8411645196e4f489828bf71d4c5a389cb1675136636e8af70cb62d1c5f08d4a81230fc412f8b410a36144c28e8b3d017a3c1428e850b16823bfc1f58b4507e20fdc12f851b0a26266c2fd8e811e0202442c88efd0b7502465a08b3d017a2d247808eff03622ecc26c8b41167a0df405e844503621f4478080811dfe222c443888d167e111c6ad86b5036a06fc10e8b79023e02445d38b210dba15d46da4091967a133431b87490122179c2da44d993f613642dd4f059a1a082c5a6879916921bf414c8e989d031bf45a445fb8bf61bf45a445fb94ee2d245a08b3d06fa02f477f84451d32234c2dd8023078e18dc74085fb168d13665a483c70f22039c26c4f01967a02f474c8b489bf337e459e4bbb9ebe2eea740cb3d1dfe02f41f08e80880f32fc5a486fd080d1f463e88b3c9dff2cf41be8ef29dfb2d2437e85aa9df72d041b78ec89df31bfc37a8d6096f30f444c28b7916913bde38887769deb112401b843e9de72cf405e8cb49dd73af45a148bd833622f2774c0431dd135d653b8d749daf30fc0dc48bd8ca61c2a102c205167d1ed631f825283e70d340f946859dae2d1a28fce6916950fee1fd8a2f0f6a3bac07d8b3d131e2d1428b851f0d0a25540e088bd159e32021fdcb431dd6263c5a283fb076225540d58b4087f7145c5a081ab07f62552777c19905851a161e486849dd7040407f894116913ba622989229dcf3b9c5a24d1395da344a773c6a9079e1122697c3930871293e11d8ec91a5d1ed6527895503822cec05485170a0a3b8c3da8c8088732d1421c8b750891293e7738517149e2d22773c98f1689293e2bb899b0762293a4a9c9530efd3b8e5a383bb0b35318e12d8b49037a318a6e7cf831f6e373a543cb490bf22e8c2fa44b3896612d416c48b391661862295c52b0a46311a1dcc3b9150d0b9e17381c89ba315cc0dc85c507723742770c99304051f2659e861703761f243a64edf967e251462f87809dbb17145ce4ed7875e124a76ac05507bd1ac65a083750d612d9e59f894f16cd3b4e59e855b00be2e02766c0a1057d095e0dc88a904ae089a765c77d0d0e1b7469c4473968e1b2c239849286db0db40ad83989d9308ec01882849d8f1fe4531812c9d8b2e9411a4ec38142138424b4ebd9d7a2d2a1d4c3cd07513b065a2867300be2f2c66a4d8794ee361a12ecc910566097459e42e185c22d0a75fcb4b13be3af663c8c1b16413aee256897b16913ad664d89d316f93a963ef8ea50f0e1b02752cea5101a279c3f8487f9f6e21fa759c3cb07511cde5a5847d0e6d14264cd83ed0a122d12160c39305ba02841604eb18dba1b2c3be4ad78d660f4c3d480a915ae124a0d5c25f03be064c0d54dfd8a6a155c51c4cdb99b617ba468c45311a128ce6fe8a330f412b3e46b8ace9d5f10a411d8031119d396e5a48e5b037110b60dc83b708593ab622b8dfe8fab2d240dc85c50fa93a9e7828c429d4b20344da44618c0a16a222cc3b5084d069617381a485f30b9c17c4091968206e4454809117150be617482f908b211840dc4b73968a0b6c0dc8393078a2dca74fc1b501362ef25e3c9d319091b0e40c8b4707c22ef424d86c3178d3a6e5a088a90372069c5c54e9983620df41714e97915208ea748c063111622342234e8f811a0f82746c9d30ed93a2e5a384e109a6125a44acaf5112a2b922c4cb490482091445483c70b113a1668e86129cbb39745a54bcb97961102723cb4b0dde22b43ed44d380fe01c42694083810601cc2694d4999023522637c1b507de2d346374ddb968207347234bbd968e2ef424a4c118dda2d046be8d85182128066df8b311bb62802741c01f003202cc1f084d280ef01c403b849487af2cec3df8a4907ad31fe3f08c7e8e3b11a41e6871c9d031bf426c4e7d968a0f3c2a98cd5017227da73dc5c70fe139e62a98e77879e341273acb3d01661f7404181448b132da42d4445786361bb46c280ed1b820d8422b821e85d72d241e6858905d539ce5a589d30ee91dc646287709ce32d0411d85f7115139be5588aa09cdb2cf42ad80fb19f5001e0038ef8924b1a2449246c99b9a1b22407cb3d016e203a63dcb4b088e1dd2525cd8f1b222d045258c7a906702fc41981429cd7022c04c8b8a9cd3234c3bd4e67892a11bc24a8491186213fc51b48a588ce2292554c37b1551165e12280550b2d39965a489410b51398e390872b16a907c638881f09b1b2cf42e2891300a20db40b0828a90ff3dc443f8b48843f0c6c3768d8501da1b7c2ca83551b6e1a2410f8d8d0f15014e00c801b003a014a730ca510e110a561f682949cbb1bc42174e5b8b8a0f142fc4e438aa6015402e829f16d10a5672d8b4b1c86274c14a876d16750a565a48e5d167a017c14a4e5f8332180c2e742958ac2) (ReplayFast.packedGroup 6 0x2d040d88e7b150627ea3f8cb3f0ca63a443f88b4111b22cfc3298b4911be2a0c4fd8ac5048a2862562cb49168e0eec1f084fd093624fc67486dd1a063cd23f8c4470fe2066c0d04aa591be22c41f08a198086259a4ffc329066626da4b2cb5316951f665a0824512ce00b42b447b7982e35e23acc6c507b1068e31f8acc831b06340d141918b4e291451c408d83222cf45a4808d168e22dc62788411681165607e85950eab30bc50d8e0114951cf631f8a928e2f365c0d68b408cdb2cfc6cb81ad1681175e32a863f1549108e01f8422832302345a38333065206445a586c50fb1115e36e86c5159d06465a0808d0322115c5a383bb01fe0404619845f1691115e59d8b45168e018c7488d0f14c627a44f3866d15063a942eb84568cdb2d1403189e713d2326c6878b4707762ecc20e80270092115c0e08b49075206d40338ee28baf2cfc02488a28323064459d45178a3232021fdc63f0cda18d21d9c9df18fd0b2e53e895483230fec1658b41065202345a383b312aa06444028b488a0b0eec38c43b38766394a24fcb4708ce2592165c3fb011a0cbc194831f0ff60c545a48653168e0eec21082cb023a127a165c2cb09fa24fc674849e89fb194c1dd8ce70db213f2165c653168e2234498888b1d222d0422388df0a2e096c28282ca8a2f2d04339888d1116111c7488b4707763b0c28b8bdb0a0a0b2a28bcb47192228d451b853510320f3c58f8bd515fa01c454c450590662b140548ce689fb066c05085c50bad127e5a1876b16810fee59f811d16821dac5a142cb968619cc0d88261178a35da046c32906662cec197808d063e0c541658b3d0e2e0fec5a280f301ee2d0462a884116910fee74689b6877f18fc30d8634875b212450c875885970ca404682cb0666145c4ff86ef16910b2e19982cb011a2cec19487fb062a3cc45248b45075a3cc45a2876b16810eb65a1895d075a04d4363819b136e0af45f289d300ce26647098d490ca62d7c0e08c54826b2cec524893f171e33a43db8135111635221d6c887167625141ac89b71e762f92165cb3f16820b2c5a2833306522cec4db811d0ed62d0a165cb41066602341948b3f16761b1c16581ab168604743ec42cb9e62040459f83290666023459d83d50d5a04746da8b4285930eb41df420780862ffa0d0c7870092081a046cb4b16760cbc194831f0ff60c5452489d31e6e2cfc0cd84fd167a3ce41fd8b45181e368c08080ff0a0a145c04688d3124e231c5a18ee90f46127c0da80a91b2e06843aa82c9059618dc326408d96961fec59d8a4913a6368c28b80ff020213f459e8f3907f62d1479b832f06520c546c08b3f0336194c3d18207169e06d40248d97171e02345a486330e7a06e436e8a031cf1368e3fd8b4b13a613f459e8b3b1e6e2cfc0cd8a49065e0ca418f831517ca3cec4cc8d810ca6081c5a78049171e2d24319873d0c9603bc6d144fd96762d2c4e98a4901f63a3427e853516822d145a488411d820f2c6274f3796962cec79b8b3d01f63a345a08f0d16913cee46d88d919013cde5a583fb1e6e2d121fdc9d31676292474683fb0add3ce659d8a4914be2c4c1fd8a409e6f2cec5a5811d16861dac5a042a392b20a8a79acb4303621992799c9cf03693cc64c78ec6834306340d04f2f9332080a6a7c64707da353a727ce4f16853cb61dd88d093fb27f45a44f2b93363c32794cb470dba0eec54c42f39a3a0bca757ca8d0f6107865a08b49036219a417580b503c23aba6cdcb4103d201646cd4697968e3b442a8869696eb2d044588b7498ab31540da839d0f470ec43d143d98dde0f62793cb4916820f34203453f8dde14fa0eec1dd07f229ca102cb3f06920812792c1ad090d35460528d508f971f2c50c8a1096eb2d0411d8b75047937ee6168e951cfe351a039c07301020b626d8ca1b1b62292a619c84116911ade4698c3286270c4c35b4c0b93ce27a4223837b181534364cb89991bf51e6644381f71a1a2d02086c1f7110e2d041b7833e821329dc3cc40c9819204240868b549e470f1c26e84d09e43293c0d381b89e3f1bfc588853a9e3b1bbc2358ac69e3711ac3ba4f19967a02e465a479995ea2b3a055c09501561e621dcc48b07713c5e55b8ab912193c5636d83c71569348e1fa8d228cd715943b0438586920e1232ec65d0cd62d52789c5bb1d313c4636e86930ef93c365a28561079e3352722c931159d2bf657e81b89ae7352c22d475d967a0c8c1b78e450eb926464c887871ae6080a5cbcb9705ad34ae05a8d2a8d0f2d2c53b868690f7263443d43b9837217141dc4f0b969615f439782d4934b0d244d24be38dfa2f8a144cb4b0b0e1cb41444f0580920f4a780c3f911713b36233852b12c93b0e36e86c518f53ace02681b49d5b2d2c5948c749cf72d24191895d04763b2439c88ce9cd72d0c010801904be192a734c6d91d99360e00f80191936274c6c18b9a9c4f33bc5e08e5e9aab35545a54d9d8b26247c5a14d91893620642948d9d16752eb604b8e6b0b950c2e2ab8d0084430c2c6c781f5044235a46b38bad1b210b4602482d0924b389c5a244d59696135c26a86ff1cd22d0a10fc925043d05be0b78b3e9c7338e45a0445f853e117a1a0c1cd068113a64e484e8994f234c6534a6b84ca29aa22bc21d1cf50d5e1ab84569d070d5c7564d8b9b162d2a71acec3168d))) (q (q (ReplayFast.packedGroup 6 0x38b416b86ff0ef5110e61b8b4288272d141e58cd4872f0e5c5a04409928a221c1ac43ad9682017c5a081ad072f19cc142439187362fca1aacb45072619cc2218afc865f008c00f8b3f032a22a470543298f7a0eb218fce0b048a2cfa0ecc1d90f210c7632a8ab112090c565578949149a2bb43bf42f3967a213c52d8772857b018465f8284821328e460a8a3680df25fc59e4069876a2dba02bc1091695009e02b8027169615d45a44067988e083a013c0690ff6009c03780ff00ce03cc59d8b3d13be297c5898a3b10323b8a013c057004e04044a08b48804f015c179806913be015c3fd8a5f192228ec40c806310362d1401385791691009e02b806913be266c15e8591065e0ca418f831517ee06d459d8b470052009c40a83bb1172248c20e8b3f0b32221c0368cd107be24cc64f88810a2d0bce59e80f712822d2215ec577169101a602b806912622d242b985750aee15e45a58c4f12aa236446d8b3d190215ec65f82f300d2015c5a485751696231c2bb8579189e2cf43fd895511b2249c037806705790bce4a0802b037a00a40db8447195220b45ca85ac857b2cec0df8cd919022d1c77186d910ce150459f86431472111c647878710521ea2159c19b169d0a865a283eb1a5d034637f868c80d301a4080805701fe25045a440cf949e2402034c05700d22cf407b80f312822d22034c05700d22d2c2ba8b4880db221c6524069863e0cbc02b8b49167601b459f85790b221fec18a865300d2266c0158be5168e033c0468b4080d32d045a48315065e015c18f8b3b00da03445a283cf167e15d419487fb0ce60a844cc8069065e015c18f8b3b00da2d7a034c941037e01a40338bdb088a305c673819b168e0af44e9825c85432cfc2c88be5168e02340678941005222e4416818884bb1b745a841898a8228e2068cb3f0b223cc46878b4711722d0404680cf128101b65a48591023a221c5a18b410dfa06c40368cb312822d14014898f13f60a12015c0d1005606d20b8ccbf1809023659f86530119033e5a3806f00d2019c2658bbd1a1e2fbc5a286ff173502365528b3e810f2d1c1f08bbc80af147459e80fb011a266c19983290ff60d545a386d900ae0c543fd8329065e0ccc046899b0a3a2cf407d82f306aa2d1c5a48b3b19ba03cc67a8e7f063e0e5c5a58b49168e17c41dd802b13361fec18e8b4b16922d1c1dd802b13361fec043871717060fbc0da83ab168a033c6c382b30b9a07ec5a085690272014409d8c8a810f2d2c46387fb1232221c5a4893f1336021c1f683ab0c4e2d140e087130a6215c44c8895712be06746548447168208ec52b8a37149a05c445a8aad0f0505c61c88b4a810f359c5a587fb1f6e2d242618f71168e0eec787821313363e346c38f5f0b9a175404f8601168235f436f8595010e19cc5d085db168a0acc4bd8751031202f415082e2810f35f45a08b490c022d2c46387fb1232221c7b88b4707763c3c4cd8171081218047db8b4b09862d1c1dd8f0f0426266c3fd8b411afa1b7c2ca81710ea2021c5a088c70ff6246444381b111ee3bec38a82850b8a2d1409d825d1a76264464d898304b5021e0c482b304ba2d1404383ee8813102478f8cf688131d4410986df0b2a2d2c4638fb71692130c7b881890ed623e447981b1168a1dec4408991088d0c7659f866d17060fbc0da8b4505662d043ec83e10d161c7429b84110dca1bdc18e439799561d620c4c2130dda07d45188dc51b82094433e834b0e4e372c005883b10862d1c77286970f160ad473384e107c2292c29c874482e325ec5a040578ff60ca4199808d1336147459e80fb05e60d545a38b49167624fc18f8bcf0ca62cfc32a888715422a8c02b819d162a1e0c0bf8171127e25944638ad915a2096c48c87b30ee2238c1d18b4111d22cd20b8cb4b118e2a0c12d8919088e16740c48171148a29341c88b4080af1fec199808d0056147459e80fb0652266c1aa8b470db22d241cb87fb0666023428e8b3d167603ec179831506520cbc4cd8355168e194c5e78655167e221c5508aa3197e1b64207840b08262d242f883bb127e0c7c6c38a830b9e180c02b8b4701e600ac1978329063e102429a8b4701e600ac199832f063e1c4c2f085e307de06d41118b45019e297424d8b69168209340178d58881315c40da80cf09363b241f040578b4a28d46548c9b0f0e126c30c896907c2015c5a0439796961ab41cb880516810e4675d8ef686ab1adc59d42f3862a1fec194832f06660234015851d167a03ec4cd8b3b0d6e2d1c4db86d907763b4467a82130dda07d40058db71b8620ec7878cdd01e639fc18f8b490f6e2d1474982b31dca15443f881b50756033c7c68759168235f46088fb712f636fc500884309fa361c7af88bd1cbe359c36f859506aa1c141a588470e4e151475088590ace0e445ee8c731e0e3bc46c48eb71d523aac20482f289fb2cfc3ec84fc8fe321045a047b787de21045a046b794922f9451b89d71aa91476046899b13fe1fec28e83eb065e0ca418f831516922cec5f28b470d6e04745a1876b16811ade59f866d0ca60fbc037806900ce339c3db8b410fb2222c44688df191a32a228ecb45011a14744cd89ff1d8e298c3fd8a39103226d44f38c9b0fe60cbc194831f062a2cec3f88b49136a279c3fd8a630fe6250c4a286b71d4a2d0c46c86fd126e) (ReplayFast.packedGroup 6 0x2bf441d87bd050d1476235851c994b36445a34c559e6a2d2202dcc8d00b5301e75c8d8897a33ae46ca48579d72215a536ceb71b292116536884496a729b475147278e4e21121a5cded06952cd66f68dfe844308846e2400b8442002a0fac1f51b852bf60fa8dc48e0b07d400540fd81fa1c123a0c0fd0e811bce07e8dc086370c6c37946ed86361bb2109c2130de526463f58990957f19d45e84385839a0e12049c76901251fc63f881b681b303645a147f58fea2d1a0f0c0bb03c12aee57e8b4493133c845a047d996a62d2a0d7c989035d1e363ec8b3e8723005c1c8473d8ae61cf21abc3ef18a9087e1ab821e89f72cd45a1416d82fe05b455d878d09f62afa10bc26b042d18a63148b4a8f472bdc794475987d21e8a335c46b0eb1189e23e86268bc729dc2f1437986f219aa3aec3750eb929ae2ba8a6a8d6b277c6c1456d9aea2d2a0e5c1cb0d6914b607a852c869f15b459e41ed980e2d2a025c0f707f207b4025401388fe004a0a0c061064605041a74a5593b629525c7cb8f168104fe19180bf027e1dba2f0c3c30bc1254e5598a4d12a5003e0ef800e993f2d141f58292991f0cc45f74c1393ca304a4b2c83b12c90a1e062828692cb25941434c8b8b2229dc31949939326322a07cc3f701f1323610986ec913b29dc44e4c8b8f2e323a488c1b119651ef65a18dcb0ea21ef2194c911065131fe5a589d314aa101466c4c6f894a2c821e4c4690791314637e8b489897069c71b4bbb96922d1440d8e7c8d930354633841a89430d2425046b5835a1ad2344c6890d9126fe7af885b0ace26fc5dd452d88ea14b2624cb3d0ab6203a364ce050d91203e59e805f101d30de03d8b708e8f30bc29c87470d39253602c82848df32d1c23385fa815b0254056847504ea3142111c6f904451f064a687c0966b2d041b7827703ca2cd2619cb410ce606c45f7837d00be3b12613c47d07b124e66eb8b4a8eff22ec49c877e98432d2c12d8402982b09245a045479bea151c70e4c1185d21384695421784da097c55e8b42842b085c10a814281270a7c0494b89967a02cc0418b70807300e45c44bff984e326c5a54bf996961b1c2ba82651cb92fde4c78c2708d6312c52047fd8ffa1fb419a466f8cde088a5f9c7a11aa6338c70345cd876217325f7cb4100be19cc4804bdb8ce60a4a5e8c67f1542266c1494bcf9696279475e4ba196961b1c7014a8f836a00ec6374a5591ae2a3a2ccca550b31166e5a3809b0b350e161ba83848f5f00fc01687ae972b13dc27a8c468e5b0fd4396863487f70fb40f283fa8eb7161c3978b7e80270054009875a971f0744011801f003619a474d4b8796761fb45c741af93ea06bc0da4b7f84d614fa5a9cb1109561dea5a7cbf90c792cd65a08b43169219a406c485f9a163424617885f0c212c7665f806113660a4a3ffca8315022a6c3ff491d967a155c0a442ed923a0bb45a14ad18fce37ca29fc46b0a7d2b365a0805f17a12b1665f8669018d2a963298b470776347c2948eff07363a12543cb4b139a218a273c0b309ce053c267815d0dca2d52518cb3f1562089a515c1cf036928662a085291afd27fe762828489333a545a2845510a902161db81b880fb021403e849885272d142a9829293c30734542465f9502096c541865e936f1bfc5888e54930307342184629961218a24bfca770cfd0956399825488272d142ad841292e71c441ed49698d2206d24b2ca0101891db639984f10ed9252659d87ed1169249637f86990ef518565a2855312490da61b486148a130fd4284492f94c61fca0cacb3f032a0274161492788ce1fd61f08e81037101e603c8b3e873f005c0088b4b0b1a0e7a106cb690bf103665a08b4901121fd406c820c91bb194c4438b3e90a72d241e28601150d11e65a3847911b909be2c7826e83ab09040ca81d4908b21144298d5f1d4124363778d2c8dbf0c6c36f439783620e5a3d4c7a9168d24065a081b1170d037e4e48c2081a7034c06f84d691f7361407648e99332323a0c6c5790319238e4af890c919f3b24467823a8e8b2d1401080230e891786011801d0bc122d66e98b3a910324bc51a481b969219cc5bf450f96961bbc2ba850e83470fb40d147f1930225cc66447db9492330a3decdd91bdd1ede77a8b688f532d2c377846b0fb51e2e29c8e068a67187c7374029968a0f3c3778d07005110fe5a5846b0a6500ae7468f2b17c900a62c788ad005600a421f45e98d623a6a2f2c5e50bd20a123bfc957126d1dce3568b3c8ee3250c72b474d99c636c2317cb3f048a010c31747458aa60a8238bc7bf10451c5673f8c431d0e37d4515451d8d960cbc18e86c288df2d2c6cc851d0dde2d1c3558a4908de28ea389cc77005210a235bc99b131e3c32356c93f194e1a5e3d988328d1b0e4c225413b827204ec5ea468b93a6312233ec12d149226640a68a3a8c4f11bc23586268cdb02d44544627990a2d1a2f1cab10a4d134e5a383e10372134c5de45e187c20ed470b45ad93a616b22edc5fb1bcd175659e834f0e9a02fc3e845ad949228ea2ccca451475165658e8d028a7f1bbc4f0453b8a7e2d2a28ecb4b0dde14ea151c9390545039e0738e3687930f2447d4517968e119c29485fa895f2754547420d968606c47648b351c5a01d479040a380c212ba03cc043048a01e204ec09d0146083227ecb430362)) (q (ReplayFast.packedGroup 6 0x1fb406988270ecd034e263893f0a7a1efc19180d3129204ac3f68a4902120bd43cf837305a2224c0ab8b3d07e214f43f6864701ba2d2c7208be5169216443348d2287e307345a48dfd15422a8c6bd8591057a26bc0d68a391482140c0e789d31b1503760e8872f0646009c4d240d38a7a1fb452480d3104e1d9a069c1cd0a7a29243f68323127e0184263874b167a03743f6853d1492042419180611bfa1e4c06983f707d60fc46b18b45036a07040a2812b02ae0bd40a6879f14820dcc4d782d111262a8a069c1cd0a7a034c5a447938f261cc44538b3c8f2714f40e680d316911d2e5a584031ac2274c5a485910dfe29042b485ab0e9622a2263cb3d0d6e2d220abc12b113e1e4a0a2ca49170d03760e8832300c203744ae8b4308522d22084c15902ae1c5a06ec10913362cf4323893f0a7a1efc6d887ed0646018406e8109167a15844c78b4481bb131c120814501b9131e1918061098e263c5a2414581662dbc0a2410982122d223a5cb3d01661d2c5b7cc3f07ad042629e8a49167a1fb46fe864703a224fc3df8db1064601842b48d7b171e034c1fa80dd137639d2069ca49167a1fb46fe8be5025a28dc0848b4b167a0c8c03085690dde39d46bd8245048222a44d78637078e034c05c8b69020e2dbc6c88e1f1c42194c5ce4db1809225226c8cb27075514f65a3853d08d62ffc5a4856d0ca60eec68c4d7b968a0f3c760453d968e36442948db100c214f46bd898f168a266c191895d167a158470488a9004e2e026bdc53d131e2d146d88ba5064601845a18397169114f66c88b470a7a14dc6d885410fda042451c8535106a2cf46bd8b489b4f055c3c94d7b848209146bd8d2493473a4c6d3499d933a268c51c4db1864601840e6856916911f5e5a586ef0b0e1f5a1e9c15707a5368e5a383bb0d8a126a6a6c3451a991e4e3c982d09b2f2d141e785611d81365603c8e8e898f0744263438b87160bd26c8c06106462d245a38d8307762df26c4cb4707761b142494d839682073445885689af302fc4f548d18b0201645a0464d8dfe16f432644218842140446840b1968600640584d778a6a155c3454d758b22187432a867e88f711ec5a44d738e821e8473f87cf1ae60c3a46ec63f0caa23745504d6f96860df471541058b8a0412411c7e9128a1e1c4114d5f93a62b926acc5931a6935566db8d2a83d307a45a04d3d99de34e21d3c3a716851eb624d8495167602a42a0893f0f5934c65a485750b55142e4cd85350a1628d2280c99b1032140451b4ceb8f7a36dc5004717927e1c5a582cb3d06ea33aa3d4c6dd160a2bd43d44d2f8e6227fa0c6c18d0b5606e265dc6df1c1e1e847498b450f9e217c1874cb983ca2a4a3a9c0b90ea50cd6191895d0669328e1808338980f0fe40f4873c975f0e741ec4bab87561cf2189c6c506251aae4eb89d30d552c862368d30921319cc68f46fb92122d2a19fc33f17560cea1bcc6fb06f10b4e33482d2963f19cc02f855b1c952af60da839b19710b865a18de505c126867728ca290af1bbc73b45d18ba211545a247c59696278c590470b9c2a1cdc42b4193836a25040c9870a8f87369460387379abe3a722fac03f005a08d22a6ceab08aa26845a244e78ff23242159cb3f06920aca267cb3d017a09c225fcb4b0dea1cda25ecb490dfa24445a0444f968a113c2a6844888ff274c5ff853a80632d040f28afb0062246a23dccbf16820df40d880510f3510d63e289330f85104e0fb8900802f2d1400b801513ee104a11fcb331b920ce2082c573173903ae434877504da25ea022cb43017a25ec5d78b18806b2d2423d847f086a2d3407d83750672011421a8673079e11fc02f85610a22112c65981a700690116022847b08fe10d45a680fb06ea19cc1e78467168e017c2b086ff0dee1b9425e814f06722b7c288826d089610c4075845118d9011621a86730b22291c2678cb300be10d41ba856101f612f40a784bf0dee1644339847b08fe2d341e7823f0bea041406580450b8a139c3908338899f19cc1e7847f00be15840d6803513ee112a21acb3b086a11f424084cf08fa2d2c2338b47090211fc23d859104321dac25e8b431cda03bc0de88410369133e5a58b1f196510d623f81ad13ee0f3c02f86730ac2112c23d81ad0ed20a7c0d88b43034e11f45a5837503c629cc1c98b3f1c7e2e0201ac1ad053e11ec3b489f718e200d41ba81bd08fa2d2c24081b1168619cc1e7805f0ac2133c0d6829f03c60dd423d876900be158436e8a850e561c841c98451089e0b74059814f008e056c73189130869133e434859104b62a0446b8d3d1cb62af405984cf008e053a18dc31b1ade35f436f49ff81f60dd419a45b18b6210b23cdc9ff16810f461e8879a84132cfc329820881af32ec06b87909a5b29d40da4d2b8c8a34d459a85d38b26174a68fcb4100be0dd41194d07967a33cc58d86e299d303b456e821299cf383c56e874099ab07346344cc7968a0f3c663475f91521d7c272c8a909ca13ac6234b8b968209345c54acd96820dd4566454996961bbc2a44cd195fa2cc2664c39d1741330e29a8a5d12190ae602f82b89953093411d83df034e01441f04c3b8fce30ea2e9cdcb1c1d173e2e98bc10b9d30565a18dcd0b263754473491192222d22109c2131ade35f46d449658de6384460a8d66906f20dc4b242878e0a) (ReplayFast.packedGroup 6 0x2642b48e750b110b1e5a282c716922d1c135866a8cbb27743d3462186de2d241fb80611b76079c1cb412b87ee1fb45a1827716921bc42ba8621168e292409586ab146e1adc59e4621969215d413b86f108d6228230dcbdb168918162238a368b0b2cf41ba8027026504ae206812a8b0701840d982388afb2cf41be8a048a7b1bcc56e8e10885f3234668842f0492359c3798c148a2702cc61b44ff90be3872263cb3d01f635e2211c04f084512fe3f6840d17bd118e5a38da31e5a0f82163c3f7081a04ac16380d3028904ae3f6867d149220a441887170e7e04ac6a442c7804e0fdc20687ed0cfa29243df80611ad624645a188c506de0b1c6a48829104511862c2835700222a3a217ce111829105e13b8b3f039a009c36285850dea11ac31d842f062e160c0468e2f151d1036461888b1b750fde495803c877334741dc43f1931e118a1efc25b18dd0f6e7148e5a87a7019427e43a984a63b721d2c2f519b90e261dd86c51a390dce1f58aa48633286c34e407b9d0e01ea17ace110eaa1bca0acc15907a50b565a282d196921bf448841f181a21c8a0b1cb3d0b8a058c6c641679d260e220aacb3d0aae02f44bc40dd8ad2091448640d38256369a03dcb530f8500f603d898f168a03744ae81f100f6263c5a280d3167e0184191815501ba25745a1882f106a209c3f68887132e266c32d825b036e070420681b3007a34345a382d103c60c94590816716910b461cb8b4883e32d2c5a186f51221059e5a183a9088a02ec5a6403d8fda232431383a5004e1fb449f835703c631c401e83d71e0a15040548d8881bb2cf435b8b48807b00f43ca407b81a62cfc3f6832300f62d2c0b380dd12ba20bc32d837281bb35f400580d31ace33d41098221107636a459e8b3f0fda03745a3807b1696059c6c383bb004e3e344438fb70aa23b44191806116920b445ff89df1dca0b5419881e3064a077c4bd875106322d2459e80d3167e0b54192897b12be255c0f1807b169601840b382d117fe03745a383bb004e221c1918541149a29140f88a45149a15044af89571692034c59f80dd168e01ec5a581670776221c2b08b4505021c4425688e307b616445be84e305ea29920f8c1431af602e41408b4d128212b447183cd16fa138c084846103e10c666fe8a0502862e046bd8dcb0f7a02e45a6894108be273c7878a39133a3a4c4d78eab0c4239fc42188550a8a26fc6d28d4711ce37547088d5306310dce5a18b490dfa06c44888b450cbe301415e81e3064a111405d8b4d12823c9a18cc6d91a790bd630281f085ab01ec5a5806101a62cfc3f6816716920b444ef89e713d22ffc6c38027064604cc59e80dd168e0eec443802f05ea018449f80d3167e01ec5a581671b0e009c1918133169215a401782d113d22ffc59e80dd168e0eec4438541149a291418c8133169200bc59e83bb140a240465f857b05a90c665a1895712be0c645a483bb169615845a28281095a1c443be859105a90c662c08b811af6171414084ad0e22238c3be84350b22096c338812b18b62df4369824c85eb37f40a18b811af602e417a85910bca27ec1198d2485eb0bd446e8a7f04b60af44d781bd035a117c51c42f586462d2401785c507762e7216aceb509c2171453242d1967a2d2c01388870fda0c8c04c8a051af62d0c4ab895f05020a445208a570e1a1c444a94291949a29143864281956e2ab45514167864601840f2816712ba2d0c2148b4882cf01ec06e8b470646018401381330c7e0eec59e8b4b0fda07945a48573198e2c943348b27005e08cc69183e108c6059c5ff8eb50a8237f40a18b811a4a02e42e281b9179236440da83e7082e2fb20b3cb49167a02642b68b811a7206e436e8a030b55026629a855717f501ee06e8b4701a62cfc3f6832300c211ac44380990e621cbc199872506561c6c198807b12ba20d45a18c57147215046d1824d07be32fc2bd8e1b0c0d01ee191813316922d1c1dd86c508d6143c2b48d87049a01ec6528ad911b902660698b3f0fda03745a3832300c20264030832301ba2d1c0f2846b0d8a2d2439e83d90502364204cc099119219ac5a44099967e2d1c01380991b0e143c5a4409982662cf459f8887013101ee5a383bb0d8a11ac68b8569005e180403d4099968e0eec362846b127e2d2437785750a1e0f6469883250ad200bc03d85a913da316c2e78681079e0c4c024809911ba03e456c8bfb19862d1203dc6031aa201ec043415787ea14a44534109895212c40a140dd8fda292406e895d106a2d0c0968a4113a612fa06ec7ed14921efc1918061167a37f4168832301a62cfc06e87ed1956292459e8dfd00c2009c0a185810522059c084873106562f945d08b48821302e43f6810902ae2d340728b4882af0514024812b0fda32ac524810902ae274c12d8bbb148226bc602415781f2055c5a442d19696009c0a18145091204ac61041678aea2d220abc6ef01ca24e2084cbe505a9037649f87ed0e5e07946558a49167a37f4030857d0c7e009c0998143028a02e409580dd0c7e15f45f2861b0e59037635c80dd03820eac6c940dd97be0fd4453872d07ae149429781670cb9034e29e8a490fda034c5ff80dd104e20d441788030e2e04ac3138c2081bb131c0698bff127e14f43df8db114921fb46cf8cab08ce13fc2898b4b104a0c62069c53d1492))))) (q (q (q (ReplayFast.packedGroup 6 0x2e041c98b92874b19cc56383a48c43019454745df8fda2d1c57b87bf1492274c01581730ee50e962b08d3b0bd107c60d3879083132d242ba870e82232ffc78d400f80a20372005cb451686034c4638b4916760624443811d113a2cf41ba800b0b222d6448c877f004e257c295857d0f662d1c4c7828103e206fc0138b3d118e2b6410280991306130405f88d1121a003c08841f185222d2459e84670aae34ec0df80e507762d3426085c5173a195433b8a4707c212243ee400b96862cec0c4811d19ea32345a28d7d1b0a33a459e8375113a221c5a480d30cfe19540cb898f180a32fc55c800b168a06240698b4316922cec44e88870cfe065c5a383bb0caa3462005cd67013e002c5a380e5023a2cf401381f10d222d320f8cb470776047459e8375118e13040f886d91759002e7db8b43168a35f408e8cf51b522d1c2a88ed10ea2372c005883d191a2bf43de8e7f1086221c33f8aad169222742618f5f1d26231c7c68ee51e1e1fb43bf83a51baa239c4238d470a8a21642b3874317ba31cc7838ef11b4a177c3ab8972852316744f482908afb221c5ac852b118e2464746843d0c12276c47a88628a572a0c12d85c717d507c60f88b4689ab2ffc1488cfc813f009c5a383bb167a2d2459b86ef0d8a34c42ba809f0fda08142608cc303720e242a087231471130659e848f80a200bc099420586620c9433541f183e2132a0cbc887118e3a340cb82cd10d6226c21e8ead0fd23b820cbc8c715ee357c475840883132cec49f8b43167e06242c88a771502065c6538a55117a2d1a0cbc18914ee164459f8b3b168a034c45e812b967a2d2459f8b4703363a345ac8a81150616443298197039e03940e689f30255065e12d821d0b8e3274102418f887a2d220c4cb3f0692231c59d8b430312257467884c10fbe2d1c5a28a191d222cfc0e684d4831313045a38b3f16922d144638b3d0312119c2ab8d3b131e33e428b8b3d01f6155c5a3846706ea2cfc0e686530776063c18881cb051602e45df8f190fba123c0cb418989822d1c5a18b3f16762d245a281890322194c1dd8d18832f065c3914517839a231c57a856d1a06279c4f48ac7043a131e56285e88323263c3f6831512da15b434389e713d22c24587821d0cfe1dfc0c88b2e83132cec2608b49168a263c59e80798fda2cfc0e68b4700f20c5c188866a80f32d1c3628b3f0ca615d41dd8b831956023403c849b198606220c7cb4707762cfc329855708ce023403c88df031e1c62260cb3b168a272c59f8349168a2cec7468b3d0aae231c5a48af71a062d0c1768b3f01f62e240e6819b1c82083c69888a8861b13043c842ed88fa120443442419d123a742a341518d8e33ba069c8c700c2034c59d803d19e22d240f3824105da05445a142ed86de0e5a020c467079e154c59f8c83020e0f846c18041061a259a0a8cb3b1692034c463803d00da2cfc0308cf1127e079c1208673135a009c1e784c70aa605441ac83eb08960e4c4e58b4708ce340468282ed0d5a2a0449244cb88ce155c692424184822d1428b80d316762d0c2658a810d59132e0698b3b168a272c5a384c70a52119c49f88c7007a33c40f3806d167e222c0a88b4900c20eec26a84cb061a1b746c1849a8a2f2cec06988c7007a33c40f38061004e01b459f8a73118e2cec01e80d306de33c40f38061169206c4142806d167e272c5a38d830ad2131c2338517115202b468883cd0bce24ea265cb470a52231c26a8317062219ac63d4241918e2cec5a4806101a600f40368cf103ce131c5a289cb179a2d1c2338b3f09aa0c3418885691b06072c122824109962c8c04a85fb037113565a383bb08ce02345be44c7927e231c01e8151169233c40308e9105da2d143108673079e2d0c25f86ad132e2fea1c5c8871a410d665a28673193d0c1e5a483c70c021e42151c8c705450bb6206844685170394515418f81a23492069c8c701a6279c4f4821d1676056601e8dba81a7231c069893d110e2cec01e835881a701844638b3b007a24fc5a48b3f01a605640a88b3d118e03ec2ab81cd0fda145426383750e561c84398865b170215a4272825b11520f1c26a4159918e00f449f8151039a2cf403087ed06b21adc1ba8333005628d451b80991b2e050c5c08b47135215042b480bf1152196c0028f1d04b608742b687750f621e8c18380a912fa05641c5412b837e06d40c7892881a72cf459d812b0aae2d240698b4708ce34ec4638b3f039a018407d857d16860dd41458569005e09044548d250d561bdc372852a81a72cec3df893f01a62522095cb3f16922cf409587ed0d6e15b45f28653152e34645a341239bc60bb46f040238046008469b41218242048c2e84129824e04a42e846b98032006c69b46ab968e119c26e8f15093d1a5673f807a8d032d2c46380568cbb337c525461b8fe61b022c4c9a118850e0e5a38ed10aa20e0a035cb4516921bbc23e861b0aa6206c1e7806b13ed14f66b88356897f2d1429a8bcb10590dae29e8dd482a72e540dc415182a6054449b42c780c232fc3cd414d881a05346d6412b82560fdc3f68d6b081a22ec6dd8153058e263c25f8b4716921bbc59f80610b120dac32e86ef168e1fb459b898f03ce1a5474884470c0a2cf42a083751e3a02647458b988b132cfc59b8b470dde0dac32e898f03ce3a442238b3d06ea) (q (ReplayFast.packedGroup 6 0xdbc031811d006e00fc32a898f0ced00fe443800b113a04740698b4903621bf41b78063006e32fc3ef8a19077602d41c585910cbe06fc1d48b9d1336171401f804e816b002c5a481b106de1f7c50c889d077608ec2b48cbf016a16445ce802d0b8902d64438d2081570c945a680bb0fa100de013836f16921bf40d88307019e3b245278a530656171458c830d1a0100b601680370835018e463888719e225844ac87df1326047449e89c100c6263c5318a45088e0a04388886b04be212c16f85d5100e0e8a027cb4901ca2d341dd86fd0cee16dc20d8a531646013c0c6409d9692078c5a68073928227f2023c00f0056002c5a4804700e6027459d8c1706de39aa04ecb3f001602ac013809c8157002c1b78b3f039a2d242b4812b041102764548ba516921bf40d880ab060d01ce013800f16761f7c005836f0056011c2338b490dfa06c4069809d0032007c05a84e109961f7429a807318210276005836f167e074c023802b16921bf40d8809d015615a4064812b9692119c59f802d007617140958155078e0b9c0dc415596921bf426880bb1cc904ae59f82e707c1032659f81d3041102ae2338b490dfa22a41128efd1e4615e405d8aff128101ce4288b7700e502761838e96808f2cec0058b490056003c5a28f311d22343c0318c9b167e194c1dd898f008e32fc562857b1179011e59f81cd06de2d2437e81b1060e08ec3368b3f118e33c460b81cd0fa22c64188809d00fa1e340dc400f81a6002c5a28b4900562cf400780ab0aae02f423387dd1676221c05e86fd0362231c013898f01221fb4204830b04fa1cac390833111ee2e2c32d804713f502ae0078887168a263c140800b167a0df40158b490362034c46380ab16761fb42048205064a14c43bf88f912be23cc14880470ef60ff422387871e5d02ae0158b45001e22741dd898f110e002c59e80bd16921bf40698b3b0fda025465f89fb0cee15ec29586550b4a14d45ce85dd17a902565a48027167a0df426080bd0dfa06c4183828500b202542bb8579128227d45908e990156262204acb3d06fa2d240d8828500b2221c4c888c708121fb405e86fd13fa233c4fa85311d3223cc47b80810cb62dc4023853500f30ff4360400f80162d2459f86fd00562cf4007815500a2132c23380bd0aae1f74665837d0362073459f86530776072445884db0476023433886610bce03245c1400f967600ac5a2800f167e263c7468b3d16920eec329807913ce27a410e802700162d2437e8b3d19362b1c0e6898f06fa06c426080950b2215dc4fd879b0bd201644a089f5015502564f389e9043a002c5a486fd19362b1c0e687ed131e3a340d889870256153c2b28dfd0a8202544c78e8d001602f41be8a770322145c03e8b18812b122c1dc81b90d9a1b4c03e8c47012a2d52095cc9b158e37742638d28812b0d141b6400f969200ac00586fd167a02f459d8b45131e02645ea83c70fda28dc2a08b3f118e0734746837d03620eec00788150bce2a643cd8ec91d3602540c7400f96762d144c78b3f0ca600ac1dd8b3d01320734005837d169222f42b6812b0036003a0c7c059128104ae4638a770ada23fc5c1890c80572d145a3802b1676272c4e98b49167a3a34005815500b2034c072812b0afa0102095ce8d110e002c0d880d30cfe31d40cb827a808f221c5ac852a808327d44bd4035931e290a015c02b16762d144e58b468057002c59e837d169201145a38b49168a2bdc06988c71676177c095818f1ce5002e0208b431ada011c5a480410016034c59e805f0ac20dd459d802b006a29f47118e75169a2cf401383750ce6130468f85c50bc206e2015cb4300562cf41ba856100be2d243398887118e1fb420480270d6e1dfc6bc865b19f6257c6c380b91b2e0a042958c050d0623744d8809f1472135452289cf11c612b45a68434874b0e945a4402b967a0dd42b0805f169219cc59d802719f62e0405c802b14fa2d3468f84c107d62c7c0dc402b8fda00aa1d2c5791e49011e5a48041110e002c5a180d3118e2d1c57b8b3b023a177c59e855300be011c48c80270b0218246cb852b032e2afa023cb49023a2cf402f80350aa60f3c3398b590ff60fac6af8d03187a112c55a8cb3034e011a06ec3750ac22d1c59f865307760e9433c866301ba2cfc5ba8d4d1b29037626b87ad086e10ac06e43a58ac22d1c3588d1f07c22f5c26940dd8092107a020cb3b00162d0c0698041081903464fb8eb28083154c5a48b3f118e1fb40e6860508ce010454086ad167a017c01383751c4635e41d689f70cb6318a020cb3f1692181423388c7039a1fb42a983cf0ce6010423381cd0aa619cc02f8d3b074a17a41ba8d1f0ad2037437b86e501a2100c7664041967a257435689e712d6320c5698d051966137405f81a70372309402a80410881181646381cd0aa62d241e78673168e2bdc3df8a4913a61e7450186050b222a042d486ad0c022cf401a8d330bd118164638b4715ee39cc21e8b48881b2d0c59d8b490bbe2cfc0e6800b079e19cc20685911502291c3568b3d00be158401383750d622e041c98b92881b2d0c59d8b490bbe1fb400583cf167e231c355895d19e21ab409a840d111a009c000899713ce18147618bfb12d6150429a8cb317aa2a5c54c81ad0c411aae2ef81cd079e19cc59e805f0ac226b401383750d62) (ReplayFast.packedGroup 6 0x7865c281e08103231404042918a0a2d1a09ac135168109fe53184be84f70e245a3427384260bd2130c397168108f63f3865a844b24245a0420d87d62c7a008c0110721068e2b981a283e32bd426c4197832e0d820eec7e9044900ae0158b448397275461d41ab972e2d0a07ec19701f906961f483c8832f0c6c379419183722c8c55e418d8ae6062633481f0807f157401f415f969219cc1ed40ed8b82072202dc05b01d9028e05f80a282bb113422c415b9d262d1473f8cbb143635ca0acc0510479052613985791385027e2bb894113ea26da004c95f0011025613f81ca81031f941d040698a5201a201ccb3b14922e1a005c00b007215cc5a4403d80b2077201cc00b167600f404f84bd168a0564005809f06de18fc01c81e518a202045a48e3b152616e404a8915029209d41d54159968e3a3478540818016027c1b781e5065602045a481498cd206c40aa8739019d027e59d803d0fda00e40058b431176027c5a1800b0c7e0794040809515262d2204fcb47013e2d1c524872f09e22d2c2018a890b7d027e0c68be51e150256005803d0102063445d8b3b0fda24fc01c8b490f52143c53b81111a0602545a480390f5222ec287808100162cec53b8d030222009c1f983f9062615b44f386ad070a2cf204acb3f10ea24644438d6d19822ac458a878312ae257c1f983f9167a05fc18980eb05221a1c4f388f113e1020645d800b16761fb449f80390e5e0cac5a58b4915ea19a4592809514ee1a1c2b689e913ce08743568937010223c40da8c5d037a31ea04acb49074a16e440240818d222cf201ec00b169219a40f8403980721fb459d4039801600f425e8b450072057c1b781e5167602040c68095168e2d2433486fd0362027c005803d16921bf41b78907012206240f085ed088a09d41d5409f967e07c425189b5125e078446788191936279c3b883bb00fa0b6204ac9d31845020659d800b007a00e41b78733062e0cac5a486fd010207846b68444810300f40058b490dfa19a425e8b450072057c1b7862f18aa3a4460b4039807a2cf405e815f001612f45a2836f118e009c59d893f013e2cec01e815f001612f45a2836f118e009c0f28b4905d63bf433486fd0362291c4c38e3b1a3618fc01c888702b2025201cc5ff004e2cf4334837903ca2cfc0a48b3d0cd20de437e80bd06de009c0f2831706561c7c01c80811d3105260c681490a9e37f440c8f0106a227d41b48b5482931bf459e836f1bf2133c694846d035d027e5a38e8d0eda274c1eb8ef91aee097c0d581a5031a05246fc8748810302041788b9f0a9e244a01ec03d0fda2cea01ec20d168635b400581e5004e2d240af88c7167a0dd4260866903222d1c59d809f1676002c0f280271692057c4638b3d06ea13040c88b470e5e1ccc394871f0c7e0eec5928cc702b6263c01e415b967a0b3c40c815b131e026204fc18d013e18fc005409f8c6a0eec5928cc7013e00f404c850104f6056c3698260807b057c46389e9041a279c4b7803d1286326c0058b49167a331c0c88b47077619a452381e5004e2d0c1ba84c107c23ad440c8dfd1a4a34ec37f852b1d95056e59e8b490cd2291c5a382610db61bfc2d58d250faa11b40598b8116e201640ae815b032e06d2130cb3d04c21afa13dc6f70ec109862898a9882932cf404c8148844b22145f5420d967e064445e8b468313057c0058c171d220622104c0b9057106460af800b0322390410489d3167629243ff420980162d2433481f18c7e348a0cbc91307490646005815f0e5e063459d87ed17ca1b1c1358c271691063e67a8d7d1b5106364c7818987f62d120afcf0b001500e659f81b9115200e20a4cb3d0166057c0a441558ae61bf41e3860105a505360dc83c7041902ae0d68218808f018421440459c7a011201fc1b712862faa005c03f001602ac023413590362d245a1876b06de09dc2c68a751c9e06d2055cb4b16921bbc1688cb31a62143c5a181a7168e2cec013893d0fda35b41eb8b0501563b5a03fca1b19c6197201fc00b1696011c03f8b47082e00fa095c3cf17c5023e772812a80ff2cfc0e6803f00162d2c13b8047004e1bd423080bb090a023c5cd863b015201fc392871b062e13944b38b3b127e36c2069c5c504c101ae0f883e0807f2d0c069803f1692034c5a1800b169605342878b46807f002c5a4843f168e1fe40238b4b0dde15d4714867303120f3c40d8b3b026a00fc6cc8e4300d505363fc8731026905162a983eb1a0104ae40b80dd1de103d6772885d10b23bc42a88ecf00f50376536873717a100e601c896681a7002c5a58b3f039a009c59e8375134a002c5a580d3168e1b142358b3d008e158402f802713d602e459f81cd062e2cec3f680dd096200cc1ab83bb0f5a01246b840d39676002c5a58b3f039a009c59e8375134a2cf40238561028a012402f802713d602e459f81cd00162d2c18b80330a79032660486a8816b03d43a940ab967a01440b2858480c7342c684853910c23832027c6c702a210b2023cb4500162d24023832b16762d2c59b8ba0808f002c17f8b48807f257460b888d029900de4f683cd16d1003e02885688017003c168800a80570f0c3a2400f801e002c5a486fd03622d1406988c7008e221c1b78b3b023a33c403180e5015639ac00780d3001600ac0238b3b168a2d240d886fd110e))) (q (q (ReplayFast.packedGroup 6 0xf2c1f4822a809f15042cd401f803e2d2c5a383bb0db2084c5a48b470db2007c5a585751c4e2d142e285e10371007e59d85c1003e2d245a38543167e2d145a0804f023a2d0c1b782e904be3592027c543167e171408e8b4306de097c2f0864a803f2d245a383bb168a2d04420801f14fa14a426e8293036900862db8ca2803f2d245a28b4110822d1c1dd85c10db219cc59d87e1009e007c01080a1079e13843fa8a9918622ffc5908501194228ea027cb41168a3c3c76884551d2a33743768db703ea2d245a385431ace0c6c6fb883710aa151450080c507762cec2e08b1b0db2130c7af85c5020a3e3473f831316762d045a48b470b8217143f088410db20ecc6698c9113be15044cb804f0802389c2c887d91686097c1b7894a88032d145a385e103710c4e77285511b2e178467981b903fa389c2ba8312809f2d1c1dd8b450ce6013c23b84791cb10c4e34a831285272d14339805d08020a4a2e6c6fd04be0dbc0d882e9117d041631f81048b832d245a08d971679013e2ba8b470db2389c1dd8b45009e0e4c0dc83c504560fbc20784788b7f07341f5805d020229ca2dccaef12a507f66db8d67063636fc59f80fd03fa16c22dbc34d0be116c669a84ef1b6e34ac69a8d9d00fd16960138b5a8b1338742a3802302521d3422e44f1966a288a0ddc62303750d2e5a386d901421384233849484272d1c23580a109c21252091cdb719ea084c6df8dd5167a33740918d35166a001418185390e81052e6db814a85770d244c0414b8c8a0d2a091c2131b7e337459d8dd51a6a2cd409184f080eb3bb40f7407196c2052c03a8071057516165a283eb08720a8416e8eee8aff1b7436c8ce510d1082659e837501e608222bdcb4b14c6189c701412b8aa60394095456d876e10922b2c5431acd148e541825b0fd633621bfc37f10fd10560fa82f487ff33245a543139d0e271474e8c731c3a38642b2416582ca04ca0f5c52909b907a618985d91ee616247b141178a461482057c9cb015d03fe2b681170af502be31f81a307fe199c1e7855303d225442248ef504d203fc4e38415015e04120f4c1e912a207ac2bf87588b0339fc383457d869a2c022bdcc8709d114c62ba826b0d8e066c1a485308adb2c4464384e911aa14f22b2c85b188a159c18b42e196860dc412f801f0042110c5d182e08abf33746838b3a8a9f09a44f989410b99019603284cc8a871b6447e436d9692130c7b88f5f0db21b1c767836c8a7b29546f8453198060e120d4cb3f0ca606a228ec9c90f4d0d2e47385d3069513b67728ed91dda31147538a1709da2044525830e8617024c0dc42e38b8a2d8a0d4c26704d203945af81b481072cf41b8825f0dfa155c5cf830b017a0a7c04186370b760b8c0d487488a2f263c28b43179ec60c5a28bca5d190e0fec12d430b967a0dc407d8ef280c733d459e8cdd167627141858eed1db2018c12045138c7e30bc29c80850209018e03186888a0b1f8c5c8868b181a2f9227bc2e91cd113561678ad11929049666e86df1b9636dc7078b431d262cec65d8123123e17443e78a33024a1352159cf65056510ae7af84c3085513d612d87d886273e14189432581422a62175cd13095a08da16cccfd1bfa1f720abc4670e66055a159cf7110fa3dcc7c382eb064e398416c419583b60d2436c8641032a076c1a4819b0566300c6e84121848238743d0812102522f9a18bc31705e30c94178430f9cfe0c3a278c69d0e8113962618b4885f738742a382fb0f4113765a384750b3513664ef87a689ab36dc3d0878b0d11131e7688b4706d2131a20bc4170371134e5a589e70fdd13465a589df1a2913065a58b1109810d465a48f710c160d42110c2211661133e5588aa880e72d2403981b4898f1a542a28360898327343bb44bf967a0dd476940ed81da2d22189c3131b9d12c6122800f86ea003a240c6cf1cc50d86772855106c111865a58a77087d0db634a836c844715643958222874336bc1d04459860e033a21fce6f11122d2c57a8e6f110631ea21bc37b0cfd10d613688c1088910ae7b18f8514a20bac38482d9064d10a644488831651106e3998c0487f32d2c58883f881572d24240829f140602aa20bc3c7172510365a483cf0ce6291c71b86010bc10fe61fc8b4a87f71fac06f43ad86ea0eb21fcc9df03d90d4e74380f5011e0d4a1b0c85906c10fce28c865e83df262c7c286e910b631142b38f63064a3dcc0f743d78cf20f5a1edc24d1daa0f821ebc3770abd093e0d3824f04750f26126856886f30de418d43c39f1a1ba21dcc95b12c62d5a1d4c02f03710e9653487f70f2e1d72053ccd304b502265a481b10de202242fb80a68747313406e43a1989a1c2a1cbcc81107d0e4670b838b89ea13dc5aa43618ace0d821c4c6e716010dfe1bf8344870b194c2d8435789c628421a8c87706ad0bc6178835086f32b7447d405b84262b7402d436d9db20d921b0c9c506c10da673f872686cb0c34776856706160d8643b8c7306af0bc44c58351864e3e141a843538ace31cc43b898b05e23e141a983518dd20b621a2cf0306c90c962a18878862f150c7bc431397ba21e2186cef110b90c2e7788f0885eb1c1441d42f19f6e223a175cfb710410b667db881e82ef28d40bb8a3685a72ac428e421b87722d1a0a6c14d1691022e30185cf0116086a15cc7e118fd) (ReplayFast.packedGroup 6 0x35f4276404b809606d203fcb3f167616e400f89d3131e292451f8a611486310408a852309b23b947878cdd0dda36dc20a8e7f097207d46b3831b140203143938f5f1f1a30146be8ab71852153436f8a3d1a8e385403f845d1d0e1c1c2a387cf045d012e0258059170210b20aac63f07622b540aa402f96922cf41ba86c70d4215d4377871b0e4a389c0778d31037201445f48133017200bc0b189ed169902165a08303003e263c04242af84da097c1358b4e8453359c59f8cf509fe16220acc39b0a521482042cb3d150a078c07d8b4910820dd40ac855701ca0a7c32a8b4d13e6024c5df80b91e32358c10585c5055e0aa414c82150452172c3c7808486072d045a4884109863dc40958cdd0dda36dc20a8e7f1bee12e40fa8d67063628040628727167e2cf41ba8cf5003e3d7c59d8f0f09b2263c52489d31dca04545f28b0b147e096c3f18a8b06723e3460281e3185215346be8d470dbe385403f8e871d3a38741b6835304d62eba16ec45d04810b0e154828d16650a86211800e82572d0459e812b16922d1c1dd86d90e321a441ba80e510822d340da82bf150904ae5a38b3d0d222d0400f82a11f1a33743768db7082a39fc6fb84b903ea359c18d8a01018a1c9c768854519ea3d7c59d8f0f09b22d247b884c310820b0c5a484c31ee23b945a385510dda36dc20a84b903ea359c18d8a01018a1c9c768854507761b6467a8b3d1ebe084c23585751e3a389c3fa8d370a7207f4743807b138a31cc0f78eed1db2387474e812b1d250b0e1b0807b024607f46e5885f05a2268a15fc0590e561c841e442a19676263c0938b4884bb29f469641eb968e0eec0f542458ae62d9200acb470db216dc0988290801b09a400a800d167a03ec42083750aae3c646b18013012617140c984310452121a117cedb07460d920c9c2a9055e173a0acc0e5167a03ec4208375150a078c0fb8acb169a0a7c4f986770b223c640098da10416291c15782a91671055600083cd095606dc1bd892517721e1203fccdd00fd04ae2b083ef0819049e5a38b3d0d221b6442083750ae618fc5928e2717e2064c627804b00b210b43fa8bd91701045e53e8e3881df2cf40598bfd16e101fe0fe8c2f1b6e33746b3831b1b7e2cfc69580ef024e01fa07fc2e51ca231b207ec9cd14ba321c1fd84f481df36dc66e8d67063636fc59f8b3b03fa0c6469540d39ace37dc67a8b3d1682337409181fd1b9614e437e80bd04be055478940af8a96045a027c24502b1007e5a08b3b1692007c0278b45169609ac42086c70ce60f3c1ff8e0300ba09fc313404f96922d046cb8b3c803f013c329819b003e2d045a28b490ce62cec4208349039a081c29880af01a60fac2df80ef01fe2d045a4804f1676007c0cd8653069207341038531015e034c5a285bf01de03f207fc12b079e03942a9829f1686113c21c8955036a11446d08355065e072408e82fd05ee398c19b40fd833607343298349040e00ac07f40ef81ca27ca069cb450ce6274c5248bc70c860f3c607899b133209fc0cf805d01a6097c2a7825d1685034e06889d31492190c4cc867318c22d44077896b0dba32cc1618c03045e2622068cb4306de192a057cd971679013e5a280d307d633743768db703ea359c18d8a01167e115400f8b41169219cc74a8f5f082a2cec420804f1dca0f3c072802b1b2e03442a98293053e2f142278be3060633cc58d843913e606d45a18dcb01fa0c4c228811d0e82239c6d78df706c6126470a87a115c63a2406e808f061a0d6c057872b0e420b746d082a10b8a069c0cc878f00ca092c24040af96762d1442080d1023a039414989f307d625543398bc5087a130c7af8d4504163b3c3f080af06be3b642ec8f8d0c463bb44088db31c1a0c5a032cb450aa60f3c4208293053e03944f981b51b420a840cc83eb08720b742c282e9057e1b940324317868a0c5a027cb3b003e2d245a28b4101a610f4027857707d20f542208453089a03fa220cb3b003e2d245a28b4101a627341f58673080103fe5a28673193e01843f08a5f01fe1d743254401968a0f3c607844887d32d245a0884101a2034a1eac26d04be27cc5a181bd162214f21a3c01900360d52189cd6719ba2cec58d80fd167e34d45bd8df70e8204746e6404f81a62d045a28b490ce62cec00f843d10820fac0688bc5009e03fc5a141e9968606c41b786f119c10406080895507aa273a069ccdd0dda36dc0fa8d670636280459f8b4508aa007c5a08b490ce63a5420a8b3b13a6292406983cf1b2e303c59e8cf3068e2c6c3f08bc70c8609fc07e899b1cfe01540cf8843060621544738dfb1c2a0b4459d8b4916822d14339801f1082274c6078d97167a1f84524864313362f1c1e7827f00ba0c4c6fd8055033e0c0c73f8b1b19e63c3c2618f5f1b6e33745a18dcb023a339c6fb8b7b09e23a1c07a808f0ace31cc7878cdd1b96339c7b887a1131607a2189c6c70aea1bbc1ce8e271dcd0ba61a1857c81a72d245a0801f16762c4c6cb8b3c81a32d1459e8e7d1cd9005e00b89f30575013e2e680d2803f2d2400f850f168d007e5a48b41168a19cc00f805508a608ac5a383bb009e14a426e8b4d10822554068404f96922d044208b450ce6007c02a8453168e0eec59d82e90fc20f3c5e2827f0882266c1f78a3917b2013a174cb491682365c59e422b968a)) (q (ReplayFast.packedGroup 6 0x1b647688f0f09b2343c3f0898f153230b449780a10136326c4f384470cbe17ec1bd81c1149627ec0318aa11afa3dc432a86df00e237dc08e8b4306de06c437e825f013a033a038c6d90776018c7c685511dca130c73f8f5f018a1c9c2a28d551d0e01ec4e2836118e615d40a881ef0c2634dc77683ef02ce3b62031c63f0ae60eac309404b967e097c1a4831f058900ee6278a8a801b326c361400796822cf45a48045169200ec5a0800d167a2cec00f80070a862d1c74681cf128215dc2bc87690ae62f842ba85910336234c31e86ff16222c2458780b90aae0a7c31b84cd0bd6012c59e8b3b168e3a342ab829f0fba2dc4074863701de221c1ba867f196a1d245598aad113207240ea85a305ee0bf40bc817d04b213e450f89b912ae1f0201dc00d117a2d1c0038b411676007c7468b49167a066c0e786530c6600ec025c0e5065e0c7c42081a9061500ee0038b4116922cec00f800d117a012c5a3400d96922cf45a0804500c62d242b985751682007c0038b3b001a2cf401d8b3e80c72cec00f8007001a2d0459f8b4900972cf47468189087a011401dc8d3110e1fb452489d30d6e16e420486290502255c6de400d96822cf40068b470a5207ac1dd86d906ea1c645a4884101ca2c8c4528b4d057e06d2006cb4916762d0400f8007167e00345a383bb0db22cf4022869111a61024443898f12ae049c140803b0b222f842bb89411aea27ec34185cb169a06f402c8933033a34fc2238c7b1102147c0c185a68077007c0038b3f16822d1c5a48b3d1676263c0938f711f1a13643f68d7d1ace25140c784c3001a3c3c36c80271cfe33743768db7082a07d418d8a0110863d7c713804b00761bb46db81f5063628046df8cf5167a354c29c814b043e131a01dc3e100c62d1c1dd86d90816103c01d40639a7202cc0508c3105b1012e5a386d91c4e2cf4348884107760dd459d8b6b169a06d402c804d17da01240178bd9170234e420c841680770c9420b402f968e0f8424a86c31931004e5a386d9036a2c8416487f4801b2d1c1dd86d9167a0dd401384d916923c742ba82050426389c24781b8800f2cf45a08375000e0d240e6800d1666099c134828b1691003659d8b41003e2cf4003800d069207340cd8653040e0dd40098a4913a60b3c3f187e707ca0aec5a18b490a4615fc2a7803b00b208445f6899b013201c417188a880272d1c2a18b48801b0d24329819b06ea1d942d7869f0be614145a34007805e021428a850d16822d244208b3b0256007c2828b3d06ea039402280070b22145c0778093036a358c006822d13e6034a003cb41167a2d24022802f01ca0214281851b0a2a143409589d316762cfc2dc801f131e1c8439587310a0a0dd46fb8cf51cfe337420d80eb0afe32fc55b8ab915d235f451e81fd009601fc07780131bee33743768db703ea359c18d8a01018a105425c87271d0e2d4c38580f51dca03947b88b411082130c59e82551f1a0dd467a801f1ebe078c5a6808304121a4405c8e931d9e24743ee82151d3a01ec0748d8f045204940318ed910220d6c6d9881313160bc41a883450226001a009c01304da27cc4b58059009a04cc1428569046617ac06581b9020e135c1db84eb01d231f4212401396822d2459d812b003e0214282802f0a1a145403f80ef0a361cc459e80450afe263c59f841b197e012c5f08cdd19ea37dc55b89d301d62ba42dc8ab9147a07f42818a491ace0dd47af80fd167a0dd4599834301de35f407288410e421cac39886491782001c150801300b204cc14282330bca17ac0dc84d709d603a47314013868637dc3768db703ea0c6c50080c51cfe105425c87271d0e2d4c38580f51dca2cf412a8f8d06ea33d40da808304121a4400980b91b963a4c7678299123a1f743a08e9d00f6378407482fb138a056c1ad8db306a103f607e8b3306be2cf459d8691002602e478c80a9058624743ee85cb0b460ef43d586510f12219207ec94100b201341428569046617942f581b9020e15b2069cb33167a004c78c85c50325024e5408b3d037a016412d84ab13d602fc0e5407f99ba1bb46db84151cfe37dc25c81f51ace0c6c50080c50e4e33d400f802f131e2cfc042841b156e04ac5a089d3167a2d2439880eb15d22cec2dc8ab9147a07f47438b530e1635f402280e50a1a210412a8f8d0a0a0dd47af874f14ba03f41578b11130a25c408d8adf0f9627e44f789951d9e284422e807b017e23bc47287070a8e216c73681431b9604946f18ed91d260164570881301260d6c1c6861106fd012e0728841167a0dd40068e27169a06d407c8059009a2e040dc85c5085a0edc1e385ab083204241f3402f967604ac00f80850a0a37dc67a8b3d168213644c78a4913a6045451f80990a462d247b884c3005e03ac574807f0c5633d46fb812b1ee22d242618b3b1682007c042850509b2274c4c78a49147e2cf404c802f022a148c0758ae900fe2d245a08b3d1676007c26c80450256263c08a8523010a14144e98a49147e0264017857f1c4e03ac4208b0b1e1e359c59f83751cfe337431f80d302aa012c7b88b4909863d7c6fb86ed1b6e07d418d8a01018a105425c87271d0e2d4c38580f50ace21dc7138b3d0a2618fc0228ee506ea33d4104869101723a4c76782711d3a01ec2168dc709de17344e28dcb18e61d044c581210856) (ReplayFast.packedGroup 6 0x2cec1ba80930d7a2e3c1028d250a8237f43f18c2b007a07044b440a1968e2d040318b49169602845a38b411692018c0ab8d97131e118401040a1967e024c0fa8af514ee340c19784ca80672d1c5a0806306ea2d2402f856100662cec5a48063168e02845a086b70ac2017c1ba8d97169602ac2c881a5014a08245a683ad189e0fbc5c0840c81572d2459d8063168e02845a086b70ac2017c33983cf1b2e2d2c0558b3b16822d2402f867306ea365c3f08993185a111c64d83fd139e06cc1428691169902ae10480ab0ac22d0402f837516922c942b983ed164e10346278b80815730144d88bfb193634ec4e78b4d108208941f7868c80672cfc0e680331b060eb459080e91e650296497865e814315845a0805f169219cc1e783750a52119c07d83eb041a314c69d844b0e421cac71b81a7046a029412580cf0dca2c02031cb4116962cec59e8063168e038c5a08b3b167a018c5a38b4b01562d0459d8b3d00c62d2c5a380ed05a202845a140ed93962d12055cb3f01fa2d245a58af716760f3c33983eb0aa616fc201859101da02ac4e589d314063b9a07ec9cb1689038e15c89cb16860b445a240a19676253c3df87e1116a1e1c0894063967a2d045a58b3b00c6038c5a5806315ee2d245a08b3b167a03f459d80630f7e2d2c59e8b41169202845a580631676272c59e40a1968a0d64050806111d2308207ecb3f0ca6272c4e98b4514060852071c2b9139601de16a8b4280c72d245a5806314ee130c59d8a81167a2a0c32b8f5f19ba1bb45a08d7d06f22bf417a8df71cfe12e4679855f1636259412880c50e4e3dc4768854500ee3e340718b411696018c53b80211691038e787836100f630041688b45185a27a432f8b3f1ad2092474140a185a220cc5a140779696018c53b83bb16762cf45a08b49031a2a6c0508b45125e197c2a18b3e80c7100c2a88cdd0dda2d046be837915fa0bd46fb8e7f097233cc2af8b3b167a2c6c4b28251018a1c9c7728f7116922d2c768854510b208447878063167e35a412481cd1d0601ec74381bd0986038c0318b3f1692150c5a08b4907762cf40318b3f042207345a58af50df6340c0888077168a343c0f740e39f1a0d840958f5f1a4e2bd46fa81111a1e07ba031cb3b167a08443f08f0f19ba1bb45a08d7d06f22bf417a8df71cfe12e4679855f1636259412880c50e4e3b442a28b4b077608b46b380fd045a2d241088b4b07762cec59e87e1168207940318b41169219a42b98a4716960eec59d87e115ea2ac437d887509a6340c08889e906f62d9c58a804913e206cc6598801168a16cc6bf8d0f14c6126c68e880915b6038c46781410471018e0508b451326343c61684471936070403140fd9f1a087c7af80fd00f6300474182d11aa6352c5a283e11a1e3ad461640638db2166c71a806281433dc45a484c30aa23b9466e86ed168235f41bc8afd05ea37dc73f84b919e6157c59d8b3d1636259412880c50e4e3b442a288591e1e3d7c2b388770fc22d2c25e83ed180201ec74381bd18e6262c2158d271bea343c61687b519363b8c0508104845b2d245a0822d168207345a48211167a150c5a486690ae6291c3298b4b07762cec57a86fb10ea134c681811113d20dec03b8b451326343c4c78a6313e208140d988b107c217bc2c1846507a108b62a1821f96922d2c57a8ab10df610fc6818c0b131e0ff45a281b3196501de5a485730cd20f3c6a7815f0bf21ad42d9807684232d045a4821f039a079459f82110041087e23385291682087c5a08b49031a0844010421f83de2cfa10ac4670a522d241e7867307d6154c73c8cb316da312a108c6fb145e10fa103cca91681081657a811116f9059659e805102c907f659e848f168107d62a18b4883df0eec1a4808d16f90756272812a810b1f1c04241cb968219cc0e68b3d097e17a20c9ca7d032507263f187ed0b5d06f677285511389064e5da8a7513e9063e136826b1b0101fe6be8b4116762cf458d807e8313355412481fc83073b941c14151969605443bd417d969629dc3bd41799696305c28c888b111a0f7a0b3cd2702b7139409540bd817a1bf474c415583360b9c27b8dd081ff0d3407f415198361dda0a5c8410595051e5a68bee825731cc1c7867b05e1049e5a58af3139a28342b541219696096c1fc4113969623042578c2082132d1c7688da501f9041e5a08b490ce63b2452785c51c9103f65a48f7109860d8207ac7e114de1ff2074c46d06b9034e64b89bc819f2d241e786730f2103061b78d64810b1eec424899e80eb02146398ee50aa201d2049c1cd096102162a88ae0810721044aa40719b6e359c6e5874116862cfc5f9845c803f001c5a5826b000e2d2c5a486c7003e2cec2bd800716961b1c5a485751c4e007c5a08b3b167a1bbc70185490d5e12142418b4713ae29244208375189e2d344c783ff013203040a38b810b560ea2003c01f1676001c4e5807080ff3374679855f19cd01c65a380710a5207ac59d8b41000e2d242a18b3f01ca119c010811d16861bf412f836f0bb601364208955169a2c8c7594021968e0eec36c871909be136c1a580e503d621044aa8b4d164606d402685c50e46069c0cc85cb0c92193c010872b1cc60934712407196922d1c2a18b3f000e2cec00f8b41132639fc66e86ed1b6e10540fa8d67063628044218dbf0776)))) (q (q (ReplayFast.packedGroup 6 0x24141a488ab065e21045a3808d07761b645908b7d10ce10444a08012801b2cec5a386d907761f845a486690c7e15cc5238d0f1afe30b43188253001902862778dd080cb2d240118b4110822d2c00a8b3d003e2cec39987210e56039453b8ab1013a2bcc52a838705da276441f837b133619fc33a8b45052601941e78553036a27cc2d084491b42291c1c9409d81ca2d044208b4703d60eec36c852908ce2c8c5a6804d036a0d2c5be87230b8a137c26d824d034e06643c782f7026231f43308239004a1072039c0731f19020e38a815a802b37dc66e86ed168235f41bc8afd004636dc50080c5106e36fc679855f16762cf458d8189108a007c7728f71169200540418f0f01422cfc6b482490692117458b8e89013a2d0c5a9870b01ba023c1868cc5168e349c0ca8f8d03a9028604180151bee33743768b411afa0de457e80231b6e280406288371b7e33cc2af8b3b167a2c6c0c48845003e2d2c53b8ab101422d2c5a48ab114ee210459d8b3d0fc23b94662857f168e3b442a883bb0a8a21640768b49198a3b445a38f0f1dca3dc459d80ab0d2a06f40718f8d0e2a0752076cb451a1e263c6168a99125e2b2c4f3809b175620fa050cb4301420b4459640e383ca068a055cb4b14ee2cf43f08c2d1afe264c531898f13ce27a45228a4d099e26cc55c8ab716ee21341754083802a2d045a480ab167e07341a48083066d02ae00a8b3d0046007c5a08b4916962cec0558cc513962d0c0608b45005637ac1ac40ab96762cf43f080151682008c00f8b4916962d1c29486f901562d1453180e3169206345a040e394ee2ac44c78e6f15922a9c565896d11062ae403d8c0b10d229045738aed1a2629145bb83b913560d3c3e68eaf107d02ae5a38b411692052c0a240158046007c12f8b43198a37dc66e86ed168235f41bc8afd004636dc50080c51b7e33cc2af8b3b167a2c6c0c48015167e092412f8dcb00fe2d0c6b48e051d122d4c055809d011e20dc422870b1dca03741868f0f18e60e3c5d88f7116922d1c69381d50cf63e34592864713e62d7415982830306378418740ab802a06a45a4407b96822d0c06081b106de173452740159afa157c6fb8cdd0dda2d041bc8afd004636dc50080c5106e36fc00f825f1686372c6ea85b1108a00542a28cc51da10056011826904ce2cf400f8b4b167629dc55880150fc201ec4cd83ef07562a845a288831112298c30d407b9dca2d245a0802304be2d0c00f8d7d0abe337437683791b6e36fc6fb8dcb1baa16c45588015198a2d1c2a888591da23c3c59d8b3d163633cc57e8a01018a3dc445b89f3180e3e3473f8e8700f606f40ea8d271bea027468788b900e101ae74983a0802b008c12f8b4304d2099c5d88b41003e2d240728a2913e625545a6804d047e0a4c1b3837716962d2453b8cc5131e15fc5a3801505222b2468085fd0952129c035409d8b02151a041c0e50105008e5a08b4916962cec011826d11822d0c4bd8b3d013a0b444e58b44813b008c1368b4b11822d0c5a486fd16820dbc0d882d700e63e3466e86ed1afa0de46e6897b19e6157c59d8b3d163625946ea80bb01823dc404e40a196822d0c1b78b490dfa06c46708ac91596116204ecb470aa23b9466e86ed168235f41bc8afd05ea37dc73f84b91696230411080c50e4e3b442a288591686164c15282a7053a34d4743807b037a02745a382790a52119c3428b4c813b3c3c0ad8d271bea2d1c68783bb153101ce05d8b4106de2d240f281e10c561c4c4de406396822d2437e81b10b9a233a011cb4116922d2c59d80630046028404e807316922d0403180a581f62cfc0d482ba8143100c01140738046018c5a08b4916962cec052809d169602945418a8101422d240118b4100c60dd46cb80fb00e62cec4a78b4b15ee1efc52489cb13a63584615879d02ea0c2461a8169030a05ac4be816502f621946d540a58806008a050c02300c62d045a48b4b1676100c04e8b4100c6008c2018591077601cc5a4855708ce34ec07286d910821a440268e271a7a2d3422f8417083203e204ec5230d6e0452020c041168501ce5a58a7713a61bea011c0631696008c59f807314ee2d1c5a08b3f1692024c5a58af51a06044456386d900cd01ce5a385431691019e19787f480672cfc0e68b4706921fd436886d7056e019a011cb4100c62d2405086b71e1e00cc7498ed11b2e33743768d7d06f22bf417a8df71cfe12e47b88b4b1676130c0398a77014a3d7c67a802316962d245a0806300e629dc5a38b2501c5008e7c6802280e72d2403180a109863c3c0198e931da22d046cb8cdd0dda35f41bc8afd05ea37dc73f84b91ee22cec0558f5f01da3e3407e8b491682018c6cb80a10d6e03b46028cbf16762d2c3f089931a1e30b4497844713ce0dec0e083fd0cfe06cc32a80731a0607c415a87a280e72d1c5a080730d220272039cb4106ea0a1402c869100e503f667a802380462d242a18b468047359c36f827304a203143938d47098e15140848c011ab2008c094885f0e9a065a076c06301562d245a38b41164a038a074c1ad189e07f2071c37510820914627828f055a0cfa055cb4b168e0eec59d8b4116921adc1ba8af50df61184558887509a6340c08889e90cd207942b98ac706f6291c0558b1513e206cc36c8ec90fe902ae5a38b251682079457a81111a06) (q (ReplayFast.packedGroup 6 0x8c5a28b47001a2d2c58888c10d0e00f45a08023007500f659f84d113be164436d837280772cec0068b4b167a2d2428c812111d201841ac402f96922d0c0d881510dfa17dc326402d96820dbc12e4023968e119c294800d16922d040178b3d00462d0400f800d007600343e98b4b14ee29a459d8993005900ee59f8349039a1f4c5a58b1114ee29a44ef817d005a09b41d28b32805f2d0c12f836f0182111425a80bb12062d34599829b0532125a016cb4b16222d1c4ef82370fb21b744c2811f06ae1c62011cb3d00462d0c5a0802d168206345a4402d804a2cfc0e68c68804b2d0c5a48b4103620dbc37e8b4b1676003428c8b4707e60eec072802508ae09b446584351aca33842e380bb180a2d3465f8ec9060e2622012c0e516862d040d8836f168e119c2948291093e347425a84b3088a09d45a6898f02e2293a011cb3d168e00345a588c100ae0eec5a08b3b0a32119c2948b4909a22b04090859107e61b741d28b3f052234746c18653005a0e1200ac05b168100360118b41001a002c00f8b49002a33140224023801a2d04005802300262d22011cb3b169600945a0800d0016007c18a801516921adc53b87ed168e008c02288d31b2e22741ba84090ec6009c34881e512ae2adc0fe802f07c200f401d81b90fea02cc75882d9148a12b201ecb4b17fe33340bb84ac80772cec3f68b47158e17ec2ca854115ce2be2017cb41169219a4035823300b231da012cb4b169200345a0800b003e00545a384670aae34ec29486f90049008e5a58b49001a00540178b411b2e008c5a5800d1682002c5a380150d222d24017804500ca007a011cb3f065e024c011402f9682002c5a3801f0aae14a42338d3b0df200965a08d9702ae227459f832f012606e200acb41001a002c00f801516762cf43ef8b49005e2d04006800b003e2d2c00a8af316762cf45a48a770b2a00945a1836f04be272c0488b450ce61852017cb4b16763a345f2868b168a266c29a8673031e0d1c0cf8cc501a100960068b410016007c5a5801514ee325200ac00d167a2d040058b4b003e2d045a48b3b0026009459d811d0029009644e811d00ed008e59d8b4707c21f7c6168d7f1a1e326c75a8bc30d8500565a18b4106de2d240d886fd035602ec12f8b470cd2079448d81e100f618b430e8c7701aa009420f400d96822d24011801f001a00540228d9716962cec0398255014a29dc5588387085219fa00ac023168e1b645a48b41002600340228d97003e2d2c59d8a77156200ec33f8889002a000407284690aee22dc066837b095617243f389e90b3a25ac285873b17522f5200acd7d19ba2d24011801f001a2d04009803b002a2d2c53b8b411b2e2ac433f8889110607dc5a386910db20eec420804506ea2cec049828b1122224c03286b71816301456480eb17f6026435d8a8d134e0f8408d837b095630ac2ce896b005e30c438e8b210152313c02c8489028500566b386df169629dc6cb8ab10cfe220c0fb8f8d168e1a442a88ed1108201141ba8df70dda0de457e8db71402031441b8dbf1dca3dc459d81b500b2263c602896d15922ae448082331b9637542d888450a8a216400a8b470db20eec0268722802b3c3c0328015181633d4749869501d62fec0de8ae715da295c0ad8a3d188200f201dc023001a2d1c348855116922d040098ed1008a0dd46cb8df719ba1bb46be837915fa36dc50080c5106e007c7728f7116962cec33481e5031a15cc01d8f0f00ca005452380631ace33d474983691b96151409188590d2a06f4639838f1cfe3a1c74e82291a4e19ec1598183024a286c3a3845b00e21f3a01ec2dd1a4d00ee5a48b41168e1a440e68d97167619a459286b7007618ac01e407394922d2c4e984d480d72d045a481a7012e121a01ec03d035a099c0eb403d989e00f40da403b968e1a445a08375169200ec5458c1f0b1606b41338a67164e04bc243818b1d920cf409c83e1052e0aa415580db05b206e42a080e11531019659d87e116820dd46cb8a7715621adc4c98c2d159624bc56489e7088e0dec41f84ab0382155459281b3129a06d200ac691168201141ba8d9716760f3c339856100be29dc55886b7002a1f8402f837514ee30b435b899313ce27a422384ab06f620fc4368cbd0f0900565658225075a0fbc2258393170239d42348c4e801b37dc66e86ed168235f41bc8afd004636dc50080c5106e36fc7728b4916762cf4679855f16360624422800d1686373437e81b106de097c168859300fe06ac5a28e9300d61e840398daf04823a2406e808f061a01945a08b3b167a00345a182d116922d145a580150e421cac4e5809c80cb3b947b88b4b16763c3c4e58166801b008c00f8b4116920234011801f198a2cec59e80650fc22d2c00a8023003e2d040068df719ba1bb45a08d7d06f22bf40118db71402031441b8dbf19e6157c59d8b3d163606244228ed10a8a3b945a3855110b20194787801f1ee202ac34a81bd01062d1c7688cdd168237dc01186ed1afa0de46db8dbf19e6157c59d8b3d1636062457e8a01018a3a5434a81bd106e21142a28ee50aa221647878c73071e0b446e5807f169219cc22a8f710ae60fb45238bc51cfe288c693867b0566060c3e787a1014201c2041cf8d010500365a2800d14ee30b44c789e713d220fa046ccc500272cfc3298b5f039a) (ReplayFast.packedGroup 6 0x1a0401c88c7169230cc32981cd168a0fc403b8b3b000e003401c8b4902f22d0c6198b45131e2cec0038b4b001a2d240bc8b4318662d141f88b41039e1a040a4839b077614a40d8837d0a321f7c49f88c713be26ec0388021126e096c1fb8c9d11461bf452983a7164501de5a389cd15ee066c2028a871832284c2e3888d0f2e080c0418311034101c64ef8b431116223410e84e904b61b64000849313ea0f4c0da403980ee2d2c59d800d167a146400387df1692277c0388543168e292401c8db9026e3062038cb4b000e231c0388b4316762cf459f8b4106de2d240d8800d14be14643ef802704be1e6403682a307ee2584474825b19ee2b3c37f8b070e022bc447085d5053a213c54e8d431372149c0bf822680ef0034340800680e32cec0038b3d02f20032020c8c1121e21c200cc01905c100f61da8390802f21ec6ef4007801a2d2c59d803d000e13645a24007801a2cec003803d16262cf45a589cd1692136400b801f15e60e1c53b821716861c0c1b882db01620e4c5a1837116822fbc53a867300be06c40ef822b074e06d200bcb3b001a2d2c01e84d9000e2c4c59e8b49009a2d0c00b8b4b139a101457b8997133232046158cd7047a0e545078776807b010401e8b41168a001c5a5801f15e600344e68b4916760e1c53b891710f62d0c3818cd5167e2ac40388b4915e6273410b866900fd01c633f888300ed00f61f580071696010400f8af3001a27345a4838714ee085c5a18703007a156c16d8371016201c45a08c3317de0d5459f81e70e6900f600680070082007c5a589cd070e2d0c579821716820dbc006801f169627341c38b4316762cf46d6803c80ff1ccc5a18b49168200c41b781b10c9a034c2fb404d96962bdc46084c080832d0403f8007001a3194020804d168a2cec59f8b43169627342028b4915ee06340118b4303622d2c28c83f31326171c5678703180a06dc1368d6f197e00041d3813d169a240203fc007001a3194020804d168a2cfc5a18b4b139a10145a48af716762cf428c83f30b8e2b3c381826d16820dbc0d8818d05ae301465f8b49036213246588406809b00340038c6516860b445a04041800e00345a589cd080a2cec0268b4500822a0403b404180fe001c0068c6516862d2c4e68b4900822bdc0f68acf0e0609b4041cb4306e2194c5a48b41012606c40e783a719c2027c0d785c5076216a42da83c1037101fe003800d169627342028b3b167a1464274407d919a08f45058d5680ef292452e898f18562902026c007001a31945a4804d18662d0a026c007001a2d2c4e6840516762cf428c84e880832cec003800d009a01045a2404d94ba2d2c4e68405009a21ec61580de809b2d2c53b8d0c808300345a58007139a01345a18b491676101444b8a771a1a23342748b3d008201c46198001107e2cfa039cbf50241005e5a08b4517de077c1b88a7513be2cec5fd856114be3b041e58c4f101e06d2003cb4b1676003400b84d9000e12f45a24071968206c4566405b88862dca003cb4100e22d245a58017001a2d0c02d800709a22cec5fa80a71b2e2cf202dcb49001a2d2c58889df167605446308bfb14be016c59e4071801a2d2c00b84d91675014e32a85d702da1e0a01dc0fb168a0fac5a5855b13be2d2453e805306e22d045f78a75007601c40d8867300be077c0ac81ed016e02b411182350876053c390859102be032c1c44071828e2d02020c0fb16822fbc6248b4c80432d040a48b47039e0e6c049865303620dc41dd8529169607b404f848b00421b7447f877904da01f44db8190804703ec2ab8df9004500ee5a081b106e22d2c0c98bef14fa26dc5a6402381ca0102010cb41168e0eec29486530126073c0a4839b0435005e5a0801700422d2200bc01700762d24011825f12f62d0201dc02301f6005c12f8b4100ee00ec59f8ab106e22d2c53b8b47001a2d240388b450cfe07dc4448883021a1e64252834d0e5621a43ec86dd130a263408f8ac900e501de00b8cd51681005e5a1801700762cfc558800d169629dc0118b4716922d041ba8071168a19fc0fb888911062a1425287210e5621a43ec86dd130a263408f8ac900e7081c38c407196822d2c5888a7713be21a40a886dd11ae365c1f589df1682083402f8375156229dc5a385290cfe015c0fb8985044a15a408f8423124d016e6cb8b40802f00345a58b110076008c5a48349169629dc07d8b470a522d0404981cd1302073c4f0826d13e6005c390872b02a233347888001075e279424d84931a3a0a3402b832f02a6083a02bcab1086d01365a58b111182054201dc02302ae2d1a015cb4507d60f3c2a98d5d1dea2aea011cb41007600ac011836f04be00f659e800d14be2d2c4ef8b45169219cc00f83eb16760d6437e861500c229c458888ed02a100ae59d8b3d001a297c5a589df0fc22d0c588803b003e0544630803d167e2ac45a08a771596008c46b88d516061b745a4804d001a2d2c588801f13be05441368b4100462d145a38b490e66051464b8b45168e004433983eb08ce35140158bc503161fd2026c397180a04643f88b450ce60fac59e8b471676119c0158bc5163a1fd46498b76807b00ec59e800d16861f4c5a58b1100462cec5a08b451692007c1a481cd13be297c3f0815104da2ccc1918e3106b100ee0118b4100762d0c1688b448077))) (q (q (ReplayFast.packedGroup 6 0x1245a281b707d60e4c4ba81270a82248a004cb4b0042007c0008b4715e6003400389cd18f22d040228b48800b2d240038021003e00345a58001168e273475e8b43000a30cc5a28b4106fa06c45798b3b14ee225c48b887b0e0609b446d88d9043a12dc2ae85c7158a1e6c0308051193a080c3268c670bee03546ba8659179a1b22002c001000e008400f800d16962d1c4e68b3b167a225c46d88d909d100060008b4116920114010801f000e3afc0064003809e2d02000c0211682006400f8007001a2d2459d8001168a000c5a181b1000a00241b78b4080132d2c4bf8aaf1556227459f8b3d14d229dc4ef8d21131e15bc55c82c7148a322401d4005800e0064445800d169622342528b410042007c0008b45113a2cfc0e980091676000c5a18b3d14d21f7c53b85291692009c1b7825f125a24c40028b5b09fa1dec36c8897048e1c8439580bf0c9a1c041a783b5172a0b9417c88510936141c0e340098042007c5a58007168a22745a08b3f00122cfc5a081d30ca62412004c97f039a0c72002cb4316820dbc12f892d126215a405184fc80072cf43ef8b4b14ee234c5e7895d0fa61f140048de9159e0bcc10e884d15ce2cbc4bf4001804200045a08b3f169219cc0038b4b003e006453b800d039a0cbc75f8b4303620dbc5bc85970f3601840018007001a009c0108b5b0e42090c1238b490ce60dbc111825f06922cec59e87df0a52007c5a5892d1c8a01bc36e8af310a230e41e283b5172a00f424d860d0a0e2caa001c02b167e0fac4bf843300d2195402581f9083d000659d80210032001c59e800d003e00945a1825f16822d240d88b4b06de361c3398a770a52000404d8475015a000c4ef8999132e12dc3bd88970dfa035c3264003837e2ac44438b411676006c00e845300aa32bc2fa80030c4a095a000cb3b1696001c0068021003e2cf40128b43168200641b78b4914ea097c0d8889d1b0e19cc53b8529005e00140ef8b4d073600041e58011075e277c4cc84b7102a1dec44b86fd0936076438040059692008400f8b4b000e006459d800d167a00945a18b4106de06c401685e30ce608ec15e8b3d14be0014026402f968219cc22980551d9208ac5a6402d80422d0459d800d000e007c59e80251686097c5a481b106de19cc1f585290f3601545a0867316f20d240ff81fb040205741624023901a00fa00cc039169200840118b410cd22d141fa8529003e001c0068b4b1676009c39981f303ca0dd401689df167e3af45a1801903620e046cd852d0062097c48d894718ee01841a18cb90c7203fc0578471073626ec4c7802f1216062c0ee8d4105560aa40dc8985023e0e2c24840398042008c5a08b3b001a001c00f8b3d00722cfc0128b4316922d14534866903ca0dbc57d8047000a013659f8945167a1f7c4438ab1009a1f2443988af044d013659f8789116500165a1825f000a01ea01dcb57091a32da01cc00d000e00845a0801f005b2d2c01689df1dd500b60e880270e6633fa011cb4907ea14a4010800716820eec31f8023168606c40c3802d1682114c213836f0f5d00b60168b41030e0a540f5836f022d00b659f815504c60dbc08b402596963af45e789e30ee1008e010801f001a3afc003402180462cfc5a08b4b00422cec00388c7001a2d24443803b004a2cec5a4800d000e00840118b3f005a146c01c403b968e27346328a8718ea2d0c37f8b5903620dbc48c83f706620cac13e870119c202fc08380810a562d12016c021004a266c5a083bb000e008c59f88871696231c0068b4916762cf428c806d09ce0fdc29483eb0a22202c5a2825b17662b3c0f882b507b900965a0800700422d24016832b12f62d0459d800d000e008c0128b3e80732d045a583f1004a2d146478b42805b001c0118b3f110e2d045a58021167624fc463800d16922cf428c832102f201b45a1833106560fdc0d880390b22029c1f9825b168a07743c382610ce6214c548861900aa093c3c081b9033a02b42b8802c80732d045a48b3b001a001c59e8179168606c40108b4b06560cc4463832100722d2c00388c7004200345678aeb15e22d0422b8b4916762cf40bc8b430362008c59f806d12c225641fb832b0fbe0eec443893f0a5200ec003800d16822cec59e817916862ecc1688b44807707c462f819d0f721e040c089b9153a296c56b85d50dfe333201cc3f113be33dc5a289250e023384083402396962cec003800d004600e42a18b4880472d1c4e68405150e31d45ac80228073001c340800c80472d1c57b87bf139a29246ab807d141238ca010cb4116762d240068b4b0072014c59d8b41000e00ec59f800d004a013401c802100462d22029c3f11b2d01365a0803b167e2cec0068007168600965a588c70fda00941fb840880770034003803b001a001c3408543169100ee5a3804d168216945a140259696277c4638b1100e6304c63581dc80432d2c0038039167624fc463800d0fbe14640108b3f00da20ac038800716762d2c4638021167e01b44b0803910722564443800d02f214643ef893f0776014c0038b3b1696231c0108b3f00722d04006817916862d240c6803b07e62b3c57b802480a70fc41d98cd309ce30740538cf70a8229144cd83fd10d62c1c4dc80531dbd01c65a389cd0d661e1c60c402196760034003817916862d2c28c87df1682) (ReplayFast.packedGroup 6 0x9670a885880470f6c5a0401d802a10ba00bc08b1691004e5a28017003a004a010cb3b168a005c0018b3d13962d1a009c013002e3374376800319e62cec59e8b1b002a2bf46be86e312ca09445a08f8d1d262d1417a80011ee22d2400586ef1bee031400c80211e1e343c3f089cb14c62fdc73f8b471da2351c2a2802500062cec59e80131682005c5a28021139600043f08c2d13ce298c5fb86971a1e003c01140259ebe130c6988da304f6138c52580850c22369403a8ed91c3a3a7474385651d05008e59f81cd168e1b2c2fd8e3506920cbc3fa88a90086259a010c0131682005c5a280210a52000459d8003167a1cc40058b4904d614fc2c6858f12aa082c15883bb139611ca010c0171676000c59e8b4513962d1a009c01700062cec59e8b4500022d24009826b139619ac5a3401d96761364000843d1691006e1698b468027007c00b800316762cf45a08b4500022d2439887e11396298c4c78c2d0fe6279c007801280330d8c1b4401780022d2459d8003167a1f845a28a63131e143c5a3800505fd003e4c9861f00ad0016398812c800700040028003169209ac335400d95ce2c1c57240039692000c6cb8b4080072cec000801d00061cc426c400396920004001801d0d462d044bd800d000a0eec5a0800b06ea0004392871b0e62007435186990d3e1a843498b491676389c00b89ed0e3a042c2fe84db049a0f840988c6d00a2003c0b0832d073204cc15289cb1a1e2a5200bcb4110821a441dd8375169a06d46278059086215a41a182b1055a093424e8537021d003600e800114ee2d04005898f06ea1c9438d87311692001478e86a30d321a7c35086930d22005c59f83bb15620034032821315922b2c0358207119e1fd438e80e8802f2d041ba826f0576313c1e6871d0276360a001cb41002e007c00e80011676000c39884d880070074000872f0d461a7c0028b491e3a02f42dd8b4903620df453b898f00062cfc5588ac91596018a001c98f08f6000c6ad8a9e802f2d0c00e80010e5e007c53b8b410d321a7c3508693000a2d2459d898f0036146c26c8f1d002e361c558800d15922b2c38d872506ea1a44035820700ca1fd438e8024802f2d2400080051676007400d851b09b23c745a086a10d262cfc0118019002d006e00e80010e5e263c00f8a7716821a7c0028b491676006c5588e6f15922b2c1ba88891106111c62b8b6b00d6298c0128cc2803700740008b3b00361cc426c401b96922d040008b3f04de0074351869f000a2dac0108023003500960748ec8804700145a480011e3a2d0459f801d131e1a843498b3b0fda2f9400b4021839e02d40da401d800a143c5a4401b989e0aea00bc09300cd002659d8af713a62d24182893f174e009c0048a810ca6066c6538c8b0395002657b852318b100160028b491b2e2d02003cb4919b63b9a002c00516762d1c00086c71692005c135843d05fe0f644c78be50906121460f8b40800b2d0459d8b470002005c3988a49131e128c08a8b49000e1bbc392871b0e5e006c2ba86c71c4e007c004800506ea16ac01089d30a4616e428286a1118200d404c8c0501de3c5c0dc82cd00a2067400e813280432d24420837500021b1c2ba801f04d62cec1ff8ba101ee01640f189d702660f8c04c82ad170200760b185ce80372d040048017168e00360008b49167600744c78a49156209ac006826b08fa34bc49a8aca801b045400d8a4903ca11fc006401b80360dec0fb89d1001900764c78ab10e621cbc08a801b06f6274453c8bfb17a6269c553401b931e04542998787131e04545588aa30cfe14cc53d87eb1e5e26bc33e4017968e00045a48b3b002e10f474640178012221c59d8b4700022d2400b89bb131e00443f68d9f003e04b4655826b022a274400d80c719da26bc011401b8e5e14ea00bcb49000209ac39885751b3100265a38009002e006659d8a49168200044c78b3f069209ac5a486ef16760aec137832f039203dc0798c4f1bfa32ac45689ed079a024c5b440178032002400b801f169200043778b3f168e2cec524898f0fda37f4655801b0e621cbc38d872506620c841998d9f1e6204540fe89d10daa2d0465f832f01de3a6c3af814d0c6e15a434780b900b2391a00dc0011676263c3f68cab04d600645a486ef167e08c41cf858f06822d0200ccb4716763a3459f800119f22d02004cb3f168e000459d8009168e26ec59d4009801209ac15d8b40802f2d2400086ef167e2d1c59d80190002005c59d8b470e62147200cc01104d60d24524898f1682024c15d826f065e072407b80f3073a313c6fe88ad006d005e0008b3f002e2cec5a38b3f000200645a389bb16750066004826b05762d0200bc26b069200445c681cd168100460058b40801b27fc07a82ce801303ec3f1898f0fb5001e398851c800b2d240228b408003008400f8007001a2d2c5a48b3b00023afc4ef87ed1686001459e8c9113362d040d886fd0f4e097c1b785bd19c206ac2628354800b0034010801f000e000475f8b4316762d2c4ef8b4914ee1e9c5a286fd16822fbc61981b106fa19cc02f81e5167e06ac209825f1cde02dc4cd802f00b50006010801f000e00345a58b49167600045a38af3139a285463c8b43168200140d88b3f00122cf453b8897122e221c558825f0e06236446d836f02de33842de80170f0e)) (q (ReplayFast.packedGroup 6 0x4434f86a30d420034772800b0ed637dc5a28e9300321cc41b787250e36298c4e58f0f1a1e2d1c76885511c9a004c59d8003167a0004008869f1682001c5a1876b168a272c3f08731185a279c56c8d7f131e24bc3518b4903d20dbc0d886f1001e2cfc0e688cf00362b22009cf5f0986261c77e8da30ace21dc26d8d5905de1ae4011400d80020044004800700062cf459d8013002e2d045a4867314ee14644ef8a5f0d461a7c3f08b4303621bc4398836f03d2315c1d98cd30b320b7c06c8089132e32045268cd703ce073402a886f001a22545188b3f046a2c342cf4017968a1cc426c401380260004349869f1692001c5a186f1002e2d045a486731676000c59e89df14be0004351869f000e2d0c0d886f10e620dbc0f48c57076619941c9899b103217d44914013968a1cc426c40119676000c59e8b49000e2d0c0008277026a2d144e5866b168d002659d8003167a1f840038b49168600040048011000e2d0c1688b4080232d145318bf717f1002600080110d422cec0018b3d1692001c5a18b4103621bc434f8219168a272c3f08b47143217ec4c78a6304ca248400f8a770e620dbc62b80d1125e279c0078b3f039a002473840119692001c5a180011676000c59e87e100222d0400382d1168500465a28a6317ee29aa004c31d1591001e5a4800100121d6c003400996920024003800104d619aa004c009005e2cec0018b3d0fc2000434f86930d4200441d984d9162632444cd8b41168a2d243398bc518121b0a008c0091676008400f80111bee1d445a484c31ebe001c2a88ee5000200bc350869f0d323c3c66e86ed00062cf458d8cf3002a2bf47b88b411afa004c339876b043238a42af8455079e372c6758287036603140138e95093200a469a8daf004a159c43b80230a6a09fc42b80550299008e2a88ee50fc23c3c2d68ed11cfe1a540114029802a0daa013cb3b00062cf4004802f0d2e23043f080011a1e30b453189cb15b2118c59f899300f1008e50e81bd01e231cc776898b188a00b4503802680432d2400983cf000e000423b802f14ee1a84349869f0d32002459d8003167a1f845a08673103616a46048021004600a44cd83ef17ca39bc0df809b06f6021c4f3805504fe2fea014c673079e2cec5e287b7005214d422685ad0fe9008e0108b3b00062cf4009802f00021a7c5a08b490ce630241e786990b52206c00384770e361c9435086a30d2600243f08022804f009c7c1802b064d008e59f8b410ce60f3c59d803116822cfc0e68b3b13360fbc5f2809b177a021c26f84db00462414081830080632f1422787b7005214d4160844d0b5a00ca014c673079e2cec5e285c30ac60f842d6805d1d3d00860098b41005e00240018b3d1a1e000459d89cb0d421a7c5a4867318121f8461689e714ee27a402b8463167d002600080090e5e2d242c38b7f000d0026000800716921cc400984770012163c6a2400980021cc40038b7f1691001e0178003167a00045a48b3b168e274c003801f0aea1f8452480090e5e14241df81db167e183c0144009805e00045a389d31676001c00f87bf15ee002452481750f3a2a5c0018b3d0fc223045a4857514aa148c58989cb19b216b43218d0315ca05cc5a2853514b2266c1e78b090612333c4be83fd09762cfc06186530b6a108455d81c309e6289a004c00100062cf459d8007003e2d1c0178b490aea274c5a0802100620ca40048b3f00532cec5a387bf15ee1f8452481750081002601780011692001c2ba8031003e1cc45a38009039a025408084a0800f00bc5a3800700522d0459d8003167a00044e98a490a121f845a485870cd22c4c4e585ad08022d1429a86ef006a0322014cb47167600bc0018029167a2bcc53b803e8053001c5a38b4100022d2401785871676000c59e803113962d12003cb47005e2bcc59d8003167a00044e98b49007a001c34d86a5005200bc53b8b4715e6010c01c402996261f844e58c0f17ca32141e784d7133600dc5a08001005e1a6c5a483cf0d4a133405f8003167a215c59d87e10d4e1a7c33983d708720d5413f8029038a069c0308617019e1dbc09f86e112ba0ba419d4039967600f45a38001005e001c352869f169216342c789550d4e1a6c5798003167a274c561803713962d241e78553099a02fc1f589c70a5e14940178001007239e453b8003167a2cec5a0867300760d641aa8061038a069c30b80cf0ede2ddc09f86e1066a28b46ed81e71cde2cfa01bc037168d001e01e802f00022d1c4e98003167a2d2459d8b410ce6001c0018b41007a00bc53b8b4715e62cec59e8001007e00c2003cb130fc2272c6078be50dde0f3c01a899b000d010659d894f008206ea01fc7e1007d010e0178003167a2cec01c803f949232b46dc403d968e00bc59d8003167a272c5a2403b86ee1bac2ac866e8073000c59e87e1167500c623e8030805f2d2401782fe806f25dc51087a4805f2d040008bb7169200bc5d080358002206c5a48673079e000c59e8b3b0c4e0e7402e827e80632d243398553079e1bbc3878c090ce60fac5618e7901cd00be018802f1692000400986cb08d61f5a018c0010e5e004a017cb47169200040098587168a000c59e8b3b005e2d241448012805f298c3f08a49005e28ec5ff86ef046100be3978000805b3e141e1402b9f1a2892013cf8d1039) (ReplayFast.packedGroup 2 0xc00080071692161c27d4003800e2d0c0018b3d00022d2459d87e1001209dc09a8b4514c6263c2ba860708de00145a340099682001c59d8003167a2c6c6798cdd1afa157c004801d1b9a00a45a48b430362000437886ed002a2bf459882f51ee2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400084008001000000040000000000000000020008020000820000010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400084008001000000040000000000000000020008020000820000010000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400084008001000000040000000000000000020008020000820000010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 53, 59, 77, 87, 101, 174, 204, 219, 230, 235, 250] 0x400084008001000000040000000000000000020008020000820000010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j7.mp hpred)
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
    exact (j10.mp hpred)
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

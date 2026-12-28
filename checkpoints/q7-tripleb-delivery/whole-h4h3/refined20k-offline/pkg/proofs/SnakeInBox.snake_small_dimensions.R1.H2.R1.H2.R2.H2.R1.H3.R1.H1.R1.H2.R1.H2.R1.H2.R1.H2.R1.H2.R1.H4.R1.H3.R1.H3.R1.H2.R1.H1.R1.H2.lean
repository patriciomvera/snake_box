import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722d44c839)) (.fork (leaf 0xfa1742a81d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a472869)) (.fork (leaf 0x15623c45883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be35c63897)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x11620c05803)) (.fork (leaf 0x1d22a452889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d6334658c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ea1d432855) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e22c457891) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ca354628c3)) (.fork (leaf 0xe61ac33863) (leaf 0x123896))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13625c49883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021c436851) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae35469853)) (.fork (leaf 0xf21a433849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1c22844f821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee3a473867)) (.fork (leaf 0x1f61ec3983b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb4561234)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x10aa13) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac3382f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762bc5582b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4781f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1da39462865)) (.fork (leaf 0x1ee1dc33857) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1762d459833) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xda1a432845) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e27c4b817) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba35462895)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5602c)) (.fork (leaf 0x10e1a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x12622c41803) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xbd5732e4)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2d45683d)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1b43284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1a23346288d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea394718c5)) (.fork (leaf 0xfe1dc39867) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1622b448831) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1c61cc35863) (leaf 0x124898))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16e2644b893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1cc29833) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1942a845)) (.fork (leaf 0x1de2c45782f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ea354698c5)) (.fork (leaf 0xf21a432849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1de39c63867)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb8569236)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619c32863) (leaf 0x122894))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a224446889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc2782f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xda19416825)) (.fork (leaf 0x1622b44682d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c234466851)) (.fork (leaf 0xe21a433865) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f63cc758e3)) (.fork (leaf 0x1722d4598a5) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d232463889)) (.fork (leaf 0x1ca1d436865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63d479873)) (.fork (leaf 0x1722644a889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21d439865) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf61cc35863)) (.fork (leaf 0x1622bc56891) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21b435865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x73066)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a473869)) (.fork (leaf 0x19224444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc157b2f4)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f62ec5983b)) (.fork (leaf 0xc217c2b84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239464869)) (.fork (leaf 0x19a2444688b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee35c63857)) (.fork (leaf 0xe21b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12222408809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1a433863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d639c71863)) (.fork (leaf 0xf21dc39867) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca354668c5)) (.fork (leaf 0xe619c31823) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f636c4d85b)) (.fork (leaf 0xee1d439833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622bc5588f) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b635469853)) (.fork (leaf 0x1d21a433829) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x10ea1b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee39c71867)) (.fork (leaf 0x102a03) (leaf 0x139842))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb6565234)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1021842c821) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16224447889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622b45588d) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c2344668c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e43b869) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1151c7)) (.fork (leaf 0xd219422825) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c4768e9)) (.fork (leaf 0x1422644b889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xd219c32863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x6604c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c728a9)) (.fork (leaf 0x18624c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xbf57723a)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822fc5b89f)) (.fork (leaf 0xbe15c2781f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f63b47586b)) (.fork (leaf 0x11318d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646b899)) (.fork (leaf 0xe21bc3582f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d62b45588b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x128820))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13e25c4781f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3a4728c5)) (.fork (leaf 0xee1cc33837) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1b432863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6685d)) (.fork (leaf 0xee1cc31833) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xda1ac2684b)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043f879) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xba56d236)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619431843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1021c43786d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21a433865) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1822844f891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb255d2b8)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1d432825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b22e44c889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ce394718c3)) (.fork (leaf 0xea1cc32855) (leaf 0x110619430))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x179eec2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235c4b857)) (.fork (leaf 0xda1ac3284d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2402803004003004)) (.fork (leaf 0x1622a453889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d239c64869)) (.fork (leaf 0x11e23445883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xc357f23c)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfa1742681d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21b43284d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x14620c11803)) (.fork (leaf 0x1d22c454889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b63346588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d639c718c3)) (.fork (leaf 0x108175) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1e22c457831) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca334648c5)) (.fork (leaf 0xd619c31823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f636c6589b)) (.fork (leaf 0xf61dc3a873) (leaf 0x132834))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21e434867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x16629c51883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239c63867)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb5563234)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1021842e851) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63ac718cb)) (.fork (leaf 0x12223c46889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23646a899)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xee15c1b817)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x106a0b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1da3ac668cb)) (.fork (leaf 0x16a2cc51833) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1101c7)) (.fork (leaf 0xea1a432825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de39c5786f)) (.fork (leaf 0x114197) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1b23542c855)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb613425843) (leaf 0x5b036)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x18622c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1141bd)) (.fork (leaf 0xbe16c2781f) (leaf 0x120890))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3ac718ab)) (.fork (leaf 0x10e18d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0x1da1b42682d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xda1341680d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1da3346284d)) (.fork (leaf 0xde19c31847) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3945a875)) (.fork (leaf 0x13e26c4781f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ca38c628a5)) (.fork (leaf 0xfe1dc39837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de3ac578ab)) (.fork (leaf 0x16e2d4598a3) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219431825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61d439833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xae15429813) (leaf 0xde19c27847)) (.fork (leaf 0x15e2ac5382f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea35469855)) (.fork (leaf 0x1d21a432849) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb956b236)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xce19431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1a228448889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63746d89b)) (.fork (leaf 0x108a0f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xde19c17827)) (.fork (leaf 0x17a2b44682d) (leaf 0x167ec829a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234466851)) (.fork (leaf 0xd219c32849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x107145) (leaf 0x2023e4748d9)) (.fork (leaf 0x1c22844f899) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239c71867)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb155b2b4)) (.fork (leaf 0x17a2d4598a5) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1b232462889)) (.fork (leaf 0xea19422825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722844c889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1d439865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56831) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c63857)) (.fork (leaf 0xe21b43582d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2bc53827) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19226444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11e88c)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 52 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc217c2781f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x19a2b44888d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b43282d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x15222414809)) (.fork (leaf 0x1762bc568ab) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d636c6584b)) (.fork (leaf 0xd219c31847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xf21dc39837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c456891) (leaf 0x180efa2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca33462845)) (.fork (leaf 0xe61ac31843) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61d439853) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba15426845)) (.fork (leaf 0x1de2fc588af) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b635c69893)) (.fork (leaf 0xe21a432829) (leaf 0x12b826))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16a2a4528a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1021f43a85d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11b806)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 59 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1f63ac5586b)) (.fork (leaf 0x14224446889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23646a899)) (.fork (leaf 0xde19c2782f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233464851)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1101f7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021e43a859) (leaf 0x13783e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3ac728e3)) (.fork (leaf 0x10d1b3) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1a432825) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22644b889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc568a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x6a054)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13224444809) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc05792f0)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfe17c2b81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da3ac5586b)) (.fork (leaf 0x15e2444788b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c64859)) (.fork (leaf 0xe21bc2782f) (leaf 0x130830))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xba1540e815)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239462865)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13683c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1da394668c5)) (.fork (leaf 0x1762d4598a3) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca19431825) (leaf 0x12581a))) (.fork (.fork (leaf 0x10613d) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba3546685d)) (.fork (leaf 0xe618c29833) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615429813) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61b43582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4e01c)) (.fork (leaf 0x1ca2d452825) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043f841) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbc5712e0)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619431843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16625449883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021c437831) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433829) (leaf 0x12a824))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63cc758db)) (.fork (leaf 0x14227c48821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3a473867)) (.fork (leaf 0xf61cc3583b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb355f2bc)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d236464889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x10813f) (leaf 0x1e634c59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ea1d439855) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c457891) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee35c69857)) (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622a452889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15623445883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc3d802fe)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f22e45a839)) (.fork (leaf 0x1ba1742a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15626c45883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1be35c63857)) (.fork (leaf 0x1da1b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x12620c09803)) (.fork (leaf 0x1722c454889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d636c668cb)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc48831) (leaf 0x17d6f32a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1aa334648c5)) (.fork (leaf 0xd619c31843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a433829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16629451883) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239c638a7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb4d62234)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 58 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1021842e859) (leaf 0x121892))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63bc7586b)) (.fork (leaf 0x15e27c4780f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be27c4781f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea39462865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x10d1c7)) (.fork (leaf 0xea1a432845) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de3ac5786f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ba35462855)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5a034)) (.fork (leaf 0x1131a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14622c41803) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xbdd742e6)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0xfe17c2d84f) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba1340e80d)) (.fork (leaf 0x15e2b45582b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ba3346288d)) (.fork (leaf 0xee1bc33863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea39471865)) (.fork (leaf 0xfe1dc39857) (leaf 0x114621440))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x10f1c5)) (.fork (leaf 0xda1a432863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x10e1ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61d439853) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16eed629e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1d21e434865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021fc3783f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb8d6a236)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 54 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x18e31461883)) (.fork (leaf 0xce19431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16228448889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x131832))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x15a29416825)) (.fork (leaf 0x1da2c45682d) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e234466891)) (.fork (leaf 0xf21a433865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822844f899) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c718a7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1722d459895) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1b432845) (leaf 0x12689c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b22644a889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x202384688a1)) (.fork (leaf 0xf21d439855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21b43584d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x79072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15226444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11e80c)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2b81f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239454869)) (.fork (leaf 0x19a2b44688b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1b43284d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1322240c809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d636c6588b)) (.fork (leaf 0xee1a433863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4d88f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc39857) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622b454831) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1aa33462845)) (.fork (leaf 0x1c61cc33863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61d439863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x20230440841)) (.fork (leaf 0x17e2c45788f) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21a432849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x110a1f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021f43a86d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb6d66234)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x10218428821) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1a224447889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e2344668c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e43a869) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1d239c728e3)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1a432845) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023c4688b1)) (.fork (leaf 0x1722644b889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1101df)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1cc32863)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1766e55c8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x6704e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239c72869)) (.fork (leaf 0x18628c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbfd782ee)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 56 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822fc5789f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3ac658ab)) (.fork (leaf 0x13e2444788b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21bc3384f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde14427847) (leaf 0xde13c1780f)) (.fork (leaf 0x1762bc558a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ce19c31847) (leaf 0x1288a0))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3a472865)) (.fork (leaf 0xee1cc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1ba354668c5)) (.fork (leaf 0x16e2d459833) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xca18c22825) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61ec39853) (leaf 0x133836))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235462895)) (.fork (leaf 0x1d61b435863) (leaf 0x12c828))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x87)) (.fork (leaf 0x16a2b452825) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043f861) (leaf 0x124e42274))) (.fork (.fork (leaf 0x10c159) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619431823) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13625449883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1021c437869) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a433849) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1c22844f891) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x138840))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb2d5e2ba)) (.fork (leaf 0x16a2cc52895) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d234464889)) (.fork (leaf 0x1ca19422825) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f63cc59873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ea1d439865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc54831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ae34c63857)) (.fork (leaf 0xda1ac3282d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22a453889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1d239c54869)) (.fork (leaf 0x13623445883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc357f2fc)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2d857) (leaf 0xc658523e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23a472869)) (.fork (leaf 0x15a2444688b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be35c4b857)) (.fork (leaf 0xe21b43282d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x18620c21803)) (.fork (leaf 0x1d22e454889) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d63346588b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x11419b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d639c718a3)) (.fork (leaf 0x10a175) (leaf 0x13583a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822c4568a9) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca354648c5)) (.fork (leaf 0xe619c31843) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f636c6585b)) (.fork (leaf 0xee1d439863) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2c4578ab) (leaf 0x16b6cf29c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b635469893)) (.fork (leaf 0x1d21a433849) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1c62cc51883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239c53867)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb5d64234)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 53 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1021842c851) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63ac718ab)) (.fork (leaf 0x14224447889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23646a859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e43b875) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1e62d459893) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1131c7)) (.fork (leaf 0x1ca1d434865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x114a27)) (.fork (leaf 0x13225c4a889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61ec35863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x5d03a)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c728c9)) (.fork (leaf 0x14624c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11d88a)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f63b4758ab)) (.fork (leaf 0x10f18d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3584f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762b45582b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x19a3144684d)) (.fork (leaf 0xde19c31827) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3545a875)) (.fork (leaf 0x1be27c4b88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ca38c62865)) (.fork (leaf 0xee1cc33857) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x16e2d459893) (leaf 0x184f02602)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce324638c3)) (.fork (leaf 0xda19431845) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61dc39863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xa213c2684b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d21a432829) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x85)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2022043f87d) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb9d6c236)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac32863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1a22c448889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63746d85b)) (.fork (leaf 0x10c16f) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee19c1b827)) (.fork (leaf 0x1da2b44682d) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233448851)) (.fork (leaf 0xd219c32829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x109145) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4c821) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb1d5c2b6)) (.fork (leaf 0x17a2d459895) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1d232462889)) (.fork (leaf 0x1ca1d432845) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1d439855) (leaf 0x110619268))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4578a9) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b435865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23a473869)) (.fork (leaf 0x1922a444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc2d7e23c)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x10e1e9)) (.fork (leaf 0x19a2b44680d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1942682d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x19222424809)) (.fork (leaf 0x15e2b45588b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1da344668c5)) (.fork (leaf 0xee1bc34867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4781f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21dc33857) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de39c578a7)) (.fork (leaf 0x1e22c456891) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ca35462845)) (.fork (leaf 0xe61ac31823) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c23746d8cd)) (.fork (leaf 0xea1cc31833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xda19426845)) (.fork (leaf 0x1de2c45788f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235469895)) (.fork (leaf 0x1d21c434865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1de39c638a7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb7d68236)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023045e8a1)) (.fork (leaf 0xd619c32863) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23646a859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2b45588d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234466891)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x129822))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1161f7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e43a839) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1de3ac738e3)) (.fork (leaf 0x1141b3) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b232463889)) (.fork (leaf 0xea1b432845) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xee1cc33863)) (.fork (leaf 0x1822c4578ad) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x72064)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15224444809) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc0d7a2f2)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe17c2781f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15e27c4888f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac3384f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239452865)) (.fork (leaf 0xee19c2b837) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762d459893) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xea1b434865) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1726dd2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3646a855)) (.fork (leaf 0x1d61bc35863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x4f01e)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043c861) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbcd722e2)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619431823) (leaf 0x123816))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1a625449883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f636c6989b)) (.fork (leaf 0x1021c436869) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21c434867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822844f821) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11a804)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b6334658c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1d432855) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c457831) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfa1b43582d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722a452889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13623c45883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc4581300)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x110423bc5990ac511ce488847288eb0a1c4768473922a0aea238c769171e1d8a228c44115e211445778a9308cd11be3278add01de11b608b8119057111ae54b8a850ad511a62cd856288cf211c232c9e71351118e2b1846186ce0d94157428795da23a414388ec88bf2b741fe806d01cd117656e83fd00e2039a1aec35d06b60aba22dc33b06820ae222ccfad1f790e861d08dd488af0e846e9445587423742229c3a11b9d11161d08dcc82030404673443f8202339221ec10119c510ee0808ce08873040466f432b8656336221bc32b19ad10d61958cd488670cac6694431865633421a3c347197510be1a38cb888570d1c65b4429868e32d2213c347196510961d48c5888470ea462b441f8752315220ec3a918a510561bf8c3687370e6c6134413873630921cfc39f18310f461cf8c1686b330241e8835917f510361e88bf688172b6c430440795b6217a1f6cad70c2505a656c8168829f2b540a7408f95b2023a03acad500e90f7e4278aee82132b7c044841902110f6e374876687b31ae435d8afe87af2bbc42289e71355012e0258047104a1a92086c10d15bd0eae6f38de9059b0b3457543a19b9200046e543998fce1fa43f587ed05760e2e45788b315fd0d7e0368068811b19840468ae4868f32bc1688cb08657333466781658dea1bdc572816515e10ca665e8b33197d0c966748ceb031d040666d82d519b903d664180f51909002e0058c9519063214192800b074e0ea464a810118923164635800b192e31cc63e432598ba2cb462f4101990a320c61f8b231881002e1eb81010752316c1d38c4d074230f41cd8c2d06560ca41a3835f07160c940058fbb1f722ef2005c00b17950c961928bd887170e2c5f1435f86be2fc21a3c34718010ca61948c1086570e6460f410187520e9c1bf839b073e31bc6388c5d18be31646248c4b187e310461c8c27183204041ac832b17f22fec5fa8be902f62f9a080cc091806301408083aa87af31cc64043d187a22f941608be687a30cac5f443ab8d222b7a1d4cc4f05a631421d3c37f074230ea1bfc3a707520dfc1ac832b181630346028bf917f62fd45f4817917cd0ea61cf8c1a874f0e6c61443a187420e7c1cc8c1c87430e6c615439f9826000c60a439b98420b3c611439986520dfc6074329868e0ca45ff434786be0d1c5f7435f87160d7c5f0438b87160e647dc8fb717750e660058bc887170c945eb437f86520d645fe4329868e0ca45f6434786be0d1c5ef435f86be0dfc7db8fb517710dfe0058bc686bf0c945ea435986520cac5f54329868e0ca45ee4347868e0d647da8fb3176d0d660058bc4868f0c945e9432b86522f6c19583471f623ebc5d9434780162f02195c325179d0ca6194832b1f663ec45da432b80162f0a194cbd1064b2b645e6400b95aa2efa004c00916f2002a18cc00916ee002a181c00916ea002a16cc00916e6002a16bc00916ce002a003c0091696002a002c005161e001a16ac005161a001a169c0051616001a001c0051612001a000c001160e000a168c001160a000a167c0011606000a160c0011602000a15dcadb15ae2bea15ccad915aa2be2158cad715b62bda157cad515b22bd2155c00b15a60022154c00b15a20022153c00b159e0022150cab500150a7e559800a853729ac005429392e2002a148c96f00150a3e43d8006851b21e4003428990ee001a143c875000d0a164388006850721bc003427790d6001a13ac83300050976417800a84b71c1c00342538e0a001a119c703000d08c63808006845f1bfc003422d8df6001a115c6f9000d08963638002842f1b0c00142158cf2001a109c677000d083e33a8006840f19cc00341eb8ce2001a0f4c66f000d079e336800683b319ac00341d78cd2001a0e7c667000d073632180028397190400141c98c7e000a0e3c63b000506e631a8006836718cc00341a98c62001a0d3c62d000d06963158006834718a400341a18c4e001a0cdc625000d0616301800283031804001417f8bfe000a0bec5fd000505ee2fd800282f317e40014177800e17dc0024175800e17d40024173800e17cc0024171800e17bc002416f800e17b4002415d800617ac0004157800617a400041558006179c000414d80061794000414b8006178c00041498006178400041478012177400541418012176c005413f80121764005413d8012175c005413b8ba6002209cc5cb001104de2d78008825f16b4004412d8b560022092c5a70011048e29f8008822714f4004410b88560022078c4290011038e16c800481c30b5c00240df85aa001206ec2d30009031e168800481870b3c00240c18526000205dc291000102a61478000814f0a3400040a5850e0022051c285001102860bf8004813f05f4002409d82f6001204dc179000902660bb8004810705d4002407d82e6001203cc13b000101ce09c800080cf04dc000406581520012031c0a70009017e052800480bb028c002405b8142001202cc09f0009015e04e800480ab026c002405380c60002028c05f0009010602e8004807b016c002403b80b20012012c0550009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xe4e1c98aec8ceb0b543844673859e01a2072c0e515b903be0778adc81cf039c56e40e981d22b72076c0ed15b90c2e1858ae88ce30b04013430986122ba216dc00505b512962528af08cdf12b457844ab89562bc2254c4a915e1018600180608cdb0b44364422184422b92111c22315c90a2e003828a865f0cbc575431386262ba2188c31115d10c361868ae88cd726ac5774669935a2bba333c9af15dd199644e8ae88cc722845744337866e2baa196c32d15d5198653f8af28cab1f1c571464f934a2bba2b2c56515e519161208ae68487090c5734245848a2b9a321c6ab15bd190616786448c7f1abc56f463d8d4a2b7a31dc6ad15bd18e63538ade8bab1aa456f400980121752215c2d10f4a080436486ed15c9107e5778a4b0ae215321cfc42b083e328c6528c9b193231cc56e811f15be320c6448c77073e18ae62e868318bd107e20f8c830c562b746398c77073e317405a8c5e8a1f3a342878e8e8c6f0bbc17a82ae82c72bc42cf8af102c60e9a31acd1d0eea347a087c10f15bd18ce3b683da8c6311c41158771057518be492892d15fd17862f08c06883f107c64645d38ba63df2316c5d31ef518ae20f8c8e8b9b173461945cb8b96310a314caed109225744744627913e2ba2312cae30fd61f2a308cf4f1ea218442978af08c2b14a428d8afc8c272bb41f883f515d2212447846119e9e297c7a8460f9c760d0c71e46059ae21fbc6b946039d1a245c747460192ca2b7a2ffc8a300722b722fec78303ea0aec2fdc005057117e66d7826b1b5917de6bf8d811ae235cc6b28b491ab917d64938afe8be71f64572430f861e2ba22f8cadd01ce2c9c07245ef859612b22f6cae906262c4c18745eb9226243c57f447788ee2bca2f4c64f15ba03bc58980ea830f14940c384ee8bcf221c2f2c60b113909ce38a8719056109ae4118ae704d609cc572882d15bd178e573824d0a0508f6573824d047a129e1058209055d123e32f86a488471bcc3af44158c460cce1998aea8753129c57843a78a5a15e21bfc2c10c090d1e391871d05610cae57286eb0fd21f72194c48f15c9040646388c3056103d61df83bb15f903ce71d834d1c79002e19485e302020cac1cd8ccb068e108c20a800b06fe0e9c1d48cab193232b462e8c7301e6317464c8c2f019e2b72079cc37189603d462f8c5d1936326461f8c4101e61a2456f40f598b2311c62b8c6d18fa03d46484415882a319c6398c7a884731cc2118c7d1926002c65645e3864a33d2194cd091a0e178c1948cf88bc70e6c6638437087e10be1928cf2873710bc2f1841f19260e6c2118c7e8bc732a420f8c8d190632146538c9b165e326220fc39b18e631ea1cfc35918c50e6e1ac841518d10d6620f85e30bca0e6c1cf85e106b117962e68c348bc7172c62245e18bc22b7c602862318051786601804f1809177e6dd80071b7917766fa80051bed176e701888d1c091766763841b1d91175e2eb8aef1e8a29347a145d795d23d0c28a8f448ba72bbc7bb85711ee917467ce83191f3d10967d280091f4d108e20a8c6d084a172c1d38c48882b108c2e885cd082917462e58c468b9b30bc5718c3100e22b72192cce9064a2b9c3938cea843f087c57245cb987e022c62045c595da0d4414e83948b870b1417782948b771ba43b2427795de0a1413b89a48b6f15fc537856c8b671f3457145af947628ba2d6c96d10d116ae51c8a2e8b533c7c25f8f208b4f2bbc4d58b9f1359167656f81e704261a9a2cac8e715d916463e28ae283ef07dc57e422b8ebe08ac3b1458f904a1bb43af458d81020ae22c0ce8d1d1e0f0c4978aec8aff15c457745698ad22bca2becadf0d022084352457b95d6116c15c80430669031e1d680c7076515e616584a28aeb25fc4c082b0831f063c38b8ae68ae32a5457144fd89e613f457e456f816e02e41574561889e1134157455b89ea13fc57e4557915a22dc15d455395da23b45cf88ee83af2b7c35481d70d4915464748aec8a9b269c577454b9e3e27ac7904545925624c415d45438efa2bfa2a0cae704da14fe0c182448a7b0b2c575453b895a2cd4253404f809e2baa29cc78f0f1a2bfa014c02915b914ae43f82b08a4f3dfc2d18f808a3b1fd43f88afe8a331bcc57845118ece2df43b2450f9242247415d450d930e2614158450b91022272198c33115d5141e6918d388223044456f450591e22bb2281c23d15cd13ee0e781e90d5513e67ad82d91eb913de5a2823c87873a341e18e8e89e33c7c79089f913f60aea276c2bb108623c2274c3530ad102363888a2e8117022c0468ade89cf397c73a44dd9daa0b5c76b44d19f0a134226bc4410ac513565b0856a89a71f8c57244b189623e42268c4b11f1d133e4f289e315fd106e20d8aea899b220c44e44cb93b62bc2261c6ab16fa1ab2106cae5041a2b8c260c7e90fc512ee4268aee89731b5415d44878f3a1b220b6caa5090d025604a853502d912de3b78766896b2ec451744b3842a084c003876f106112c67c483031f15123e412848e8923147c578448f9542121e37987d8890b1d7c5c98760847f08fc573447588ea2bb211dc23b15cd0cd6575833516aa0cc219ac33515d5120e17182dd055d01c6038864f15d9120616886cf0e2a1b22122c245168e08fa23fc3c1077a0ae223ec80d101e2bfa23dcae70b7a08240ce823a88f3) (ReplayFast.packedGroup 6 0x8323d4caed057611cc326868c8f4f2b94379865f154a17ca3d2caed0c9a1caa3a5caef0e821dba314c74b15c90f7e5768a930c510ab61ef82ad15d91e8e5748501006e0c2a3cfc6d71416193a3cec6eb0d551e4604580850c791e3e423864e826704d40998afc8167104405983ea8f1b084c10a869a8f17182c1bf478993162bcc225c44b13122bc23c3c2d508fd1dd6576864b0ee72a4c395420f83b2083c321472b95da212439544c195ca1bac260476f95de199c33488450dae0aea144c669051215323abc94f12ae133a3a8c6d70d491d3e4bc897b05611d3641f86968e97194c3f5874389a62e44350474193ce27a415d473f853a0a5239ec2c9052901ce03c80730ac51cee0ee81e108fd1ce62248447055d06b60d68b39035d1cde0ee81e105711cce064841107d514ee29d8af08e5f15c457744038806257457643ff8e5e25541ff8aec8e5f2564574472d9d363a741e18e811cc639b2395caed12a215421a1c8ad06862ba238dcadd01de2c74074459f95e2167c0b084a28dbb01bc07546db9cd23a0a366ce691cf91b2e7208e5687570eac71546199c2e38aa2efce171c61176e2ef85da8bfb35dc6c645f98b9a35822f0cd4b1ac117766a58d66887310e469c4325864a34522ebccfd1a2911161928d0e886b33f4687441d883a17e4721441d8756177471643ab8756107421a84451bbd0eae1d58e18883b175c20e86dd1b49175e2e986db1b1d174e2e886cd1af117462e686cb1ac517362e685e11a99173621c85d71a7510e621884391a4910c619284311a210d7e167801306ba0d7a192c427064a33fa013c00f001a0b040238483004d172620d896880d30b3c05b806d03fe01a22d2c77b03da17f2243c71b12f60b4437786d1090d14d6533861888432b2c556440d959625aa140cacb10c909fe140827e856f108415b40978842025a15ac535056907ee29a81fa82a314d40a8416b8b4a05aa049c5a5012501de2e4807686b30d64644840d0ba23282213c359084e173464544f989f2174a36fc6df0ba51ca678e8f308e4f3c6c79847219e3a3cba38ccf1b1e5d1c5e7788f068e2b3bc478247139d66115a386ce8b1d411c267448ea08e0f3a2c74f47059d123a7a381ce5f1ced1c0671b8e4c8dff38e472646fd9c72393a37dc4531c450e866cc83a08df3366c1d046f79ade360a37acd6d1b051b966b78d848dc735046ab443f9a863562005c00b1a6110de0058d2e86b310dc1ac8c64886f318463c44259f261092217cf931f310e6e1cd8d1888270e6c68b400b8736002c68d439f882634021cdc6e3085e10fc21b839f07363322371c4131a091b862098d02884b3e5421244b19f0e12c22e9cf710ba518b67b6862c89f33d0427c46df9e7e13e22e5cf3d0b95176679d85ca88af3b1422b44559d86115226ecec109ba176476744dd89ba3b722fcce290bbb0eac70a44539bca114a21ecde3087910ee6f0843a8bb7377421a43ab888a176c2ee8ddb075637aa2eec5dd1bf1176e2ed8e06874336ac1d044339b5210ca214cda70851177e6d1841c888b1b7422285df1b4217e46d845df8bbe36fa36ecd8b0db735d4366cd5f0d9735242f0cd370baf348421ccd0d08630c9467d4427993e1032192c5d1064a10e42188cc1193a109a192c32519d9174664385cd98c231d21e8cbf507a111665f983d0884b116421285d11f4510962128faa88b311642e685d11f4117362128fa889f313e47ac85d71e9913e627c8f648b97172c7ab85d71e95172e27c8f6288af115c2ec8ed288af1374770445588aa1764768445589ba3b7a229c45308aa0eac6f944558bba3802229c5db1c1d10f621e8453075637c2229c5dd1bfd10f62ed8e0c887710ec21e83ab1bdd10f62ee8dfc8877176c7054435886a10ec1d58dec887717746fd44358bb638221d0c3a1086a17e46dc44358bbe371a219c457086617e46db44338bbe3712214c455085217e46da44298bbe370a20ec453083a17e46d9441d8bbe3702209c413087a0e7c662843488270c94678440d881a10ec2198429198510361928cee87a310742e585cd08260f4420685e08d931b7457146c780722b72362ceb91d6e1b1475b83ff1d711b164aa8aec8a87244c487854308e5118e579859708c51b0e579859b08c517d67468e8f0b0217d235dcae7031a178a309c3ef0c2516ee3b685ba8bdf2bc42cb85ee8b8700042e144ad94ba2bc4531853d09591ae6167808700d11abe167806d06aa01a20a1c2d10326057c0a1420d8402083213cc26b04f10da6579836908d111e623c8af280bf1dec0f68c9b19321adc2fe812b15b9015602f80550761018e02b8063076115b61db8b21076109065738503167a09022b3caf30ada2d1c2b344fb89f62b7a055c2d3015515ae2b58af28ac7158c57946ad8ada2bca251c4a315e11aae3f08ae48d531f7457246a78f962b8a352c7c915c51a8e3e78ae28d431f7c572469f8fb62b9234dc00710610e361c68aec8d2f000441a42d985b229b234ac9a915dd1a464eb8af086070c0c55b468f93aa2bc22e7c9dd15e10c6618c85ce81d703ac56e467b85a619ea346c8ef15d91a2e4758aec82d305940b4416782ca2b640b3408f8116023a14ac00105291a264768aec8d032294574467991462ba233bc2d102850e3e1c78aec87230e445764395872a2bb2216c2d70859))) (q (q (ReplayFast.packedGroup 6 0x43249dc87f0e99228643f86968d071b2457740b5816a1a0c56f428d8d0206a414647b195d2212451c86810f7a0a3614682ba8f3719f43d842038f36080c572410f95be045c03f810e80bb039c02e80e888d32bcc1008468869f0d3c05e840f114107b668e8d1f03da07d415c48ef835e02640d8486f95be17545c0863a90530d44164873e81c7038c15c47d986b2261c4518c828c232bbc41f841e888b2ba41848b590621109e16a82ba87a32bbc3088f190e5224ec3ec439f90522b743158d0b073e344c1e88c731a4e34a468e8d1f086a017c21344399052342c56e83d118e6111428388df0871100e308840311de392c72e8e4510dd1f7e308840311de1f7a4c9c6110fb11c4e201871289bb100c26e46e190521b822edc6c50bb510ee362843a887b1b1421e46fb8d8a1bea209c82908251fee414839e864b1fec4148324873720a41cd43ab8ff620a436283aa8bf320a43fd85f88ba320a43fd85d0883b1fec41486c5083a395a4c5c7fb105211122e9c7fb1052174c6c6498990521fec21c443190521fec218498790521fec213435990521fec1ac45cd90521fec2e68d668dc7002c371443f801610fa36fc6110dbd13e630884f88b9718442e545d98c22176238bc8ef0e2d1c56477871488ab100c22a445788063ad422b498391de3bb24bac8ef1ddd25ce0b0867692e30b241d6496f83260654157496d833a067c157496b8bee35146a74969946228dc57f47fd90021ff415d49638836259457582cb0759257e56f8419021e04340428047055d2576303842d15f90f3e126818d035d03b60768b1101d50f1e3458b9b0d110ba61e383cf15f901c60388ae285cb0b9417482ae92b72b9c0c485e292b32b9c0cb894384ca090a49dcf2b1e5a152c7858f12925f3c7c46a8f2092532b9c13380b10c8924861ff83f11295181e19e833f15f90dfe30d860706fd24767138aeb1c92392c48cc60f1c5e384470d49179c8a391c3078e110c31241e34f8b970be51e6e3cd8ae291ff1fac32986a891f727ac2648af091e3106c196443790821532005c829086e002c685885e8017104c00548ef9dc61e247724829997a2bbc3648cbe8c23184457547fb87a22b72362c7fb10522ba2201cadd0d8a100c57448ed8cfa196432048eb95ce02c4136882e91d302c40c5889891cf0634472c51f09dd1e2e33f86210f15237e31a8cf891b32bc4165851f09450dd60c5889686e32bb432689310b2900fe1ba837101cd00a601f80290ce10e9e1d38af091ab282c50482ba91a70fdc2008afc91a32b7c33e86590c7d150657380b10a81230602a806301dd22f6045865f076122de1588347115922ce20d8965076d1e7e3cf8aee915b19fc310837e914b0b0c1de856c906f20dc42bc8570d2d228e64d811f193121d643a85ce851f2bbc57488450d020a3c327442b85621b441a38ae3056215d421548a187de0faa44fc2cb081e0eda44ec67d0cfe0ac244dc2b10a1a1bc424047c78f8e2b9244cc047112f00ac33841a3834606cc31c489587fe0fbc4a5417b82f605e431e48938c86068431e489195de2ba415d876f108a0a3c34047cb95ca194c3e5475195c61fa43a8488f95c61fa436b85b290fb2934577422f8caa08bc353487b858e0a5243cca3915dd0a8e57782a3053a153451c8ae890ef00bc338407b810e01a2035c07b00d521d6142868e90e71ad43598afe90e32b9c126818d047d1da63b686e70ed121be72d87df9ce63a143ef46798cf21a02436c34505711fde57382650fed07a63b682ba839f07a40e7863890d72b8c3f5864d10d32b8c3528b870d4d219e32c85f286b331cc1ac445980de1cda1e8c45900720f42432ce4510c7386c71748619e3e282c790402581d60094073485f9a3a079468f43d39d1a0f4c74747f58c3e1fd2255caf107522d54255485d9dfa3c4a411c4230de6208a427cd1d0f06347a425cd471a9d08ce57286e70ece08cc269483995ca1b9c35582330ecd1516136823e842b3a342a28e8e83d708540f58688906b2b9437384d304661d82419c505040e1542176c2f305da0aba0fec1fd03fe0aba418c263047d20be573824d030608fa416cd1d0ef6347a414cdd709763762201ceb708063ae2128cd710ffa35ca125c25104962bf2330cbb10cc1209e3798a5d0846208e0d187668fbf1c3439687131d5e1c5422a87de90071f9c4014807900e2bc233ccb7b0cf1204636b89e90c9d1e7657287e90f39203e03880e69017326c64c812b02620ae2403c2c90a75201616084a690071fb457f47ff9d0a3a6a035c06b0ce51fee6eb82ad1bb11fde0cb823a8feb285c50887628fe3069c0cd86388fc708b43b347e194ba108a3efc7191dde1f643eecf010fb73c5c79547d98dbe1764258862d085e134421245418a822b9a3ebc1a5037218e22a0c24d0a811f561008ae50f7e2e0c10647d38fd60aea3e8c2f305da129a385c70b0e1e0ac23e7cd4f1ac91f3632586408f971fac35047c98c9a23ca3e3c7eb0cae1a82118c54d0462199a3e2cae704762cec32246098c120dfa3dfcae50dce1fa435547bd95d228e4276c849035319940d4868088eb2bb423a84730c9a13b23dccaef147225dc3a5420d8402083457247b395da212454985508f63196c32045178a2e13ba3d7c7250bc51eb6573824b04c209123d5cae70496097c322420d8dce) (ReplayFast.packedGroup 6 0x1e9a213c3cd1256109a43ecadd02322a8a38bc4291af63642312c3ad16be0eba117c625045d10a638b84288bb71c5c2ed44338e2e10ca37cc7170df10e8638b83a087571c5c1d5441d8e2e1072213c42705711ca643e851515d111667848af108a63c5c1e887291dfa264c77a854b1e550e561ca8391054a1162558caf1059617bc04184a283eb00c40fa81f293ab0ab44ea8ae2863315dc18c4aad95ce16f43fb4aa995ca20943798653120d2a8e56e80310e35016e1db805b07592a7e71a891c92b300dc1e748db9302284a425cd7f0bee181442548d7840e236c46b828c91bb1b2447d82b88ffb1ff457147f795ce256459487f6907323745d5869084672b941198b8310712a661288ae2952f35f46a285e0952b3bcc77e421f91f6087a46ec8dd11b6193a348c8dd11b61532347caf10d1e2eac3484a9192ca2a42079ce3b1c7a03cc4364a91913a0ac4442894a93470ffc4a887a2843f1b244d1407d95ca099c111807d043d2a36041866e950f02c456f4a8195be2b9c12686f694ff188445a48539c76155c71e46d38da61fa43b6867485030a0442949b3880a26ca53dc6ed0cd929e655e8af294eb062c01349239086248c3464a7395ca2a6c3f686a88e2f367c12c8d9c87371c5c1cd8a711a250e6e1cd8d2a94e3347468f8b431a15124616082f509de143424843579ca639441ab88c915d929be57786d9109229b63278bab0a991e3e5778a930fd61fa43a0878f057529ae35b86bd057529a61a28aea94cf197c44942bd857a0a52531c8850c1106460c887ae94c32b741fe80370be102b6056835e8f432bbc34a8b9d0cd10ea63d08ae283c7078c0ef8afc82c3004c0078af10e7216640b083a894bf33e42eb8d271a52217c685843494b32b9c05e824d09ef2b9c27b823e94a72bb44aa8688845f08bc15d4a51907a040434b4a33868e1d7a512c26b04ca1a823b5ce971d32180c73c86cc8c4729740f487110ed5013e311804f15bd285657886f314ba1a3a4bac357118a2bb245ac8250845213679385ca8def2b9c2818b2b0485112e578859708960e9a372c6f70dca35c46b98d691aba2d246ad47878b7a15842b14715840224a214fc54d053e19aa315cadf190618ac1ac47139c7638f430788b515d118ee0dc81a50c7515c63a58aef0e8215c45c58a930cd60f5c42682bb0f0e0e52362c7130d89115e22b86c48877115c38a4429885210ea209c4131a551c5e1cd8d2c8d8b25d438b445392ea3c0a21ec43d0d8a114c7124781887a388222ac43d1c3d033675884548197032c066477d87862bb410a87810efa17d2508c52f14ba2bc2297c52f15d5096612c8adc93eb05c450a48ff8aea28ca44cc015144921ee0ab89f48fab080c3ea478b82ae2842387c70f0f1520a647f8ae48f5f02bc44c471f8e3e1eba2ffc97715dd179e2f38ae888cf119c57745838bfe2ba21afc00d06bd110e397858282bb0bbc43d415582ba05521adc44706b50b9e173844310511e6e466879a937b3c7c79085a91379130e2618ae6878f0f1c576437581720dd21b1c7970c8e194432041ff83fe032c1b186b88aff17042bf8a710ad10ace1568ad5056521461568ad710a101d603880748baf1b842eb4a4f84d6207c12246dd8dba2b7244dc797113529361358267120f241c5724a4991162224158442b88562b8a522c849152623ca521c44115e128fe4248ae890f7110c43d4a3d9d5e115250aca1515dd01260248670946b144c18c4a3385620d1c37687951425289639c887a819b03341574a158e821b5c34a4a138da219b2508c14d1176216c4fa47e395de1b5c2a686951422094c3f14a0f95e616fc2b446618cc22bca4efc26b104d27760aa82b08cab2b8c4ee8654939b277c577489b8c9627320aac15502961e5444d40bf817e031415740b5816a2b72506c7130e290d261a4834b15f927ee21889890a0e217c68549839d2e13764c18eab09b927e65008f2083d31dc40f449f78042007c4058adc869738ec1a58e3c93eb15d44208696869338f471d834915d50d2e1a58aea93e723241a98aec8a57221429549f195e615945b1856a8b8317045638ae6836b06dc58a81b493df1a845c686a88fb32b7463980b518be1f624f6c18903160aba076c0ed15b9277e36c8a3b0a9927765cb859081c3038415c49db95ca356c30289d99aca35ea4ebcadd18e61f623eec5d912ea1f724eacaef1506199a4e8cae30fd221a20b6c16d15c9273e46588cd05612736466865d0c810d6e1ad89cb853a0b7443d49c995ba02c407f871a85d7067c00682eb005a271a2fbcd810bee356c6b244c384862ca411d43338e82173a198caeb06662d4c198448d89862b7a245c48b091a0eb24e3c2af0ade19c24dec4c515f926e605f89b4861b35c43fe8d7283e709340d8404195d20c3c5a6830c807700ec02080e483df07bc0f98afc936b021433940ad815a02bc15749b387f22bf24d7c9751e0126b6165856c9357022c1d849a991aa1d04578816109551b2626389eb15e112ee57786c90c9d0ec61d98b5307610ab615684bb15d10e3e5768395163a0e3a4d0c9a115dd269e5748145006e116c187407180e22b724d2c501035d268e46a80030571268634a8b890ccd267e4988741133b000c1e682b8835f00dc0d7499b82be128a4cbcaf102b219dc04e83a8930f216c34b410d8086)) (q (ReplayFast.packedGroup 6 0xac248804f03e61d8451988370ef505ae104816a83f32b7c0fd8aea80cf2b9c58e806703f22b7456f84e309be07ec575427d961a2bba0fdc20911d22c5a0fccb1d15ce019c104883909c62b7457884df09ca20940928aeb145a1f84027889702d7129c23085c282cf082409284df09b2138c2728aeb041220c40178460824b137c05c856f08c22c8a033c83915e22b740f58ae7049a2af426f84e509c2284426186f713e209ac575806715c60494571883900ce13842728ae715ba07ac12686f715be138c4d18503016a2bac05c84c304d62af458e8af109be1364169862915520d8c3ca8aa70ac60d4c2308a2d1066269c3f0883d02d504960928a2d143228a4411874a824b136427284df09c2138c28b813b15ba09345788ae90bda1e8c4d280370682101434181f311de0ba40518167024a09e4577827d12ee11940fd877b03f10ba626c84e515d22a5401b80a303e5019e26c84e509be13842718ae715ba07ac12686f715be268c28180bd016a2bac28b8a2b0172130c09d8abd163a2bc412484690b361b0c1a98ae305d22bbc50c8a290f4a019a41cc4e315ba07ac4d18ae7049a2af458e8af109be136427284e115ca080452c84f7048e092426180b9016a2b7c09d8aeb0a2e28ac234859b0d860d4c57182e9143228a441c8aeb15ba0b4c4d387a515dd20e657780679106137c272872b1092056459589a500ce20e2595c7bd051a1d0418dc6d713610ba657485ed0f46269c18d840501020ba41d74b278c321b2a4d3cae9134e2692515ca2b12952c9641e89869647170c5754a81904a18a2399c36107e21cca3fbc6210a1a192c47641eb95c607ac5498aee83d707ac2928aea83d72b9c58e84e515ba13840f584c304022b943fb886b145228645168a111502209456f80b110e12a06578863310460aec58241eb83d62b8c5498aee83d707ac2928aea83d709ac3fb8a29143228b45788a110c6607ac572882310d60aec58241eb84d62aec55c8a29143228b455e8ae7163a2bc456e84df09c61384508826715be11a41a98ae303d51fde55e84df09c2080c3fb872f13e11fde3fb852515d51fde270820315ba1fdc5728ae30f2e1394261826b145228b457887e115de273442088ff0c422a023fbcae315762ae42728add09c2080c261826b145228645168abd15ce2c7457884df09c628443fb826715be11a41a981ea96431e543cb82b083d72bbc58286d90c6219a432689e3134607ac3448591101a18ba54ac4d909c62ba454a85ec963f2ba41f8830a963b2af45794ad79ae22b5c6b946ed971a1d8a059c36107e202ca336c6ed0cd918c631982bb0c3e18c258dc8490b292c6613584c28cab2b8c54986d90ca92c5e31684a69617342c5854b138bc217f2432ce2715d62ba4709860f10c9236e38e86ed11b52c4657985970e7a2c3e2538562961b1ef43dc4b0b93162c1a584c3d305720f3674683cd1d1d2c1e28388df13f5245e7138aeb1c3a38bc48b499d9d1a3a3c1e9899d04292c16577884715a52c0e42085508ef71dec3c182ba82d71884158416784f2059c0b5827a960335c46bd4ad5834206cc3b14287850e07ac15d46618f322a84330425f95aa2b9a124cae70492097c1214afb9d1a0f247474ad5849209841214831805e170c253430f95ce0924418402f95d200bc3388323061d2b1e1e18e628c5b11842e144d18c5a134254acaeb0a46181a4ebc9651295149e56389d688b3149c22c43d18a4e114c1e88a9493f72b5456389fa8807149c1e8435786ae149c2014439958e2b5421c47df8a4e1f7a4c9c52713251b2e1ab86ca8e070d5c38144e786ae139a192cac706490eae5638ad5075517e65638ad50bf117465638ad50ba1262e563898a8ba72b1c56a85d293132b1c56a898888632b1c2184359958e0d62283cad50a0d173656a8ac70b991b8e56a86e280172b540058d411ab112c629384b089a3149c2684af986ae396a57bcad51a7d2bd656a8d3c8fa70d5c72e46e995e21ba44f484ca8d2b1fa43e944ab805e009a20ecad506ae2b1c713841c844b237416988d4842f085c112854c88cb211c23284ab0d2912ee3418695175a12ea255ca09095520e646c86770d0620e2570cd7d1a8e178230dc729036106be51c8ae90e5228ec0d746098c36182256dcb5706110ebe20d8965075d027e51d8aa28013105c004409d813e02740db415990922aca0a2c159028a19da293c52715b62bc47bf8aa71f01149e2938ae495b73dfc2d08f80887f2b5469f843e95b335ac2fb4ad78fde08a45724ad59a66080c69a496b95ca35746b4896a868738ec1a18e3c948326bc78b48578e460d1c0808856811b29040464ad395de279c33343558bfa176a034c08706aa01a235cc2af0ade118435c4ad1876a2c941db439788fe0d4c1cb446588ca2bba567cd71044e35ca4ecc2291a8a35cc6a789d881db2b7403783fd01d9091e133818d049a02c42de8246959b2b1c56f8c85114610c2565c2b1139e1a5a564c9d7158f317405a8c5e875335446b28a968407080c1d48ae689d3166c27448a188aa38ca443c8cb11412206440888705612b0604383ac957f2bbc51c8666956f0ddc1db4ab595da16545d4868a95672bb44a885048e1f22143874aa3974e28ba4cdca5d12ee28ba495caf10e720b2c4cd41438e72050a265c4cb1742173a3d3cae5104a) (ReplayFast.packedGroup 6 0x2a4c57745c9800a29aa206c40d0b912e260db86830a992e1e0ed834700022dee57384c3048a02e425345378a6e059a5bac9ed0a0502ce55e80b2925310a42fd8d9081672b0c5798ae915ce02cc2df8add05d22baa2c6c18903162dd44f640b39d462dec7098cf90ff60e6c21f8af71a8a354c3728d8907421bec57980b315ca2b9c1008d5d1e122bc45718a111e662bbc77989770a962a8c3948add049a1704494862b14be2bd44b58d4f1b2a3594219845509d32bcc2cd8f6915d239e45758e270c1e38cc3808e490fa61c0c3ef8af910ca10a46c88d7b1ae235cc1288b87044e26743828a0d0e32264c7958f17135e28f474d8e851ce2398c1a984e907060df41848897006a0c9c2c64b7b95e602cc5728ae70e4a2dec2df8a5915b92dee39280b31b1235747098cf90ff60e6c57b8d451aa6285c5138b3315ea25ac6a78d951aca10cc22a8af30b823a8c7098cf90ff60e6c21f8af71a8a354c3728d8907421bec0598ae515ce08047b48f0915e22b8c73c8f3315de3bcc549854b160a2b7426185e316d21f6421a85fb1b2210a470d8a9f1c6a1f4c37e87030fbe219457c45fb9aba35ec54b8b7b061908a66b88d73061a08a411385fa970f35c46b98229044e116a5c2c4531e2d02ce56180b285d3103c16f82e881672af45738af3016616fc5748aeb081e0b7c1748adc96cf176c29b86c1964617f22e7c20109d102ce0598af115de152c7798ea31ed22bcc7098cf90ff60e6c21f8af71a8a354c3728d8907421bec5738ae30c0a2ba47848f3315d6389c30785cf15ba149c1268a5f15ea353c2e0871516cd173e7098cf90ff60e6c21f8af71a8a354c37283a10df6389c5748aeb0c1e1c045718af115de25dc5088aa30a963bcc75186051e1239e47998adf190618ac52f8af51a9e170455d8ad91b2a10cc22a8e331c921f4c38187df15f221942148d911af617743798c7313f6326c64c86bf0d82173a26cc79509b12e067098ae915d6389c3078b2696ef08241058ae909062d4c2538b7588c2269a059caf315ce2dd45a3820904162ba473c8b8116ee0b940598adc96ef36245718d4515e62b9c1008d5b168e3da473c852714be2bd46a789db1b2210a45bb4b819b122b8c6a28af315ce08046ad8b470412082c7b48ae90c56297c57a8d4f13b636442148b7705ca2b8c6a28d891ed2356c3158a5f15ea353c4ed8d9108522ddc5798ae715d22b74174840f15d52dee427850696f3000411e4b779c2633e43fd839b087e2bdc6a986e507421bec3028d691afe365421984551c3638d437e8a9f0fa61c0c5788aef0a963bcc7848f331d461f7c4328af896eb1c9457985c116ea2dac56e4b7595e617043928f6915ce2ccc57a8add049a130c37b8ae315be2d142938cf916d210d46418d451d46285c51386051e122bc45778a930a962cee7798aef15ce2b741268e131b1233e43fd839b15ee354c6a78ad91b2a10cc22a8725087e1b941d086fb15d239e47998aeb1c4e183c71986ff0a6639246ad87d304ca1c0c3ef8af9068e219442084290a9a36443418d7b036a177421c8b3b0a0d2dce573856f0bc52dae57380bd0bc52cce5648a5e826b326c09a8c98882310445994b6983b6342a5b3cd5b0a6523a617988e880bf141c4fd805f1a390e5e208849480ab01541cb4b5f9d3639b451e8e8108ae260c1e84b5b9b2a10ca58fcf1f11ba3c8224ac597092a2d3439c497195d200dc58f40e18b2e0abc230897080a3016c02880e096b3349c57a430986120c2a5a9c0b9005d2d462418898969f26744c14b4d86ce2cca5a5c5a51a3d2b061b38ac0969323fc5a2c64b11d922662308899055d2d0e7228af8967f00dc0f94b3d9a3a2cee02f8d1e86130c5c1844b3987b21d02598cd7b1661019601d82b880b3016403283b0805f2ba4171802e966f00e401b8664966b01c43d948ed8f2e23b216dc33b05b52cce04283ac966338bc6c884291c352cbe37589e90dae1fa433a4b2d8e52169a595c5071aa12c8e28385e0963b11fc2c647139c7638f438988b115fd109e7468e8f07a6109a58bce1d1c5d109e4988426962b17841aa4b0d9d022b867228af91cd90d1671d83451c792b1e4248abe8277187c3b041138276284408945379a3a347c0f682d30ef514ce73c8d691096365421984551aca35ec37f8e331b22392421487d31c361c0c717835684ff354456341138226028c299827904fe14da563cd5b13b635945704a9b9d02260a2c6c3b707660afc2c64a959b2210a2531c5071aa23592071c3b700b6038a45ac04f116a2b7a515c2c5075901f6044807c94271ca45514897912e2ba24d3c2c50529266621488d790ca2be244bc313162a0c422e7ca3715e225a42678a9b0b9d20e638c89af0fb71f6c4c94831933214123d1c0670a3e2baa316cf1f044a3c82270ce6f1d021dac5638e9689b31bc45094491909228e418d446595de2a4c3dc40679586019a1d5c62d055d0d06016802685d30d841f880bd07d507ee30e8a6283f30fc451c8a9307be184c325888111ad07ae577816b909228e4549854c82cf0eac20e86cb024b183c708406780ce1494575406795ce2b740f5824d157a2c7457884df09c6139427080670e5e27c41048ae316fe0494122826b03f2080c1048201024a2b943798ae309be136427184e509c228440b388ed0c52220c575816b112e)))) (q (q (ReplayFast.packedGroup 6 0xd9c4f680b315ba17045b984990b2e2b8c2358aef12ee25cc34184671de6130c3158cf916d210d42f180b504920d4c7318ae91c2636243fd839b15ee35146a98a5f15ea353c56c8d950866115456f843f0dca0e8437d8ea31cf23ccc30786ff09ce2e9c55e8f691c4e38cc72487d31ce23a143868a0d044e101424c859715ce0804574803715de2af42b5897708d6093424f8a11168a086407883ff06121ca4517854d10820d1a078c94b075e04bc30a83f9079203c4344807101c9089e6ae8d651252089a202cae9006e1014289830884a3170457380ed0166126455e8468844f219457c8e6d1d021cb451e89af0366100c6b88d7304a23bf41138b4e852b1a0c33440ed8166127c24c80ed0b8e119456e8aeb15ce03241b0888311d21a4c57385bf0e4a1c7c11e87d105291a4e0c28aee8d0b0bb42c6446595be2bac2e38ae701da0d8457280b3093e12642cb8ae3081e227c1d686f3104a022c4838aa10ace0df44418b4508c9171e57380ed0b7e2ba456e82e915d503b657585c115c603b456f80b3093e165c5738419169a2e9c2558ae90b8e2b7c3428aee8b8f2b740588aef15ce0934574895115ca1bcc4248977030a1ef439287230e3a1c7c1a3823f10ae080c43d826b0d2a171a342c64b12a2165c3ba8a4506a62d944d644ab95ba072e57380b1006e29d45a8820912b5044e06284aa81db2bac0598ae50b822e9c5718b4509322844296811301da0d4c23240ed95ca2af45d38b450b2e2b9c2b385630e5e080c07681ca822702cc2968ae515ba170455e8f69174e2b8c5a28cf90ff60e6c21f8af71a8a354c3728d890742356c6b486051afe3654219843d1cf22ba4709860f08aa1bfc08983531cc6139c7318cf90ff60e6c57b8d531ab635a457286051afe36542198e1308aa342c7518f331de6149c1cf843515ea353c4ed8d910852386c54f87d31ce23a143868a0d0365044e5748ae50a5a20943798ae7049a12642cb8a110ace158c39782030412082c31480ed09062d442c68b5306ea1ca40278323160a2bbc3b08a33112e1dec42089550225171e4e986aa88cb25445778a39109225dc54987b30a9a1eec0e5caef1092061446d8abf0e460d1c4e28a508367219457c8e6d0e5a3a0451e89af08063bf426e8e970ed60f4c1e68b8103da072a059cac3016503b63798985104a2d143fb8a3281672b7407680b315e206cc10184650b8e2b9a232cb6b0e4a220c0c28aee836703b456e80b303662b9c2e3824d017a13dc3928af111060614577427d95de2a4c13e41b395c602cc0768ae715ba2bc457281b31106093405e846504d60914392818515dd11965718ae515ba119456f80ed01662b9c2e38af10366220c37986c1041608243428ae515de2a4c49b827d0c9a1fac3498a4488cb02cc57180ed15ce171c56e8af115ca06cc4128629126e1192360caf115ce02f438f869d830a2bba349c1e709a51a1e027837488cb220c57784650f7a0ba4575468585ca1cca0bfc2b102fe28ca330c6290f3a0aea0d9caf3150a19820d0c1b303421d82206c2d501e503b656180b315e228443428abd15e6170457380ed04021c940598ab91576285c513840d04ca130c56e468583b62bba278c6051ab9103667c8d451b122b9c579820116662bd46a787250b363da444189511e122bc45718a111a162b7412687150bc6130c56f862b016a10d44a5841b12c2389c67c87fb073610fc57b8d530dca0e8456c8d95086610f4392888312a23a8c73c8f3315de3bcc4248a930a962b4c0898667099e1dfc68f85070bba10345778a9304d61c8c38e88830de608645a28761068e187c5288465059a18943d2440d9aba17ec2f08d9108521e0471986fd123a1f4c38187df15f2245c2ed85fd1ae21fe46b940ed81662bc40768883030a2bba0edca3912ee2a8a02fccf900bd072e36085da830b28e44cd4113966e2e32076cae715ba09345138a170e4a35145718abd15e617047b48abb157202cc73c840d016a09140ed8ae7049a1c9405a824516d209ac2f18203030a2bac5728d89110625445788f330de6044c67c87fb073610fc57b8d530dca0e846ad8d6915ca18146bf8d95086610f42938a5f15ea353c4ed8d9108521e047138e330dfa24743e9870318e62bc437980b515d62544751864b11da072c56f8c8509a629cc45187e70fd61c4c21c85e10bfa176c48b8af91ce63a14386872d147a115c22c84dd09c2059c3658d1d1a3e18643c285a50ef63844401811701da248a089c347000220f441b823d166e2e3408983410d0219940d4839907da134c29a86930d0e1a12206cae715ba09345138a170e4a35145718ae5157a2bcc2e08f69157602cc20688eb15be2d145c3440d92a2220c4a58ae70e4a36247518af11cf23ccc391840d0a4e33e468584350ff60e6c21f8af71aa61b941d08d5b1ad22b943028d7f1b2a10cc21e8a5f15ea353c4ed8d9108521e047138e330dfa24743e9870318e62bac12689511e122bc432588ed06c62b7c64280b111462c1c2f085fd0bb6245c57c8e731d0a1c343968a3d08ae116426e84e102ce347468f884f0b4a1dec278811710861f7c59b8ef50e361dca206c347000220f441b8aef15ce09345bd826b166e2bc457286f315d62a4c5c4811301621bdc11e820306821ef434086650d2a0a441f684d30c2e1a742064b8d9712) (q (ReplayFast.packedGroup 6 0x1ca41a28af112ee2594128889d0dde04d441884ca868b0ffc1a1c30915d5090e5778965091a2bc454989770dd22a8c5828725048609ac31e88930ea60aec26586b3099d0ba605a87c484f72bc4552885b130a285213cc2dd134d09465d3894a8367196c246413591ea23dc34740c995ca2a9432f88250de6241a059ca5f15e902967238af880972b0c02540938b7e0ba2048c4f11af501ee3928aa280a301441db404b80962af45794077990a0d6203ace331c921f4c7388e850e1a0d5c5068e2f0e32386c4c984291e56364478b89db135e353c51e8af51d36349c3be8d1e809702cc03d804b00ee024457385bf040228443c4844708922bbc0658a3900ea2b72048caeb05960eba03bcae700f616fc5748add05d22baa03ac8830e3e28ba025c0b300f62bac1b0859715ce2844165852d0a52103c02d83ad036603240458ae515ce16fc1b0859700962b7405e824d026a1f44104820b0e7a0d3c44c858d11d200ac5bd808f0122024c03b827b00ea029413c4135957a158a064cadf0192104409a839711d22b7209acadd11d204d43e8873d094d06ce57385bf15d20ba456e413595ce16fc12840a5814a03ba076c61f0c7d012e57385bf0f12111c2248aef019628e44248add110628bc49b87250e3e2cdc11e87d10ce224f44a4804a80f72b9c0d982010b8204d457180b315ce06cc0768aeb0b82220c4a882010b2e2af456e807b08d6158c1a9836706ca27b42f18b73016a25cc3418aef147221243d287750a9a193c51385750c1226a209acadf04ce1f140588adc80f72b9c10084470892089c577856f06ce01ec0438b350ce503b62e08ae90166165c57582cb079202cc575852d1a1617047098ae703663a8c0768d8919f21fec1cd8af71a8a354c5718abd174e2b746398527073e093438a843515ea320c6a7805f15b217746ca843308aa3bcc7138cf90ff60e6c21f8af71aa61b946c483a11c261bec5748aeb0c1e1c047198e490fa61c0c573824d0e2a320c01b84051ed214b468582cb04023c2c2cb8e791e6604d457382011b12284479987890912111c2248f1f0ade13a438f8342826b27c42b1835306ce0d9473189ed1ce209245b98e8502c225cc386812d141a185457d813507f23a6c1848a3d03560f4468e84dd0ba23a5c6be83451d010f2656f8419169a12aa1a2cd91133239b21a1c729145d089e5738447089227b45b940058a0e00144ec81ec83672bbc0d98abd1ed22b8c549888312a233e43fd839b087e2bdc6a28d530dca36241d08ae50c0a356c6b48d7f1b2a10cc21e8ea301da3c2c0598ae71e662bac713852d0b82342c56e8527049a297c21a8af51a9e276c6c884290f02128467c87fb073610fc57b8d530dca36241d08d691afe3654219843d0f02389c71986fd123a1f4c381888315d6149c21a895115ba2b9c1268c7315263a8c7858f33157a3da41138c830162125470887bd1c3638bc1a283431de5089e7b48cf90ff60e6c21f8af71aa61b946c483a11ad235fc6ca8433087a1e047138e330dfa24743e9870315d63a8c7858e7900be17842fe85db122e2be47398e850e1a1cb451e845707a2137427083c9044e3bca250ce3315be1bf448e80b1092a1f4c70887bd0e06386c1a28e2f06863bca1a2cf1f1e4224bc112887d0f490d0e48e87d315d639e4113835715f20d0c1a28b67122d0f2667c8f1f1e42282426384c9101614da02fc50700be347a0d9c1b315d5089e73c85c10fbd06ce57480b315ce089c0d9818903162d44105849e836702cc5748add0b82125456f8aef15c62b9c57280b30a5a089c56e8ae90b8233e43fd839b087e2bdc6a28d530dca36241d086051ab635a46bf8d95086610f470984550c1e1bfc68585971cf22af4293839f086a2bd46a789db1b2210a470d8a9f0fa61c0c77983c90366320c10581ca879333e43fd839b087e2bdc6a28d530dca36241d08ae315ca18146ad8d691afe3654219843d1c261154574860f0dfe02cc2968a110b2e089c56e8ae7049a17041e4839f15ea353c4ed8d910852386c54f87d30e06342c2938435006e2af47b48a93080a14a475180ed1e1639e477981b30412082c5bb848316a21ca41608011017221dc47f857516f60c8c4208aa3112e2e3459d83f9014626f224fc5c1157a118a24ac2cb0b2e072c232c419169906ce7b48ea31b123ccc2b183531cc639c4742870d141a06ca1e4c2cf03962d1456f422799f21fec1cd843f15ee35146a986e51b120e845718ae50c0a356c6b48d7f1b2a10cc21e8e1308aa2ba430786ff01663a8c0768f0b15ce39e45088f330f12122478f8ef315ba00dc113872503162a8c3948309157a389c1fe85c11ed238cc73184e706ae38bc70d84291b22276c6a78af514be18ac20c8494844f02cc2238ae708922b8c6a280ed1e162b742b7824d15de2a4c2448f1f0f1214b46858ae915ca18147518cf9142209142e085e3047a157c5a983411ed21ca456f8c830c562a8c5a28a5f086a2bd459d40f19116222447f40ed8166126424f80ed01e20ebc57540f181e22b9c07682010166128424c859715c62af42e0846b08d20d9c1b289ed044e2dcc56e43af8b2e2b9c10085bf081e2b0456e80bd04a32dac4ad8684844f19dc3418aef147221244bb854c81e32b9c076820101e2099c2e087c501622b72078caeb15ce03b4100825106ca) (ReplayFast.packedGroup 6 0x2af423b85990ad62d8473184e70e0e31cc2968d0b15d2183c28d8b550a52101401b8d89174e33e47138e2f092619cc5a180b5017206240b089730a8624840968b8106120e7c25581ab1a3919ce5618ae7092602e424f45fb9cc61b6a249cac315ce0934281895b0316127a0e5cac3026a2ba456e8ae70b82124c10581ca89272b0c2e08add15ce2ba409a8493022602c44ad849e880738cc72486490e0a100a2a1cf691cde3a1c74d8a3d08ae0f4426e8e970db6398c2cb835306b62c3a1f8c03707e2039a293c11304410b9657380bd07e2093401b87250e3e08fc10480fb01fa0b944e3836b07d50c7e57380bd15d20fc418f45158d2a1a921cfcc9b0266326218fc2df112e0c7c19183eb06ea0e7a24bc5970ac5124e09a844715ce2ba408984a7005d100e71785fd16863a145af43df9c22100a1d9c35301ea0eca077c0ef01d21c6c03883de887f3a1c74d41f19a3a07c468f44038bbe0294713861887f325445598b7f0d1900166ae8ae50bf6001454b4373969634721a1c9ed0489089e78f821f1e4108861ad845f055d05fe68e877b1a3d04de56e83fd007e039c1c48566805f2af450881350f1200bc57482df15ce16fc224844701962b744b8871f142500be09a802f15d22b9c56f84470b82112405f87c504c6044c39c84930f122d5450881371546145456e8405006e0c241fc861508c210640428569025e0ee209bc71f15b900be2e08135088e11243c48a1115d22b74202803716e61c94551851506120fe409b8ae3009625945748add006e1e245088ae7026a14b422485c1088e2dcc3928aa30a2a0c244aa82510cfe2bbc51b8a310ade0934322826b044e117c1678b4901e22aec5778a931082157c3f1850510aa00bc3d4413795ce11242238b73031615bc1138493092e2b943d5861508c2021c2b48137044100be2a1861f0ec5009e09a852d009628445748527004e2af45d385c106862b7401b830907e225540bf8ae9068600dc1848ae7049a126429382010b8e2b7c4b28921016a00bc4ad846282ff2b8c5748ae715ca032456f80b102fe082c0e5417f8de62a9457387c504d6293441386570cba2bbc3a0897706821e2c4f0817f120209421a1c72913362bba013c04b026a1264293849d19f21fec2968d0b1a26180c7998ae90c1e384c6c48ae70736002c392871d15ba1c8c1268a17157a2e9c2e08a271ed2009c100847714b2171c27b856b09860dcc7518adf19061f6405a872f04d6398c4b2843518e6176c02f8d551aa21b946b585f715de3bcc58284b116b61e2c713845505621c04719865b09ce392444985fd0e0e28345718e2715d2183c7098b49061a35741d48a951c3638bc5a18e6d1d0e3a6c51e89af08063bf426e8e970db60d0c5c040278b822b8c57286f3154a00dc573824d0e4a032456f80b1004e2de421f439595da0ff41ca46718026003c49541438412004c0a140ad8026005405642eb8022003c175443d8df210f21d0c3a1087912c61d086fa885f12c421746498fa61c0a315c7d31ce517f63e98e708827104c57b439b87362bda219cd970865176e6948af48b4716845788aa70b462b922eac1fd0d71174e3c38af28b93292445b42478402091a2e3c71515cd16360b989f48abf053443d455384b2204a29bc8c7168913664bd84d886831e5446d40af815e0d0225dc4bb15dd132e2658af0829f1a0c0a74407859a101a205c2cd0815149e55e8af28227062c0894295852a25ca017c18b005d13c645588a9100513a630f85d489c3326c64c85c9101504d65618134898f19743e644ab8ba6176a048c091075112865778a391092153222cc95112ca09420c0cae5120e18f43788181056110fe573872508530d1c122865d1499104638c87da8793141c2ee43af92aa0ff42a9439f86da0dac1cbc9ed04790d0e2ed8d451625090e573826704021f1209acabd026a2bc40258a1104860d0c4bb8aee8487090c578897715dd090e573804b026a2b74126888312a22bcc5788b250b82090c4418af112ca094433e8347030a2bba121cadf0e2a090c5728a1512162b8c573824d15be1c5457286f30162220c52682450e4a0614577434395e62b9c2df8af115ba02f44418b2506862b9455286f3142a132c4858aeb01262bbc4a881db0f7a1d0438f834712921924101864086872bcc2df8883017a080438f869c85d3259444e825084872b9c552890515ca0944100826705d104d655e8ae315e62ba45738add026a024c57541358096180c7098d8919f21fec1cd843f15ee149c52f8af51aaa1b941d086fb15ba04d456f88a318e632144fd8d5115b23654219845515ce093457982430e2a09fc6c884291c3638d437e8a9f0fa61c0c1a18e631ce21c1c57286051ab63a8c7b48f3310ca2be47368e871d3628f422b845909ba3a5c36d8b810bb617f46a285e086872bc4573824d0e2a2b943798aa501622ba401b8a1107fa2e9c1a1830915d50d0e5738af10e522bbc347899b12161c94526823e84871704579413595ba2b9c1268af315e2012c06481350b821c5209ac04b15e22ba456e8037026a1704579413595de04d45798ae700962bc4064820112ca2ba401b824d1422196c33e8251129a254c1ff8abb15d60c243948242826b0d145788347026a2ba450883fd0bfe2a8c3948342868b22243c5413595e2284454989771546))) (q (q (ReplayFast.packedGroup 6 0x15942e080271282362467c87fb1a16344c56484350bb62b946ad839b1aaa35a44258b5b1c2211542b2800b0dca10f429780271d46230c4638aeb1c4e147c71986fd068e220c2c78aeb0a3e389c5aa85971c2236245738ae515c635146a789db152a386c57788c51192159c3978563118e230c7998f69117239e44a887bd0aa2269c1938317076e38ec1be8e6308063a3c10a88cf0ea1163e3c488791545159601388c515e5152646488c50a911546402842a86130df41c189ad06122b7c36385c88a93165c2b18b110416082424145439a9e276a299c8810b55009e577802714f1096612c823e8a4f38bc570443988721782283c65309a5017e56f8c8300bd044603f8110896b38bc2838b151c391276067842c886710cc21e449790660a3428240cd9d2e0332249ca4713c6199a237c7811c651036206885284af095c18c411b95ca1b9c3f4811a885f11844da44258ac20eaa1abcf1f1c5e3bcc1ab4405922a1f221f0cb8309a50f763a7893b05610f46101856886db094c3d0436b85621d3c191c6d10a99009e3d1802685ff177404842f7911e1d4412c80710be10b9647782b8853721044c341fb8de621d20fcc42f084904de5758e270c1e14ca08ec59b1581009e5618026800b0014580411b89a62e0c3df40ed93b62a52065cc9b14d6326203dc7770ef22bfa025cadf15aa03b2017c04f0b1d009e0138a39142204d402585c115ce00bc572807b15ba02f4126888309ee2b9c1008725031228bc25a80cb0f1211da03dcae70402284403d8ae7048602c456e407b95be01ec56e402f804e012c50881350b8200bc56e81fb026e2b9c571854106822a4c1058203049a02f44248a39129224f449b894715722aec59b80ef023a28e44248b3715c6226c5498ae7049a02f449082e5101e2a8c4798751023615d208ec68106d6203c1f783e107ba184c0fc890f12260b543ea86e708de09ac40b8a69048a2bfc19a87250536047209bcadf15ce2b8c5498203049a02f44248a39129224f449b8947166e03bc17b8071101e0fc41f787bd026e11d217bcadf0cbe2b8c549884911e61d44488847314d618ec437819b114d07ee56e802f004e04d42e08b6b0e4a28e45088883096a28bc3c481aa826f2b8c41287d4823b013c3b2411b83f611ca07dc49d0932158a01fcb6f0ac900be5738027109228e45088135009617045d3895115ba0934571803f0b82012c0138ba715ba2b8c573824d147221244a88b3714220c8c2e08135004e2af45d38add15c62b9c1268a391092254459b8a11016200bc10480ef023a046c07d87250e4604dc2938aea826f2b9c058877508562bac0008113047903ee573820904162b8c1268a391092254459b8a1115461e2407d83fd026e16242a48a350c2a2baa07dc9510eea1ecc2ba880f05820bdc44c8aea805f2b9c12680b115c628e44248951166e191438f8aa30f1200bc07787b301fa03ec40782f705fe0cd2191cadf08b2197c4b2807b0a6e02d433f820b041203bc2ba8aa30e4a293c1a0842b0faa2bac56580010906215419189c6807f1ef41e88abd174e2b7451c884912a21a043de866515c62b9c1268b3715762ae450885410162171c1a08405040603bc08e811b06d6192c326803f144e1c943918347159608fc42a826b0faa0aea01fc80f14722844551878912fe0db401f840107061ab457585890c290db61018a9312a221243ba83f908ea10ac11986e702f2205c1b68764880b2b9c12680b114721bdc4ad871f03162a8c3c4846287a32b7c22c807b0a6e02d433f82030aea0dac551864d0e4a293c1a08b490faa2b2c42a82ba86d72b8c54988f30ea20daa1b6c29b0bd50dae48a87b0864729ac0278638863f044c1ad84a680f728e422c80b50cfe19f42f1857500f5009e561802684ff0d6421a4027804e2b742e0831f15d5072e72485fc81972b9c1b5836d01962dd20d5c361092d009e0138aea82c32b9c0c18942805f00fc53083890ac9009e5618ae715ba09345d38ae9026a012c5718a9303962b7c4b28027088e112401784a70ade0804160818b05c60dd45728b49149e013c191865f1082157c31e87d5112e18e442a893507fa29ac2f48550804f384c5618d8919f21fec1cd800b026a14b46858d1300962b2421a85db1aaa1b942588ae90c1e072c56f8c8318e6017c6a88d6b0bee2d6c22a86ff12ca009c56e8ae7157a3a8c3018f330b8205847098ac31b1233e43fd839b001604d42968d0b1a26012c56484350bb6355437284b115d2183c0e58adf190631cc02f8d511ad617dc5ad84550dfe2b8c56e8ae7157a3da475186031e6617043028e271c66392432481ab0402082c1048d451ab609fc24185e1152a0d5470d85df17022d0c737862b1d0e1c1c74d8543147a0dd422b83d10646137444b8e9707fa17ea0d5ce131586362467c87fb0736002c09a852d1a16344c0258ac9086a176c6aa86e509622ba430781cb15be320c639805f1aa235ac2fb8b5b08aa1bfc5d38ae31c4e38cc7248649104a14dc32f860512ca2a4c5738add049a00dc55e8ea30c063ccc2e08d450bba35ec54a8e1b1c5e2d0c3158707092602dc05a80b9124218f42a183090c422e043948b490aea0d5400088410bc20abc4f68b891ab606ac4b9416195ca35742cc820108ee0ea42b58a9516c2386c7318a9f0bfa35145618ae70402) (ReplayFast.packedGroup 6 0x2b8a3b9c1170db90af614c82bc8477099c0fe823a80831404020476b87820e423a7ca39006e2ba23a1c06d13711cce31e811f0d611c562808b3e8e1b005c00884610b360eb2381cb590c6a02ca37fca8d09451ae64bb86b88df705340a4814b15211be641f8986852f0a5c15e403395ba00cc08c80e88123024454a46ef9d321372012c02508fd1ba601c8662877b0ef415f88b2872b1cec1ca411195be045c08840ad810a02b2365cae5103e241a363cb57065d1a9e5748849099b2ba451c84cc8c030e0c1c480e489e32bcc2cb87390acd0e6630088a9073108be57186a709e208ba2e1c44d0b851b0639286b994ba2a8a34ecae70ade1f14105818e8a7f2b9c126853e8d270abc241804992de01221a1cd4f12d635ac425418f95ce09341a1409f831e027a1b7c36f156d1a3656e824b0e3502ae1e0807f022e02aa344c2cb00b517365638aee81232b243708d1316b235442e6809115c500c60f0803117111a166ae84aa8cff2b7c64288a3131519e63c484a08ce72bb4463877487eb0fd456e467188fe0e3a332c50111cd184e440855f056113f627e8aee8c03200c45583988bf72ba4525822a869b0d3443645f98f221aba2f8caef147625dc2f845f789ce1c122f6c4f3067e17b22f8caef0daa27a42d345eb809a180226fc4df092d163e2c782b08bcf22e4544891302b10a6e4bc829a8bcb326c35f8c9889db13b457444fd9526179225ccaef0e8219a458284b88627181c27e83128bcb2bbc5258a6e8b5713745868e968b1f2ba444285e48acb22e4202405980b20ae22a8c67915d115265788597156114ce4fc8f1e8a5f197c2398859154a2432293c5e70ae90dfe1bf82b089cb164c57e44e395e2165c46c44df95d22ea446381010a56179226cc9e313ca2ce224cc59300111256027804d0c790dae549836a89132544295894a887b14040c3442395e2165c33843eb881e0faa1d5c60d115e229a17fcd451a9e0bfc57143a98e862b92013ca111586009a017ce1d0a4d009e013802f0a5a2baa184cadd18e62b3209bc2030f89019e20481e2805f0c242e08af115de25dc5718ae5005e13642a58ef300ce3624013885f19f22b242eb8b591ab61fec1cd8d551ad2212c5ad8d451a9e181400586e5087a3c2446288b9118e3da457585251e6614cc5748e1312823a8c09b43579c921922184caf3118a019a09ac3550c0a2b8a033c0670269073657185f90c0a0d52017c02f118e230c1a340fb8d2a1934352407595ce02f4417402f805e009c09a852d15d500be013852515d5009e013802f118a1704579402f80ea2b94017879315c500be6c48ae515c618146ad8cf90ff60e6c6a28d531ad235fc5ad8d0b1a2600bc5788a65004e01d40e688c3068e1e540808a7f190a0d6421a85db1a9e002c37a843d01f6231445c89411d462bbc57286051ed23ccc7848af11ab6076c2a58ae91c2604dc77940fb95e2299426f84e515ba03ec3c98ae281f7073410186f315ce1aec26180b7017209ac46188c514662bcc07d810115d60b441d5422b947e199207dc62115be2b9c0c68ae704061bdc1268adc80ef01dc21a4075958603ec2e0802700ea250475140759a8a33e43fd8d0b1a262b941ab8825190a0d6421a85db1a9e2b8c3028d5b0736354c6b48d7f00161bd46c48b5b087a0c247998027118a3da445c822b00ea00bc5788a651e122bbc77981db0a96384c09b4357845603ec57383571d462bac0498adc86af009c0178af114ca362403a822b06122b942118ae3118a231c46188b906ae188447f8aee86af2b945788ae30c0a356c67c87fb073635146a98d691afe002c37a8b5b087a3ccc7b48f091a16344c6428359086a176c6a7835715e229940ed8aee86af384c5778ef30a9604da184cae715ca0c24135882515be085c56e430984561404573818d004e03ec4648075005e2bc45328ae50846013c26f84e315ba25641ba8683061218845758adf0b8602c411e4309918e0404286866c845703ec2e08075005e2bc4532822b15d2076c577422b95d62d74573818d004e03ec4648075005e2bc45328ae509be2b742e1824d16f609ac211804f06ea129c37b8b7315be0b443108100842f02c443840fb804e23145794075804e1c8c38e8100805f2b0c017405f81e60b4c429402f80be17040178203004e017c53e88c901f63c2c575851f06ae183c7138f69039a36242978cf90ff6342c689839b1172230c1a385970ad2158c10b8aef1de62504751851f068e14bc3c48aa3146e1ca42448f1f1c26165c73c8f3316aa356c572800b15c63514302879511fe354c37a8309058235a42588e6315761ce46bf870108ca2d6c2738adf08aa2094310822b00e90d5e5748027005e017c53e88c9039a080c573852f1186165c1ab83470b82085e10185690ac62bbc3978789109228e410b853286af2db42de856280bf009c4628af2805f15942e08cf90ff6342c6898c73159210d42ed8ae51ab60e6c6aa8d691096002c3728d8916b610f42a88e1308aa2ba42978565004e2bac30786ff1c4e38cc724864915ba22e457380931d46147c79988c51ed2230c46383471cf2125456f805f005e0ea42a48a950932122470d8f0b06ad15462b285c1004e15942a88add0a5e2b94575851f15ce22e446188c7092a0d1c56f802f0b1e1522017c2c105c60dd401781008aa3)) (q (ReplayFast.packedGroup 6 0x25e421b420f856e161a0eacaed117214120bdcaf10a5a108a0b4c14d15be20942e4896502f5058e42a883b159505766b48d7e82672bcc2cb83530acd048e4ff8a0515fd0396579835309e101965798ae700ca082456e8af1016e02e439c859707ca170457940a994720c2a04ac6e70da501965738add15e22bcc05b80b90e72202c5738add0ade000405c8af306ba02f405a80b115be2bc405b87391652019456e80b115be20942b780b915e60d7457880b70e722bac4e5863702ba0b1c574888315de28e435982ad15d22bc428f8af315ba02dc05c87390b7a123c05a80b115be2ca42cb881309e217bc2718239046a08342b9857707020de41c2816511ca12644598777024618f4246820f0266105407285570dd10196032808b0cbe1964070841b0b2e13c416488bd0d662bbc571837b06ee1cf41a088ff0b92188401c886f01ca04c423f86ff064e2baa032cf3315be2bcc1ae8c831d462bc439c8c7315922b743d5800b1ed236245738aeb1c4e272c1638e110b2e0f0c278872f0ae615dc5718d450c0a354c37284b1045e106c4b2896311660ef402d836f1cf20dec1bc837d0e7a39940b18b5b08aa38cc37e87850e0602545758af1074e0754296815b00ca0cba04ac0950a52146c18b839f1c762c2c17f8a951c361704201409581521bfc10e8169012a023a117caf115e60d7456f882515d6272c7088ae715c62bbc5748e271e660004564863d1126188447f85370f2e399420881c9045e080424f422f95be209431e8621112612345798ae914722b8c2e08ab9157624cc11788450d2a1a943bb89950eb21d4c551422f95d228e45718883099a1a04117839904ba21a41f685350aa510466c48af30f56002c5738af10b2e35146a986e509622b8c3028aef14723bcc1e186e11d463c2c7b483630b82127c497848f041a356c42982bb1ad21c044228d7f09ce2d6c22a8e331c9217f43838a0d082226bc51e8e9b1d0e39b45a18e2f1c362a542a180b30e061b64689864f1a162824403480b95ca1704247478595921b845788d13064a342c405852d0dfd058e37083431afe1c0c6b48d131ab6058c685451595c621144ca85148a6b14d440a46b395e6165c27883791179123e57982010f0d102e56f8825091d0f3668e8d1f0efe1e1457f428190a20a0420541b187a60f342138737006a06d40d886831659136615486b309b10b6e23f82a505b52006156880089af135c57945c395e611a42b18ae50de6170a409caf30b2e0f92274cadf0e821364274481195e611a45b183e48e9f2bbc4bb87410576211455f473f858a1cfa394c88511590c2e3a7872906162ba2402c03503c206c2400c4bb1342199c39481ac8ff326a425d47e585761a5432b87e486172b6c185478795e616641f2433b856214ac3c3431186760c42185c7290e9e0c2a3fbca5714622a8a3efc667171619aa3a2c6d90e891f6e56784e08b4b347c68e8d711ae62b5c40085a48ed72bb4037876a8e172e7431341fb83f62bc21cac395036119b6385866c8fb30d54186cad706190c4615283108b3b237455f41cf8b3a073c2ca47d395e2147c22085ee87730d4c23f83b889af165c26b41d98d5607642f9477789a61ddc34f47cd857607a40d287648bf7182c2fd430d8c0a0c345728003159e0ae23e4caef12ee27323dfc7710c3a1d92238c61f0ee211c2365c6cb1632241a3ddc95105d11ece10182010f4d0e36326867a81a709ac1368826819f034c067838c8f570e6c56486e08f5302e40168048828f16e424c4141828e050430a84988f2b1c4452e8aa28a8708045718d450a851e46135881d047d146657285a30b2e1464483478b92ae253c4014787939e128a119c69515c505b6572816d0cae2a94379823310460aec3a0885913c11de62cb835311491d3657984a7007d061e31b818684572ba44a8822a8df32bbc36c8a3b05111b56345807101cd1b0e56e80eb04991b0657389ed0bc5137626e83c31d2d05ee32f817a807f2bcc01f85688d1f0b2c20c83b88bdb1c4435c45e781aa035c1c645c38b46165c34744e58b1613922cfcaf10596167a2d0ca53055a0c2a29ec17502e6228c0658ade8a4f1b5450589b08827104c68e839b0ff633e45a08d1e89bf2bc42d08aaa87db2b7401c83ec86270b8418944d589be2bb211dc23b15cd012600880488123262404844c7975a149a248ca930921128e4bc86f889270634360443d85c217b2200c2e10879095e200825687e30fc456e43f9917e131a1f4c49315dd0f9e4088aee835706ac579415982b22bb2102c449040a25ca1f2caf309aa158a1f1c9ef15c902ae03780aa80d70d9c10580b700d50f8657283e10d550bce1b285c28323179c576414385ea0642007c00f02850926573820104910bc600e801903d90b7e011801f03d9030638885ae815302a406084a283ff00e407341fd87f22bb200ac01505e22baa00ac01515d20b7c575401595862b9c00a83e707ca0fa44468abd15e611a410081fd15de061438f8adc83fb2bc439c82f315d500565618015002600341f38ae703fa07fc55e86c283ff1e240ff82cd059e223457789410e9a0d1c0c2853d15e107fe57381ff00e2005400681fd010e0f8c1f28abd15e6166c57789410afe0ee4507837b0e5516de2d185b68eef080c2d18a770ac51dd644982ba85472bbc39782a30da2) (ReplayFast.packedGroup 6 0x218a367cf1f1e42218426484e086472ba4577867315da21245498951147215d419186ce8d6303b46a28d4e84af13fc12b41b983721ac213ec27d15d1197673c865c8e5b2bc40ad809d0949103644f8177106e103433084c10782168c4d5465d8e5a1974742477d9cf21c243828e850786398c42d41fb94ba07ea32ec82f0c5516062c0865d0ef922a6299883b15fd229e22481448efb01ec3be408181020f041d8485388b6214c15c4801900202a2452cd650d66220459546718c362e221cacaed006e0e52011cd730ce235c2010c023004203ca44fc16f02e220da0bbc17502ee20da00cc019003603ca340c68115d106ce43981b29137022c44644fb89f61a9244bcf1f1e4214cc497888f940e21ca446c35308fe0ec2283c7eb0a0d20e651e8f69107122161ad8108886331cc56e843102361382374ca5514621ba2363caeb08361b1c478488185be138243fcc7307ee2b7459184aa90f327944f18872834b273c43c419b834a066a3b7c8d50edd0f963c4897d07c9101654988490462254445c84ed080a22423bbc6530eed21ee439864280e701cc007487986c60ac243bc0a51cd91ff668987fc90eb05c40b9874a90ab357442a486d968618aa1b5caef10920daa432c46f0bf9216e70d883090ab2cac42a43c996560f22418c785106121666a28b2286472bbc54988c7020215d4191485795e6165c22086ac8083010457445fd839624642fe48559aca1d9223ac8b908e9214e0f0804500c121462c585730acd212e0ae8d4706851dce70d8772809b013c026439f8e5e2a4c541839e90871f543f2483d841625b22efc261098512a670e85de8337066c33144a595e212945b784a886230c44574454595ce02c42a245e18bc22c8c4fb83728dab1cbc36a483b9e3e281c79046898b2e1a2241bc85315d2183c57540f381e62baa419c82f0c91154e2eb855319f11eae68587aa906317f4417ce271c5d042628c82ae808f2b7c02381089047067c014433d95d60cf42048336903f231433684d6902b1b6457745d78bae2d642ed8a7107ed1d966a2876515c50be634182f903591d9638b87650c0a357459145af8ac62bbc3c485ae90171cbc54185688ffb2d6442f47df9646217a1e5c715013226921e2c737078a0f2c0f1404d809a1d7a2fdc5fb15d117ae2cb82cb08c912562f5849486070c0c48f891b05751a0642489510d010d661ac8b590bb629c413f47db952615d425047ab8e7e344c2ed855319f209fa17fc6e305fd10ce36986e10dca057421947a98da61b84372896b08650c9639f83248bfb392c2fe462b9c9618aa324ce4b0c911e06724862a88471e0421147858f0238d222ac45508451dce22a8e348ecb35f454a44138826354a3a1c4131aa9002e209800a87370e6c6a946e187363552369c39b001517764fd85dc8bc327ec2f046b393f635422ebcac90bad186656486e086b30d642eb431386262ba2196cad10659058e0b182b08a2b264428a41419642186209ec13d0281096e12d8aec8af315e45784327864e2ba20b0c16115cd1a163b98adc8a330b8c3d4450b8b36146210bc21715cd0fee2858ae8849f0fec127425d857e097221ec43d15d10a6e45d829a87f31e5c1fc467182e21aca0b5c6d902d5128e43f88cb09450bfe37282fe8b0709342c145438da636243388d5507422d6c6a2834288672d6c1d042ff8a860e82059ccf90ff60e6c1ac80b30ce231cc4fd82ff0d0a10ca39fc3590dc11a166aa8d5115b105765728d5b0c0a0572311cac30c4519c60058d550dc9188e56486e10736002c6c484b10dca35146a9435186a21cfa2e8c61f0c4504d62e881350d0904ae4628368822f04ac08b81b289b31364267425b95262c6a116c22d04b6134a172caed06a619c2152c2a50a020b9210ecaef15260872092c12515e515e62cb85788e7b2c3c57944ab86aa12ac54c87da8e1b2b8c32686548e17347468f82f10f0618b2199c33315e11b3e11884968cdb27cc4ba8af28c330ac4367866c814b029471386188e071064208440b95be259420546fd92ee16ba374c9e305b11b56541803e8da70e6c56486e0836706cc56f46b582ca1bcc271ca4309c51ace0bb87fc8cbb3a344938e8e824b11043c341199c4e2bac2118701024a115208ac119008604522f9c6b915e1161e2b78049855e18dc015804885df2bac16282ee8b07063427b43b5894e16f435d432d876a15b404585a30be50bbe177832c8aa7342c31a83168a870d0c5ad45358d6a19ea285ca39107e142a129c253045a1d92286c72f150627c21f3c84912a20f9c24b4505961617820d8caef1d1a3a3c1e98b09133e000c0d8449f8b36127a24cc5310931127e1a98b1c8023005c0088af3088e118a18cc85b1595093e12785b50a260c6221ac353055e129c3a144238dfa389c7194299959202cc56180dc803b2bb414c801c882b19642864411855e1184515440388320224162870c87ef2b2421a43d595da01bc1ea83f707250ef64b08802873f04cc576401d804600743388aec86ef2bbc42289e706150c9e3858582800b001454a40dd95ce36242a18a948187030c06e83b6862f344c5ac430b8fbe2bba16dcaed01ea0e3a03ec07d15c90b1e04586590cba2b7c20c8624856f2bb428289550da90976011801d05b50586100816084732b7439980ea845f29b4577421d95de))))) (q (q (q (ReplayFast.packedGroup 6 0x8363f383990eae189a0dcca5d004902364418825011a1c3c20a850a813f065c04f416b95ca18a402dc24d149d009655e802515e21704008859715862b9c02d87890ac60d9c4b784c315d6074c225405b95de08341b3805b1192009457885c100222e9c0dc8ac315ce2a4c51d8aeb02f614b40848ae902d6254442485ef0a4e125a106c02515e21704008859715862b9c039856f048209320dccaf10b2e00941a985c115862b9c00880730ade090412641498b6a15dc2b4405b95862b9c57885c100b6009422484470ade0904126400984de0022055caed01ea234c1c94063929e11f202dcabd15e2165c0128aed06a617042b14025804a2bba022c8b908b100963888ac315ce08045728209168e080c57885970ede01140128537152621ac031878912fe25f44c0857506fe0b0446a846100b5018e5618ae704022b940128a930db21dbc29b8a3b04162bc40318739086e0b04215406384062b0c573820115ca0094549886b0ede14dc0228a3b0db22bc4575852d0bde29ec46a843706fd016e403873c804b016c3c4897d0049016e55e8aed06a6011451d8ac315ce0804572820b04122d1c1018af10ede0094220854f088e2a8c2b7896f14221eb457582cb00b62dec527826f03a61d6c25282a7098a12fc10f88d30ed5016e5618ae70499011655e804515262b0c573820115ca1dbc29b8a3b0db208245a3820315e2165c02d878912fe26042ba837f0582118439e88070556193c34a82ad0d4a2c444708a490bf60b74575405b9476169a022cabd14761b645618ae704022b941058209168e080c578876f004a1e2422084470e7219a41858aa30ade25bc5458a8f15d60424574883f108a2aec1268545149e011433e8659041a1fdc3ad875d054e18fc1ec82ba808b0b04561842b15cd00ee39f8541190500963888aed15e22b0c5738b4715de08241058aeb08622ba455c88830b2e0e9c0b2852d0a9217bc165876f00b625fc4c0889d073e0d4c3568a3b0db2080457282030076263c5048a01140e09340228149004a273c0e486a50fd61fbc34a821f015606a41f3894f116100963b78ac315ce0804572865915da2bc45778a0714022ba457582cb06a6165c1b1802511aa0de40cd81a90c1a22cc4a78663116206e201dcac315ce080457286051a8a356c3698d8915da08241058aeb086238442588af1168e2bbc5748ab9110614b42a485ef0596389c3b7805b12fe260444e839f06a6165c35688cf1d4628ec36c8ef31cca080c7858f210c9e0ab403181490cb2093401289cf03921a944e885150fda1fac41b84e118e6000c30687010c3211fc273839b116626b40ae8c83112618ec5ad83251056189c06e894f0cba200c29c803b1e65018e5618ae715da08241058aeb08622ba4577876f00b625fc3be4045940e28044c78ae9157226044bf8ae5098e0dfc4a788d511620a9a01dca2105b100963b78ac315ce0804572865915e22bac165852d15da0d4c10185970a3a009420d896501c60dbc022803b065d00963b78ac315ce08045728aed06a6080c032802480b72bb45788ac315ce2d1c57786d9073e2bac29685ef0412082c2188ae90a920d4c2cb86ad0c220e9c0328ac315ce080c57786d914762ba4126876f02ca120444e8aeb110619a457882cb139a0ab437c8aed06a6080457285970eea052432c84fb139e072435287eb0fde08cc10f860d00b602ac03188c1083618ec1ff83268eeb2b0c5738aef0efa1dba27dc02506c6106c4b2805b043d08b657284fb045a1dd2012c65915da225428e80250725233e5768ac315ce2d1c105820905da2baa43dc65310f50bb6176834e89f71fac27d48cb9e6617620b5c78902d62bba1bfca4906fd231e0aa86eb949209cc1bf432b95ca1bac19582030d9522fe22685868de32b9405a889d149e1bc448348bb95ce16fc5b548b1903220ac57f443795de25fc21b45cb8b9613e2432cef310b9162657885890d5a04b429d484d9dfa3cac789884d09f313e4432437f913a0dfa3bec70f08551dbe5618adf0a81064e57381930412130a32ec46f1c361df47178a0d16861c6432e876e8e4307e44c1872109a11b1651e89830d8a2e1438c87f29157217c18b486589a207e2428ce81113e2b82192c85f064920e638287ff141a20e23f9c5570fbb3cac3ee81f88e431c842ec476f8aae28f43b781f88fbb1764268476f8fba1342390cf2b0dcb3bf437245db9a26176a229c4530e411c262298f188deb26bc39046e5935e3c62371ce871d391b7e74287088dbb3a1474e400b80161bd2369c6e30de9190636986e48b63002c37245579ed21b7a27ccf6909f113467b484d08a3b01c4320443189061b72184c431061110162028ae88a0f1dbc577431986320ac2039c07315e510be006842e855722ac57742a78a0e2b920b4c35310a1052e15582a711621fcc28e8556827f05240a58168827b04fc09e42578b62095a411c2f5104517762eb85dc86a30b741a84519801a1462359c86515d5175e2eb86b2864b0c945ac48b7853a02a2457c231112122b627387069157211c504864e80ef01dc59146dd86a204221f3c00301c6223420d808b1125095657483530cda0f9c576404995d228e4104820b00920bcc4bb82ad03521d04185406380c61b72093c9bd024e089a0efc1df04aa2e2244bc53310760f6444b482f9c26) (q (ReplayFast.packedGroup 6 0x2bbc4bb859715da0d4c126818302b612bc4f5809d13aa12f406b80d50bce0e4c2bb855504be03d2039cac315ce09340b08ae50f3200ac3b780d115da2b0c573824d02c22b943cc802b06a61dbc23f88bd0651007e5618ae70b2e09340b08aef073e00ac57683530ede158c10180d115d600ac5618ae7004a14b4165805b15de0e7c4bb8183147221d41268aed06a6165c0048169016e01cc2b18235026615dc00f805f1de602f47518e651b1200ec67c854119060d64370816102ba2d6c21986b10846139c1e180eb1c22216c3838a0d1c361dbc5728abb0172152c0c986f30055064e0c980071c4e38bc5a18e6d087e028451e89830dea3bf43848f2b09f217647998425055a199c0ef8757166d064e3b78aed06a62bac1658ac3004a2b9c126816115ca165c0c1852d00b62bbc0158977073e00240b480b700e6158c11a81330aee007c23f88bd147221d402f8ef3017a3a8c7328d89007633e42a08c8306b21b840ae8b5b08661ac421184e7078603ac708885b0e0e283470d820301721cf42a580b514e6389c7178b431cda10fc51e86f50142260c77e87091e5613e42ec8f33030e18dc212855b057a0ab416b840905720fa433383b705de0b4c3a084950352255c45840d195ca000c54087b881433a040648e78803f006c00f81dd02b612bc04e859d097a028406a80d1055a0a2c055405b8b822bb42cb835300b615dc55e86ac80b72b0c5738aeb049a0904015853f04ca080c576876f04d618a4577839f0f72000c13781830f5a0b2c296859706a6016c459847f01ea056c25e84ae80b72b0c5738aeb049a0904015853f04ca080c57682090ede09ac3148aef073e1ee4001818314722b9455d83530b2e17fc075826f0f5a0b2c2968541032611fc45e805b03461fc43eb86e90f16189a0c9c00315de007c0ad84af13d6167425e87a1107e03d436888bd113a224a015c5c115e22bb45618ae7030600ac4418ae915d614641ad817b021715bc11e402b957a00aa075cae7030610c41a88519016e08f2015cac315ce2bc42cb8aed06a601cc01582570a42110426b885702d2082c5758187059600242c383a70c6e0bcc27a8381070a0194573824d03061eb429f8afd03a203ac204810b067100ae5618ae715da2bc42cb835300e6060c0c9844716e6082c0cc802515862b9c0c18aed06a62bc42cb80730326111c2b7823d00562dcc2a7869d04c209bc1358541049a05845778ae50ede28e40ca819700062bac29682cb0e5a0b9423f82ad116622f40d4893511250666574888515d5065e7328ac31b1200ec0128cf90a82320c1ac86e115ce09340b0815d16b610cc5768af10b2e35146a780ed0846139c1e1835300e6064c223869d04de09840c18b730a9e0654708885b0e0e386c2b7823d0056082c101826b1e663bcc5778ae50c0a356c785885f0ede2bac176852d05963a8c3968a0d032e28e43c482a70eaa1d6c5514197925e1c6441c85571cf207e426885d91e56290451e843f1cda0f7c1aa8309164506565768353049a060c1278395060a142416d419395862bc4576859715d60e9c03281d30a7d05563788892811b18a4572866105762a9416a889b098100965d385c115862b9c012808d04ca080426181990b362ab40ca819308c22af452e85ae811b0094572808d0ede2b0c5738aef09fa25dc36c8a9314762ba421b85a70f920ab429b88c713ba12e43c782c102aa065c2de8aeb0a4a0b8417984a716e6140422784ee82ab2b94329853704e605545248abb13ca278c37e8ab9136e26ec439869f071a2494458421f92ca299a106c0190b550426572865f154a0caa06cc965117214ba04fc8190d35023655e808d0f1200945618ae715de28ec04f85bd0f29027e04f8aeb15862b9c5768aef004a02341a981090e5e153c2a385730aee1f2400482ad0372065c2ef80d882132b0c5738aeb013e2ba428c8aef15da02341a980250372113422784a7021215a20dcca3b0bd900262988008813f2bbc4418025011a06e4226809e83732b0c0dc8ae7011a08340cb85bd089e2dca106caef1106027c012410995da0ff42b781090d5e01b41ce839083732bbc441808d004a06e4226809e83732b0c5738aeb15de08241058883004a161c04fc711030902365778a3b004a25dc5618ae7011a08045568794811b2af42e08aed15862b9c575816906a600943b78aef12ee28ec04689f10ac614342bb85a30b261f24156809f14ba009204fc09f098609840dc80d90e222a8a06ccae90c0e2bb41fe843d0626111405580f50812036421641b995de25dc51d86d90cd2278c37c8ae51576055455c8611113a06e4136826b15ca19643cb822d077a28920dcc70f056102365778a3b0db200944bb8aed15862b9c3b78ae515d62aec0aa835304060824105820d15862b9c5768aeb15de00944bb820b041210c40dc85a315ca28ec574837704061dbc046821f15521dba10fc8250d6a1744330408d804a02343b7420d88620bb42b38ae90e5e184420f888315721e8444e82ad13c6279410f809f046602e421286fd04e6196416c87410c1a08341d48869103222c40e4875712c2252a16cc7eb0c8e21a2119cae91572220c51d8ae5157605ac3a0860d118e083432c805b95ca016c1d4420d841a2ba210fcae91572220c51d8ae514b626dc4dd88290e82183446386590d52) (ReplayFast.packedGroup 6 0x13fc1c380df0566083c221407395de28e400e884915262b0c0128ae7049a058457281830ede14fc2f18a4f040625443de8b3700e62bbc578859705960e9c29d816503760a9c0db88d5097501ce314827c80932bac00e8ac3004a2b9c0c1824d02c22b943b78537006e1464049804911922d8c1b2835308c208f42538ab915760b440bd8aef016a11ac2448849147225dc3958961045e2e342e687c10f86133c26c81e5013d01265618ae70a320074012824d02c22b943b781830a6e00dc039808d15de2a4c4248a3912ee08bc5c68683035a0c1413c8b7b0ade129c024408d8ede2b0c0128ae70306007405a80b70a3200dc1268af102f6165c27882cb16a21cbc29d82ad060a2bbc40281ad0d0612ec0f582250aea289c304407395862b9c28c8025006e007412681830a7e08f413c8aef055a0c145498a39167e06b40e181bb0d0608bc2bc4049837619da015c21310dd00765d38abd0b82012400e8ac315ce01cc05c80b70ac200aa039cac315da0d4c573802503060074574824d07fa00dc12787ad0a7e178c13782090416153c1ca850901ea17143498aea80572b0c57380b701721ce478480bd1d462bb4012818315d2399470986231b1200ec67c854119060d64370824d02c205745ad845509ce00ac577854b049e0f0c3b78f3300e6153c2b984c304be35141378d4f069203b442d8e1b0e0e389c02d40739e662b0c5738aed06a600940c18ae91b1200ec67c854119060d64370824d02c205745ad802b15de152c779824f078639943b783950a122bac03980b701721ce478480bd1d46384c311845509ce0a6442d8839019239e2039c4c304be15a4272840904de2bb41fe80f505b60e4417e849c8093007402485c115d201cc799840115d501ce5618ae7004a2ba40158aef0a96399470986231b1200ec67c854119060d64370824d02c205745ad845509ce2bb46a28d4f01da216c1e187071c3602f4751835301721dbc575860f06a21cf42cb8f091c4e016a024c01d0b822ba45618ae715da0934120820901d62baa00fca411e661fca00ecabd0b82007c3c4802b15da0f0c7328ac30076009467c854119060d643708ae7049a060c3b78d8902c22b94219815d15762d6c03980bd017202dc05a8ea30ac21ce47998f0915de3bcc2a58a3906ee0074397854f10ea130c6a2826b1a9e03b421184e71c4e1acc41c8e7912ca128c552865f0092087c36587eb0c521e5c0c081db157229544dd830310f50076015801f0f122b0c5738073016e02e45778a390a963bcc39c8f090ac23ccc05e8ea31b1200ec0128cf90a82320c1ac86e1049a05840ae8b5b08662bac5768353078639940c1876f1c4e046427380c91cf2007441c84c304be15a413781950b46162c70888a103960d2c00c889f1552234c2b8401d816e02e477987391e12158479980bd1d462bb41a983c31cca09340c18299046a129c2118499014e007427380cf0bce0e3c41c83c10e76216c0db8e1110a6065404d828a80e72b0c6c4803b004a33e42a08c8306b21b84573824d02c205745ad843315ca2bac00f878900562bb41a983c31cca060c3b787ad0a7e0904527826f0406082410582990a9e18a41768423032a3a8c2738e111c36216c3838aef1de6152c51c8a0d06ee01cc7998e271c5e012473c840d0ffe2d0c51e8e6d0dea02842ab87208093259402440738416082445f404995ca04242518aa50cbe055415d401f8b822af45618ae7009202f47518aed15d602e46c4803b004a33e42a08c8306b21b84126816102ba2d6c5728433003e3c240158353078639943b78d4515de3bcc6a7854b01da108c273808d0b2639945618d890076009467c854119060d643708ae7049a05840ae8b5b08662bb46a28d4f01da108c273802b00922bbc2a58ef302d202f47518aeb003e3c241e181830ede389c359809d00562b0c573802500922bbc2a5801f1e123bcc05e8ea31cca362401d8cf90a82320c1ac86e1049a05840ae8b5b08662bb46a28d4f01da108c27383c31c4e1acc3838a0d0e321dbc57585a3016e080c10484311c222aa470d8e2f00e6209457240738f3a20dc039409d84be27c42bb8349013a032473c408d8e7a158c1a882031c2228e44bb8e1b10b60ddc3838a0d0e32389c71780d11cda2d0c00c889f104a0232068c43f147a290479585cb1e4e3c4c77e80a1130502763838a0d0e320d646a780ed10721ffc7998a3d080229047088f2b1c36172c7178f2716863c4c7368efd0142260a024cabd1cca2b0c6c4803b004a33e42a08c8306b21b84573824d02c205745ad843304820a6421184e715da0f0c1058aeb041210c4708885b0e0e386c1768ea300561dbc1018ae50306293c314853f04de1eb400f8f0906a605a4577854b147225dc024802b15de152c00f8f091cca2b0c6c4803b004a33e42a08c8306b21b84573824d02c205745ad843304820a6421184e715da0f0c1058aeb041210c4708885b0e0e0bb47518ef3141a1c6470d876f04062b940c18a4f0c52168c3ce88371c4e38bc03940498d5a1cbc2bb87b90692389c02d8f330b0e01241798001058a0ffc1568379070a0a8c0cd88b3117a227411c4073968639b421f80a1147a260c520884c80b738bc5a18e6d087e0284362401f8b822b0c573802b0b2e2bac29682cb004a016c577839f001228e400f807315ce))) (q (q (ReplayFast.packedGroup 6 0x204c01f84490e7210bc1bd808482d72bb45498b0282c3110409d415f8bd6044c5a8415b9a3a347c0f881f682ab389c35941518b421a2a09dc2e10cc904e61e98982808f011c56f410d868215d40b1410b9cf20f0c3ff410984d6098c07a832c81db187c46840eb8bae359206fc21904360eb206ccb270135035e2d28354810b165c042868e81ab07ec57840d1835222ba067c7391025031657286570fd60f8a05dcaa50de620743f240a79a8a0d0a050c9e90921027e56f89bd163e098c090810c813b1ce43c3409b8db61372046c3c3087d01d6740801915c1011e062804680e71e0c09d404d84d60132033c34714fd017e4c1805f1619016e10a858107b5015637a87270a963c2a024c6190aa500ee3f5820710d100c6209815c804b2bb403783c1072500260048abd15e5007656f8c8511461772004cba715862b9c12680090b820582004c5c1003a2b0c012800900922ba45778a3912a213b43c48a9310922b9c12681830062173411281eb0d062cdc0db88af05a61cdc02d8abd00aa3a8c01081ad09b63ccc31684051de600ec67c854119060d6437086411b123844258815d16b611543b7808d1c361e144198067017202dc39c8e271e121972033cae702d6080c2f1405b95ce2bc42248447058615bc29f81c30376129202ac2d30e6e2b945618ae7049a060c3b785bf017a01d445d8a4f038606ec101862915e20b0c252404995862b9c12680490b820582024c5c11586362401d802519f2150464183590dc205745ad80731c4e02342378aeb0c1e2b0c6c4803b004a33e42a08c8306b210cc370815d16b62b9c0c180490a3200240338073001e04641ab809b016e1ce478480b51c4e3ccc3b78aef003a2af42a58ea315263bcc04e8e2715ce060c28c800f1e6607840ee8b0915de019c2a58ea31de600dc3c4824d0b9a128402d804513d61a0c73c81ad10720c1418083070bfa009c1988e6303820d4c12e84c316f61cdc2a785590176015204ece130192197204dcac300e6071429f408d804a33e4561854119060d64573818301ba0714261400f889a113c0074073803a2b0c0128ae703060024575851900ce2af4577854b0c1e01247518a931de6362401d8cf90a82320c1ac86e102ba2d6c21980370f1209343b78715036e19c479980791092003c709844708aa3c2471388a106ae01cc0128cf91586150464183591b1203b46a28d4e80e7032432e406795ce060c578817b088e003a02dc2f9094101265618ae701262baa004c5c115862b9c126816115ca00740c1876f0012220c57485371112222c5248aeb16420b4428c8461001e09e457782ad152615d4368854d143629ea004cabd0011003e0858ae680132b0c6c4803b004a33e42a08c8306b22b9c126816108661b840ae8b5b0092384c22a818315d200dc00e876f15de3bcc5498aeb0802024c28c860f1e663a8c004854b12ee389c450835700ce130c0398b6308c235146a780ed00b6259432e8f09059614b40af800f0d8e12bc34181c113d6186c334405b95862b9c012804915d2060c575800900ce130c28c807308c235145b1801d1192093412080b504d627c43078d89007633e42a08c8306b2058421986e102ba2d6c70984551c4e22841ab8aef12ee152c2008f3301262a4c77980370ede016c4908f09059614b40af800f095e1a0c4f588010cd101ce561802515ce060c574824d00ce090405a84c304d627c43078d89007633e42a08c8306b2058421986e102ba2d6c70984551c4e22841ab8aef0a96024c75184011e66007477980370ede158c2cb8f091a8a353c02d80ed12ca197202dce131c4e22847518ae519060d646a780ed1c36235c32e87810c06042432f821f01b21c1c32182bb00b61adc3008e6280cf2ba43078ac31b1200ec0128cf90a82320c1ac8ae7049a058421986e102ba2d6c70984551c4e22841ab8aef12ee152c0498ea308023ccc28c801d15263bcc01b81830ede082414c84a708c203ac70d88d704f2398c4188e6d055a028433886e303ba28f40d88707130628342298efd0aae1c243ee400995862b9c0248ae915d6009428c824d03062bc40bd8597059614b423080eb00121ab439e83a70b121bfc16e827900ce144c17e84430b0a05440a781b5037a078c204833880cf06fc59f4049957a0074024806706a62bbc1918a9314720b0412a846102f62baa033c04915860094573824d02c22b9400e81830a821dbc5758aef1526212451c8073017214dc4a880b504562cdc0468abb04fa25dc11782d30b9a2e243418737035a0afc04e8aeb003a2b0c573804900e62544046827d05a600945778a93049a060c4248a39166e25dc5c48737057e1a040ee834d045e1a0c0d681df045602e40b0876f0b46164c2c5806715de2a4c4bb85cd13ca21241f48ae50a6e28e410184a70c5220a400089bb06d605f40ed855b1572026a033c4c313e2070c0e0813900ce0cba04ec6ad00121cf409c8001078a0dac459817910de2ae443c409b85ae22c2046c76f15862b9c0248aeb00e602f400e80b5008a00945778849147225443de8ea3016e02e45498ef31b1200ec67c854119060d64126816108661b840ae8b5b1c2211545788f0b02f6165c165852d08c613c41d3853b0b121bfc101829902ca1e7c70d805f0f0a20cc713808d15ca24bc41282a6811b19747998187084a) (ReplayFast.packedGroup 6 0x2ba471383c31cf2384402fc15510c6042c51e8a4100aa06b40fc84d1036a06dc78f885d0992017a025cae500122094574870f157a2bcc38880db14461ad428887710096211441f82bb16420a9a025caf306a6292c36c841f0cd60704578828d0e8100ee7088ac31b1200246858ae50c0a356c00584b115de0d0455e8ae91496036c514897f013e2bbc4bb8f0b15e225fc5148a1f0f1238445618d890012342c57286051ab6002c2588341157a2bcc55d8ab915d2220c06d8ea30e1e22742ba8b210ce614dc32c81e51cca00ec4b289cf034a225428e8049106e1b0c3a1884b022e2d6c11384551c4e22840e588131de60374042403b95ca14dc7328ae90ce638446c48d0b0c0a356c00584b115e61c447518e79073e204c1e1813306a60b2c2cb8ef31a8a104c0ae8b5b08aa17dc506803b083226b4312836f06f603e4361403b8cb220945798c8300961eac06e885b021628f45208055035a07e426881b5125e225c3f58647007619ea04fcadf190a02c43d581bb10962d6c22a809f03d22bb4549884911720af204fc9771e162bc43c48ae91106292c7088ea31de60a3c5798adf008610642cb8e7910260f0c099835301ba15dc4d6868906fa0eec04f8e650bee216c169428f95da0c8c305822a83d32b0c6c480091a162b943028d5b190a06ec3d5884b16b62bbc4bb8af10f1218d416b8c730cfe298c38b839f1c222b943cb8ef31586362468586051ab6002c258845512ee3c2c51483410e222aec55c8abd15d2220c52586d901b63a8c173883703d22ba452586d9108a0a3c327894f140627f4401847d0b6507a615d81e90c1a0afc3a28e271cca2034431885b038a3c84454898f129e0eaa16bcef3190a2bbc4bf8a29143e2b943028d5b158636240048711157a2ba406d88ff0c160b6428782db05ad0b9e57287970fd6191c35242db8f56362438b8d450f9d0b663b887bf0c3a1bb216bcea31c222ba44418a4b045639946858c8503761eac4258b5b10b6356c00584b108aa22b4506824d15be02c44bb8f0b0c6a31cc33f887d0c5a1c640d681f909a206d45208a3d011a07dc42c8354857b0afc15e42d3941a042c0df42d1849a063435d87910fa90b0e4a88474857f2ba44a884ed128a0fe429542bd95d22544239858f12a2192c479417595ca209443340bb95ca195c0ba816f01921bcc55280bb15be293410b42b1952625444248564806336245ad8d4500610a3657288250db218a41468b2112f2184206cc71114ba036206dc5c1157a2bca010c86d00420292023cadf008e02c413385c7080611ec4af80db0ba904466418438809b0444026810e855f1c94214413781922b7c5728aa50de6195c0628a4d026d0a3655486290b460f420ecc8250eed022e57287eb0d6a063412686bb0f22080c105820909a6076431486370116168c56f87af0e0507f6574828d03f90aa654387908547205c25b42198f8a1b0410c835e851739e41e18a9a84fb2b8401081f684772b7c0588047047506760cf819d086909e605880b513ae2b7a139cc8306b2229456f426f99062b7c5918881029509b64f4809484cb080c06241e386aa078a130c4b515c1059e6858cf913061bbc7468e8f07a61b34498837302cd097e3888a5d0df218c2033c53700ce23fa12ec387004d09560de85b084831d0c2d841bd837a1d0a0ddc1bb0e8508e61e4876480cf297403342339cf20f0c575860f033107c642d80be819b389c06640bf9de622b40f8408590c60712009c113063e0d6c0678085002602fa023c267008d0836436820c84373bcc1e18e7903322834436821a845b356c3e7421b8216086a01ac59715d6093c1a9831f008600d2106c71902160832103c6f50dca081a112cf09003d087e38c820d947a083210dca3d041d07c650681f0841f2bbc779854b0dea08365208207835a06d40ffc4d103f72b140fc41f7895221da0f8c7ff147a007a0f7c20115ca2a94379820304d6034c42141778e7206aa06cc5bb16fa18ca00fcaef1de6152c00f401990ba006406c4021804205dc3ec41478a5209a40a341e5958601920f1c4a910ee3a020f0caeb0a360cfc19b41df947a290439381ad03f213440da81b70c5a083442e41dd926204e20e9c26b10421f120e8c3550952071657081d1011a07120cac3c3032907461e188ac838b28340df401f8e32007a0dfc719037d033645081cb0ffe10ec38c81ad03f213440da8a41019a3a045618ae11b122cc20e1c1b103961ffc51e8457162e2b847408983170a1c9c0d681f909a221940db41c186a6215a017c02f027106fe0d68a3d03f229040da84d082733a043718a3d148201540d681f909a206d40db8227027221720dec619115601220ddc7ab0e7e1ff20dbcf2d119506d679588ca836338743c241ad9e66155a0d1c4e70dbd06661ab8704832f192438241958c921c1a0c9c5d715b1061e5958ad8814b02943154183968639ba0c0c1ff15b9059e0b38aea821b03c4086417d90f62b7a05dc793017505461e38150813b0274579400f96e2003a021c5b9008505862de8160807700ec571414982922bca0b4c21f15bd052e3ef8504824305a457940618552052a021c271027900d6575811306b61de42f589ad08320b2c4f682af07820eec1df88a708b60ae40f78043006a018419781210c2905ee220859706a60b9c39e408586a6)) (q (ReplayFast.packedGroup 6 0x2aec5748aef01b62bc402a806315d501ae35a84250c6e1a1c3af406395e60d4c5748a3915ca0024185837700c60aec030808b0172003a031cae91472220c41381a9102e1d5a030cae50de60aec34a808b00be2a1a02aca2d157a2bcc56180db055a21145758ae500121bcc12682f316f609ac41382bb0d2a022c05880b701722b7c2b0805e80472af45778ac315d228e4441801901b625444248b3700c22bac55e8af30032095c0c68a2915762ae45748ae511062bbc51c8681073225444248b3709da2a4c1a98ac301b61ad40f588910d060f3c26d84f500be2b7c0588143042e106402a802304790186031872503161ae4578806515e60d4c126806b088e01843a6406b95e6165c1a980610acd018e55d8ab915d22b944418a390d020e644a88849166e13b43538a93157a2bcc1a08ac3049a036c031884912a22a4c57283411472220c0c289770de60fa4117874b0e4619c4326810111e6079c31788170efe134c3da878c80c701943c885030406082c031838307120602031caf115d2254409980e50f120b0444881010c9a23cc0f3892d07da1a8430b842109bd01861c1838901cd017e0ec8ae480ab036c10188090d7500fe4c18b2303c500ee574895110920342011c271058a042200cc0db15d2220c5618abd15e6093401185c715be1c3c1918023157a2bcc0048019049a036c56185c715be03645788065091e111c579820100d21b02011c00900321db455e8af30e222aec55c8ae911062bbc52586d915ca1b9c04a8341165e282c578805515d6002400c876d15de2b945978abd158600ec7088d891a162ba412a84b1037a01244258b5b08aa3c2c6ad802302e22bcc55d8ab911061b6406d8ea3007e03047138a1100963bcc0f58e651b1200246858ae9037a01244258b5b1c2222843b68ae5165e019412a84b108aa3c2c5788095141628146ad886100460b5457985ef088e35143e7871710c617f40e280f30e2601ac40b87d50d81015657686731526254434085fb0202184c33c8159059a0a4c09182a31422165c337404b95d2389c7088e7907863bcc0f58e651a8a17dc3e78a0d0e2e018201fc76d165e025450587d28077002404a86e70eda1c4455d8ab915d2220c50f898f131a0a8c288812315be253c26384cd0aa219cc3cb80390522274417b81c70392225200ccaeb157a2ba457786d901b6006401d804b15de2b0c55e801901b600fc0dc8af103ca2bcc100848f088e01a4360404b95da07aa01fc0db157a2b0c57982010b3601a440883530ba613ac05c824d09ed00ee57488830f1225dc4c08af1091e021200ccabd15e62b0c6c480090e222aec55c8ae911062bbc52586d90c6a036c7088ea31a162b946ad86050682002c258803b010a017c02581b901821fdc5788f0b03ca389c77981eb1cca00640b78003113e18343b887010e8a31cc02481bd10962d6c45081cb007e2ba452586d9107e0fec14f8062807f02ec56f867f14c61c5c43181c51e3e3c8411384c900fe0b2c2cb841907710066574803b15de1b640f58e651de60024441804b01821c447138abd15ca0d0404281b903ca3c2c3fb805f1c222b0c6c48d0b0c0a356c00584b115762ae431a80db1d46143c00c8ae915de1b640dc8af111062b941a08085157a036c0ab814d107e221c308810d05762bcc1a9890904ca00fa00cc0bb15be321445187ab0376212c5ad845518e619fc531871710c605544568a0d1a8a14141aa827d011a28f45208055035a07e426881b5036e0064316406190c6055403040bb95ca1c3c41289650cbe22744e781411642252c44a851d129e1b0c40187330eb20f82030c7ff03bd012e574803b15de2b0c0258ae515be036c55e888306820214579805f01762bc4220839f15e6018205dc0b115ca1c4452586d901760f5c15d80d280972bbc574888315ca0d04042803b009502165748a4b15da2a4c4a8884909a9017e7088ac31b1200246858ae50c0a356c00584b100be32140dd87ab10962d6c22a8e7900762af457786d901b62ba475183c3010a017c56f80b100762b9455e8af30e222b0c5748aef14961b6406d86b500c21cbc0e08af107ae045c57786d915d2292c01d80db11062af45118af315862b9402f8adf00c21cbc0e08af107ae2aec00487110d6a0a8c058883f0cd61d5c2a887cd0115045e08b80090e22288c5728abd15e6017c56f80b11586036c16c82bb0115045e0a08b2101a62bcc1a98ae505761a5432886470d52134c2db826b09d60964351408583722bc47858ef303d6351473287cf0bee1c5c5068155010a042c79081be81a7034c43840618162273415682f3033a050c11e405f95de2b941a08ae91106292c387811715d200243878e79007638445618d891a162b943028d5b001612c455e8af30e222aec55c8aef0db2036c75183c306a6012c0dc87f715e23c2c7138ef303d63514732841302ba2d6c22a88a10bee28340308ef315d2389c0dc8f0b15e22bcc1a983c31cf2292c7088ea3107e1844335803f0092037402f4061828207a454586d500c2072c0858a3d148201540d681f909a206d47908085009203720f4cef31cf22ba436c81eb1cca0f0c7088d0b0c0a002c25884550bee28343d080850e2e01243e7411795da2a4c4a88849013f040424b40618cb2209471d8e3d106e1c4c030864710e619ec40684b2810b) (ReplayFast.packedGroup 6 0x26e5748a3911062a4c01d406b9de62b0c55e8af301b600640048ae915de0934011804b00ca35142818299040638446858ae50c0a356c0058d89096200c422a823f0f223c2c578834115762ae467c8ea3108a212441f8e6510b6026c55e8af301b62b0c1268ae915de008c02580650a062b943c88abd15e628b451182ad04160824572800900d62baa04dc09b02de14f43e3850f153a22b450680948137399468582bb02fe000c575807700fd025647e8e1115d23a8c6858c7307ee02541aa81f7011a28f45208727035a07e426881b5036e1c2c316885d10fa026c641841c812b2c8c0a583cd190a253c174403f8ffe28f45208727035a07e426881b5036e1c2c01f885c80ff3a8c0468a3d148239945798e1106a60f0c2cb88ad141a1c9c0d681f909a206d40db8b1f10ba27dc1e0809b00fe321464181050d1d01fe639841c80ef38440fb835507ee2c8a025cae5001229744bb86f30192128c5528adf01621bdc1578791040605b2011cae915de28e400480230dae01dc70880091a162b943028d5b00162b0c6c484b1003233e43fd8023105a0c5c3a1884b16b6115457786d710c205c473c8abd15e62ba451c80db1d460f0c03f8725031a1ae45788f0b0b2e012c77983e51a8a0a643b983f716460d54254819700420b4a03fcac31b120024685801919f21fec011882d062e1d0c4258b5b15ca1b9c57786d7157a2bcc5748a39110618146ad824d01b63844751807f157a2bcc1a9802315d22bbc51c8ae501b6002452e8977165e27a404a859710ea0c2c397839f0afe20fc0e0849b04061ae41a387470e9220d41638aea812b2bbc5748977004627a42488e6500122b945978e111a1618146ad800b15863624258801919f21fec41683170e86212c5ad84550dce1b5c73c8abd1472036c6a287cf0e2e216c335817302e225dc52e83331e1227a42488e65078628e475182ad017e2bcc1a982d510ea1cbc2db82e509b607d203fcaf100ca1e44281820300fe1b5c5118a2d145211043b3839f06d901fe03f8e651526254442486790ea22cdc015407795da2a4c4a888490d4e018e5768ae911060c8c0f5864f0e4605e450f825280bf25dc050402b82660e0c40740239cf238440048d0b15ca18146ad800b158636242588aef06822aec55c8abd15d228e4441801919f2036c751802315da398c3398a9312a2212435384ed092e08543368939127e230c080834702f231cc02481bd07ee212c5ad84550bee00ac0c686b915e23c2c779805f1a8a39e47318e1109622d6c22a85f7141a2bcc2cb8ae915da212454987cf0e2e216c3ff8a3d14821c9c0d681f909a206d44978371135a2baa02fcaed09da085457488491cc6036c708805e8057008c5768ae912a2220c5778a3909da085473c8e631c2200246858ae50c0a356c0058ac31b1212c442483411526125c0808c73037a01244258b5b08aa17dc00c8cf907ee1a9c0bc82c10ce6230c1a3893f127219b455d8ab9157a093406d8ea300aa2bc47858063157a2bcc5788597127e24e43368ae915da21244a88a931472220c57280db1452207c25382c901a20dc4326856d0056096a031cef3141a018c058805e80c72bcc2cb8aed1526398c73c87910a0608f414c82c910b61ffc51e8a410e4e06b40fc84d1036a20ec299892f02fa0dc42b6405f95be09cc4378825112e073c41b80cc80ab002403382a90fc1008e73c8e110012342c57286051ab6002c5618d8909622af45748aef1472006467c80db1d460f0c0118e6500aa1c940c6818b0d722bc47858ef31a8a104c0ae8b5b08aa17dc506808510b6042c51e8a410e4e06b40fc84d1036a06dc385885d13063a040fb835507ee2c8a02ac0231cca2af45798ac31b122b940048aef06822ba451c88830c0a356c00c824d01b638447518d0b00aa017c7798d45082605745ad807f030a25dc3798377012a2bbc574883f108a036c55e8d451de601540118e651586220c5728019049a00240c28a5d0de61c8c1a38b2100c601da04ac723061627044e28095016202dc05c8adf019e129c101800102ea0d1a04acae50de6036c57487910a06080c03b86ab07ba1a5449981a8810b2bcc14c8717019e1f3c0568c830f5501fe77983c31cf2002c6c484b108aa17dc5068af30b2e35141a98cf91e160194281823f0532216c0858a3d14821c9c0d681f909a206d40db8f1f0e1616a442e89831d0207dc1aa8b2304fe32146418107020a0c3c138848b076615dc09940778a963a8c1e18e791c22342c57286051ab6002c6c484b1082605745ad84550bee28345798cf90f22140c14c885b021628f410389831d0207dc1aa807f0ca219640bf807680ff2b943798d5b1a16134c3f5817f07ee2c8a02fc055004639941e18abd1cf238440048d0b15ca18146ad800b158636242588019049a036c7518af11e12017c0588c830f5606ec4258b5b08aa02fc42d87171a8a1f3a031c0b115be209431482bb034203b202fcf0915e22b943028d5b001636242588af30062140c22a829903e1015655e8af306a600245728ac315d22bbc51c8883049a036c5118a2d145201fc22081c1073e165c26b82090416017c55e8af306a6036c5148a2d15762b0c574805500c62baa02fc0650f222bac35a87d300d61d7c1568379033626b42838adf0fd6017a03fca29145a2af457983531586)))) (q (q (q (ReplayFast.packedGroup 6 0x10244ae8129007a0a92011c09f15da022c57985bd0b360d4c034802281172bcc001809f15da16f457580ab15de292c5728af3000609b44bb8377011616f4015408b814a1134227856f011502965778a4b12ee0ddc572826d0e220d441a980a481572bc4220813a814f02bc21a40a595ca16f4004824d031a01844ef8b7a8143129c41e80ae81172b9400486f30b7a09340c6808b14ba021c3c882bb15be187c242409f95de21245498af30006027c577884915261b645258a290a99027e01b8501079e1a0c575816115e228e41174095816216f435d81ef10e102361258502810f044c1da40858f1212b2026c04d15bd01fe7318aed0ffe1b74428821480f7342c31a870f0cfe2c8a03bc73301d101be17882df02b6102424f406b800e0012031c18703260b7c41684e080bf14f41b9403b990a1eac685867f004b03ac46f8a628033342c13f85050a7a1782003c273105a298a001caef0006001c56180db00062af4579820115762ae45778ae90032002c0188af100ca1e1c22380690d8100660018abd15e6080456180db00d200ec06d801900062b0c55e806915e6166c1a980231c2236240048d0b049a171c64187ab048212c40dd80a716b611546a285cf0ae615dc1008aef10160f941e18e7919f209fc56f8abb15722ba451c88831d460614249871f0492130c05a80b904d202741a48f0900be2ba444181850e461c747088ea312a21734080825113ca389c4b083cd114208e4012405f9cca02fc0e58e27114100ee578806500221b02003cae915da2544353884915262af45798201158628e444180db001200ec5748aed12a228e44418849152628a400380d08077017c5788011007602dc05c856f13da1ce410283690d06018c24b403b95e60804008859b15d22bb44248951152609342e38adf1472220c27b895b03a61b040c5846308c2021c3c48963064600ec31081ce80bf2ba4576884912a22a4c51c8883030a017c38e8723013d00c61268af30b8e2b7c4b282011472220c52e89770946061424983470e3a1c7c26182cf119a196c33e80b904d60ba4246863d013a253c3a984d90995002e06d8abd00150096431821a80472bcc10085830172174a005caf3048e2b7c4b2800b15e22bac100818d00d2166c1a988110ba6113422782c105ea2dcc1ba8487009e0cec32d857c80172bcc1008124800f2bb44a88a930f4a19344628939127e096c57981e70426091c2464003849a2bbc5748ae5110628e455c8abb004600c457480db15de00645618abd15e6008c0158f0b15e238440048d0b15ca18146ad800b1b1212c467c87fb004a176c3a1884b16b6115451c8ea30006218441686d714c61c5c3b980071a8a2c8c1aa84a9014a06547798a0d0e3206b40fc84d1036a290451e808d03ee39945758a93109219e43cf813304ba17ba018caed03222a4c4a888490d020ac445c81d5166e0e6439581fd04f2243c07786d70dce01ec33a8123102e046c3db869b023e1afc56f402b947209344bb84930095001e5798ae5049a0634168804b00c9000e00480db157a008c00c80310312062c577872515d228e40c686b915e2000c779802b15d22bbc011800302de143c0048ac31b12036c55e80190062062c3928a39031a1ae45788d4500ca3c2c55d8ab9049a20fc7798006805705bc2878ae50fd6195c5798d45158601947858d8906822aec55c8883049a001c0ab814d000225fc565869d086a1fdc1858a2f059a2424481826b15be284434f81650eb212944478638804b342c1fb400795d20ac4732853d02de38446858ae50c0a356c00584b1082605745ad845515e60d0467c8ea3010a216c4568a0d000e2a7404a4007818a080c59080cf015a04fa001cac31b1200246858abd003200c4577872515d228e40c686b91a8a104c0ae8b5b00ca3c2c0118ae50c0a356c1268cf900063bcc003800315862af40188aef0e4a2ba451c818d0d722bc4032802b0045001e73280a10e2e01243e740038012342c57286051ab62b0c6c480db157a0064018818903162bbc3928ae91472063435c8af11a8a104c0ae8b5b00ca3c2c55d8ab9055a211442482bb02fe3bcc5758e111a16002c6c484b108aa000c7328af306ba2ba451c8883049a33e475183c31a8a021403b885b011a01fc4568a3d0c8a1a7409e8a0d1482082c223872701ca04840d6857703f213440da883b0b522c7c03783d5004a02ac09383ff000e0e2c31380390e3500c60118e110012342c57286051ab6002c5618d8909622af45798aef06822aec55c8019049a33e406d8ae91d46012c78580650f2200c4281845504060a646a28ef300d602ec0b7853d05621f1c2878e65153a216c4568a0d01822bbc5728ac3157a2bcc06d8ae9049a008c02580650a06080c05d87910fd60f8435a8aea8183242404a897f110d02ee0358ef315862af457980db003200245748aef049a008c02580651a8a140c14c8d0b15ca18146ad80310f223c2c5788cf901762af45798ae91472220c5118a2d14522bac578844115d21f4c35a839f0a0e066c3af40bb814200ac73240a1906e3844685800b158636242588455157a2ba451c888301b63a8c42d80a1109e06a40cd83ff126a102c34283f7044e2c8c0e840a1906e3844751892f038a389c431402b95d228e4441824d1526254445c809b0f622cdc47987890055) (ReplayFast.packedGroup 6 0x3a8c2e38d5b0f9e1c5c2118aeb0c1e389c359802303463a3474783d3141a24c41b982610271008e75187010d66068c3ff8022807f0b0c576403d95c200e2006caed001a2b7c29b8aef15261b6451d803d027e23fc21b403d8016002457781b91e162bc4576800d15be14dc51d86d906822a4c6858c8303761eac412800315d6183c55c87110c6a398c6c48af31d4639e42cb8ef3086e227437585c911fe1c3c0bc8e271c2631cc3b4803d0c46085438085f7141a1c640d681fb09a206d45208a3d0ffe072c4508b5b030e262c065873105120aac0428762807b2b7c497865303ae18fc4b3889680733a8c456843f0045003e05c86c0801b2bcc00680db001d00ce0588b1f044e193448a824d075e00ca007c5c70499003606d8aef14761b641a08aed1526003445c80b1001e209429b89650cbe10dc174889d0b9223fc1ff803902f21ccc074824c801f356c0048d891a16321439f87ab037610cc0ae8b5b00160024577800d1146000c575860f0c6a18146c48d0b18e600ec38b8423001e0d5433f8d451645003e77981b91e162bb454988b90c0602c473180031d4606c40e588ad141a389c58b8ae1087e28f45208727035a07e426881b5036e3c7c790885d0d9223ec4c186db170211b4395824d0bd100360588aeb00162bcc57781b915e217ac00682670806063a006cd5b001218146c4800d0e2e01246a287ce801b003413380b115e62bac201800b15de06e457885eb031d003606d8d5b1c4e39e40018aeb0c1e002c00487110c0a398c5768d891d46342c57781b915261b6451d8f0b001a384c4a888490ce63bcc21b88ff0c161ca4642873f0f5606ec219815d0e022d6c35981a3001e0d546a28c7300f5003e5068e630d662bb45498b1703862b84746837102710036005800915de2bac71388a30006183c7318d890c46218c3808ae11de606e47858d5b1cf22bb455c86051cc63a8c6858d45082631cc0ae8b5b0d66068c5068139157605bc3f5864d0e1a003c006880d0a6622a4329862f0a6900366858c850cfe14141aa8e6315da07dc01f800d0271009e0588113072d003e73c8e631d461acc43181a3001e008e506821e801f39e47318aed0ffe1b7403a842680172bcc2de8027089a113c2b7800b15ca160a005c03d15e6009c2208af1089a113c2b7800b0b7a000c57582e109d6136c00784eb08822bc40048a5d089a113c2b785bd0e22008c25385030499003e38a8959006e003c5b985830082021c04c82eb040615742ac8321063a2b7c3d38050807b2bcc013844d089e15bc2de803d15ca160a023c0c700b100f6579802715de2bb4549844115e21134227856f0b7a000c00486f3007a2bb4579802708822bc42268aeb009500f612680370a0206340078b73134a1e440f982eb04061a0c52e804f08a21d843c180fb0ef5009e0018047004e00f45754027808e2bcc2de802715ca08044084027804e2bac5788af30b7a000c09d402795e6011c2de802704022042013c047004e000c57985bd01922b7c3888aeb15de25dc02b835b0142204a02bcaa515e6035404a4047804e2bcc2de800315da22e457582e100c2000c575802715e616f40238ae50402015c578859908f215ac578851f04020b842de87d30b3e0d941b383a3074a051c19e812d0ade25b40f0808c80c30934280818d02c226942778af10d061e8c1568aef15262864117405795de1b645768a93147625dc33489e313ca2bac3e482ad108e002452e85f10e222bcc0238ae50402000c17085bd08d20d941b3896d098608ec135863108e2022a023caf3004e011c0018aeb0b7a2bc409d404795da2bbc54986d9147610dc00487110f92019c4238adf0129009e0058af30b7a000c57582e1004e0ff41a983510242011c001802715e60d4c575835115de002401e85bd08d22b944bb8057033e067441e873d15be14342d188251552097a02bc0090006002c5758027007a2bcc2de835308d22b941a88aef14ba28ec38888150046012c25385c30a1a09dc3e482750501011e578806509c61f4c165881302f6165c041883d005a208c4728311111a0ae407184f300ae102420b868c804f000c57582e115e616f45768027008e0632013c0370a0206340b083cf09de2bc4341808f031a000c2de8501006e0f3c341816115e209340048aef1526025c00480030b7a0634170850109de2bbc549816115e200dc1e7868312ee119c508824d0402082401382ad045e163450e8023094e1184000806100ce0aa441340978dee2b7c0338a19086d023e57282010b3604ac23587a3055a2864117404780062bcc2de8aeb008e2bc409d404780121c44576800315d60b8457985bd15de17c451d8a930db225dc1178669055a27944f182f300962b941008047098609ac238825f01172bb43268af30b7a08040958003006e14042c189a302a202d4143892504a216444b3847c80972bbc36c8a3b043a0024001806715be02c40434023815e22d4175400d82e60852005c003013e008c575800d15e605845788aed0096002c577404b831a09342de804b15dd00362808037079e063412683cb15da0ff457985bd06a600f4226844f001e053c2b78b73014e003441181530b06153c2ac80970ed6023c446403d85c214040c6803703e62bcc127824d07fa16f4277851706a204842918b7b0146181c07a8afd062a)) (q (ReplayFast.packedGroup 6 0x27b40088f088067036c7798d8900122bcc005800d15de006c641873f0f561ea468581bb12d62d6c211802f1cf22bb473180031d4606e47858aeb1c4e183c35981a3141a00cc709886315c23a0409c86e302e605bc51e82151482260c393885d035a06dc0ff40338db22bb4339870f0fb500be579800d15be006e0588aeb15ca166c1008267011201f420c804b044604541b38046802f357400c8ae51a16035c255400d95da362457980030012342c302800d19f2093401b87fb15de2a4c1a08017157622e41fb85db0036209429b80f118e62bac0198c83027e23fc2ba8163000209ec420802f0e2e001c6ad8599007a2a4c6858915121e244c0bf8091157200ea01ec2b7156a02dc05a80b90ade193439c89ed02d21fe4102402f95de2bb400b80090016006c29b80f115e60034019813f11fe0a6c7858d891a1633e43fd83f70bb609043a18c731906018c5ad83a10006389c45c8aeb0c1e197c4b286031576398c21186b3005e02d413c8045091a254c70988971de600f2017caed002e006c5798aef0066093400180370a6e04fc47f8a93005d00f6431803c80771794065812312d20c6a019caed049a000c01b88b915d614dc058811300560004253803301fe036c3e2403395da17a407483ff02d500ae32f8965104a0d04174889d0b9223fc1ff817900ed006e06d8adf1146002412686051b122bcc2e38d5b00360024006824d00062b7c0158af11a8a342c67c87fb07ee176c2a18d890e862bcc2e3815d16b6108c6ad8e6315d6389c307841900861acc779802b1e162bc456f80b11146321457680171172180c5778003006e09343028e63001636240048c730a0a0d5458b8ae100723c7c79085a90066131402e810f04c626ca017caed117222242af884111ea0ada015c0db15be228c004824d0c0a362457985c71ab6006c5758aed002e180c7318aef001a002c579824d15be171c0158e130012342c67c87fb07ee176c2a18d890e8605745ad845510b622b405881371ab62a943798345055e152c52e88a3190a18147518419009a0dcc7798d45141a2c8c1aa81f7087e28f410389830db631cc20e401b8e2e31cc01d401781b6002400d800d19f218146c48d0b002e320c3d5827f005e1c5c6398cf91b12351411c8b3d0bb9014611c805f0bb900be0048d0b002e320c0dd87ab1b1200bc5ad8d45068500be0018aed001a2bbc004800b068201445758af11de63c2c55d8ab91a16005c64187ab0482183c713801b0a6e39e467c8e631b123a8c1d081190d66068c02c80610012002c5778e2700062bac3078ab9157601447858aed001a2bc41658ef31b12342c00b8c830f5609041d080591cf2398c08c86b303462bcc2cb802f003614dc0788825152600dc67c8ea30002230c2af897f108231cc3f18057016e02e42b789ed0e72129c4cb899d09c2070c6a2813480af09346c482b70506015c0658d45026901862e4806100ea31cc6a2813480eb398c0e180571d1d01867318aed1936326436781a70262109c01140599cf2398c5768d1f0e1616040114057941a398c3598aed162e070c57081dd1d190146017800b15762ae40048d0b001a33e400b8c8304fe06ec3d5800315d6183c7138aef15da006c4128e791cc636247518a5d0a96076c4138e1300b631cc311886300c61c045708b5b0bee3a0435986e3130628f422b82071de500be0058abb0012342c00b8c830f5609040068cf904fe06ec0018aeb0c1e389c5778aed003614dc07888251cf20d045498037049a18147318d8915e63a8c3928723144e285c1a381010002157c4208b7b18e60b340318b5b0742046435981a3005e36240048d0b002e320c3d582410376003467c801b04fe2bbc576853700160d1c639806316b60e845138003006e285c392824d10822e341a08723020203c42af8b9515d6183c71388251cf22a4c73186f30a9601cc779830b046208544e28050805f2bc478585971de610dc1858231141a1a0c14280cb080e16b4557802f016e02e42b782350e72265c102899d1ab6008c0e1870b039900be7858e7915da2a4c7318d890e3e13dc15b82031ab63514150850509be0d543e5802e80a33c240114041938a3c2a00bcaeb15da006c5778003006e093457980b10226106400b80090a6e02c40018113008203c441280670fc20004461855f0d32009c166850b08c9005e57885eb004e005c16e815f01c2040c07c833505f603a2020c72516f20d1a00dcaef001a33e43fd86050016362457980030012342c56f8c850f5606ec13f8ef3008201447858aeb0bd6012c0ae843316b6036c7138aeb0c1e1c0457985eb0096356c08987390832165c73c8e6315da3624751802700220d9416e8299135a1a2414b8d450d6615ec0f681a300362c8c5068b1f06aa008c58b8e8f15c20772028c0db1c4e000c575860f001a33e43fd8d89001232143d58af315be01042f5804b08661c0468581bb02ba2d6c6ad81130e72106457789770a96002c779827f114639e45768a930c0a398c7518027002e00441b282dd02be0a6434482971a8a0ab435981ed0b1a068c5918a0d06aa2c5c570807f1d0228f41038c7302cd01066a28040809702c41338403031d010606d8d890012342c64281bb0f560d0c5ad82ff15de2bc42a58f091de6003467c827f15be39e412686051cc62bb40058af30006) (ReplayFast.packedGroup 6 0x36c0018af30026006405c80b70012002c00b800d15de00740328aeb0c1e29746c48d0b18e609540de8cf900920fdc641806316b60e843028ea31c4e04640108f09003e11bc0128f090016002439187251b12342c6398255037a004c67c8049002e0fdc0018af3001a2bbc1a0801d1906018c5ad83a10032019408c8e2701722bac77983c306a639e430789770a961bcc52e80b5104a00dc1268ea3004611bc732821b152614dc033884102022e9c50b8863000219c434b86671c26129c01e8073059a26fc3a084891552106c06f40258436076c417401f95e60d4c38b801f000e356c2cd808080432bcc1ad84a7019d007e6418d45004100660018af3001600345778341002e007401b824d08ba006409f89cf15d623b4015800101b6007a00cc0db0031008602887168033000c575860f001a0f0c73c80131a8a09341fe803700ba117c6c480091a1631cc12a81bd19f2012400b83f715e6002c577801d1906018c5ad83a1104a18147518e27023200946c480091a1631cc12a81bd002633e4024801707ee000c579800b001a2bbc1a0801d1906018c5ad83a1049a0ff401b845f00ba2bac08c8e270c1e0f0c73c8d450c0a3a8c39287230e3e13dc10482991ab6120c2378ef3003206641aa8a0d162e21b40858a3d004208840148b1f040e1bd414581ad15c2060c0fd8e651702134429b8101147221240da85750c260c2c0208a40804b009c1ad802f13da009411e8ef30402082423782e30052356c0cc89c7163e0064506804f06aa1f8458b8f0b0419009e30783fd15e62bc47848a5d0d72076c0548e13053a228410d802510c500861128af0803b00dc12683fd0162272422f818f048a0a743928aeb06b602a42f9401781b600740018adf001a00dc12680b115de117c0058af30042005c57540218162093400183fd15e209ec3798aa515d60abc01388b70d71007606d801300062b7c0068c85114602cc6c48c7319f2002468581bd03262d6c3028d45003a1c5c211824d016200dc38d845f07ee2bcc1218d5b02960d540d88233006a3624451801319f2002468581bd03262d6c3028d4507ee2bcc05882431ab6052c1aa81b115de00340058ea315e23c2452e8021016209340068af300061c9438f8245041203f407b8aeb0226009c208855906a100860ed8e13095200840858a3d08ae083a00fc8250006093401b802f08be080c10484a70faa120c016401786b60c7c017401381b62bcc0058aef03722bc4006806500062bac1ad802f15e600340058aef03722bc40098003003e2bac412835b002e019410182090416129c3ea8483005900be126803708be1b02016c003005a04fc4b2865f104a09341ba871b08ba013c3cd8639021a29aa009c00b15de06e4578800d15e6000c5758012803f036c56f8af300162bbc0dc8af1001a000c5758012802f036c0018af3001a002c0048aef03722bc4032824d006e005c575835b0c1e3bcc1e18e791e1618141fe8d891d46342c0098c831a8a1eac0dd82ff06862d6c00f8e651c4e04642fb80250046070c43086cf06aa31cc22f898b04de1b041008d5a804b362406e8717043208b200fca3b0db20d045498437101e195429b87350b91005e001800d00162bbc0dc8af115e600d456f400d9b122bcc0048d0b001a2b946ae801718e6012412680db0b8e009457980091b12003400b801f18e601241268ae501b6171c6418d0b1aba18d442a898b1936326409886bd04521c5c6a287ce804b33e41fb806a803f35746c480091a162b7c64288a30f56007c64287ab1a1618d442a8c730cfd007e67c83f7000a31cc012401795da007c3018e631b122bcc126800d15ca036c2e38c830e7e00243d587a91a1606ec4b58b5b0846389c35988ad00062bac30780171e162bc456f8aef1aba002c7518ef3141a00bc709886315c210fc01c8a3d1e3e3c843678a4114121b24393830d035a07ec26881b710ba260c36d8b8106aa3514088402f95da22e45498a3912a219cc37d81590e5615d447a86910da2184a00bcaed003e180c7318d8915e609340068ae501b6171c641873f00121eac3d48d0b037625ac5ad842300162bbc56f802f1c26216c4568ea31de628340018aeb0c1e06e467c854b18e6389c4318ae1087e28f410389830db62e046a28016805f0d1452e88b903b61c743dd401f805e2bcc0068ae51cf22bbc6ae8e63001636240018ea30012342c00d8c830e7e1eac0dd896b0f522d6c2118ef301b62ae455d803319f22bac713860f0d66068c0218ef31d4639e47318d8900122bcc005800d15de006c641873f0f561ea468581bb12d62d6c2118e270d66068c506800315d6183c55d8ab901b600bc572820115da29742a5897700762bbc00589770a963bcc7518e791cc636240048af3001a006c641873f0f561ea468581bb12d62d6c2118e270d66068c506800315d6183c01980db006e09340178aed15262b9410087250e461c7450b871f098602dc05c826b003e2bb4080897714ba2a4c424867310ea17343d28b890c261d3c4e18072803f384c4318ae11d021b8c51e801f040e3c244c180110e723a3474783d316e60a540a2899e80771ae40ed87f71c2600ec4318ae11d021b8c51e8207130616043fa805a80873c2c02c80751b1200246858d4510fd00f626181890d3900ee135881b03a6130c2fa80b7017e))) (q (q (ReplayFast.packedGroup 4 0x141f887890135002e5768aef147221241b880d080132af45794007802a0d3a002c20108ed000e576864d122a1652000cabd15862bcc001800d00022b940028af100ca036c2478447040200ba002caef15e600045728201000600341fe800b049a036c57580110012036c577800b157206e4007800d00022b9455d80311c26000c3118d891a162bcc12685c7190606ec3d5896b16b61154575860f19f209fc5d38ef312ee152c1008d5d1d461c94391871d0e3e285c26189cf016e02d405c827904d60274784801311c6399471388a103960714431800518e6001a009cadf12ca0c2c18c89e513c606cc27440118d7202a414e803d005e08dc2b781af00f22042007c00115ca00340088af101b6003a008c00d00022b9400880db001d004606d8f090006002c006800900022b94577806903722bac009860f1b12342c579801b190606ec3d5896b16b633e43fd87a904fe152c779820106a6166c0a483c31cf2357475185cf098635142b982690f9e01bc0028b230846389c23780230436399458b837d06aa0ec41088d70801f01a45798201013a0044007401392ee0ff44f688b7092500060058aef001a2bcc0018017104a007400c80b7016a02e40328a5d0de625dc000813f02d22a9406487b30026036c04e4013868209ec0d283328003) (ReplayFast.packedGroup 3 0x2f438f86bb16d619140c2818b04d62bc416585970daa0044167800315d62bbc004800101262ba41b08883030a2bc4165840f049a02f400380050239000e572800d126e002c000800906c22bac05e8aef01262ba4441871f030a2bc400689370daa28e400182cf00122bac0008093017a09341f780ad00da04fc47f893703020fea001caed1092000a005cb4d076e0eb456f800b00a60fbc4a4893d0bf2188447f818107f5004655e8176801f2bbc5768a9315d2165c44c83b70186002c159897d056a13c42c2812f0885000e00180d0801b1e244be81aa800b2ba45768abd15de28e454988b905621ae43958af100e2)) (q (ReplayFast.packedGroup 2 0x2b9a000c0db15860004004836115d6024c5748883081e093405e8aef1472000c10182010412082c3e88ae5069e0fac1918aed07e60fd40a682c10e462a4c424822b0f7a129c0bc82c5000a2b9401f81d50fd223dc47c83e2800b003c578805512ee124a001caeb001200040498ae915de0d84441840f049a) (ReplayFast.packedGroup 0 0x2b8c56e80011586))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080008004000000080001000000000000010008000000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080008004000000080001000000000000010008000000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080008004000000080001000000000000010008000000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 87, 100, 156, 175, 206, 219, 235, 251] 0x800080008004000000080001000000000000010008000000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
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
    exact (j8.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

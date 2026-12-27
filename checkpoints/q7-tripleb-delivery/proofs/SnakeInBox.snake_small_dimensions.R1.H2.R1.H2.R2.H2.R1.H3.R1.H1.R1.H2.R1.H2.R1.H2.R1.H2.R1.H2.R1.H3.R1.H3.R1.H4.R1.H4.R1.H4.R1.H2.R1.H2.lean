import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ca1d432845) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x18628c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x121892)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e61cc31853) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x109145) (leaf 0x1be36c678cb)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe6dc6250)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1b43584d) (leaf 0x134838))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c440871)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdbdb024a)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xbdd742e6)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf55e3258)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 12 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3746a895)) (.fork (leaf 0xda1ac2582b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xba15426845)) (.fork (leaf 0x15e2b45582b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1e23bc738af)) (.fork (leaf 0x19a2444688b) (leaf 0x141852))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd45a1246)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e639c728e3)) (.fork (leaf 0xea1cc2a835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb4d62234)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xed5d3254)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xde19c2782f) (leaf 0x114621440))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de39c578a7)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a625c49883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe0dba24c)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ce38c53867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11f80e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x18620c21803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfcdf225c)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e636c69893)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d22a452889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13623445883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd0d9a244)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b22844c889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe95cb252)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be36c698cb)) (.fork (leaf 0xfe1bc35867) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x17e2dc4f897)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63cc71873)) (.fork (leaf 0x1a224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12681c)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11e80c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844f891) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf95eb25a)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2f45688d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19e2444788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd7da8248)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21dc39837) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb8d6a236)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf15db256)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021c428831) (leaf 0x11762726c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63cc5d8b3)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e2644b893) (leaf 0x14685c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xe3dc037e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043e861) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x120810)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xffdf83ee)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 2 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1bc33863) (leaf 0x131832))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a453889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23a472869)) (.fork (leaf 0x15226444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xced96242)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63cc6d8d3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22644b889) (leaf 0x148860))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe7dc8250)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f637c6e8db)) (.fork (leaf 0x10a16d) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3345688d)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x11018f) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdcdb224a)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43a839) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xbfd782ee)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x6704e)) (.fork (leaf 0x1822844f899) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf75e725a)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xd618c2582b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xee19c2b847)) (.fork (leaf 0x1762bc5588b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de39c6786f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd5da4346)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb6d66234)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x14227c4d88f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12b826)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x108a0f) (leaf 0x115623444))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1722dc5a8b3)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xe2dbe37a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xc758723e)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xfedf625e)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea35469855)) (.fork (leaf 0xf61bc3686b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1da3946686d)) (.fork (leaf 0x15626c45883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd259d338)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023846e8d1)) (.fork (leaf 0xfa1d439855) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb2d5e2ba)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d88b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xeb5cf252)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f636c5d89b)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e634c59873)) (.fork (leaf 0x16228448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xdf5b736c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239c63867)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc357f2fc)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1101a1) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfb5ef3dc)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23646b899)) (.fork (leaf 0xe21b435865) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xda1ac32863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd9dac248)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3b472865)) (.fork (leaf 0xee1cc2b837) (leaf 0x128649276))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023c460881)) (.fork (leaf 0x1be27c4781f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12c8a8)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xea1cc31833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de39c678c7)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1288a0)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239c728c9)) (.fork (leaf 0x14622c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcad8e240)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x101dfc260)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ca19422825) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e23a472869)) (.fork (leaf 0x15224444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc214427849) (leaf 0xcdd94242)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422644b889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe75c7250)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023f44087d)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19e27c4780f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdc5b124a)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x106a0b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x11d88a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x5702e)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x12d82a)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ea35462895)) (.fork (leaf 0xde1ac3184b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbe15c27847)) (.fork (leaf 0x1762b45588b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19a2b44888d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd55a3246)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21d432835) (leaf 0x13a844))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb5d64234)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xee5d53a8)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1de1bc3382f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1622bc568ab)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2644a893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xe25bd24e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xc658523e)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150870))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12f8ae)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 10 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 17 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa34c62895)) (.fork (leaf 0x1d21e434867) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1d22c454889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15623c45883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd1d9c244)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21d439855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb1d5c2b6)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17627c4d893) (leaf 0x149862))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xea5cd252)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xde1ac3382f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee35c5b897)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e638c698b3)) (.fork (leaf 0x16224446889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdedb624c)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3a473867)) (.fork (leaf 0xf61cc3583b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc2d7e23c)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f821) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfadee25c)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19e27c4888f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd8daa248)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xfe1dc39857) (leaf 0x13b846))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb9d6c236)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023fc60881)) (.fork (leaf 0x1be27c4b81f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf25dd256)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba36c6685d)) (.fork (leaf 0xee1d439863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da394668c5)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe45c1380)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043c841) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc9d8c240)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0xba1540e815)) (.fork (leaf 0x16e2a4538a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x130830)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 2 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x105603262))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22a453889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d239454869)) (.fork (leaf 0x1922a444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x122814)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc728e3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722644a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x129822)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f63746d8cb)) (.fork (leaf 0xe21bc3584f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x10413f) (leaf 0x1be33c4f88f)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14224447889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdd5b324a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021e42c839) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xc0d7a2f2)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x79072)) (.fork (leaf 0x14227c4c821) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf85e925a)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be35c63897)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x133836))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de33c5786f)) (.fork (leaf 0x13e2444788b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe615429813) (leaf 0x124818)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e639471863)) (.fork (leaf 0xea1942a835) (leaf 0x125643484))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb7d68236)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x110a1f)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf05d9256)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021c436851) (leaf 0x1368bc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x17e2ec5b8b3)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe35bf37c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043f879) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc7d8830e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xff5f725e)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba35462895)) (.fork (leaf 0xda1ac3182b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762bc568ab) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe214426811) (leaf 0x123816)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023846c8a1)) (.fork (leaf 0xea1cc32855) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11a804)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12a8a4)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xde1ac2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3945a8a5)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a22c448889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe05b924c)) (leaf 0x38c358670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1de39c718a7)) (.fork (leaf 0x1021f43a86d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xc4581300)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x12620c09803)) (.fork (leaf 0x16629451883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfbdf03de)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 13 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1b435865) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee1cc33863)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63d479873)) (.fork (leaf 0x13e23c4580f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x12589a)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xbcd722e2)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf45e1258)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1141dd)) (.fork (leaf 0x1e61dc39863) (leaf 0x1378be))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1a233c668cb)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14785e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe65c5250)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239c72869)) (.fork (leaf 0x14624c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcbd9031e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1025fd3f8)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635469893)) (.fork (leaf 0x1ca1d432825) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13224444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcd593242)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61cc31833) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba36c6a8d3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13225c4a889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe6dc638a)) (leaf 0x1b633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b23544c859)) (.fork (leaf 0x1da1b43584d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023e440879)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15e27c4780f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdbdb035e)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13c848))) (.fork (.fork (leaf 0xda17426845) (leaf 0x11d80a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x4e01c)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xf5de4258)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3746a855)) (.fork (leaf 0xf61bc35863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xea1942a845)) (.fork (leaf 0x1762b4558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd4da2246)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12363f272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb5563234)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xeddd4254)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1de1bc3384f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee39c5b8a7)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12781e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1de39c63867)) (.fork (leaf 0x1021fc3d85f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11f88e)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x12222408809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12f82e)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 17 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c69853)) (.fork (leaf 0x1d21c434867) (leaf 0x106605262))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722c454889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15623445883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd159b244)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf21d439865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb155b2b4)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe9dcc252)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1be35c4f897)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63cc59873)) (.fork (leaf 0x14224446889) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12689c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11e88c)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c48821) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12e82c)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x15e27c4888f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xea15429845) (leaf 0xd85a9248)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf21dc33857) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xb956b236)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e25c4781f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf1ddc256)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11762744c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ba354668c5)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x1468dc))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xe45c124e)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2022043e841) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x120890)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b452825) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1005f93f0)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 14 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce19c31847) (leaf 0x1318b2))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xde19c17827)) (.fork (leaf 0x1722a453889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d239464869)) (.fork (leaf 0x19226444809) (leaf 0x140850))) (.fork (.fork (leaf 0xc214427811) (leaf 0xcf597242)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1d239c728e3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1422644a889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe7dc838e)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f63746d8d3)) (.fork (leaf 0xe21bc35867) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x17e2bc4f88f)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x12223c46889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdcdb2362)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021e434839) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xc05792f0)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x7506a)) (.fork (leaf 0x1c22844f899) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf7de825a)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622b45588d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de39c5786f)) (.fork (leaf 0x10f18d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd65a5348)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1d42a835) (leaf 0x125643274))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11b806)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1f636c5d87b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12b8a6)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c436869) (leaf 0x13683c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc5a8b3)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa25449815) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xe35bf24e)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043f87d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xc758730c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xfedf63ea)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235462855)) (.fork (leaf 0xf61b435863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xf61cc1d833)) (.fork (leaf 0x15e2b4558a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1da3945686d)) (.fork (leaf 0x1962ac45883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd2d9e33a)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023846e8a1)) (.fork (leaf 0xfa1d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb355f2bc)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12a824)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f636c6589b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da394568a5)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a228448889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xdfdb824c)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x104a07) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc3d802fe)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11620c05803)) (.fork (leaf 0x14e29451883) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfbdf025c)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 9 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23646b899)) (.fork (leaf 0xe21b43584d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x19e27c4788b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x12581a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ea39462865)) (.fork (leaf 0xfe1dc33857) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xbc5712e0)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14c868))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf3de0258)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x10f1dd)) (.fork (leaf 0x1e61d439863) (leaf 0x13783e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe5dc4250)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239c728a9)) (.fork (leaf 0x18622c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcb58f240)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xee15c1b817)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x152874))) (.fork (.fork (leaf 0xda19422825) (leaf 0x1025fd260)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xea1941a825)) (.fork (leaf 0x15229c52889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19224444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xce595242)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1be36c6b8d3)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722644b889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe75c738c)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x10616d) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023fc4087f)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63dc79873)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xdc5b1360)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e43b839) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xbf57723a)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x6604c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12d8aa)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1aa3144a855)) (.fork (leaf 0xde1ac3182b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xde19c27847)) (.fork (leaf 0x1762bc558a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de39c678af)) (.fork (leaf 0x19a2b44680d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd5da4246)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce39471863)) (.fork (leaf 0xf21d42a835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb6565234)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c4d897) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xeedd63aa)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x17a2ec568ab)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xe2dbe24e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xc6d8623e)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfe5f525e)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa34c62855)) (.fork (leaf 0xde1b435863) (leaf 0x107607262))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d22e454889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da394668ad)) (.fork (leaf 0x19623c45883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd1d9c336)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023846f8d1)) (.fork (leaf 0xf21d439835) (leaf 0x139842))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb255d2b8)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b627c4d893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xeadce252)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f636c698cb)) (.fork (leaf 0x1de1bc35867) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1be36c4f89b)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e638c69873)) (.fork (leaf 0x1a224446889) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xdf5b724c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d239c638a7)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc357f23c)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x340380600a113826048020) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfb5ef25c)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 9 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3d479873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xd95ab248)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ea3a472865)) (.fork (leaf 0xee1cc33857) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xda14426845) (leaf 0xba56d236)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023f460881)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12c828)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11862926c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3946a8c5)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x128820)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x12622c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xca58d240)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xea1541a815)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1308b0)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722a452889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23b4728cd)) (.fork (leaf 0x11e23445883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe214427811) (leaf 0x122894)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11e635270))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc738e3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722844c889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1298a2)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f63746d89b)) (.fork (leaf 0xe21bc3582f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10813f) (leaf 0x1de33c5788f)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x16224447889) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdd5b3364)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3a473867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc157b2f4)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844f891) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf8dea25a)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622b45288d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x114a27)) (.fork (leaf 0x15e2444788b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x124898)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21dc39857) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb8569236)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14b866))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf0dda256)) (leaf 0x1a233c658c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021c436831) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13e2644b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xe3dc024e)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043e879) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc8589310)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x151872))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xff5f73ec)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba35462855)) (.fork (leaf 0xf61b43584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x20230440841)) (.fork (leaf 0x15e2b45588b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15a2444688b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x123896)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xea1cc32835) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb4561234)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17627c4d81b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xecdd2254)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x17e2dc578a7)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe05b9370)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1021f43685d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc4d82302)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x14620c11803)) (.fork (leaf 0x1c62cc51883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfc5f13e0)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 13 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235464859)) (.fork (leaf 0xda1ac3284d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf61cc35863)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdb5af24a)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee19c2b837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xbd5732e4)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xf4de2258)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61dc39853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ba36c668cb)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1478de))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe65c5388)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18624c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x121812)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x102dfe260)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f3c58a4fc99f922c12806cfc916053f2e7e58af69f7f3f2c57a4fd395ce3f4c7df8ad8a0173f4c56a500993821d72803c9c10a8d40164de8528a00726ec13f5001937604627ffc9bf01153ff642f8a8110c53fee4c4875911cd3fe615384349fef201c442885c9feb271432c8a4f0cad3fce2ce89a70dd53fc64e18035019d3fbe2fc86569fdb2724229828f05d93fae32e85eb0c753fa62e785d113b13f9e39b88f911853f9639b88f90ee53a3e7478f909fc732d465b8fe18eb60a444e44fdf992e3e7c64c4fdd8d761af435f86c11f2e3f6e3f587ef13b13f660b489c49f773e6c4098fb580da019a7dbc9c705a239ac16c4fc5961a01e45874fc1971a3e745c74fbd975218145d54fb9978a2f1c7e3c14d0c4227127ebcbb71f4a2ee27e6c0db16c53f567ea8b7316c63f347ea8fd11f862dcc7eb8b27166e2d247ea8b7516a62d727e6cb3b14062cf27ebcb63163a27e458f4fd59faa3f5c7e18b391fa22cac7e68b1b1f922c2c7e38fb91f7a3f047e28fb71f6a38ec71c8a9a9f6b3ed45544fb79f6e2ada7e2cfc515813f067e08ace9f7b3ef456f4fb99f722bba7e3cfc715f93f5e7e18fd11f9e3f247e58b4d169e2cf459b8b2716522c7c58b8b0515ee3f5c7df8fbb15ae2b645698ac71e1e2b127ebcae70b562b8a7eacb5316c13f4e7e98ac31f322b127e9cfbb158d3f0e5968fa3165d3f467e78fcd16313f3e7e78fd11f863efc7dd8ae915d62b8c56b8ad915a62b1c7868ac49fa33f2c57c4fcf9f922c1a7e6cfcd1f963f1c57d4fcd9f922c227e5caf11f422bca7e4caff1f362c027e3cfb91f862bb27dccfbd1f722b727decfc11f7a2b327e0cfc51f822afa7e2cfc51f8e38e471b8a989f8f3ed45534fc59f6e2ad27e1cfb91f7e2b6a7dccfbd1f722b2a7decfc11f7a2af27e0cfc11f8638dc71a8a969f873ed45524fc19f6e2aca7dfcfb91f762b227dccfbd1f722aea7decfbd1f7e38d47198a949f7f3ed45514fbd9f6e2ac27ddcfb915723eec7de8e311c5e2a427decfb5153d3eee7db8aac9f733ee47dd8e331c622a4a7ddcfb515413ee65578fb7937e2aaa7dac9bb15393ece0048a4700153ec60048a4500153ebe0048a4300153eb60048a4100153eae0048a3700153ea60048a1f00153e9e00289e9000d3e9600289e7000d3e8e00289e5000d3e8600289e3000d3e7e00089e100053e7600089df00053e6e00089dd00053e6600089db00053e5e4e089bd13a93e564df89bb13a53e4e4de89c113a13e464dd89bf139d3e3e00589b900113e3600589b700113e2e00589b500113e264d7800a9f0f265c0054f85913a002a7c1c89b00153e0644c800a9eff225c0054f7d912a002a7bdc771000d3de63b780069eef1db40034f758ed6001a7b9c769000d3dc63b380069edf1d940034f6d8ec6001a7b5c761000d3da639180029ecf1c840014f658e3e000a7b1c71d00053d8638d800a9ebf1c640054f5d8e2e002a7adc71500153d6630b80069eaf18540034f558c26001a7a9c611000d3d4630780069e9f18340034f4d8c16001a7a5c609000d3d2630380069e8f177c0014f458bba000a7a1c5db00053d062c980069e7f16440034f3d8b1e001a79dc58d000d3ce62c580069e6f16240034f358b0e001a799c585000d3cc62c180069e5f15840014f2d8aba001a795c55b000d3ca62ac80069e4f155c0034f258aaa001a791c553000d3c862a880069e3f153c0034f1d8a9a001a78dc54b000d3c6628d80029e2f14640014f158a2e000a789c51500053c4628980029e1f14440014f0d8a1e000a785c0070a1a0012784c0070a160012783c0070a120012782c0070a0e0012781c0070a0a0012780c0070a06001277fc0030a02000277ec00309fe000277dc00309fa000277cc00309f6000277bc00309f2000277ac00309ee0002779c00909ea002a778c00909e6002a777c00909e2002a776c00909de002a775c00909da002a774c00909d6002a773c4e700113b9627280089dc7138c0044ee189be002276fc4dd00113b7626680089db7132c0044ed98992002276bc4c700113b5623880089da711bc0044ed188da0022767c46b00113b361e280089d970f0c0044ec985420012763c29f00093b1614e80049d870a6c0024ec18532001275fc29700093af614a80049d770a4c0024eb984d2000275bc26700013ad613280009d67098c0004eb184c20002757c25f00013ab612e80009d5709640044ea984ae0022753c25500113a9612980089d4709440044ea18282001274fc13f00093a7609e80049d3704ec0024e998272001274bc13700093a5609a80049d2704cc0024e91821a0002747c10b00013a3608480009d17041c0004e89820a0002743c10300013a1604e80049d07026c0024e818132001273fc097000939f604a80049cf7024c0024e798122001273bc08f000939d603280009ce7018c0004e7180be0012737c05d000939b602d80049cd701640024e6980ae0012733c0550009399602980049cc701440024e61809e001272fc04d0009397601580009cb700a40004e59804e000272bc025000139560028023000d394e0028021000d3946002801f000d393e002801d000d3936002801b000d392e0028019000d392600080170005391e00080150005391600080130005390e000801100053906000800f000538fe000800d0005) (ReplayFast.packedGroup 6 0x405e5a9901716ba2dc47ea8b8a9fa73ee45e851db97a62f827e5cfb9179d407e80f8fcb1f922dc48ed901716bd3f2e5c38fc916d62d8c5c28b79140a2dda7e4d1db16a62d6a8eed0131681476e8099015168d404e80991db23ba3f247e591d91fa547767e28b12a3b7470459151d9a3b22b842a28ae2a3b327248ec8ae30a862b828ecc9c515c6012c57051d799123ea464551d599863e9c66251d399a245c466951d19afa43c46bf51cf9ba2246c6e951cd9bfa462c6fd500f9c3a3ec470f51cb9c4a3ecc7135017a02a2d2c80b91c11fa22c9a80ad01523963f1480751cba3822c928e4d0971f261dfc42e51c78c061c0c35a51c5988207c462151c3939a42cc84b895aa3832c742c08b1ea37f180c3819098a37b01bc03351bb864609bc1a951b9939a258c4b2880f21653a564e281691d2a05b28dbcf971f463e528dac3d304e6101a8d9c9cd12ea19f44b151b185120abc13551af939a1fec8c351ad8bf219528d5c7350f5546a635f86bd20c1469e7bc8f71118146964e48739118e3dbc7bc87c6a3470c7c3ed89c6a34315cc2de8f3d0d65467e6dd84131b7946764e2865323323cb47cb519b918629dc4625199938a45847a58652a32f0c8418c8f94a32b271438685fd22c1464e4e6895b150a258a7fcc9cb08a63fe28c8c48b1399463e2ce87070b75463602282eca31725dc25189cca31306240c58f90a30f25cc4508964a30b10ec22089d6a307412c7ca803301b1460625381df036d45fe4e3843b062e0b628bec18b00cd45ee0ed8189022206ea8bcc0a901563e428bbc3e707ca3e428bac9c921e20bda8b9c7e90fe63e5a8b8c9cb0f060acc4e44f338b7e3ccc2dd516fa0760b4a8b6c49d07a212428b5c1dd1f2945a66dd88fd1b79459e41f88431f2d45964328a5910cd458e0da89f30371458632789c4a2bf272c2198a2d0859436e19290daa2bb220444589d8a2b7256c192834f12ee12844b150c78972431a8acc9a71022168c42e5157915a44528aac6710cda27628a9c66f0cea276275ec9c5139243dc22e90cb05da05a475e91519d2a3e5284bc811212d453e3448687229b1dec7c9514b901e1dec42f51498d961b144ec513388a644ca8a3c657149619528a2c4ad0695450e504816ea2831b3c4ec513f91fe24044ec513d805e270a89dc2f1139143ae44790eaa2732fec60751379882078462151358c3641e2899c28f05f144c62b986b2a23f180488f512f949a1712896c9cb07b644ae2299114a25324ac88b51278eb2249c85151258e1a15e434790b6a24717f43565121938a42c45059070a23f262c831911d91d629e4477511b8c4644662f385e0a1d71c4c8755117939610ac51c842ea1c3272c22990e0a22b10ac4e551139bca3eb46f351119432087a887c3d1091d44363bb8864a217354c1c88d54a2130c942445107864a122a882cd2f1a7d440e6c48fab1b1543d670390f4a2030f6c24250ff9466123287ec3d1090d43ee3a78f96a1f3269c3bb8860a1ef272422e82f0a183430470850f5a182383a879c8f711ea2762878c893077e2722877c61b0bfe4202876c90313b143ae4d089b2a1d3261c4c189d8a1cf123c50b8484a1c7438c2e050e58442285410e50e39496170a870c3c90855437e4d189870e1626ca86ec8e9151e23b286dc49d091143662f68f96a1af272422e82f2a1ab12840c6848aa1a7128424550b5932642d2868d0cb1395433e1a78a2306a1433632f8656a197271422e9070a193197c33189d8a18f063424850c5938e1e8c53e87a0a18720ec4ec50c19c163ebc70650bf8c06239a85ec70d216d42ee34986911f2542e6831895aa16f262c85ac6030d5942ce347868d1f25426e3bb909aa16305cc4e250af8d6e29bc35750ad911a2182855cf3d1ea23e5a854c64f14ca1942853c7d50fae2762852c63514ca18ca851c9c90f8e29f43e250a1938e18cc3d28f5520c1427e39d8973117d427639787a2a137201c4428866a1331a2c4c586aca12f203c7c950959392424c51382f0a1270bd44e450918d162732847c243044d423624489cca1170f24218508985520a947c85087938a04c422a8fd8a0a70ab4829508588aa115c3275083931a1ab2840cf9d0d0617942f0507f938608b403580d2a0fb18047c9507b845a06541115079938a17fc3275077830e089a83ac38f07163e52839c61b20a141c60b689c4a0df266c4b8891d136141b67d989a11246261c4d9506b8dea1bdc4ec50698f9229e43e65067939a258c544895ea0cb270c03b822d01a5418e45788b11f2541863ec87d31f2d417e4c489cca0bb271c29287d90f4d416e1e58490a0b321fc44389d8a0ab20c482a5057930a1d4448088e8a0ab20cc7cb505385563e42828c5ff11621782827c9c50cb22984329504d87a20fa44c09046a09703b40778f94a09312e424250478e72411647c88c0a0871214820c331065e3e4281fc7cb139140f6196832b1f2140ee17d83011f2940e67168e3c9fbf3f7c65150379fbe328281acfdf193d40ce7ef8c9ca0633f7c64d4fd79fae2f0a817cfd7178140b67eb8bbea0573f5c5de50299fae2eea7decfbd1769409e7de8bb2a04b3ef45d850239f7a2eba810cfbd17593f067e08b98a03f3f045cb501d9f822e5280dcfc1172540667e08b90a02f3f0c59b50159f862cd2809cfc3166540467e18b30a01f)) (q (ReplayFast.packedGroup 6 0x2d0a80ecb3f16b140e670a9038a04f384c81c502f9c2a38627e5ce131c314bc69788bf0a3b74bc48ed8bf2a05740ac5ed52f1a5e23f2c8179027203a407c5d252f1a0562f7a977d02b17b940e670b9038a183382486051cd9bf24732976cdf7239948666fa9218a5d737cc90c51139b9e444a8e8cdcd222547666e591d8a01737248054fbf9af63efa806cd792019440e6bb910323a2360a881d1031b1d4ba669292e79a1e480e67c8fe3a3a6338a80dccb32035408e6589022a04b32bc81251d5995640b28e9d03123a647546548fe3197147568ea8cc6a3a7474c66a4fdf98f23f7a81bcc77206d40d663a9034a3af31c48195031a5ca40c48eb8c6f240631fa8ebd1d719194b9662c92e3988a4b8661792df98364b7660692db97f240665f390219f722f52814cb7d23813ee68e78fb9205240845cf8b7b20313ee67dc8bc8a39f2d94807cb3f16a940465699010a3972b448085039a072472c8078e22a397472c7155039a072473c8078e20a39f472c7145113a226378c8e78dd8a227444c6f651d9a3b237848e78dd6a3b3444c6f5500ba016377c8e78dd4a017444c6f44fbf9f7e47446c34fbfa206364a806d00d23a23612806d1031b213f167e291d11b013f168818d8ca037406c7e28fe319813f168ea8ccea037474c66e5023a046406c7f18cbea03747546665023a3a6336a812d02520463f8c65e5023a3aa332a812d1d319b140b681690251fc632ea812d1d5199140b68e98cd69fbf3f7c8169203190d40b68eb8c94a06f40dc8169203190940b68eb8c92a06b40d48169203190540b68eb8c90a06740cc8169203190140b68eb8c8ea05740ac816901d17464092815cfb9179947068e0902b2046406c5d051c19f722f2a808d01123823f148068fbf2016476296ccfc913854b5e6ed91f51bb93d864e287010b7e3d843285043939a12dc82152d5939a12e48214e8f939626a4217843502a63a3a8becf9b010645f2969cf9d028e04b408752d19f3e1dfc3aa8724a59f3e6c2b38562a59b3e6c2b58562a35b271432e91aca5973e6c0358066a3633e7c8d852c99f3602840418066a21f273424e910ea1b72734192849d21b6286c24751199f3a4462963cf9b010e019a962cf9b22f9461e8c389cca5873eac41e889ea5833e6c036832700cd43ae7d990eaa24f449c4e45135a26a271286fcfb321bd4afe388824aa0ef08b483b4fe59f4e3f92828cf9d20a141ce7ce9072a3d747ac4e552bd870628a41c251bd815e3e6c0428327032646f295dc85f14ae219a95cc21f141a088a95bc9cd091e286c24450ef916243ba95acfa3013d4ace32989c4a56319644e252af891a2732956c48513994aae24789cca55319544e252a78cae2712952cf9f0e494a8e7d68930a5433ebc4cc529f8f8a272294ecfb109c14a6e06989c2a0db222c8364fff8b023ffa94ccf9f04d54a5e7d0855ea52b1eac4e352938f52271a834d06913914a463e789c8a51f1f344e4528d8f8e2722945c7c913914a267ce810ea50f3eac1e352859f4a1862941cf9b00cd4a0606689c2a4ff035c4e1527d819e270a93dc0d1138549e606a89c2a4ef0b444e352759f3200b2939c16f138949c616789c6a4df3e9c151526d9f4a050a935cfad08e549a60b589c4a4cf3e8403052658866272a931c42d1395498621889caa4bf10bc4e5525d9f3a178292dcfa904b5496617789c8a4af0b644e3525585ae271a929c2d3138d494621a89caa49f1e844e3524d8f46271a925cfb1136149263d389c6a48f0bdc4e4524585da2722921c95f139949064b189cca47f3ecc4d9523d92b6273291dc965139948e64b089cca46f25744e65235890e2732919cf9b0ac548c67d984e8a3bb245c8c588be9f9300d429389c6a03b40747e48b8117062de45bb8b53138603d45b18b6716ae477490bcb3b0b422cf27e4cfc916c6485c4e18b5316ae477459d80a7167948be0c3823f045148b615782b11f2148ae4e6898b0d16464a914c9c5028e04b47ec522790ba29fc431522597ea19945fb522387aa3e42910cfb309a613a290fcf990ef214fc28e4fef938a19747f7521d938a413c8cc86611f2d486e41e884113b147668ec8ae49f933f245b551cda39a380290cd1cd1bfd485e7e48b6c9f8b3f1458851c1a3822c8290ac6511389484e3d289c6a42306dc50381baa41f342c1818d0ca41b31043618c42a417354c41a8d54a41331043648c42a40f245c3d55205a2e2217a901cc7d0e2231ea900cc4f1882287462151ff9a161f6c68651fd8b02021c35651fb85aa271a8fcc9c3019e27f406651f79f3e0c8c8d851f588be24a44e451f3938e0b644f582d49d133a247438fd8a3e3272c1ef91ef88aa47aa8d5d06123563e5a8f6c171138947ae2198a2b085547a64e180d713d6034a8f3c57f2105479629187a2a3c7069c0d28f90a3c315fc2dd50e7a1ce27328efc9c50c0645827e6c5f322c53f0e4e38f231e561e827e8c5410a863f3e17989c89fab3e6428e50159d223adc7c850178bf61af43584fc18ffa1fe47c94fbd871a0e244eb4fd79a160c4c6864fd390c22a0c42e51dba3b63f4c7eb8fbd203e2e9c7e09017202a3f547e78fd11f862e245bb8b8b16762d4c7e68b3b16ee2c3405989c29f9b2c545948fcd167a2de42d38b1e9f9b2cdc5928b3516962d747e68b6ea02b40545a28b5316b5) (q (ReplayFast.packedGroup 6 0x17e490a540b80fa502aa3dcf6f11cd51e62578493092151de2e585c913b14ff64e3906127fa3e5aa0ec9c720c250729fdcd2b1a7a352c9fd5475938e41847cb8737252951ce4509242a8e3262ca0d4fff9ffe4a52a37c3091f293fae32e85eb1fd6292431e546d8872275aa01c23d280551ae32e8f96a8d31ca4952546797ea060c5fb54658c0a1ad2a31cc410d9a310aa30d22517ca4ba2898cd471ab146a683091a92261517e2bc86aca03b2d4c80e545d9f9249f2a2dd1cb1f924042a2ccd1528af33a467f545597ea19ac5fb54538af23e4aa28cdbb121a36f2a27d29b1cce49f2a26c073071e433aa25cd5307363552a24c9c50bf223bc7ab92a6a88f368c6d854458da23e5aa21c5812595507e4e291df0c06507aa20cbf50cce2fdaa1fcc35287b3064610543b938a17dc9538f550d6d50e64e285f70d6a3d549535437893e1242a1ac24304414b0e79e86c7214e4b0c4ec543398821b4462151679aa6459c6aa4f4d8d663d34356543188ca2712a17c73f27ad50b629c85baa85706740cf8f90a85306440c98f90a84f14d49455425994a1cf465354239ae20ec46b95421931a15fc8f38f4d0d65507e78f92a6a7f74c2c99d930d1ad24c3c80693faa8231aeca08541d9f2e46ac39a8fff94924a4a976d2ed1ffd506e35e93b2a8332de45bb941781f203f47ca5415a4ba3e4aa09c74d105d504636089d8a81f34eca06cd4b1ab9502e0349282a81335746b45407994a09f465354058486500e0a5821ca80327248308f9727ff1d3494853fd8e6e4922792c6351e4a18ea82ec91720b94fee9898d9d27ea369c9fccdb31b814fde0a589c4a7eb4c648ec90c125d63f2c87a9026a7e73c8479585bca7e31afc7cb53ef848a275a9f6c61b0c3e3e4a9f5cc2118694d769ae89caa7d3484c5399248a7cf272c22a93cea24f150489353e58a463e4a9f1c8910afe15042dd4f53917e3d4c46353e1a4de3e529efc5211fa94f767ac8f4f0d694f6e2e28a530b7d4f6639d93d7a49a3c9c94a53d5939a06549e9c4a124694f369e689caa7a315ec91953cf9396052c88a53cd82964f2e22e9114a793180c2bf89930d594e069b59380a78f17c448d88c4a78b1e443c688c6a7871bbc9c886eaa78347d492f53bfa3ea117494f53bd8e664b429ddc8c526d63c8c7948632a7733e4c9ce8fd4a76f1ad435985f70ae641829dac4b7098248f29d9c5fb0d694ec62c080850b754ebe37793ad8c3a1baa9d5d1f524bd4d8624e9360a75309e41c58352a74f160406e85baa74b47d4229929ea747273425c90e6a68341843659340a743040407f89d6a73f271449391dea73b18a43138f92a737160404485baa7331cac3a392a4a72f1bec38590f2a72b3ccc2df8f2b26d54e4e11e8228a33b4a7c9458f6d23394e4631286231f254e3e2b986c70d5d4e362918fd4a7170f3c1e68f90a71304bc94453879e6a3cf42e053858c4644629c1cf9720c21d3c9485381918e231439b85ef1f2d4dfe4628f75117d4df6436887321e54dee45188a51f254de639792a4a35746ac4e353778ae61afc9bac6b714c61aca9afc8a326bd4dce11989d6a6e312e4261923ca6df05dc0be9074a6db3e448c492d2a6d723e447d8f96a6d315bc967536788f64d829b2c9f706a1450e4e2914320e14d8e2509361a31648da9afc73125a14d769318a0f24a1488e1e99222a6b709bc94c5359851a4a629abc9cd0942066c8c850d5a1aa27329aac27325314d4e0969288a6a30f8c1f08f90a69f01dc1a5534d8df61bb47f9534b8f321e7445f52c5810e01ac96253498062053c93a53478b2a48ca9a2c9c31f924cf403b927ca68722a44558f92a683429c3629060a67f22a43a992a4a67b0eb443a89c69ed33d947b488e6a677442c6ae533983de06c2837c43f13960f247fc4fb190e63ec437b906ea4f7270c93f89f524f54cde21f82a724c14cd64e180f900e64a6a7e2cd991aea3f12999cd571ac94b9e9738d48a66334cc6a4532f9a663512996cd111a4d4cae8e98cfaa653339467d51d599ca34028ebd1d723a94b766238c5aa5cb311c6305033a5b630c2818cc1d186140b660e8c36a033406460752e397ae2fba7dccfb917d14ba65eb8be8a5cf4b9c9748d34a5cf480c9738d28a4073f8c9018d129fc7474c7f18cfca3a7474c971902d206232b28e9d1d319cd4b8e971903325ca31ca971d2e125c63172970d2df25c2312296fd2db25be30ca96dd2db25ba307a96dd01925b6304280cd02120322ff2810cfb920422faa7dacf9b1c8a40f47da4fb9a0523ee45ec53279c8238fc7cc8045211200b2992cf9b015201b40cf8066a36f0c843ee87e3063246da88fcefb1dee447a88dcf9d11561a4488d5323925e1d12990c9ad0ebd4c7e4d685d8a63b26b42a4531b87820a02976c3c101194736234811ea01f131408e51cf89b609328e0c4db03e9407680e8b672382473c5bf5029a03a40a48078b68a3a347448e65113a2264bb298cd1d125d94c5e6db8dc4a62b36e46e153139b6e370a988cd9f1b594c3e6cf8daaa61b35b47df530b9aa23582984cd4f1ac14c1e6a88d5ea60b353c6af53039a5e3502980cd071a394bfe6848d1ca5fb341c68f52fb9a12347a97cd01b19e13f7e6338fdea5ef31a47ef52f5987e314a979cc3d18a5407e61f8c54a027305c61451dba3b6301a80ed01d2026) (ReplayFast.packedGroup 6 0x289489d55df85120c8c9aa54dd8ff653729acc3dd26b157767c8917924e9576e7ce9052a8c7518ca198f96abb310544eb521f8c3e487aaebc0af2b9d561eac3885ca3f7271c8fd8a2124a557564e3843f22dd574e21f89c6aba339ac7379280ab5b56b443155cf810a4a0aae6c0a101463e42ae5c3a713ad5726a928da6ab8f11747ec55c58de2244c92555c380ee56d2ae0d14b10be1df485d55bf88764614aa483a707724a1aadec9732b4956ee510834eaa1f117499b55ad90be3ff487895acaac3271422a95612a1d56e62d285a31f2556de13c95a8a713051c9c455b5a67a21bc1a755b38be622f2ad8c383144a0e02ad7c27d0e7a271aad6d1712b3556ae3bf9422ab530d4c4fa834cab4f3b041858f94ab4b0eac03b834eab471c1435655a1a67a217aacfcfe1051e56764788a6111d5566e4e489c50082117489d8e71219556664b988a12b25565e89d909323ea3f84473559590c63ff48ba55939182296c46355918d16262c4b3558fa37e27128b7c9c7054e45baac6c1150365562e3ab92a4ab133fdc44295878f024722ac2c8a92afd560e4e2927313da47b2ac0c27d0e620d2aabfc77b26f155f64e380332aab0eacaaa557b9f8e4982abcc30f13ad55de11a81b2aaeb271c18e83ab2ae700cc9294e5f9cd2397c9394ecd9d9a3b444eb549d9f264d0ca4e5571a12e259aab7d33d10de0d2aab6cf9320c61d5c3bd92a4aad71c4435a556981e2496aab3c61d0c7555968ba859d244d558e450898912cd558673191ecaabf01d41a7555d8b4a425aaadccf51392345468b91ff19c24ca29e8c59727a155664c5923ca09327340d09048a377246492f5365864609bc9b291baaaaf271483a812923da4dbc0bc8fbcaaab271c13d843f24ed554e4e6898b237155462df8a510b85553e0d98e9b036d55364e3827524ad552e2a085beaa9303c407989d6aa8f04440929288aa8b0c8c146935aaa8717c448d8634aa831c1c9d7553f810e4b02a9ec91b122e497c15389c6a1fb273424e90fcaa77012c2a289c8aa73136426a9236a6af3a0473d81b0a17327344c590b8aa6f2734a9b83e726ae45daa9bc9cd09424abc955819920794d5e81e9356aa6b0eac1d891650eee271a814d01d205252945b155338b321894a98c53b271951fe4e489c5124e41e4a3f90a2aa5f1cbc8ee5271938e49c45159254a3a7474c1a4552d80ee53f425691d394620d2a9fdc325284b12841a55423911a167442e4fb99f4a3e5aa2dd34326f1472e8e58be31386516c5a98fb9138a489489c52d7a5ae508ca128d1b1a5a34549fd53f5a5ae4fd28e8d2d723a14c36a11930c9f8b5094a118fc4a0174b5c8055103a846440a977d1cb25dd475ea0391d6a023472ca03901123a63402812d40720494b868e5901125c23182811d40720454be6a0392f8a057472c81552f1a3964bc27f1d1cb280e40447f1532ba022472ca03932aa067472c8089032a5bf472c80892dea40740448e594072406349aa95d01123963ee2a94d01123964b8462d5019a396404480c5021a39640448105029a3964044814501da396404480e52dba396404496d8c36a027530480952e7a396501c80892e6a6334b5c98c5113a5ae444a8ecd2d723b14c46a129310a61f5094987500da84640327dfd4231ade3efaa93d4251b355496a128d9caa4708fc83b55218b2e204442e551f828a05247c8551d82a2054c7c8551ba4c228449285519a1e2223444489c9051e0df2a8bcf9726d61d3c4765515a9c24a1c4eb551392524452a88c80110063e4aa87c455025e3f62a86c98b28e725cca39550b9d863e52a84c63d14b618da934d269141e42c28dbcd0b236e3432a83c9cb08ba053c88a5505806249f2a81c9c90a82249c94f5501988207bc62154ff938e0c040199254a9fb01dc2568348a9f72734345898d247953e634593b4a9ef08b495c54f59316180c35a54f3a6d6228488e54f18be617c40dd54ef91424dac46251dba686476c7c954ed829608f411254eb8e723e5aa5acdbb296a36f2a74c23f014a088aa73d0112396408489c9019244a2f92a72d2631476497aa71d25329c30bf417f89d6a9bf1df4a6ec86f10bd536e296851f1fa9536609891eca9af08f411354d5a41e33fc66f8ce8a9a719bc5fa54c3a1824bac87a94c2a9a31abc53486aca99f1c14344945ea99b15cc35854cba1e2223492254c988ba272aa63c077138553167f09174a3b725cc39888bea983472c5e994c123b550966ca88a71b2d472e5cd85f317394b5e96b89caa023404496c91caa80f501ca1289c6a847508c4e154c39c3640e2a60d02b25e152fe2cb8579246552f62298436a977166c29c938ca973255c4a588e6a96f00ec89e9274a96b24344858f96a9670e941d789d6a96315cc8d086ad0a7641f2a57d33d257552b62cb85790b894ea6a2693a91f2952ae8788889070d52a62cd85391fa9529e393874b254952965bc80f516ed51eea3d88eea947011ca50c88d1391527e4e38737252a3de445e549d8e5e22faa4dc0ad10bd52662cb859b1f2550be4e3886f285d525e1a183472535525699e8864a9273c3c78685baa923170478e85baa91f44f401c9274a91b1d64479548b8296090c8725489922e17c4852548784e6520aa42d2131ee24932a41c28b253152060439324a15342a44e2547f8eaa3e4aa3ec9c50cba)))) (q (q (ReplayFast.packedGroup 6 0x3f5ca375739a5624a9ca9d91f524895cdea4c8f930efa2192b9ac71121055cce31e9731949218eab97c6ed0de62762b96c9a71dee3bd42d29588a0b3197c3319058ae573e9c7cb5729934e1a04aa056419cf65902b93c45308215c960ed81b8ae4715ec2dd57219dee3bec30d85e70bfa5beab8fc8ab2231435e4e4903b21ad5c764d39590ae37269caf95719910a4432b8bc1df03b2275ab8ac9c9248e27bc7e757138d061a147c957119a1645cc686570f8bd61af4b86c65d25095c2e4e4846100924912990d3210e855c2605289c2ae0f1c44381907aab970eccae557058c024972b81c59b2d695c06194923ca5e331b4acb8c6aa6234c4497896ff17d94bc69788c02adff2fd45fb8be514262f8ab7ecd2306523482b7dd34328295be62f8873b2def22f4b7aca8b117d5bce8c58973069d5bc62e685d31f2d5bbe75e91149d5306cc75481b4addb1f6c18489c8add7462c23b9240add348e47979342a68b49249a29294adcf47d422988eeadcb1c4438290e4adc715fca4856e1939a2284b4b56df90de4cf4ada8ec306955b7603992811d060d42b6dc77d27bd4f4e4e6903d27a55b66ae68fb4adaf230453a88c4adab16542cc8f92ada73e548b580752da339ec73f8e77256959268f19649251144468888220ad9f264491f56cd931619f4a0d93f10d695b2e2d0909710b95b264e285412d754e4e0c39392ad8f1c4411e86b2ad8b35646ad920b1a864cbab61c22d22f2087a861c83921855b0632e85ed0c755afe03b81b2ad7b14f429d913aad77271438691dea9d725cc9b594ef2b3217b4a7556b9837227dc0dd56a78ff65a9ab5bc179030241d2b5ac80711122172b59cc4103d6310ab58c35113ee0d4ab57c4ab25395ab687895f0ad5743c4444907525795aa610f8a0104495a9e4b99696ad4b3af488b501f939a127cb0d52f5a5ea407c6208c431872287461656a389aa45dc95656a192ea22fab4fc329244d5a7643787fb10d15a6e116819504515a664e2892722695a5e4e6923714de48eab4ad69509b2272ab4ac9a7043d535e0a594d6a037342c686920f0fe2271a812c9c926ee41a483093410bf61ad446f88db2145538e4e3918529c54b0e36792c2a72f4e5c9ca552591a243cc9b588d7271d4c3698695249f7f3efca92530f9f7e4c3a81ad03520494c469788c04aa4b54949885407aa4a36a2811d023280e406c6795693a04633bab48d02319d940366b5900c9d7b47d44e5543188c627244969430ab2f08d44e15095a12a565a9c1d3831391566eacd8ebcaca33c0cb2856258e965892ae0ca712b81516e77e945aad1f27340cb9558ad1b48b47c892232bbd543ea8789caad1702ac4e1534f895a4d3aad2d18b2b4956f68c595bcad13187ca5d5473a8e62732a86d50d1399521e1e69486a77b228c9de53c7887e4f1a99fc80d267d5a1e4e689731142257299bd33713954d261569348ad0b0f341469354a40f481c4e34fb59c7e3ed2b2dc2af2cb5551615583dd2a894f4640493d0abb31f748cb87e31f7156164079584a43f148c90f519f9b7636f48cf95d8ad070f4c191827323614e261ef9388a4d349a44e2551baa36272a9f4d3e9138d488622d824524415a0633f85e50c4649729afc7f926bd41be83789caacff135c8c5893d232159f6ad789bd0e81534ea698bf6a5c74bbc9715539aa72272ab3dc4d9139559e63988828acef263491c567587ba0f7c7c856738d0248dab38c9cd22ee48d2b37d0b32a1959b64e684d5246959ae8bb9298acd325cc4e65667a686490ab32c73b138d598e4e687f7131251cab30c98920cd597e4e590532cbb10fc931565b87ba520ab2ccd692019595e0a49655808e49d2b29c53f233959469b585ef1181593ea3d8f96a5531984954564d832a592e11681b6a4f349e44ff9280ac930f5c1ec8f90ac8f02bc0588f90ac8b4c349875643ac46589c4eb553baa76150c4e24e779cee39e40db5641938601c48f45003ab5e400a881cd592a4f549c6b39102ac7f24146de563d854e5814902563b97ea454c5fb563997ea06145fb56379d0e075a73fce7f1d0a06da73dce7b1d0206daa35c66128d558d638286eaac67394c725916b01024ad2b18c6890d0e3e4ab17cf571f2d58b67298e512832270ab15d5af118558a64be924aa813352ca04900cac4f342c8d18d0cac4b4dec39592a4ac473434685830d063658864e491ff138d587e6858a2f1a193f16186831113ad468e8d1831113914cce9998fc4ac3b0da46a1514d8efa4532b0dc9cd246a28d49575619939222342a0928aab8f27140a595c6a7ff272444293feac2f22342dd56158aee1b44b09c6b314be1ac2b08c52d0ba65542814c9c316a6168459e9028ac1f25444ab92ba9d8f3b1c7ca560d985a483461a8c4aac1712b403b81bcac13270c5a99028ac0f1ac452886b4ac0b21bc4e3516b83b645aaadfd4e12b7d580e4e180a520c958062508490abff271432e85f7254d420e2be868f210557f640288091f2557ee404857d246548266208c4324121b4c4ec55f993860294070927aabef054c71f82ad00625772afac03124ed57ce2ce95e4a8db10f4a36520198a248046168c34abe327241538fecabdf21bc3fd94df22963e4aaf6c325097245b2af5c22513fe0872af4c8a12bcf4dac47755e5900e222491355e3830e4602af0c9c91f9e) (q (ReplayFast.packedGroup 6 0x2ac05997c92ac253c4932911523d6246c8b889c721b628c42508490a1b7273486d918b2d1208640ff820d042a02a405580b32f925584be194f12f8e04bcaa390751cc25f2ab44c9c52d125f1c4e68f9d212e5b8286dd1710b3e07fc10a80a9015602ccbe490db2ac2271ca6e8a3129e202dc1a581b72b5e25d445088bea32b4654a2957cb9cda05d2be3c68b22e202a48bc922d1f3e2724446953322b25b2c9c886012df555864d389cd139628c4b5155578af25e5286dd7c9016602ac0548215043607fc9c592110cee436c4d3901ea1b71bbc05480ab2716167caa087050dd6189431190db1396086c10c80a901564e2c4e2845524ca10f49f39171041a425cb65942321e22724918922d2aae04bcab057c9af92167c10a84c1096e5efc4e689a70e0a02ccbe3964b11425baabe4c59f043207fc1068215098212dcbdf835b139a269c1c580a5097e1c1474180b32f8e5f247ca97b32a9e1ad447096eaaf9312dc4e684c11cc203f473691212f9227344558a8d139648e484b978b0a72271caa8888d2be15f269da880f2e42470cbc58539138e554444695f113955f1e4e689a712ea46cc91c88a910224f0abe2ce9f03755f0e1ef83dd22f1563e7999768abe7269caf990f1111a5dcc2c089cb1392114cb9392592b1e398483a57c1a9ba272c8b8912aaf7f12dc34589ccaf7b33d4b0f8cf6af77380c4ca8e04ad4b30ec90056b7a6de5adc7de57b9a73a1c1c3755361893a27348c59361151e48e2bd9c1ef03d63e52bc9c195203d5e9e604819718153ede8b59210af6f11642269716af5757246d957958efe1e047c94f459e8a27347b59794abeb0eacafa4ebda0ea0d327a2cf451d7a063c33e89c300ee08b47b597ad2e9e17ccbd5548191f2231abd8c3ab2f615eae47c891711913d167b597ad138e3d1421f89ca9e8b3d14bd58f6b290219f47b58ebd031e5edc7db81db2f4e12b40da806f138e272c15397931352272c8598f992f6552064e4948125a242cabd9d6832f653ede25697b70cfa3af44d489c713960a9c0c78fa71f6e5b4c7ca97b900ea272c0c791f52d4a49440a981fb244601ec1939282af73180ca3d57939e123c143a5936b2b394b7696e91d69f6f271c13d82a71f6e0eac4e157b79e8a3af40c78f6b24765edcbc989caabab271c7ca80332ba95ede7848f0526d54c96043832726493d1633e8f44af6b0a9ca7089d7089a491abd8c03305b53d167a28ebd1ed65eb434689cb2f5610fc84b9481054e5ec4301947aaf67488ca8e9262af633e642568329031e47d4a8d922300de4b1c1f881b303fa07ecb5257afa65e4ccaa40c9c9124e1d3c3c0853f207d3d164e1880f2f563af47b58f4529025c4a7a2c9c70ff6063c7d38077045a3d14bd7933d2f5a5d3c908952d022a45ac1399179289d5ebe4e3929514924a4abd6c8f92b255206bc589c6a08b0e144fd83869e8b203c194818f1f4e45c43bb877d1396272484b97131f3a3d1482284ad29025a0cb25951d2eb245e4a5b916aaf573db47bc959caf5341d41928354af030eacbc057a79e123c142f9811726d62302bd2d74324bd5e8e7c995fd25495e864e4845d054e4912bcfc11525a55e763bb9171279a27227bad2172c113dae7b58f752b39441e25c9106af3721bc7e092baaf335a4468157978dca315abcacf091e0a5e549b5959caf2b3af47b7818f13965e4e26a95ed2b25435625c83250942423451f90d4af1f021c1be4ebd8c0651ec4938ebd2f1e56747b59793139a06544e689cb2f2a273424f9592af2b1354b0d83d12b255e461e8901ea15f40ec0f294e0af273dac3a58fe10d1a19f485981971f32272c4e486032f2642bc4e497911392272c50881fd2b263e644e584ad266e488c03783f103655e464e582a72b26445c21f84ad2d0607eca8d951d00de0fc40d950afaf16271abc9d793054e564c21f84ad2a36488c8de806f064e4a0c2c0807d0e1a526429c90af0b7645d481d81eb2f215e4ebc589c6af23045c0da578f9e0a3c249b5578da54a3e4abc5c77d2d115e262bf882eaf0f272c21f83d12a355e160a59392af0723b453d88eea7931c349e4578184f654b27dcc397107e3ee28cbcd0b232e3432bbfd0351896317abbed0f12d955dee2d0933d1ff95de61918f90aeef1b1494257759d3e3e52bb9c37d14620dfabb8d771247940d69789034a3af4bc48eb5037a5e240da97bd2f125ed3f7e9788fde9fc74bc47f1532ba5e24caa901d2f124055dc6535923aaedf3e5483a827506a15db68c5923aaed702041c04fb99f723e52ae9c7772ba6272abb4c9c9111a4672bb3c195045a5aa2bb2c49925395d8e26a9402aec31c34301857329a1453e3be914eaebf04c4208558f825204acac7575daa7614e47ec575b896e13049205759a12e3e74b46575790c22a24432575588ba445aba9c19b066202149655751a416350aa1ecc4f24024834a1e556b84424444ab553e9938e41848d5852527d15d3e25681b2ae9b462c4ba81b2a553271429b92a8a8735d0c21f919aa80753b44ff9402a87750ec52a9438aca727143c09652ae972fd43398bf6a33327142a0870723315d2668587e31a195d1eba1843f117958be792962f0c754f8e38693e2ae8b126c94e5743888624644e3574191ce2a2c474573f90de1ddc8b2573d91125cdab9dc70d0c061ae27ebcd0b1a1a) (ReplayFast.packedGroup 6 0x275cb8b951908920794976518f8a465d747ea4ec9989a3064818538b80ee5d32ac7d727251223f42f996d6af875f0c4e55043a0865f0c4e550438436085405280ab139202a4821958f27162234764918f102250c44e395611dee51fcab08f9d22f2167c10c821b041a085405280ab139202a4821958f0d223b249c5918f0ff62234a1889c721f20ec419489cb03fe4f9c22a8ead00ee4a041a887052dd254ec2a08e95224239a483a56e991563e748bc8ead06521fec1d8834b23163bdc4e480a5111a1ddcb0b84a12dd223549e29068add32734b749240a8ff271438386270a8251fa8cec5e92d41558610d8215014a02ac4e480a92086563c764938b231e50c44e387771022203ca998f92a863167c10c821b042a029405589c90152410cac78ec92716463c40889cb111a47acaa2943108aa45e44e28f9d0e0e55842a097952339463e4e589c9111a086c10c859f244e508c7fe977b2b56271c8b8878123d64f9c93190bb28622714ba187070c3a552c2a0918f269a3fcc9598f291f063ccc7c4946b0bae4c7c43d887912e646942bc9342ab1f273425b83252559410e4d3976913954e2e05580a9014a085410d82190b3e4e2c82189a72b1e0fe4b0d5043815202ac05289c9111a085410d82190b3e410c736906f2f92271c7ce922710de45e41948273269d4676799919ca087029405580a901764cf482150e183ce275a821c215043607fc10c859f139641bc4e390431cda438422991712efa269c8a59757240a2044bac97c727224e343409452aeaf445c8b89756aefb4e2c80f54538b6e4f0a736c9cb0b3e086410d821520de271c8218f9d2f92269cbb45043a716410cb2989c9111a43e2b29c9cb245a4382837c9cb2716597c837843f1f3a563cb2953df8a5a4f7a972d2e520694216446973eaf93272c9c58215043608642cf89c9111a594c21f95d326a2271c19495332d9643f2b29c9c9111a272c9329263286211548b889c528465da438385411022425c79995612ca5563e36f86e71396457c9329263139250c422a9171111a27142a0958ea6a3574ca114ec984363b244e289cb2f864f9c8b89351139a269c2cf821908aa47ac4e394dd24ca5f2405b80b3210a4d444e688a11cd942161fc83fd069139b69a889cd1cda25d44e5821b04325f0c76489c508aa4994ba193e7134e5f2405b80b3042a4214b394e6d84363b244e289cb2f864f9c8b89351139a269c2cf8219041a39b4be480b7016608540ff945323165bccbbe8a8d1cf6553c1948eb51f2a508ca7c9179050e3b14af989c8a8a74d444e688a104363b244e289cb2f864f9c9a889cd0432115493297432f9202dc0598215210a27344d39696abe704bcb9350859d0656bc75688bf22f217cc9c45673939a25d4b39575b934e5efcbad5351842a086c05580a926a212dc19284a109213b2676489caaf9743c4444837eaf8f0454ba74e8386521fec1a8577da3160d541a483291046217a764c0ab0152085476489a7139a12dc19296a2aed3273425b83252d453b2605580a9042a3b24bb497c304360864bbe868b2f163a0c4079721212d3a0e2cf868b2f923a0c4e497c7051e02dc05992272f9652ac192898b23295df68f589c69d93273425b83252d45465691c8a8d2e015f2e26084b706e25bcc91c57c78d16272414797692f865f2405b80b3043608642cf97c721e2222495e837f065211fc26093b5151a48e2be3c68b13920a3cbe3915910ba5ad47e98329069e0e048c5975b268647acbc589c6af8f45c488a4e83aed25f0c05287072f9202dc05980ab042a086c10c859f111a15049d38e831dee3bec77f8f9d208645e485d828d27c65f1cbe54e83814a1c1c446859f0a8216ec2bc8215015202ac7419795111a5da4be1821b0432269cb6591eb2f16271abe3d17122295f2e4d3888d28463f4c194834f070213049a196ea9d07273425b83252d455da6052870708a62724446859f0a8216ecbb486e70c52189c2bc97951f264e947b39422aac3269c314862723915f2605580a9042a5f24ab089a7139a272c51896a2aac35584be48e83042a083410d821913965f0cbe597c72f96272cbe195612f923a0c05280a9042a086c10c859f0e0e1874bb4911523d645c44e3978b232a0a3c91697271f3a3a8476496891cc203f4aa58a3124b25df495651959d062724446954b01fa3b242088fe12a055f1e4e28e6d08aa3b248f591ed0822271c74f97c6aed350c422a8453139222342a085bb1e66594cbb4877f23295f2e4e586052f96115422989c513921c1c30e9084af97558474b89cb2f865f2410a820d043608648f589c72f8e086c4e597c3043247ac4e3911522e2558474b96892f923a0c05280a9042a08342cf97cb1d92398407e8e6d0e0e5e2caa589c924b248b487883571f3a5b2c95657cb8436272cbe1821923d6271c88a91712ac23a5cb4486052f9202ac05482152f96085410d8f9d025e2714bc58a31255a57ccb6557cba08648b488d95f3139254ccb6550858a824212be3ce831d7e0a341ac828f1f2a45e495689c91cda3e742d0921f212e2234913554b911a552a764cec91d423e52736ce611cda4482b44ce831cde3b1a86dc3bb24615586052859f13965584a18845308aa27244e2888d0a821c1c30e918f1e665da4b29877f232955864e597c3043207fc10d82150152))) (q (ReplayFast.packedGroup 6 0x4ba2c31cd0330c33464ac7585f894201dc0db585d96f24e845bb571d91425c72c2dc9930eb25d02c2ccfe12e81615e01f9266a6175ce4985581b98323084816981ab0ab35346ae530399ee4ca2a94cc1925be4b74be09528a15f42bc0f194e0a1c3310462191c521c1408e6dd88fd1b795b76b6e89c2ac9339247229648adb3391472396d8ae433bfc3469720ac4b3be477e9624abef390c72095f6a5ef4bdc8114fdf9fbe408a97cd2f725f140be7ef92f8a18343048174fcba1823f2a9dad3b526055ce69da8d3cab1f4ed469d5311a622563a81bcc65206d463e600918eaf6b5ed44e455bf888256fa7facff52e715a8eb5189ccb0a7565c069564fac9e2732884d109139957d6afa89c6a32b46544e650d5a1aa2732883d10713995ca62ce9728aca33c1cb2856ad911a5ab2b53d6a71399516e77c945aa6cf229c9b357f58ffa5fd2be8c0a32fa15d4e0509752aa671de4a9958518d0e22943009384ad0b0c8cb4250018be64002803d53b200d40267f09008b09f14fc8ef584d8d1215f438190b4b09714cc2df58498c02568ac23c19b00d606cac16cb7916ee60b4a0c55a38afe568ac22c49f2469475e1419298a2fb01bc8be5529aa52475ac21c07525696106381983f8cee1baabbec98f2ef960f662592e4a06b17cc0d952e1a5c240d2c1dc49d2c3560e60f081b6a7f336bc6d0916927f160de89c902cafc715ec87154d1932615fc386860329a1503e9da940f2cb144c6898900c9db7345c76d57e7a41a312abd3d7a72fcd5166a2c97e2b00f2de45bb9807283140467f09010b06b090c11458338a6e4a5ac18d37728363e5a80bca51202d3c767948f1d242960be7d28fd6b05b3e9cb78582b91f21d3c47858299e163c147849516b04f501c6d958259a161f7c68658238342441ac10cce1138e272467b920f29f1472e6858d0d2e92472ac0fc7552a05556e76d961f2ab5607667f980ab0373b2489b8c4ab033354c6aa83950732275abc9d7931399605e7d28f94b02b318c81b58139b7623f46de581197fe463aa20d44128c5553617d954cb01f125c248510989424422bc7c3312f1d603604081d6afeb15a4bfa580b9a2a3b6ac04c9cd12f21a1491b58079f4a5bc2c02c571259d600e47b88f50e0e15042df8f3330033fa49b557f198965fc2bffd2e922715ff60cc819b1f215fee73c8e852b615fe643792baafef4104b2757f58cf652faa91c0a52a455fce17d926eafe333fc62f903519d15fbe2fd88fb0bde1af494257eda272308a87ad13920613ee66858d0d20361fb44ec544b9aa63554a258fb8a433486487a57eb99d633fa7dcc8431f715fa62c085c4afcf40c496e57e59a2a5f8e76d8d36afc3507ca2457dfaac23e9ca314ec9984630b4b068c351d915f766a39102a987317c81a533ba272308c61a530b9a964c2c99d96452cb24c4cae48db31b824764a6153f585124a62b27c4af092e4642a24d4492c9d4fe698995c927f24fd2bedcdbb11fa36f2becc65d0bda18e2bebc04301464d22bead6d51f265f4e29d8fd4a5af4b5c7c857d180624c9abe7c03124e95f368209436ae8b08cc1d99744a45f0294116922eadb714bcb6d532ba6563f8c99695f3a41e337aa7cd3292659514e33c867b1f255d5e05d80b924ed5df6384923eaf9322442bf85c0ad1f0654b475699938a1504b4c506f822a4a22a34c74b28d139b634685fd24b94c7e882931ea43b3fbc4e28f970a6648728d2c2390456089298fd3052c89516667b89c9138e338490794589f13478c95652b38a7e3f529a6c8d323354f160c394eca243512c7ca8d53072e3552b74cf031e0e50c287cc739290151fe26184b9230d558662097b3188550c69b588f1223a1d3c2fd8f96a5db17ec88e55199f463e5a770c60122315d6ebad8f96a40744f49015011939240fc5269290a3971f747cb52d7a08246c2975d2eb21e95eee22c94e0a55f273424984b1255d58264448864a42f485cb0456fdadfa5eec96b57a7a42e5e9c8e554e7af4e485ca7353f5af764fd2996d6fd26594bc6bd3921725e24042970d2172f4e4b82981d6fd26054416b7e9104a657485cbd3932aa067485cbd39032a5bf485cbd392deaa57485ca955529a42e5e9ca945019a42e5e9c80c5021a42e408280ed217203944e6bd39138a5b75e9c90b92daa0275e9c80954c1af4e530460b8c2aa5cf5bf4bd3921725e24b9a860d7bb218143d6bdd90f49db75bf4695558faf4e30528c7d7a718254ed6b7e8d2caeb727243a79383149a40fa897d12f0b815efe4e488910a764a7abb4c75911e1480e01b9274af0717e447d9782a7e31af49f84fe3af4e5bf490b8fe3265a5ef490154c3af76444ca61512b9cd6399c94357c1a26e30b2be1d18b00ee474a821c2190436410cbe197c122e244ac4e557c1815602a410a97c1134e5da44e557c1af86410c05580a9042a083410d81ff0432167c4e5845323d644544e3922d1f3a5da4be097bf2eb62a349c593b51d0e204440790972722463abadc8a12eb55f062cf82190436410cbe189cb08a647ac4e38215015202ac05297692f824454916915f041a07fc86d958f04365f0c10a832509421242ac7c9c72e860a3c450958f11423a1c345898b2716419aac7d727251223f476783f50be6563c461918b12ea01dcad7964b23a63b6c99e8ee1295e0e9443084450652) (q (ReplayFast.packedGroup 6 0x462c8f497ad2de16456a1795af30a26454c4298fd09aa2234878845d054e5e6ac42d8fd285e1ffc388859d31e656bc22e9885147e0f9cc8798511f823e648bb819b00d608341228239250616049d899010a765fdac42d42f2b5e117426a814b30a254f48f5990cb22b271c48b990ca85f50bc1f38a3f322a0a9cc7e859d31e656bc22e9851310a510c446885502960654373822d041a091411c925f2fee0b0c02391771f363fc2a21d42f07ce28fcc8a82a731fa1c442ce95af08ba052c0ca822d041a497c16182b7058a510c1e888a7321245dc035927ca8875784023990122ee4104a21578dacfe564ac42c45d322a0a9cc42888d285e28fcc7e814b045a083492f82c3056e0b14af0804722ee01ac93e57f7ae8a0a9caf095f72fee53827f8ca3f2e8a0f9c45382a708ba54ec0239177208201acb278ff129c23f54a62978cb10b56bcc8a942f0b3a3f4cc428863267a28fcc7e82a708ba052c116820d24be0adc16295e124fa011c0359176b10b0f44c2888a732126214bca584781f6499aa17d91509aa0a9c9e6579ba4a247ac15b815d21ed6456c7e87110b3a63ccad789c710de645445383d1147e0f9c48b979b22e258f4c7f922d22ca4934a17899f134a3e6c441852321aa641cc2898812a4a230cac985f3231608b4c23579b938e64541e8891707ce3abc453886f31fa1c442ce95af08ba5e6c4cf89a530a2642c4e383d1122e28fc453886f31e656bc22e885526e64934a179295096a148c75480472a6d642e432973f31f2453c7cd8579300a45dcc80990b029e578446185ed22e6493c96c95dc9ea30dbc1b49244af371174c8a89c707a2245c1f38eaf114e167443798fd0e2256bc7fe885f30a25e6c8a68f9b0af260140a5823d22ee4dd40238f512bc25774c7dd17325b2493ac8ac59d31e66454b1e98ff135663eac8ac4d5279963f6c7e8a3f1d5e0f9cc625913a71a6446a9d95e0b21f271c48b9851321b271c54187fd1f8245348f258fdb1fa2a0cad7990d22e20a9c4e38917249a148cc288fc0b21b63f422e98b9279d63f6c7e8eaf147e0f9cc62590b938e245c9b598010a4a171c790924ea72f271c913899f07a2245c43788a72a76012402391771f3663e42f3919b26d6149492787eb272d64269af98510e0a16747cc97d72c623e4c2bc9617320a1ef48b2590788ba26042f8814b2a7a22fac82d369268e5244410936b2b25600647a88f730014dce1e898510e0a271c48b886f134a267c45398f32b5e117442a924d285e4a542918ea9008e45dc0cd91a29d532234c2889170b3a532caf08fe10fd255fcc409631300a4dac7cb85ed1185468e441888d111243c41e8891707ce28fc453845d22ee41047cd806b2c9e62047f094c5061a468cbc795252b26230c8c589810be6611c7549372b20712d486d5901aa7601242dd58fd8b3a63ccc7e963d135663ecc7fc199033648b2c7ec4d508ba4f3aa07d3f92d22503ac7dc345066a48d2c7cc86f229a2192c7bcebb1d8245d2bcdc6870b3a537c8a7979aae8b1104ba25461a5c66044a30918eb1eb1c148f058f38ff661f2c62c14b3189637626a80a531b963c675d8ec105f163be48d9250b1bf076cc6f58ed9d763b04b8a58ebafae3e42c74cfc72229639e22e950731c24452c72c04131c70c04af058e1828e3e42c6fc11722c563760a582432d35636e1e89250b1b305dc0be8f94b1af48e45479236ae932734450922aa5fb33d44e4930125fa342c68697491a061f74b48946331ab312c81b58d38d9a5cacbd958d191e2298c476584993266122c31d69130c5503e681940eb19f078c9364f5191f63d448cd56fb8bea178cb7d58cd8afe1acac65d18b2321632673f8f94b18f18048fe58c5a2f25a6a8fad1f51395630e68c93b4b1834b749069528b17b27341e584b7211940cea949033317962fe8ff8ce0b17b483496e58bb82b657aac5cc4d50ff62732b32d665249962de39d87acb1632284c5858b5938a180ca0f947b8d5a51ec35a58b3939233d48ff94f8b163262c4e28603216e53d4a0f947b9e6a51eac57cfd71f465c42c56c9c919ee483cc0e58ab8e224392a3dc8ef28f64f747cb58a9a8525b0ac53c5412c2d62969a19696a073518c7d09560a183430481c58a38b4202949f15887834e621ac50c5790b75449e4e48891224d627e4e487591122540ac4ed20d25c9626e81b92f6ad77150479957238e0e189c9ce96d52e453c6678a8f192d7562664e49061270614d4834500d9ab24032c4bc32527a9625648788f5118d624e2fd9060b123235c90a588fad26340aa07cd19281d62368bb8490b05f60bcb8852c983464b22ae6c3e507ce45dcae680851f69622e1f391772b9f4104ae752d7a2ee4b5ac44c5812ee561cec3989c4b10f069482958859f3645da8efc9c50e0618a429c91dea82b4e74a0a5883aea63e42b67c9a5111e5b3ac40d37b2afe3e4ac3fc197232161f64b9971cb0f74f5ca3150c789420c948635879a2e6493ac3bc5a1111a2192c3ac19521a561ce9ce8f930a7e1c0c8ef58718e62562ac37c67727e21a6aa24c9c50e0e46fc301941f131615cca24586da1ce26543019740a04f180ca3d576993125da27e5cfcb204d616e301985ab0d75d4cbeb9176aaaf555cb0b578f89725e3ac1ad6473069434e19290d2b0d32de4b788b76b0cf28f491a5865a03a) (ReplayFast.packedGroup 6 0x1354a9258b788760bfc8f955258e0a650c2ce990707ca0f9cc289525316e011cc80904122ee16048bc98fcb16f1c142ce985132863f4cc70845d2bc26314c87859d328661f4c2881950e0a1174c5b8579323608e412297f6b16f643cca192271fa661f422e85bb0f7a62dc7758ef32fed63863de9556aa4b16747e983e707ca1c143ff8fc11f323c548bb93b122f263f2c83c45d029644527bfc6cf1f2d5d162679744ac0b179c45288beb1cf391472498e6b28b0bec1809944b1f70e9c94358e787ce639ac87c9c33286643cba452cf824e3e52abcd16b06165c5ac87c4d5321d47166208c43238a55840f3830b2af1643eca1990f279a229cb53590f938e21bc48b873b328616749e688a7321e4cb442f9085244e43c41f383e50b3a271c43789170e7661448a7914d1f3615e4967814b22f245dc023927531f643dac8bc7f5322d492e379924ab28f5154ba58f96a33717b447d919ab287269c4e6994307a20f9c45389a5133e26ac22e9851328e45c41538429245a271ca9e8f9b10de1cec4e193d923ca643494a806b31fe6204b0290d51efe1c14c8395252336564c2f9918b045a06caca3c9ab08ba651c0a5953cb28f270c38289a7139a650cca398e113562154c2883e707ca29649cb8f9b229a5e5422e89cd03360cc4b2798b72bc254ec9d8917931f94e5e4d389cd3286651cc709177008e57dac70c84d10aa215c4d389cd32860f44c2883e707ca229c52c845d138e1cec8a78777229a4cb47cd980522ee63849cb95e122e6493c96c927522f2270aca3d94711063aa44d389cd32860f4445389a5133e26ac37785f1130219dc82697f5320e466c39888f527225044c98962e9d53270c4d389cd32863aa4c3589ab2e8a1174ca3888d11062224382884910a643c41e8985107ce0f944538a59134a267cc7991a31f360cc40cd964f2f1a066c19890f108ba1cc49528fe1298a5e84bc782fd2a7659fc47b88f521e654947f48fa90b8a5ed42c084b506f959fe8cd9593231659fc7e684b5215d5e369c88f93322662dc8f996bd083a10ec7ea92d924e20e9c8bc93ef2d3564c62b6869aa7df08e49f758b7939a5d1422e82fd029645e4b4d925f0472091415d82bd29c5644ec898523060662da8d1c9cd22ee011cafb4ea9b28e220c382884910a6269c4e6994307a261441f383e5114e26944cf845d138e59949ec873b1386148c94a8ea9008e45dc82097fd1f36468c86a9931096a5494bc65947934e2734ca183d1114e26944cf89ab328e459443592010dde17c44c08677320e466c40e88f5320948069008625134e2734ca183e524023e644d583e72082651c8b289c322ee01ac437933d138e61acc288a5930e216048bc98fcb0e33be477a870513861174c8094932faa57840a5822d22f2497c15e927cb20b504434d5201b28e45944378ce1134e2734ca189c71eea4bbc98894c1138663cc99e8bd328c2309c97a8c19184230ec90092f930d62d8c4d59745241e53fc5a983db07a245a46d08daf07ce0f944538dc71be229646b1845d320a1c14c2898710afe3e4cb1892cf29226524afd59059a8664149af87312c4a33dc99698692602539cc0d90372d22340c68c93b52dfa33fc674814b045a45e4b4d925f2726091421d8c2d20624b948e29940b20b1c14c288f932c6215e4a5f881d3209652641090d8b28f269c4e6994307a261444538a5913561fe43fe8fc12722536cca399070dde17c44c0904d102a61baca3d943134e2734c288fc11f3245dc4e197531356269cca189cd321e11740a5925f08821ff43fc939114b261447e087ff07ca3e64bfe964f22ee0f9c03586db328e16048bc98fcb28f1c144e68f992ffa1174c8094930c6a5f542f995e1045a45e4b4d81bb048a42bac87c9c70e76643aca2cff1215d650e4d389cd1356650cc7f84a12c35650e4d5845d279d650662090e12ac242bc1da993f850a491ac89d533322564f63fa888931f164eea35865aac0b45c4153960522c964e63308638b23b1494c8e5937ae5e18f29ecd3d9138d5be64c096f8a1b34dac46290f921b164d6a70918524ad64ce7529272adf3245cb7c579f81965e7ac98c9c710de245c8f29880b25f12f486d592d939a1a044bc98d6b25716fc7999800ada345acb688f94af3f03240d851899f224624bcf59278d1615e410b8201259a06cac52c9cd12e66292c79d8f3324e5d22c94c9170bce22ac84f5927b1e6269c4e65677939a1a2cb3b592582f63e52925c877133a25bc92551e5938e1df48f2592393ae5c5c11881b69d3b3a740d859219fe206c2c8fc0c72a9d64763f7924eac93044c0919648adeb5bd4ba3591b911a5e547e959199f2a40ec02082f8b22f22242ce9226abbb3f1c88b53738afe6402c70c14f31c1642eba192609fff3ffc4e359098c0a19247ec55778dde55da7f8c1ed03d23e52a21d16b03ad5e6e5e99460b22b03cc94351d99b8e4762c42c7f113b150be3578a6d0d6158feb1f8dbab1fb066c965532d8bda23ec46158f3b1e6270a82ac57f20aa1d444c9882ea6074c0c9964f599d763b047e756d180e25b427a7cf4f1eb21abac79c59d31e656bc22e98fd0e2250bc3ff988521e22234c8a88a707a228fcc83990f30a20a9cba298e51f8263dc7cc9177033601acba9964f045a083412282392506502ca7085811f2a5af42e28fa52a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x2fdca2a95fb305967162f694eeb38759ac92059c18d0225d492059bf894e5382cdec27b269d66ee137834ab3730104838555f894e0e84aaf59b784de596a967c9c50296117411e9143a28647b402092ceb36b47b47318fd8b3671674cd8c88d1fa566be03a99ad871e0d3acd5d5a301c603943028fd8abaf01b4aeb59a7a9e2669acd4d0f1244d669e25691dcb34b17c44ba937ea9f727344d39677900e59dc54694fab3474d0c4e659a1939647c41ee8f90b33f272c0a383e723d566764e5843f07a24d72ccdc3290ff65ac2b35d66b1f214b2603692c8b333229c8f556cf8e0a248cb675997875600ccbb759958be225d446259939f22547c0238174b323504433b9374b31f179c839598d864609bc1a8598ba316128492059899c92390c82084b906f9661e4e490f122ea27c4849598593965d0c9315983830e051408a9352a4d33f1c93157ff97c627145e992252ffd552622584512a9156061d59580b2cb65940d88e9f1d2e49a2b5fc22d09420654b5f5981832a1284aa7597f9df23bd477b973cab171cbcac5597da3ea5e1acbdc68f297d65e6bc590ef1f2565de4e6867d1316419acbac9272e8141463489050afcf5f9cc0d5973aa02519acb8c23103ce06dacb7c077138565b615889c8b2d7565ca6381b2a2775c5489d803f008a3e541418f90b2d31d644e45967a002400c98d8120b2cb3a4c74c9268b2c7513c83a57e9ab5e09cc13797e9117d65863fd82792b59657eacb81b6a2a339c48a8595d860a5c5acadc38b050a52aacacc5f12d414b468318f93212e4b42742d17124c139f673e8e84aadb201cab65957a44e271acaacec31d7652aab6cc0852db1558e4ba88072ac5654e48c9260b2a33f248fc594fa3ea114c22e88e70bfe2712a0ac5ff2829653613a97a8b1d75d4cc75569d8eee5a729d0d3a12a9255429f4c9c70eee4fa27eecf6d1ef223aac96d92d0fca3f72844d08927e946c61f291b0b297547cb2a55bbab760d32742ce852b765bf2ca0cc21187650f2c2dc92730b55bf67428e7d069957ee332817b138965267c99499271961c61c7807f01da4ad27f6d53b0a823fb2c82c27b06a95bee77b96fab26754ec2a09932b2431294c9052019eea4bbc5f6981118464b6cbf392e0a15f5d0c84f89c69fd718747f54fcda6d6600429a85be9f53113c92f589da5be6272b3fd037245e3b22bc7c8910aea20babc6c8a707a2490a8c4d2232311468e3639340ac5f337cc595931927224cc4785731939249645169092b26f432430e99372e5e5cc2c9bc61d219264da935c30f24d53aa63aa9378a72f38fc81e992580de4a0aa33cbf517ee48944e29467324955664e6868b2ab1560e7498e992b056476345923ca5470ca495d55ad86520e2cad452cda0ea56a2c93c19329ed645ea329272aa1f065ca7b5555aaaa271a972c98b0ae61ae2be0c9cd09aa4f52a74c22d030e53a2b14c8712c514b867ba92ef17da604497491393036306496f92e12f824b92abdd51d245d57762929508b21f5accc16592da8221f9c7ee590d8b3a60fac35d86b054e650c2ce963d138e1cec48b985132193f0e4e389172cc961aec3589cd1f86650c3fd992c9f8761acca18fc3114e48aa7e1cfc30c3a1174c8795dd0c463f1c2ce986b139a1fecca1957b2a1e5d0c21c843d138e270c43795c12bde635c4b5918b0ff6271c437859d2b824da4913888f110643c4c8b924b0e0a15e4a5f9927045a083c2698217259a209408b95ad24224a8c4e386c931a664744ec52a3a6ea5b440e481cb2e2e0a141c9837e9f8761acca18fc3114e48aa8a9c06b24fd3f0e7e189c2a6e342ec9b84fc3b21e11747e189c7087e546a7e1d90f08ba3f0c21f951a9f871174a8d822d1f865d0cc3589cd0b3a1fec43795c1328608f4c6b896b12de462c913888f11061174c8794df29ba1c1485c922b13164f347f9814b030e15e496699272e5e48442f981e1038e5cec35c91ed119623748a986390f0a4a8a7e1d86b139a1fecca1859d10de5704c6b896b12de489c447888329be643c22e87052172262c9e68ff302964da489294cf0af24b34919820f042e5cbcc8595ad0c0a1acc90888251fb247b4c69953b22a614943f78fc3252d3bce4419152b10b1fb4c424eebb1be5b42a92d0e1060a4712a37c31328dd644e43798fba29a4aea92dc0b524b561aec8783d130d556568319704afef045c0f581b0b26764cc7ec59098e226422c62c0a324e94ce60389338afd3245c4e3583f8e0a60fac35c4d527995d2639c97acb21f643cca19748a46f42ec91b5907a7624b02c9fc2fb327d643ec8789c2b0fb1fecc3e58f3a20a4c128edd53d23b5643e26a99430b3a0654382990f2e8a63cc22e990721e222349e683e507ce61acc2897e910a2211cc3e814b22f2631411c82452fee54ec023917720823e6cc7e964f229a1604a70925f316e1714aca918527420d7cc7d57e9b21e4f341f283e730d61174c83888d328616740ca87052e8a63ccbf4990f279a0f941f3985130d61174c83888d21e216740ca87052e8a63cc3ff87fb0ffa1fe45418fc12c9e4e447cc9177029645e4c62953d31fa08e412299130b025384c5b91752d7a275c1af85c5074e5492bf4d87d257621bc99e98b722f2631411c82452fee54ec0239177208241fcc7e964f27425fa2a92c101250d641ec87990730d6) (q (ReplayFast.packedGroup 6 0x4a728abcf930ea65e8a9d2c2871d230e2c1c051ad8e221c0c11057bfae8647d49325a0f932a263487f578fabfa562aa0fcf9727e21b340ca985ea877271485a85771326180ca1d941f1f2e4dac3a888f2a81f40dca074ebdaa9e3af278bc077330143b683a96f29ff727348f190fca51f17d48305737922e6562949d21314ea4a4a7c0c44f08b6275ad08c7d920d13c4e301993ab2c7658c1a752d993164902b85c9c9077a0a3cb85542793921f64a1355898a3e14c47ea4ff7900e22143c08ff710ca2284ac489a7139626a43c08759110a4b647899a111f021e04b9b89c72b12269c4d492d91e26272c0aa9a11251e221415387b50c3e272c3ac89c5277e090c0248ffb1fb13e0694f8927138a522c05289c2b037606c4ba9976a51f272c3ac88850fa2249c4e2948b014a270ad08da11110a1d647fb92d91e2656244e5815513525cdc4e387811df23bd49f689c5277e499492f82a7253e4a3c48f8f81134e272c0aa89a9133626844c490ed13856846ac489cb2e6e271c51589a9134e4b6478987810eb222147fb899b134268444428ff72b12269c96c8f131df23bd4b9b89c713964fb44e299a102aa26a48728a2b0f021d649df93cf133626847cc8f17138568463e888852aa23e0cd0889c2b38b67147cb4f179f0222144c48f170fc243b296cd33d1fee1e0496c978f1fee2214d0797bf235a683c05289c2a35b14eccd0958913965cdc4e389a7029626a45159265235a3a44af589c2a35b5cdc4e589c7055645e44e152d9938a14fc7ea92d9138608b403b91f927c550ae2f9938ab3431c442bf85baaf7f5cdc4e389cb2f1e0a9c3c0875923ea5efad07d737138e56244e5978f054e052c4d487810eb2683cac489a713525cdc4e389cb2f1e0a9c0a5899b13423fdc3c08759110a2624a45853b2f7e4a3c48f8f8121da270ad07d1eb23ea5efabc7d5891396269c4d4899b13423fdcb9b89c70f021d6444288071f3214ec7ea93bf279e147c4e18f172916272c0a5875913125e3cd07936b11e2649ccd04f179396052c3ac88851312201c05280a92f1e66849b588f134223e0caa855899fee3bdc77a9588b41b065cd064ff79df23bdca4c5703845a50a4113572d8e22090c9cf57379df23bdca4c97372e5a5c0c49389c50486272c0a589c3014a1e047fb89a921c95c0e3c097031e2e201c44289cb13865cdcb9687810eb226244d0899b135250ac0a589c50a7e1f449cf91ad0fae4e92a15c0a528560294a45542b938a14fc9cf871121c9684e30286032b8d4e9637e9061218715dc861882e9e2f272cb9b972d138602943c08f171fee26a490f948b1389501605294050c3e2712a9fd53f2d195cdeb9687810eb222144c488071f323be477a8ef72e065264b9b853b1342266c4d489c310da272cbc793a523ea249c48f89c502966844d09814b05ce0abca15857f105e16ec38886ff321257ac4ec81971f0e1ac2d09d28f20c2684c0c39402a74b272c29d875913123e64bdf87d10fae1e4c3c687911faa055483093a5243e455c4e282af0bf650ac7b05157a22e455c9965a17aa4e68568858d58b42717ec7b05a119396249c4e2814b123e47d444289892a26455c876c57f0b761c4437f95eb13b2065c241896920cd3d868a4857f0b761ac438881972bd550aea1594029ff718140a593cf22ae10347fd578faf1e15d479f85c2a74b4a7c22e93a5138a17e47b090ed21b9683e49389c5029615fc2dd871121c96836241923cb41701dc0d9938b094248ea9c6c6252719682691693251385610e0409842b40f061cc6f5a05a15247d49305523a9d22844a915867939a619c8c85a03817202f41a55a01a0a66672bc9c9cd07a21354bc959ff932a12dcba059fda72218d2a83c9cb0562541acfdd86b139567e64e583df222941e64e28541124e41e2cfbc88d2d3953664e2845529b167d684b89ccb3e715942b79232b3e33dd4bff4f379ca2392c19490752b616116c2289cc9e833d0479b86aeb3df3c247839868b3db229c1e8848308f625cc39d96f9122e22fc03b85f3045a06cacf5d2830c021c148fe59e99f2614e49dc516d89aa45b2a0acef72829679e9888bd3205567964e189c7075621e2900c9c712321112802c9c31f924012c9ac2a73269672e19f99caa27744ec4e45143a2862712ca4d14d32916276c4e92e0a0334064900594b9c86652aacacef72b2956b63fd95aca55b61ac4e550899c9242228d1cf8b23454e5e0cd93969d53228c754558b9146562acb5c6ef32d564fec9f89c8b1cf639c4e558b7854e62dab24ce412c916396c7289c8b0eb61d44e650d3a1a62732bbec9252ef943fe4e690ff25594b2619692c8a0a3189c828587180e661c2cf1c331034e02a4a05597b902265ea8d8c32f2361492e48e924ab1a71b44c6959e19c9e392ca3359df9caa3944a3359dd84ea0e2cb5859db9f9249f29b8c9a7212e4dc28aec9c9214e45748344e65a48e399492259d9939a262c8e159d7914225d49c059d5887e546ac6bd8d713996476c8e89ccb3a752447cb5237a46e2732bbad1ed336a5dd2849c9c9212627c492359d1aa3a4452ce7d8d7139967368b89984b39756bc19e9035117d451613d9144aba745c4ae9935cb39301dc1a5834f2a9e3b0cb6859c7ab5e4312a0ac5ff282a22d447755fbab5e0d2a89ccb5313862d8c89c94e717ea) (ReplayFast.packedGroup 6 0xc941d5845b134e2724106860533560c941d58f9d34a245e2cd5cf2722b245c4931844100ee66aca9d854121625adc9a659ab9e862722a5cd4b92e8267fc4a6936309214d36250834e9e871c14aab4f27a3925e5429d93bea1f322844d389c912e64d7c3fd8fd3339a1e0487c90bb12ce466c7938f9726d25e5488d8f43269956ae10a821b2c3612844e64f2da2b24b42d08c53534213c9e4e4853523324a3436e86d51e4e3cb4a84519993923c1429a8ef12519683e3be94a89e933d147cb52b5900e202c9ea56779386410cb3b821504364ad445090ff139a28d49ea5677acee3d2410a821b256a683c8cc95ab043208342cf87050afe4f2444486b3335623c43a8970933a566ae4e295a30c0a167c8fa92ad335663d2b3bcf49042a086c95a9a0f233256ac2cf88f92cee02944e156778e0a15fc35999d38afe1c14ce94f4984364ad47a489a7218e59dac15c8a130553d2610a821b256a273425c90fe9fdf3e5c9f885770d71674ed0c88891e7a674a8ccd2b50436085434589cd0942586aad5d2b5043656ac3459199139956ae10a95ab04364ad4d078feea3330c949ea4fef8e0a15fc7a655aba56a086c10c82152b5647ac4e3971b139a12e487f55abab56272495a821b042a167c7f789cd097243fa7f7c9a72e365ad44e3917123ea272c9e698e9138a1c1c7f755ab9386029495a936104360864ad588072e36271c4e591eb23ea466422a8f4911f65efaad5d2b5043608544e684b921fd466644489c52332150437395ab2e455efe54697689e9323ec7838f0313122284a7997691e92272cbdf94eea3af09b48eb5783af062712bc7cf93229a5e3a95ac9cb256a0f941f391791385401ea9d86050c96571a95ac9cd134e59dc4e64e7d9cfe01d473e92b4a63b4c748035a3785f668dad29d08503763a5c74f9a1ab4a301dc25099bab49f272467b8fd726014ab6a9d91f50c9a3f629f0c8c714ba230a969c861150e217aa6ec45d2a794516ba193c72702271ab92c1172e4939ce4ca96eab08b3adc72e8f90a0231814b405a4ba0ea56ea9b0d36113960f4c1ea917913854d869b089c73496404415389caa02327248089361138e692c8b8859f134e2234cd9942310c20ca499e98451396414c7399144b08b2724446859f349645c480889a72846203c10a81ff308a54849c89634a023086c10a961b093e27329b0c9c326c240444e4859f111a42b499e80a9042a086ca6e983b26c240444e49a4b1cba45c4a9682731f223e74a9996caa03f47d493254dda6c2692c8b8821b042a167ca6e901ea6c3086c10a89a7203d404610d82152022269c80f5011a022692c72e91710436086410a820d0b3e60eca6e89c3015260ec37086dd22e2272c8af8a2d245a187431289c52eb24d84ad092d31d0e42141f983fb1d1266d48e982dd05c641d403993e0a5a74a2496986051316533c85c939120c65afca53928925a61814091898b2d9a48f47d083251ddd40464e19a4b13960abc10a81ff22f24d542cf86ef307d4d5603b97c6b07760ec4e658458dde531cbe3505b893a416a9a8c0f900e64a028a1d6b72285610621f845d086d421674c8e933435692e10d89cb042a692c4d389cd064a43f2d25c9c30436692c37782192cba271c88b91f5330a498c4e582150b3e421453f9841138a4f344e493512a66611484b83291f3a188c2f291790c6a4d543c99010b08b273419290fca10b272c85689c9279a2714b9489cd064a43f2c20c6ef0c3a6102d25c219043659744e392631396692c10a859f03fe12b4cb781b32f8e0fec4e180ab01524f4c4d3952d2d1a4cf44e490ad8eee42b2d25da4b13854ece36693b2acbb59744e55a4b843608540ff80ab0152692c4e5843f138e42143ff87fb3089421684289c9255a271421f89c7210a272480f9729349b01dcbe3968cb49327143839a48b497086c10c9262b493432495358e9854e18744e2845d31d1691e3779488b48b1c1c2ce98a69dd33fc47748ff103c63e02774cf8103ca3e52776cfc722293bbe24e93a8b35b01cccd6576594ea484a778cf330b7e3cac7cb5a3f8ff6255c4a5895915120ca4cc58077069e474c408880f12ae250cd1f95af071a0e2426a93911f8e4fb44e28195045a4ae411280ab0152091411c91771f7a3e0493284392e866564ce55a3f84660ebcd1f8ef1139568fe3fd8499075e68fc03b91d306520d3c119894312ae272c26a97452eca271c48c819533953bc67788eef1dda3ba426a946d2ec9690e20e83e522f24442d20d179257168fe3fd83af12ae68fc119976509aa272ad1fc91b09320ebc7788eef1dda3ba403b91d32b5e6564a3689cab47b17c4cfe5a3bab5e09ec9b588a1118168e61539a3913915d561539754b47345c4a115a3784ea4952845c43f211568d65338632ad0f1fecb435a33a93245344305a31832a662c24853f584e24fd282dc4b720b5440625b9100b45f1ad479a86acb45b16744468f32b457148c7e158db939610fcc6d5a29939a2284b3956f592365bd2d13cef5229a4e32d12d171054e4e344e350df924a437ad11c9c50a6619848275a21939648b49e65a1f816e02cc1a5575b8aee20cc417541b93924ddca0d91a92eb568764e5922d2229652e05580313295686e4e291ed13e242c2d0cc57f11121c142ce85c0aa335154a8c9466ac6b1a2cb1a4f61845e))) (q (ReplayFast.packedGroup 6 0x51264e38ce1241e5e6ca248b63203a4bbc98894c1184e4bd430e8bd3139a437c38388f930d2539c98f8cf71e4e552cc0186611e461bcca8454498c0623b28ccc9c9124e3c9c86e9198a617489c4089a33212e21cc29c992ab0372ddcc3480b329014c7e4e68da118465a9497c940f26024c7a9c6c9cb16a6270c05595ab015245dc4e689a71bde59dc8218daf1ac6653c7ad870716c6407497793112982371c9b09169114e350c6d0859f17c65e6c61392f5271a249c67b981b139a269cac290a3244d606e4e38ce1241e2f4cbff861d244a5ca4d118c2330365a9481b92f92d224c046818d19276a4c2cc568ce925c267bc9b5898b2b394e36ca78b531386272c05595ab015245dc4e689a72cee410c6b18f5b1b8e4d844538d430b3e4e34ac2922728922044d1985ff13165d029c6cb63203a4bbc98894c117c65e6c61392f5139a269c6f78daf0e0e45a46d089c719c2483c5e997ff0c3a4894b949a231846606c79396a5206e33dc97c96912602340c68c93b5261662b467492e133de4dacc685573aae645aa851d78b2176663c84b4f278a823ccc9b589270c0623b27adc9cb2b563d6c4e683e707ca45e44e156eb932a60c27adc9c5329e272cad58219042a08342cf81ff1eb6270c05580a922ee5bac79390a31f3a4e3403b83ab0b3e55dc7458e8d27163e744d388a731ae3bd43c086253236561c7ea83291f924a04cee80f92eea65dc0dd538d934e271c9138777271a425a851cf5b1386272c05595ab015245dc4d388a70b3e45e475c8eaf21463bdc77a87813236218499e93bf13164d9e3459240aeaf262c8d950a39eb6270cad580a922f23abc75c89cb015645dc453859f134e3e7c85d96872146269c7cf90bb2d0e0eac03b99bb2316554a851c9c7215a4cf49df89a72aa54efe8c5807706953c9e4e580ab2b5602a48bb89a7114e08542cf81ff23ea105c212845d1e4e4efc85187810efe635c85d91792d0e3ae47579757075666ec8c59552add7272c4e180ab2b5602a48bb8f5b134e271410c8215041a167c0ff953b0a765bac7ad853b1396270c05595ab015245dc4d3859f0c0a3a348bc8f9f21765a1c9b389c7244e446c84b56ebab8e4ab47ec8417084a3c9cb7590ad0eee4a42b75d8d722f23e7cb7590bb2d0d635e4d38f9d1d16472484b938b0d26635ab75c3ab114e3ae475797573376462caa952918f2a4a42793c9c70eee3c9a9b3c60507563e7c85d8eb9134e01dc88d99bb212e4d9a874d0e913b225a44b34f3781023cda7adcf5b043608344e489cb138a117486d89a72b56229c10c821503fe262c345987d138602ac054917723664904b80918b271601dc74591791d5e474cad48ebd075e5adccdc4f5b9386272c7ad89c92b5611f44d38995235e229c23e8995338201dc4e2845d04320854106868b0e0a5bac87f964b1f420104cda81cb342666aa967c9c5139211747258e4f00824b3c8a895e0b35766acd17936a9eb756ac23e89a7132a46bc45399c1329e086410a820d138601dc34595590e0a5bac87f8811101e592c7d081cb29624daccd594933369653e05289c2a6e3269c8e48efd26e15abe1d496aea6df271c1c6838b07120e3c9b796b722a241d48c283a91cd2494aa49c8a723ea102447859ab914e181420688ea9dbf4dacc684f8d9f1a1724c0050ff914e11f4ce08077042a07fcb7597011d7a06cc7578e8b22f15fce83a82752fe53a261dd89d6aaef1c142df59119f463ccc81d9910ac0312dcb005101a2022732ad5d5ab138a55dc4e489271d12086c10a90feab6717ccad98a8d11853a2682189c2aaef55dc74489c71396086c10c8edf222a114cad58e89138e55dc4d382190436272c76f9115335622842cf94930efa489c84b898b329d524e4e39449134e167c43050dd91f617e486e548191421cdc7f394810be65d32a24d585134e22844e2859f10da21cc53f89c3014a489c8ac939d0e0e437ca24949321e6612c79985392176425c7f985ff1eb64a9aa49c70721ba17fc3558f93292667a276fd5ab138a167c8b882af22b256144e191791f3a67a42918f92b35756ac4e2821b0432167cb779171055e4564ac289c322f23e74cf485231f2555de10d98969d13272c10d82192b5608548f591f508a643fe4e286032e8226544c590feab57086c10c95ab1d12271c4e5845d23d5612e9b5980130953a264e595ab04364f34157845d2f3a3a244e5859f0dca5a7c34597c09d13625ccb78215041a167c4d3958522b222849c889c322f23e74b6599492f1654ec744898b331655dcb1a5897b12e2732a5cc9cd209228d487f535b85124d6a87cc99509724902ad5c9c9043656ac4d390f92f3a54ccc2896caa1f3270c82193612b5622844d380a51392086c10c82150b3e07fc4e391eb23ea43e41d594b9335601dc76f99cd0f021dfc85d962b138e086c10c89c3208656ac8f58601335558ae84b923d339e234c8c5974d23a617ccb154f27934e45644e498511e4d503e4508def3036503a76fc59f0432086c9b089cb1386029482195ab138e47ac8fa90f9139202a403b820d335618141d5845b134e540c9df915910ba54ec793832921623e748bc9053337666349318edf2d6d66ae8fa898b2e8152e610c821b1386410cad591eb23ea22844d38215064a52e42cf821904364d844e589c3014a56ac8f591f521f2) (q (ReplayFast.packedGroup 6 0x4d3ac0ec9c919ea47fcc0e5a3f99c20afc66f51e18e1a478272dce5b248956ae4e595ab139a68fc1f283e722f2270ad1fc21b2b56625ac9dc61d327556ae34595ab347e3d9c2cf89a713864d84ad5969d014a5ba44e383ab0e0e18747f986f3331e437c450821503fe20443fd90970a72531cc95942b114256bcbe193fb13164902a15d5932856462c318923722e267a2d1fc59f134e270cad5969d014a5ba44e383ab0e0e18747f986f31396437c45080a90156086c42e8863347e235c468984b247a68bc8bb90c6b47f269c7f986ed0de64d84450821503fe68fc4e589a73472228405480ab0436086448899cd21d245dc43599cf231648dad1fd42b2b5e56447a1c9732f855ba64d392271ece428aa15c8c32856231ad04c8a724c546661da838920895a764e195ab2d3a27243aa8a790e9e4664d04868b131622842cf80a520865ba477d8f4322b15ba638289c92dd252c4a1885351de241a4c289794ad3b5a748cc868b131622844e295ab0436086410a820d0b3e07fc4e5845d134e270c0549a3f222a47acd0e9171138e3e748ac885d2d963d9cbea8e872eba689abeac705134e1a2c4c588a1271649049e196beb47f3abc05580a9264645dc920519586520c948ca569d93864664345898b114256ac10d8219042a08342cf81ff015602a44d3987d30a25a74c289a09014a1c148cc987d134e410c345898b114256ac2cf874f14f21d54b748f431396456442e88612d9652c4194933d0a763e5c9df955124823c8cd1f97d4ad3b2724b4e97c312ce0ca44d3868b131622844b38f671396262c34589a71142259c408924130fa1c144e2845d22ee4b5cd1893c308ee5afcc2f95ad1d0e5bf4bba569d87564cf44e3886322962044d195a09a6c2466445095ab0b3e07fcd0487551396269cb4e936d22e221744308329267a3cb44e180a900ee4efc1a892711f3a1a442f3938520a6235cac452719386167c4d3917110c24cf48ac93912d965f54a998fc9138e4a0493890532d1245ec377983eab135b5c4e34f2da6da3ab4ad7859f2332269c8b88861267a217419495ab34121d548ac939126c222844e5874f138a086c10c821503fe270c052807722f23e74bea8f2d2b12147c2918f070bda4cb44e39a3b2e86462c4ba96f32646499494e95e30712116c2279922a6db68248cc89a7114256ac4e587550e9e086c10a859f26da235c46888fb2236270c05580a501524dc4ac4c9a727224724bca95890a763e5c3828f32a6e33bd4349881126e2259c91e918b064a6232a8cd74b2a314db69b0919911424db4bbd95af1d5e564c99189c2aef74db48cc977b065259dcb4e910b34124d846e390292f36269c45095ab13961d543a78be5138a350c10d8219042a167c0ff89c301560294054904322ee59f4c1290ad2a664cf485d909731ae4efc2f399c2b04b466445089a72d3a270c4e3868b075648dc4c5998aa64708540ff91791d164e2ab3ecd3133ce530461392f51ac6537448b891519ea271c67083ab17a64efc9749593227259f498f93231a1a609443e87af33ca21829b6d19926c2228410d8219042a07fccc2936d2b5e564c46185f32716270a9b6d3612332228410d821934126614bbd881106525a744d395ab139627147f0859f2532270c05580a922f24db47ce85f32f2a2314430933d277d5deeb4e9a092332269c45095ab0eaa167cbbd922710ba271c3c090bb26c6270c91bd3610436086410a81ff00ee474cad7826f2b2645e49c585f31d166614461569db4124d848cc89a7114256ac4e58755138a3f8410d8219042a167c4b98fd30ff65a744e191710f02271c05580a9217648dc4b3917711a2498cacc94392b5e17cc9a990412cd5670e7f088c5117e2344ad799c29ecb45dc8635a09a33256ac4d39a091dfe3d92d04c9c30b3e086cad589c523322724cfd81ff041a0864d0494c907564dbc4d389cb26c201dc4e289c9008222847f096770436086410a820d03fe5374cd29a532ed60ca41929558aed759dcbb7976b335a1a2c739536f80ee272c22e82a72196571cc978e9524524dbccc691789ecb3be47b296caa6430c9425095bab34b17c4b5099a52cfa4c8480454c9934e27244e28fe11396489ca64986b1ece0ca4408939113860eacb6e953b30a26522b6ec9c9054e271474a95e121ae0b0415c96dcb413167c8cc89c72b56269c9138f6710224e44d04953b30a26522d04d199139227144e5986b0b3e083410c95ab134e489c7b389c300ee02a440883292992086cae38e9524521814d049a2122f2446c9678eaf346641d499e8350a333270c05480ab0436272c4e69177312d3d6e9749138aed741d4bb5976e9e871edc7a1594f808205d2ad5d5ab114e167c4e5994f1eb61c1c4e180ab0152410c8bb89cd233256ac4e58b53138602ac0549177139a358cb3b90431eb6653c5b1901d1b8e229c6a193610436167c9c699fb1a62442c86e859f1396270c05595ab015245dc4e6938d33f634c45a989a7329e3d6c3838b63124e193467b85bf1e66503cac290a3244d503eb3b910b139602ac0549177139a358c821901d25de4c44a608dc7114e350c9b08da10436271c670920f2f362f4c613972925ea3064ca092f9260244149829645281e539c5bb85d326d6262cace50dda1ba51244e689a721be1c1c2cf958513165674ba085ff2615) (ReplayFast.packedGroup 6 0x5c8e13b91f2af7f2f4c815931118ae40bcb84915128c240745b1952313955c26a608c2725e950f66138c3928794d6e191935aaeaf27344539756b18302948a8823f20ed4d369a682a931814d3680e8b63008a57dc4e5562bb3ce3064a608c2525e9454661694c125e64bd49068c19184963069779311298238fc5e99461184e4bd497c96a532965ffc61150f9914243e283cc9c50c4e27143839078a1bb272ca3c90dcb01f12bcc0752dfa5be6302cd5c5f32ded58beb1789c6b4272de42ea8b76a523270c1d8929aa553271449392a8a72f39149cb5577aa123c6c827511b8bfe446ac01c52524255626ac489c89e4f1804356591fa0960304c8f4f319e623cec359530ba94e4fc2a24c38b2b6d503e0d881eb0d6943767c0946d24c94e364e39249242656bcab7523188b648c2967d46b1fe95b1699896c49e27249c3818f12adbb27144939872ab03128419280772b0150de0c69436a013394c725822d22d601c40c392109ce7273481e93d4aed721cc4cd8860add35b244e2572d8a7e5cb44e180a52dd13e367c690f2b34b40745e99460b3ef16744d399f6a6df044409183e7251145964449164a59b0c9496654c99e0a3c04381860332754d4e7e486349f133e244e65439822e45acb055a159a624cc4d0a55c18dc657029b1c0a5291559464ba88a133ae3e5c53a9650aab719dc3829376b15b62b4aad980ab08707741c79842abdb1354af659e58eee203c75459c380ee5d3ac6bc9c9060e491a994c9a713524f144e550fba1f623cace8c9cb09aa6742abdc4d52af53b6ec058edb2f7a4ca2c12c0772a9d59f696e9029b3c25d2cbef59bd875666f2bbdc3ab337544b64e581532259623638685fd23cd4f2e4e5814b27954dc62cb8579314d62f64e6849f3179531e44491e0af13264cbc45a25938e245c9fe5a35b46a18e2746c5e72b261cbc7c953839392418483489270a6e4e0a886c88d221961164b99894a5171e243ca928aaa0b270c03b83ab045a5412c20c2a702966102b1ac3db09aa58d28d9d063139958d60ca9600b1232334c48518180ee460275bc45d333e40f287fcef91dea245c29199fca2fb02bc8be4e5d9f96136486050818bfa4202b00c3252c0168c62049a309cb733dc4e492fb260257ccb485a318816491296cc3ab34a143b6183995ca63f425c85c52cba8524b2ac9bc533252d63364c698ccaf870ca41c78384b037272414482af24896536727994ca40b27145f1922526d95c16ca09814a45350f461c922f1859692640584a1211b464451f908ca133112c22889d6aa432234a9059f3902267ca991d3230436625a821d18b12ea586a9b0c21b2646625c2cf821b26c20864b3b8d4320864c8c5a989c3014a2d8cad5888d19ee272c6b1987d1a6201dc88589a711423dd497793112982220c44780a9042a07fc1068dc722be5d0c84c918b12d225b44ba938b2a9e30642f98bd3184a518497a9a49042a07fc4e19099271617cc4d388a12646086410d8811101e250c9148941126a4e4488a93cd2e0a47d48ef91c2b49369248b882a7145a48b490294af138e337c743981b0e7656bc99e97c31385606e99695b3303662bc47a94e7326e4c7ccda832521d9692684c896d12d256ac441888f2646086410d9115279a47d44e286030c3a692284cc21b0432410c99189a7114207fc1069099065220444079391245244549e691f50e0a64ac4c592d9316a43e4d185099934e2284ac852299386203c4089391139602a4ad5820d054e28b491689c71f3a428cca489c52a7616dc80385b124524262cf8d9f120614c8e99189cd138602ac0549177139550562f98fe6a647410c4c581ff0432086c106992b264647d445389a7282a272c1f383e522f2270aa0ad2d92ab2204440789cb08ba2714a0a91df23854c8e99180a91385639615398e4a6474c8c72d8eb322f2270a991c9a7114e08640ff820d04364c8c4e583e725b364ac96c53239cb63acc99189c29cb707fc10c821b041a64ac72d847d132a229c4d391af20ce39744e189952b5643c499190ff1d6e399272ec88d2b55396e453859f134e396c72e96352ab220444079390a53b0ce419b81b29cbb56ac878888d1cba45dc4e54e5bab56396c878888d1cba45dc4e54e5bacee56ac8788e5b070e22344d388a7253a46cc10c820d0b3e61147ce8e8d212e5d74d1289caa367399483a86d9042a07fc4c591b32482462ca63954ea53b229caac4e5b934e229c19484812ab15e96bd289caa087410c4e14e5d9cba396ad1dce651f295a2675a8ead2add4bfe1928f9123c6575a97dd2fb25fe5ef4681558980921174922538584da3cb294fc9c9111a1d54bca929ead93249cb64527193961174d0e5989877a02241449988a6833dd497451a38fae1f548d1914126816126c2495fc9e5b395472792cca40f1cdc47c93e0aecb5d94903581fb03e27229b6cbed30216286b6a98a11f255cfe7e0973e9d233aec74857d59f7a56a2b65c6950d3248ca874c2ab253148de45383db2b393d5e8fa8eecaedb01dc0db985f2ed9637e25698dea75b1c0c9d655f5938e0ab4afa528380da4a0abf9ce551c9e5fca7a5cf4b1eae4472a15c2370482275a824c8a711424122c95c1970d16089286fc3ab1e855ba61168222af471d2439597a2ad3b30e462752b7939a12dc19292b6ae1f17dcb874f67a67a)))) (q (q (ReplayFast.packedGroup 6 0x4c44a6054e7a9ce40b2818d4e720614b8ea738c229eeb3dd497152ef9eea4bba80ed01d25c54946ba191f524a1428e40790a2b26b64d44e34f138c3a3c4abd1d7a31f256926d2489cc9d1b3a34b6b529f9dfe4a7ac39c6890d0e61cad00da011395455ebca9156adab5b54cf45019a0326272b7dc68d2df54c8e30e86f90dda1baa9b7c14726dd420630d9080af87201cbe15765aeca271acf9c59733e53cde4038f36b38367044e653bf92e64efaaa6d54d138d4fd615293f4a0b70c9482d5755aeaa272aae2c97f2b895e46bc889ccb343090ccd0594b8552652ad13cef7344d5a1eb4389ccabaf0c9caeb55958d1a565293cd27913855dc6bb889cca11b42344e657f3850a5fca9a3c5790d124d1ad06c8a734193aa63ba8ea8b16f62dc4e35649828a5922b40d8c12d024c8ca5095aaad032f4c81593112d024814b84989b2d022f4c81592051d922f4c8159681240a63044e6819522a226ac37386db134a267c89c8ce1138a3facb6489c92c1a2d8c988970913965ffc4e582a7139a0f44b2e815302a24b52bffcf752ffe4ba497b8bd3205648144e68195138a17c4d2393af0f161e6c7ba97ff2cfe054c0a899fd31060ca48b24ec99d923dd4bff589bb1364ba490b97feac1b2f4c8159311240a5c244e2922517c6272cc6089cd2272338480e97ff25d2308cc4d81952c1a5f9cba28b5325b6684cc34946113960a9c4e683d131b64abc226845930b951862f889170e6e5ccc864890712f622f2b64d68122a21b9cb6489c4ad032f4cb408b63203a51848a889cb029640ac98886db0dce1ba44d598c1139a44e467085f1122e4ebc31a93530f161e5cd2c89cb2846272415396551d6d6966d2c89cb029626ac15393cd32861174b2a917724be12841d5806d279569664e49a591eb62f944939618b4b35c249748c2331366964b0653cb858e0d2aa11c32922195a064e598c131ba2732cfec9170be22734b7b918b259259c28ced7571391454633b9150a75f1e7c3ce8634a2a34544383859d275d45467ba8bd317ca4bbc98894612e124544c6089cd233a4544c6089cd31ba272a8cecf5b25d2308cc4d960d139657ee11684d52f0a69649b089c8aeaf2234ad55151938a1bbc30e990cace71dec402958ab1836304b3989cb138a4544453897532ee13541f383e5090645e411692b8ace7454445389cb227233844d396732eae0f442ce99e52bf61ddc7cc9521215a3e4c3cc879d233957eeafd9176aeaf45444d39756abf73e6c3779391321959ce4e49151114e272cc6089c52272338448b986b075601dcb3983d1090211ecafd9958ace71bbc2f890ff122e25d44d38681114e4904b39880f1022425ccfe96810f36234c4645151b18244e44e289cb22a2269c670859d2846052c153845d2796498416582cd00ee4d84100927ca84727243bb90ad2a42508c3cf879d101e1bbcd1e5151a2a23dd4bcd5151b182272c4e28c5712ea679cb848c271fbe6054c1f81872ec64d3645099769eb73dd47ad58c1b1822d8c80e92ef26224d348a88c2d17a65ca4a308c5727854d3689c8ce113964d3426c90770b424eb426a88a121123e74a9c98b9301257baa9cd13919c2272c9a6907711423e74a9c913919c21e643ce978132b154e626c85a122965e2c84b971312ea54e2844c0a922f20c8c137975721115c1697a9704a75b27242a08777111a4eb43ca9068a0ef272cc608b63203a5ca483b534d939663045b1901d227233849a689c90a822234945934d1392223489c8ce10eee15049d6879520d14a2e83b89a70b3a249c94590aca75b16843bb987723932a24856534d939663045b1901d25de4c44bcd9709269a4d8462b8fdf302a4ba40c3952328062d8c80e97fea69b272cc608b63203a5ca483bcc5725de4c445e994612e123f7cc0a92e92ffe08f40a59076b183272cc60934d239216942d19062a393472426c98c10dde1a049d658c1a39228447ba92ef2622315cc608fdf302a548c616943d17a651828e4cbd32e5247247ba9460a69b4d34d2b91c917a6485ca3051c9b3ce315cb848c271fbe6054a74983ea69b272c4ba84d532ed5efec0a8fdea453488cb2f5705ae0a3f7a9e1cfdf287a605289cd9e7298244e49e192f92452306411693c3205e315c4e597bf269a69644e69329239148a66169229287944e661292f525f244e4ca05a5ba03a5e6a89ccf752f355a8e80e92eea4533dd4bcd56cb875609d48e951c9939a19dc377859d111a643431186252392425c2bc96cb339d69660a5822d09aa4e4c44695aaa69b271430e96c913894ba66138c232d494f0eb848f752f355efe4e497bf17a640ac98893c317a640ac98894c125d25efc5e9902b262227249a69a5913961354c6e89c5240a5ca4b848c2725f250f49148c2d02a25a8a974cc19184a4bd497c99411eea51829e1cb63203a5184b848c2725f26504b528c19184660fc9e1822d16c640749b089cb09aa5e14bff53c3a0564c445b1901d28c25c2497c8c27328230649e18b63203a51848159311184e5c2497c96a518462f949749138a7875ca44e6583f985a4834b4e56a3832a12e4ba990412d45620ecc49882b4b35efc4e689a70dde19dc2ce9a590e0a60fc31293c3212e15e4b6599cea78727342ce89a70cee4f0c40790b8b4b319dc77d86230bca5652d2bc9a734ab1bbc33b859d2759) (q (ReplayFast.packedGroup 6 0x4da64e5814b23dd5e6e7e0979aabdf1cdc464541b9316506a967d53b0c0a192c93956eba702481cb7592aead0f3b6c69b513fa926497a90ed09712ea5c729cbcf912a6e4e5c037836126414c8e11e96770451492e34089a72ac55f3690698d4aacf1914ab34eebb0165ce288dc40f1b5d521e1579486ae531ecc3e197289fb30eac0368fd8ab83623ca9358379aa60e8c6aa501199d24042bf6d7ed306d695e7c389d8b3073c7c78d8632b40f3ee4a7c5011ae124042c68d0972e3958b699294fcb4b32f4c80e97ed34b24b8ccf099df1f4e58b47ca599993961f0c3df845d33326342d2cd7ed33ba5462c08d20f30c547be4e583db23dd4f0e878953b0f824f0ab94cd0d19ea618a955c9cd096e0f6c955500b8bde5b5ace0c9cd1142670290cd2191b8e402a98ed31d0a5543560c690d49fb309ec24e834aaa2b0ed4a8a5565a6c2315a90bd33d10cd4cfe3ba933eacf320044b99678ab232284ac859a98ff6259aa1fcc2d0cfa50faa93d86129aa563a89bd1372efd5b16b629526aaab2214a9a55dd922e5b04a3595dd1f2d509603b9424accb270c8f4927f25223f24b3257ff9392114cbff52678082499a72bd83f18326502a50cce929414586a9d9160b2bb51ac7cb852534695c9645c88bb252945b6192916ca6ab228c46052b7a31625d495b5a15834e54728eacceb23a95606d1794f29d53272477f8ef9212e3aa44e38efd25a256044e150bf931642fab62d6c534295de61939778b46f68dc4e35a2991121674b10c7052dc53a760c592c69d433a8474e5435814a50d28cbc2271422088abafc4552ebd4cfe397933ea39736ec4848dbcae235c448e589c7241e27227ebcfd7232e5882a9fc0e724894cde9129541b0ca43d2c92d51921e94046c30958f2f7a33faa7ed94b1f2146268c4845d29fa108c80884d5139a085c1008a1109b24d843459925138a1674aa0906f022a071cb5c5925b24a5a328c4d01129fa085c50893612312271c99b99252445462680894fd09aa273410b820109b24d848c4953f138668a49aa553faa7e270a8c4d683324a4624bac978b138940464e194fd042e40449b082b11eb6080425697252da60a147d3859d09aa273426884d309b24604cb0807724220764cae8285056238fc2ce845d30d6011cca5944929965a7c4e3595d938a1c1c30e995d2a76011472b904f2aaa51accd49a2d242e01dc22694b324f9485e90b9564b2bb0ac426884d309b257dc4e399a9244e2234a659731089a657290bd21732b940467cc94fd09aa27341078a1109b21a0480899cf1fb253f426a972913993f664e2845d008e3f64302898b0e0a42e49a385790d2e1ae2808d4fd09aa27341078a111f32204483190972e52271422e804720223f62a7ed4fd302206844e697293022067c0ce922d0422271422e9116b02353f4c08936134b2681c1ea998334ae2712d03d9252d196966a7e981126c2270c7218e3f34b25ca44e254fda6c2061c4e1822d29fa4d844e1822d3022269c0c387fb340e21bcae084ad22363bac2ce963d1eb65f344e19811134e1fecd03886f2b8212b40c3822d26c25e144e2859d24964c8c913888f110658f490e8735227e245c450897300ee40d446457cd84520544be69686a9fb5a0c256992500ee637c8c0951d24225f1c11481d9245a54fc12091171eb61134b689075296609e4a7e57cd87a212e4be6511b93864d841169785138a180cc0889c3045a4d84bc289c5340e1fec43795c1050a16744d3963d223666a47d3861d0e066014967511b934e446caf7521d8ff621bcae089c50c3a269c38882092252167490e93692f7257bad03c9c7087e0a9cc0887fb1386402411689a7030e4d842ce84ad340e40ec8f9827704e23bacaea8f5b00664cf41d383b31ffa454c9118f912a3a41bc7438229037e458ab91c9c705f65c8a8a9c9c3045a061c035915324223984bdb95e0a0ef47d4a8d5925810e0c9cc9253c3850a5cc2bcdd14d28d23e4aacbd5970dde087ad1ec71124395ee64e2861d1dfe17fc8288691254e18b4bdc4f5b82a652da9e5d8152f31650e158912cabdb0684af659d58792114c15399d49d6f272417e9423876a491a8c7d93f1f29454e4e1822d22a564263599909285d659e7ca803332cd60464e6818d2f213dd67ba9811231e5bfc9a05a59aa3e08b49c953538b9a1702957d18b12ea4642c6dc7372f59450e8a189c4a8c360dcbbf94c3342744dc7644e95938a01241218e94a5b72f4c80e5143871e0e2c8a157e797a640c290bc9c9050a635ac41d1f3080210140d9570b939248b4b85559192e61fecac85109939a12dc0ca9108a2c301248b05a2bb456271acfed5af23c959fead796f6a75f22844e696351395691e4449900a5d3273425b9108afff0a3c1de918cac1b6574187916aaaf3605472d595db2ba55e28c6c9c9245a46347c856c9a68243d27f5c73b10de4a528a8d6b723da41c4094803d20e94a1636692849d9330b487a570d8bda5c32bbbc8fb0cd25ddac4dcfe7328d407680e9811231e5bfcc3252fbad464812b82d0132e095efe81699e925ea60fcbdf5911b2222722ac7cd1b2b1d5ce668d9738a76b346c9da5693ad264beab84d6931a095a46b4892faa9435a446825037989a40daa61cc4d2985679ecf38c24b13b679c61354c1b3ce5302988d311184967a69888c26a05b) (ReplayFast.packedGroup 6 0x512ca0651ef9396052c8f751459f924932883c39d073e275ac82c49d32096806ccf9a00a0172f4c80e586fa5d63f2a979cda325e54c5667a89c9260262fcb48581d938e337cc0e5407a80e4c529cad4071b695726ae49314a5e757246da53099a964c22816d02d25e55306a6092f2a027404c97952f5a05a4bd2ae7d4c125e94eee80992f4a63337bc98c51139bde444a975cdef25d55bee6f893189f1737c4889560d9be24baa7bec85d1efa217a919c079246539f64d389ccae5b187cb9654399c9a50e273bce771cf639f2b7ac43f2de948c61249230b42368444e450eda1da58327c7cf8f1f161fb4363914922e569264039a48a53f3bf494f4eff9dfe5beac20c4d13081435686a89cc9eb70ac47ad57778bda5ddaa72d4e513956756cea89caa6df06649b754e7a5c6539acf9c68533e54d6e152935ab29738fcca55a278b4a689aacacefb2b294eae7e393aaab835704b8e52e39eea4b8abebceff1dee42caa05d40b1f2157be9b595ef1f2d50068829306a087271c66f9042a84f509ca005025914e4452c0ecce9303a34da925c91b24c165de5a992dea43b0eacbb75999b332272c90e83db139a229c4ba9976a43b48744e589cd333261441e88a3f24960f941f388a7204a167438289c322f25f5cccc89cb07ca0f9c8bc83d10be21bbc0a58a3f2496229cc3594dd29fa4c9419881a72bae4a0c036955b0b0217149dd918b2b9e4ababebc9c9111a5f5caab9617345a16fc8348581272a3cac192986f231606548059107139a0f941f391790e0a0f442f88677147e229c19283ab228a462c4c099ad2bb20654941919122ee414c4ca80313062494c7b891a6b0df17c4b6b9144a34f5d0c46151458be21bbc4e691452b26469cad7986f2bea209c9cb57d787ca5f5aae7c3612b755f5ebeb91e32b9d4096ccc89cb139a0f4451f88a7138e245c81289cd138e66644e583d1147e492c4e18705114e245cb7589cb08ba66641e896f9114e245c90383e507ce45e42f886ef0cee052c12192ff077a0124c1a82b101d663142c080891f924dd4a449a3527e219cc83856ebadd61674d138705122e17c42929a351e52554444788832b8a245c2f886ef1e4a14943739a351e5219b48aa94ad1ffa25ec74656eb832a5baa812c9c9204a1ddc44681a134225bae4e683252dd61284883583587ce0f9497f8043064a45e451f814b08ba0ac4c6280c31f92031405f9835291211e474a9962a017418480597ef255e26547a5500ba6d6402c8305999a43a6664c4b503f93924a34540903ea43b269c377990d0c4a4872c50c88d31414c76ba19264b33366644e54f0d9f3214ecc838f90aacf10e42279264aa8714949c65841887a12a47b0c3af1ec1416e8f1905aaba75e74ae989c730822722b16c4a713ad3f963a787d31fc94b969f892e4a2bb4cf485654b5ac7e472c7f494b4b0c7337c4e389c919ea47fcc315a458b026912cccc9ab09aa66629f4c9c710de4fa2812c9170be227244e586770e0a1354aad888d2d9e1ddcae2924b20d240943ec87d720c24e04bbb897b22b96496c9292dca08733a4c0e4f77876e6452ae2c99f2b89504e8bb91eab27717e4c9d5231897a48c2bbbc5fb2eed4f8613792d6ae575154ba5972ab267601c8105729a91e692ab8eccf51392623cb8e4edf8e0a62829fcd55b2e2162b66758cff31594f0662186cd18814bf672a8e531fad69667808f032e2157367848f0b2e21586e7258e4d1fad5c76c3098bf2021492e92589cd134e66664e6898b33814da648b98ef0556271ac68d1152f4a445c45392069fd73fac4e3572bae56519ad00cfd934014876c28921ca497065492557af9a62442cbd74f1ba67a2182ae2c8732b893c867908f1b249d52d66dd8dbd2c7e52d44849476abf70c9483a95b0a6a34d444e15983a7323e5a925d24b33f627249af853b2fea61447c955cfa2ee0f9c050806b2b9d492e4e5924b1e3e3c6c37785f1330654247e394dd0a6a2722925d24b139657ec4e158e9b3be60b2925d851241a2d4c9778bd31eea67a4c1f8c2d2496442c1928d4331d263446e389cb1386271c1d58d312d02338429d85412ab6052c5f2936b26d24d04ccc971d1be243f46d0961b114e0f9cae68b6334b230d497e98d5220a4c149e090531ac63e6cb228f9327f21d54b2c8edf1aba5ca46a553c1864a272c87e90d3114e4dac19289cb132a11d425a9431223a47d49e086052f4a10ec220993327c256bcbea561b8942586a925d24b13964354c7498d10be2271c4c98677110a272c29d857f2ab61c140a5984926d64da4c18999928263ddc7b99743087e5d1c9f088a7208563a6c6889cb138e270ca9d89c908ba667cc7488a707ca0c94b1689cb1392117415395e12ab6052c9b5925f278e0adc8c592af2b520d741ad97a0ab9b5f5cae658e99392272c4e398e91396271c4e482a708ba17c4377935d31de550cab38f0d263a40127bbc70513925b3c33b89cb0eb2264c2bf984930625e2441b8f77227e45c4d1c93ff133e664289fd13f26b939867b99788b1a3272cc6895fb1385634637789170be26144cc190ff064a634445383d12dd55c764ba971d0a76556c84b936b223d634682198d1064a128491a5153896212427fed37d2b8a43cacc8c91f33215baeaad86770e0a5baaaead4770b8155065e994552a815ee64d3909710bd))) (q (ReplayFast.packedGroup 6 0x44fec0a97052629539e5e994e69f130f6c25b83252a8a3e228bec32d22f9446688c8f92a20f441c1a45327939646f4aa29326a3c314e48f0513387ba4f9a993c2a708a60ef4a8e941d24be591c7c88045264e0af48995151a2a22712802c99325d943ee9b590fa9e97607ccbc50cb938a0e241c696b7219559864e688a12cc13ff66a1910b2819569e4e2870326e2569a7bfd1f508ba62c28a4c5332bcd5ebe6a197aea23317f488c54ad939a52b491e5559aab227327c7c9cd1142676280dcd0b1a1a406c7c791491efe2762a56ca8d247145561478e64a63f4c7c4e64f259e8a419a9a6c9cd12ea4d32972cf090cfa4b92a38c603124e196ac81c2453205405e33e898b202e51c27f7c9930c061c0c7f751319a86442c89852e58c061c3497250bd8b6a42f2d0bd5c52cb1454e24a9152a6634cc4d0b55c5a21661528d4c7372b6554a6ad59784a88b1b34a2252ed91f64bb2bc1d1f508ba5e0a80fd501203d4cae5e98cdf138e4caca7c99df28aa62bab3ecc1917a630b4818967d2a515cd69f6973523513ca65a88b632fcd41c608a81912511576ebbc9a4a9e1b07140e696b8a4d70604935580d897e061c11e813103ba6032a30c36f2125408660c8bd31eea3084a73902128c1631e0239428aeab59ecbaa814b13955186bbf950118325184bbf901fa8665caaa08c9cb08ba052ca0853f3832e4f22aecd5d92cb14ac6a9d92b09cf739ec7ca5a019df61a3485c5411a45a445a86ec9c50e1a180c854853328f565668de968ca35318747e390e4a1c715d487155a3832e0634ad158d19eb63e52a0dd6c925b94fc667b9798b11b1a34c465847b0c2549c97e961b22575584bbf56c997c65b244e2543ba8d22722c39c9c530b61c0c9d7935f30e650eac02cfc13009684ec6a9a13206d569e83c96dcad932f4c91296c8b15b62b469b58ab938a14dc30192a91dde3f1cc554eef938a249cb24c603215151f64e2892728f950760a899f8b06b0cac196951caab32284aac53959b4a4e529b7d1692b915a8634790b333af1d54831907d924e42faa34c9c50c06249c2a0870d215160c6831947aac1f4bbc90250cba7de432aa3cc073071e0d42a13c9c91122509a8f1c2792a595ec618097b0a0874bac72e58adb15a410ad08d863281966560ad91eaa3df4e147ca57638e1a629acccd9991396052c26a976323de271ccca845d34225be4bfa886f07a2445ca83915f2ba60abcba191e32bd61c44a3c898b0cfa1fecb079831138e21bc39a9469252a479482d907d1fb960c69ec9830a8f3272c8f789c734225e4cb7c5a11b332272c26a819534220f941f39179045a4ae2d08d9991396052c26a81952bd61c44bb19a110cfa4ddc8f789c7332a4f348af82af2e8651e4ceb85f111423e84b5095af09425b0c9b792cca8f3272c0a584d522be08e412283252ace1274c209479306a5074a598fbd335a0ed41fd834f00da6884b2492891dde569c0af81572256611aa0ec325139613540a59567093a6104bea5a11b332272c0a584d5032a665422e9a113332272c0a584d5332a0654157941d07ce5b0ad08d8e7279e0f94b61541d864a5f02ccad1ef138e272c26a99952df20f44ae999991396052c26a81952bd61c448f789c7332a2724bb1941d0cfa51c49bb888d10de6842a0ec9cb23de271ccca97932df16846d08941cb32b27248f789c73332272cbb184d5029666543bb888d34220654af5871127e2262c33e941b31a260c29f8c9cb09aa06549f858d1a3ea6342ccac9c923de271cccc89cb2ec613540a59171032a57ac3889995131619f4a38937723522234d08989920d2247c29d99593332272c0a584d52bd61c4483691ef138e3ec4bb1867d131608e4122832507a21274c2094792ace43747de94b32faa3eac86795af282201e435a997b0c024b42ccac9cb09aa06549f85959922e675ac1ac9cb07a243729f8d3f107ca0f9c8bc9834a7e30c94be089cab24f0d8c6a151efb332272c26a91ef32960a9c9e691770152649a8f7d9991396052c26a81952bd61c448f7976327e2262c33e947126ee65644bc999513960aac8b893f13332052c26a81952bd61c44bb1867d26ee51c412191ef340247d4ccf96c2b32b667445099a9332a0f941f396c2b32b266cccc89cb029657ac38889c920da223412199852a266654d00885b1f99680645089c913162234ccc982b286214d41169069257216847785959b332272c0a584d5032a57ac388976327e219f49bb9471047209141219959064a272c26a9a01093a09ecc20844f2fa96566cac89cb1d52262c4e484d523de4fcc4e58a2b05560ab426a814b23ea407cccf917722f23e6c7da98c71e194fce450917113162724446982b286214d483493f31de216042d094992582576acacd95907ca0f9c8bc822d2571656645083ab064a6614cac95af28494fc6ccc89cb029613540ca93f107ca0f9cb614fa9939610ec7d453f193960c94be056e391125b8a82ac8890fea415286dc46721b560d6ccc94f69e1b2234a4c8f0d1f253f3647b88f52baa3f32cdcd6b7337241d286dc24521b55bae7de94b306a1423e052908ea72f526485655f5a2f23d6a7f4cfe91f2d469e5e98f74abab15ccaea54b58dfe1c3c4ec51cba932489abb1c1a12ec558feb1f91cb296a276437f912eaa63166ca9859a19122166c29d99a0abb3) (q (ReplayFast.packedGroup 6 0x12e419289cb09aa57b482489c7255e245c2f896f70e5e69ec8778ffb2f16262cb899570b4f743544e554c1a2163684bed9a64b21b5c849f69948b11702944e684d5312e01dc0ca988ab2f3547410f57cdaf9a19f47fd89c7333227144c589751142259c408880f32f15f36ccc89c51ff65f34377861d32195f36ccc89c5244a2f8c5e9902b26da30b44e393412676483462b977f313a395cbe689cd064a272c26a8cdf29824be48858d431ac645a4d3d8195139969ee87e91011b425be46d79a7ab43b68744e556bb911a5aeaaf7c9cd09420654c3352f1939636bc8b492f0afdf531cc469498b4f734c4d3d55d998ae5762d0bd1d52d0e6644d0b4ffbb33227147fd865d2fdd3fee7fd89c72bde25d49fc85f133324adc4e259f3b3e665e27fdc9cb138e57bc9fc8ffb33322714b3d99f32c163d2ad0ec45334394ddeb489a64a7f34fe4af789751ff6272c4e389170be253bc9a69999138a198429293252cf6068419284b926ee02ac8bb84a109214fe64e58ffb2bda4d32af7cffb21aa272ac9cc52532713fee7fd95ef3332271433e86bf269a251c2b99612a56f67ccd4655efabde3feab8ac453051e5c52a2fc70d28bd57be4ba89a113362a244e389170be259ecccc89c5114257bc29292b727f24d344e599433332271c4c588a121014fe68929a8ca56f271c4e4877720c24e0c42492129ff73fecccc94d113894dde48b85f1291218e47e39596abb36a64bbf4ffbb332271438689c72f1627347fd83251a6257646a189cb2cf6358c3019377256e36bc88599991b424fe295bc9170be227141ed92b7275e636c9c096d728d614cc4679214a6ef1c342f893772ec2514c451952ea7f351a467b916917c6483461694c1138a489466f8bd320564814c5c93411cae4cecbe692f92f325a44c79920d13964bc4d3d940d2efe61849fc8c569ff75764b7c89c6abb35e4c4e55a95ad4a350c9459a952c365762d0bda173529582e0c3822d23125a0c992951d2bd65b0c1ea960ab0ff0c14c8a5761aec24ddc4ca987ea19b271437e90cca517350c77598c3352a3ff4b2c5a7bad2269eab9cd7391dd64a2abeecd4322165f72b05d071022a06fcb055835b06a087aa43c9cd02a6054481e94871ff5405e5f189c517a648949a090f4a1032714840867d202e449497297e721ba4c2ccbc914d0d761b04c9689210c7e191ca5389d91f2e174494b505b82a6054497f5943ad06650c82d5a99a5f62f8c4e28bd3244a619499d530b938a43bc8a6867d0e1a65e4bf39a2326156a5eb2c9a959396591482159b18b4266c2b04c5a12c116a4ea9598e8b523395c9e5508ba116272ab75c0772faa129cb755a8faefe6992d46c9172e425e2ca4e554196c62f4cc32954131d169966a189cb31e64044d325a8b9d6e64d2d44d1d51db53d2e4e48777111a3d2abfcc7fb2ff16a1e8b8885cb50b0bac1749044b33366649a657e78e1a53d2c74cb6321ea63a4bf350a1938e245c850852528e94b7e67a89c92b9e679c6b1910b1a86272c4e38cdf23fe4bbc817930126da63ccca09645302a410cc3192dea52f149494b5a83a0225dfc7ba93eab5035264c8d5a7fa9324432d3ed9912c8a5f94d0b9042b4bf33d4c5697eb2b8a6644d2f5a7bb1e64044945570f91f65c3ad3cd1692085697eb229a5eb4ef0f44b2e5111aa3a4442821d7ab2b92410ad30d10b1a863bac7fe96591f7e5f94d305a75a2d269a2d39cdaf33aa3682d38d395262d69be4e695112a1969b63989598b4d75f94c92d2fd2b9a54e4c92566f939a4d7cb375a69a5e64c5ad32d64534c9697e9899a5ea01b44146a3940d2c8a440c806986fa5e661bad33d77f311d69969898ffd34bf4c64b2c9a5f1cb969866a3910334c659ecc135317a80e410e8ec9113208561be8b4986eb04f609c98b931934c24302875c98721d561bea03986eb4c7609c98b93191f966986975916923b1697ec0492eab0df4c648ec986ea0535dfc8149136ac8f0f9c8bb9647008a49d415e95e0b1c7272401f98e2b00b58c4c028f92b4bb229c45093d4a87b4944af355a7a6be569a945d40d25e1695e7af9a56b0135eac8ec5889a1e26222ae7d9e72b9d62e68d3989c9d934b6cc4e5137afda44dc76494c2aa734bf4b0d9560af6f26544c590d2a113350c8859089241e4c12905d40d2b8a482cbdb577d910e5df2844ccf513925ce498298bfb17e515a9d6ccf513925fac9d652e3aefe5c72cf4d2ef201667a45e992e2a76b0d146985147a28e2712b43d1d52d0d4fd61eb832f27e95d461f8840324695a96b529751276962b667a98aca75b3bacc5f8edaaf6f34c4bf25991a2165a92978d6591f7e4c4cb7d92f11cb94c26bf69a12a23358c488c52f1af564764b0652ab864a4aaa96fcffd2cb1406680c92df19d64bc280dda592b9a406a972cf0125c941567828f0b20a968064e68ef73401675e77c8efd33ad444e6e091129f1737047c551d99b824762b84cceb2e115bee6e396faa633371c98c51d19b8e4742c61d8c326114ed69da9308a20b44149845305b1864c12b9cd3b526094c1ec619306ad4b4ed498352e3a5c65a9276dcedb2e714ffe76d8d38b017602c69c59dbb3b6270a958c71102ca4ac2cdcd9b913893fbe33b8feea8733954a1c578388a65e0aa0ed41d139554c63be9530aacf559c4e54eff9df63bfad1cd2f72629) (ReplayFast.packedGroup 6 0x39bc93d5889aaa262242e24ee3938e3384907913926015636a14958d1f21436e86d8ee324415496a92830723893976bf595f325166a546858d31347e685aaebc0a52bad3fee80e89c517c648947fd51d1a5765fe41d8952ca0873a8c95f50239b42408c8214ec796a654aa849d0931cca3b1ac67d781138d65ce98899412d3a65cc9b658d99caa3944c6c98ceb5335bc493c57d39f265264be95641aa0a513ca1496411f294b96bf297dcafeb485c93e540ba852502ac1fce9f03615d9e07983a501b14f8611687772ff25b64b4a515d875645744e356d98eee1fec4379876b51f442c4e58c5729ae6054616969127d66a3a9bbd021302a4ddac82d67b134e4d8a7dac18729ad55fe4e389170eee5c84386978b26e2425c9a18f932afe1cbc3d89344a2db2d8c60c91372efe54acc87d3c1321d60ce9e094332fbe4184292866130655f1e0c897c6b42b2d4cb3e501f9832635480f9a12a6133064b51931125f665045f189c517a64894c329308a7eb4b74b4397dca41b3dd49f59887183140b681692f5241a3064988525380e203b494d55edae3a40441538cdeb13b1c443819196aa0701dc11984ab036d4306c3097e521814d36388823f29e94306cc895c5218165e63fa98f8abe75facaf954d5ab825ef4c3055f39dd657cc76d57aba81a5964bd591d92c1a3f2c7c593132c8a6644a6a98c2a66f2f8c99b89c4b183272c8f5925f055a45dabbec9a52ef94306b22965926265eacb7d91d92c1a3f2e7e5967b2181455e9bd9156aad308ecab44fe9afd66956b4395f32fc9417682e89c6b33350a4aa35619922e51d2d3bda771395621ec439619134e6664d2a89c4a8ef51dc7f4561998ae5864c4398c11ac666644e59979269a1354a81989d13964d34af69252b13b627419289cb09aa0a9c1d5843f07a24fd49319a152a3a45b4054806d1f6a0d84c82589db13a5b649f09766b13b45a44ba8da117c62f4c81589c5244a4db4c4e983f302a4834616910b1a86272c2f884d5054e483c5b191252fea1c34a3492e535326a346988cf71cb65dfc67098f32022515cb228ffd2fca5964bee95c925e647648e88e5d243236fca238daf08a60f6c77698ef344653baa81d503333253444e25503aa06494ec438975269a0684b0c89cb0be21354cbc83ab064a4c949f095eb24a608dc12096f52b5e46c49e3822d07ce106cd2153c793965864c43897511420eac92993c711ee23d42f896f52b5e10ec2209743034213541539999138a6744b77915321d65eec4eb973724aa3eac7e4906b21494f860a9815127c25472929d8871142272c26a9619054e66644e2925f24c647d48bb90eb006257dcb9b82e124a5540e9a695ed13954cd6388820b03ee4cd42df597993926664a3455d7abae65e2c0fc9c9111a27142a0981f2a061d3ca4c8ef0ae6f5cdc397878f12ea17c4cf998db2e6e3ec4b6b965128d61e6cc009936af0f21bc8865229939602a40559228aab73f24a544ef1939241a4a3e8ef0a1d30cbc13890e8afeb25e433e97f50be2556c4e2870d2f0e17c44e2870d12f222843019a23208e5b32bc3c9cb054e67547bf9786aab7272c15389c52e42187c9f693430e62556ccea845323b5556e4c596f5275643728edcfc70c3e476ac1dc4d52ece5d4ca8e58879396621c4e683db09aa0c9425b90e6b10f272c86a9619310e66644e294d1307636848858d43241a556c61689cb20b6483c4e687072d02358c30e85f134465c3ca348f9719ee4c0476489cb054e2734aec96d9311645dc8fa95629d932d8c764983f2e72229c8268d3131e64bc47fe986135326354bcc920719c15ce64e689cb09aa625a903c917240d416eccc946913914b264e692c922ee068426a957b1c924f4aaecc0452bed558e9ad99d0b11766644e2860313964584afb988aa66f2f4c99b583b939a0c944e584d507a243f4108983aaaef27147cb946b2aed621ec4389caadb3069cb6c56f98aee1aba962c3312589615e0779856b10f621cb7c89cd07ca0f9c0d0917909aa4c94a8e822d043d5be6b0c96f919c244e4ab1920f33322734c4383db07a251a467b9301241a45a46d78da118ae358c4e28c2d2bb25864ab189cd310e0f941f3905aabb32d8ca688ec92bb2350cc1f945722166054bcc9738a0b7416cbe85563b33251a44e4585780660c04c2b565da2d24762c43c9cd09aa625ac1dc9cd09aa60ecc43965cadf35be4b0c9563139a06842f884d533322714a5c93253046229c1f283e72a3a47748bc95970f365222ab1d5ed13995be6b7c95632cd65864ab182a72df2273426a9999138a10fc1e894870c0641dc7ec965cafa35f4497f566bac320a9c4e684d52cd644b47c4566b9b4234c4b35910b333227149068c2d244a315c6b18be31a862f4c815920531724d0472b97bf26766054bbf969331e64bc4a0695c128d233dab35d99929a22712887c53321513f664e6827b09aa054c0a8903d1fb2443cb35899530b1558e4e4999928d15be6bc996f8a97b19949535487939a0f4426a948729796a56d4a9a5925153feec329136af9b1684af25619ac325f347fd867d2ac54a7eb4197fea39722248e5561993964354ccc89c529a25f32c1ac9cd09aa08b4be08195306941e64e289c9124e1ddc2ce854120f242b4a909619253e1e4cb6a504983aa074cad857cda69a66644e297cd0342)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x63ccc609a1125e13e1689793751f0a3cf41d590a0aa6b01dc7cc859d111a54d47c285791f264d7c9de94249f0b52449ba927d227a634ac24c88d0eb261242bf9a1911e25e249ba891f1f0a695acc0c3251396052ccc0917109aa27243bb89c71f522234ad5859d1cde12840ca91912ce2270c03b822d2d364574ba29349006206dc122953b01b23b5c9d0598193862724446859d10c24cf419299b32b5639bc250819500ee08b4a1299811cfd4c8e0a5932329d939fe1a7944f1cfe542a81bcb6325b64facb5193113282635481b96b3305a6a4ab6acfc9249d6a4e5b19a92a7cb4f94b6a5783afca64947f4519ba3365e0ca9e58cbb0a2167477e94cf300a2654c6590d8accf3f944e34f138a823c4a9a9c57326a54a169b5946b1f2e17e49424f1f8e221b7c83d4f21938a1984790904e9d0f17dc36686b4a2475fb480f4f479e8e448ab80c82d0d5d62fe7518ed71dca275ac8ec9cd131664729b3d367139967068d78c57338265bc4e58917139a2284c5f8f9d03221a2caac931f2e02488440789c30c4a148cd13964b045a5f1c0d9954f290217cc7439a350c8a3c7ca2296672a765594ae399632d8e4cf42d89a32accf54c44e458bf939a2044349923caf7b5e2cbc754c19b5e5302d0bc5a10b3a465ad44da89342d563ec30958f2f7a62fad4bcd431ffa442cc799a96b3f3114ccfc513fb28244fa9b3c98b26cd54464e689732a22599a93bc9cd0d16262c3fd89a729594b5ebca981ead7b5af47cc80a922f209bc96b89cd13165de47fb814b24ee64647cc977922f209bc05492d726b6229c4e6898b1fee052c93b83ab277e419c14482a7045a01dcbc594ff20ea4d941aa96a7094e12acb3d928732556466c8c8f992ef245e413780a925ae4d6c453845d029627344c583ab277e419c7fb8289054e4d8411680772d4e59ec7d4992b234a497c12284411f7a0d542539286b23311740a5828904de0a9c1d580772d625deca3c99dd20ea12acc8c80412f620eec21d90caad7b3e64054917904de4b5cb46954522d236bc6d09565241e621c60c80a516c65a8c98892fb3282605477b8ef92932271429c94c72e0a358cbc5946919c233dc72d96bc9fef0eac0cb8195032250a4bbc826f26b64efc4539066a4ef45e41379887183202945b196a32622503c4e585a1045a483c7cc8d6318ae01dcaa784ad3026368425584a733025de4aa2828926b636bc93b82a72a9e462c40388891fee5b848f0967b138a694c8d28fa908ba091475b89d6a4ef49dc94389c525f651a4bc599412e0a33dc670981526025af293bd887139608b403b99811316553c8c588a720ce0eac15384ab2f8a694cc95978b2cf6134c20d98b72d4e47cc93b96eb328a496ab5ed79917a64a2c7fd9456a50f11742d083ab054e08e4122820b29c24a1c1538fa8a50f275c943888d1d6d4a1e7de89d7076a4a1cb5e93a0b1c339bc60c80a516c65a8c98896b3045a01dc8bd8c2d2d3a4bd4a078c57302a4bdc08881bb03c639244e5814b3302262caa7918b095a3e640548eed1142419c6d785a107560a9c6b1845d3026368425584a731c259ec747992b1f522f4c1228fbd13ae617480e9945076a4a1ca1f96bd27425dfc5a98889111a5a4c8188cf725ba623c72e58e1a21639bc60c80a516c65a8c98896b3045a01dc8bd8c2d2d3a4bd4a078c57302a4bdc08881bb03c63a5c4e5814b3302262caa7918b095a3e640548eed1142419c6d782a71df2358c22e98131b4212acbe2923b2d4e201c69898e123da4b6c122820b287e5dfcb4998ef24be3ea416396eab1df3384d3258e19cde30645b196a326225acc616969d25ea503c62b981525ee272c1168f9922161a343478d6300ee553c25698131b4212ac2538e972f8a660429c978b19c25a44c708165232e02a47768daf34ca5dfca1f8bd3203963869f6870d07560a9ca4c845d029601dc0ba8239048a5384af0888d31c25f4c7e491fb24f210ec9d04eed829666dcb3a954729f9511ea078c2d1a62442c4e39447281e272c4e38c57185a621cb598c1916c65a8c988969d302a3e646b1910b045a01dccc0898b032e06440c991a9245660fc776820534ca39b46d74eed93961174bc591eca88f5e2c5f29219922e486274bce971d265ae2be2ce992f894866c438077045a553c2568d4331e6315cb598c1916c65a8c988969d302a40447fe8d632cb23efcae4998133be395498c8fcb29024bacc0391d925e65f74b4392dd21ea2d4ca9551a9832e462c833540f9142503a7bfd343102252b2a07c9c3134e262c345998b139647144e287031f4a01dcc43822d1e2e553cc8e8217030e06441088193101e2044916939d281e425caae8f992d1a464c4e396db1cda3dfc30191c72f4a68bc0f58f9726d646a40d84e6dacea6872a07c98b0bfa503c73659d99d2e3a4c0d8522b9d2648aa8c9c0772a9e3c5ca14970123265dea915ce6f1d2e48840d84e6fb10e270a8e2c9c30d16262cc438077134e08b4910954f238a272c15882af28514716345988700ee269c116898b2442553c8e2868b0e0a269c1168e6f307e553c4c5819504225a3c103819303225c04915880f10224e44cec95950c02503acecd9d91f323e44bbd89c732925e2ca9d90d0a81f17cca0751c5939611740a5821720494886450998a9cdf076c0c381b6b07f3a64c1f4e6b9cd6) (q (ReplayFast.packedGroup 6 0x48ec4e65a0db3c2677c83a89cd2b4a48ee4c5923aa3e7270c03b822d23e655341379640ab1327241de9588a6af4d5c4e4979333c201dccef84ad341a48944e291d3267a4b34b47903723914d5ec43822d00ee5f1c25699e133be41d4d0695a9064e48944e293572cf650429abd9e133be12b4966968eb41b6784c43807733be5e4cbc0822d2f8e12b45fb8bf52b5e09cc13c917928ce3e8cba78e3f02a6262c91289c52c7205fcd069455310e08b403b97c704e609e4a33974f1f4645e4ad799e133be5e0425690750eee41849a28fff267a570c948927d064a4d5c72c968f07da59eccc25a0d939245cc158845d14720fb474781b1341a3fc419493a92966134ca085a0d87da6834ce1517382a6515491289c51392117415880472bc245cc1169879321629fc9a258799392054c9129455138a11740239657321657847e49878ae9f45e4bbc940aad1f5e0425699e133be41d44e6968f2e9e0ca4cb0961913960f242299887045a01dcbe3968322f212b4cf099df20ea5ebab0cd5c328ce27247d187772e965154b0c574f939a262cc4384ad00ee08b4a5681970d1a1a3cba7914d080a52bc8e9568fad1e2734450898b310e5e0411680772f8e12b4cf099df20ea2fdc194880f32c2570cad494672b5e09cc20291793386502c0cb8f991f1e245ca8c8ee10c0218ac7ee924ead1f2734450898b045a52b4b70968f34021a3c9c5914d080a4742bd7c32932c256a4a3383fd28160ac4a8d58fb939a262ca56868d0d1e63ea84dcd311396358c4e689c93166426c99897af34e147268e4910cb32339bc81091d518325a8c98892db32826054b848edb2e0a5a4ccc88d312d0e5714b2c8fbf1396052cd448daf2cea1154c3791eb26624cacc5954c39cde30645b192db27d65504a615899b03e27244e689c71342029444687772ed601dc4e5898b029656bcc4c88a113996266833819728fa4b7c1398fcd2b254b7e4e480a51cde08b48bc97c71f9a564a9f3ce5924f9607e4e689c313922a244e590371cde64144e3910d267a3d0c5468969231621b4bc38d3100ee1ddcb3d89a71316223462b89a113363064055981f28525a241398eaf2c764f3c9f38da123ea4b7c976857331314b7e4e4963f2ec627145f284551b5e4b7ac0fc9cd1386272454489cb206e64144e3910d267a3d0cad7888d2cf608b44d0899b029651f49c58405045a27349c585f3151a27244e389171f9a230aa73d4f72a0a50a281bc9cd2cf6269c4e1822d278a262cc828c57151226844cd814b0b42216ca01884f0b36165ca8782211ac606449a19067231625cc03b91e92a0a0eaca149779337547a64e6898b0b36165c9a1906712e634c45a98e6f0296270c2d096e516c65a8c616902d1392223460c8cf5138e337c8ff902f260247a42a085a90b562f945bc96c70d5a3d34d49903729ce468ca6197992e4a515c6d091590c022394c4051e9939a27244e3898b234241a483091a30bf61ad2c15c9cd138608b44c589c90a6a2234aa88f2b0ba660ac0cb819123d2270c4e49069139a1ddc4e388a1303d47a68bc807723d24a4488689c6b057270c4e4888d0a6a554479589cd1316052ca7b947d292215e4c1590692f2a1ddcbeb88ab303e271ac15c9c9111a45e47ce979520d1607e833918b12e601dc191977aa26b5b04abb597b9f8e187410f578398325e0a798c8892fc5599ec26939c9f0f468c9db4f83a9865dfcc879030aa4338fc72398a8a2b33bac6d7916934f94ab62d0859d043d555e2d086e9043d68b6153994b22ee4f32836d06d138566768fa91eaa0db272c75498dd28d22722754c9cb2c6a50eaa58c88d296150ee4e1822d032a50ec4e4888d13961354754906d029654a44c5947d333a68b429d90b3296166764e584d513860654836814b13922234a3e943b1142262c976999d1d524daca1894f31f2e447c8fa8923123e1814a4c95570a761eec95690b31f26425c8ac95210af22194a7b899b2d8e44bc7c180ab1ebe45dc4ec91eb1f0e599aaabc9c9111a555c2dd90690af21f4c7c989c71f32504aa58d4b11e6265eaa3ec7110e0a57aa836d99d2876272c75489c3032a13544e2906d2b5651f2d16c88d345a3ccc2d0821ea8fb27244e289270a822284446947d226a5264c0f8f3322e21ddc9b58f97138e1d3cc159a77207e24dc7b89592a0db27247e396e8b33b2724cce9468ab571c4438395eab33b270c0ca89cb09aa500c4e485351e0a3c0c4e1822d111a5544b788f2b20d21ddc4e3999d2b5601dc8f4599d939222348349171139613543bb89c7333a052c4e18195287653dcaf580ab0e2245dc8369557339a544c7ce911f251a3e448208fcd0bce3f8494c896d2cfd500e2d0859d29ed54a61169529280562867cc935f032a052c44684d52d8645e4b7296313142271c3bb973f3366180437385e724b962867cc95f72a766144c50543ba87666040ca89cb0296135419293d507ca0f9cb6189c2b30312844e584d533020c94c1189cb09aa39bc25081952ce23e649ea88a723222654af790fd134a1b7c4cf86e50db6272444695ab0b3a30645b196a326224b6cca092f5029630b47e692ed27d64474300910b3092350c4e196bf00ee08b42f981b72a6a212c42b8f85114e272488e86011f8234c46d089cb09aa358c79786a11f26310c7b1875531aa230ca499a392e86) (ReplayFast.packedGroup 6 0x621cc1393171b5e4bcc116807708a6368425697c707925a0c8bc97af31f55c7ed3889c333de34c4d0689c719be0ec41d783a52c722fdc5fa817f2b12275c73796eb2dfe3064ae799e7323a2d8c96d994125f22f4cc32822d00ee578c61693eb203e5a44729972b286619ac5a998e9307a5284caa9403032e0654b8f57adad7e0f9c800595584f2368497e8d63215a218467b995528ae12cc2579158ab1309144e199ef341a271c1d8814b045a134ca45845b215a2724c8189cd32565c7aa45c5a10b3a0882b8fda0d138e270ccf794af139a245c4c58811101e0ec45fb9a5d24424904ad6896d12d256bc779924d346618ac300971eb23b69c44e199ef075e68344e383b1045a052c5fb8bf502fe58e4c6e8243014a64744e6948b22e21ddc4e482852b11522ea57948b1022203c4e384a72b5a56bc48b91e5249a42cc84b93430c563b82a45d4b309a608a4a4594290b3a61447cc97b8b23b63744e680a5064609b49c296eb2316134ca4588a126cd67becf09a7133be41d44e180771d062734cf781971316456acf7d9ef1b5e39bcd3889c300ee6784cef90751d062734c8e9a0d19be08b46988c1933ce573c5e997ad341a337c7378c192b9e6784ba5963917ee2fd40bf922534e2270ccef9075138e6474bbc832322f2535cbef99e7185a5a7497c99ef065201dc7418daf029619acc16955918ae423cc0a8b632d224b6c9f5977f29426852bd6c34f06a2433c8c595af1b425eb4bed88a1328e5464a19826d22f25a7c0a59367211d5a7e5b192db32824be4b4f823d185a5b849b38807206d5a7e9b39196a9af39bc03b822d029608f48c094d72726134426989d72d3e03dcb19569f8b3a5a7c878888d294665b4acd59efb4e2270c03b99e133be41d474189cd131667bc0cb915ab3df69c44e1807733c2677c83a8e83139a262cc8e9a0d138e08b45fa8bf70cea534c48b88a133de5a3ca40951922b61a34347914d2aa60ca4bbc92a32d2e3e64439886d12d26204779963b296a238c91f5553939a22844e3891713160d44b7995af04da5b84aa9959322f247944679197108a4df4388923ea2b73a0c4e69221232a0d3a81bccdf18ae6054d418d63206d68566b19a0d19be271c4e19a711a6239bcb7f97db2d1e3684d0a9a88b3df27343459367232a5bcac8ece6f032264746d793890be669c4ade89c3045a01dcbe388a133de0ca4d0689c7122e3e74cf099df20ea3a0c4c596e122b625b44b48f430d1e56bc8a688c31de6236442e859b310164767379a712b7a270c11680772f8e2284cf78d6306526784d0689c70322245ca40994728665f6c6d08f9d33be41d47418cdf1a62052c60c99e72b9e262cb70991d22b667044b689691e86423c347902f2b5e2d8c8a68ef325b62174ca085a10b3655b4d4759efb3c239bc4e1822d34e201dcd0689c703225f1c48b95bd2902651ca1999ef2fb6390472299df20ea3a0c8908d3102963064cf395cf17a60d44b7995af33d239bc11680772f8e368466f89c7183204b4097898b185a36bc6b196e12d3a670440392f9302a3fc2cf4d23b114e59d46d789c71cde08b403b97c71b42064466f814b1832573c4c596e126ce6704403908f205e2d4c5b18d6333d24dda7f8da83206f5a44d4b523bb3564a22741c4a1064a0d3aadec191139a135425083e7064a48d2d06d9e134e2677c83a89c300ee0eacbc09321139a683472995192b7a683474189c934e2270c03b99e133be41d499083ab331a48ec19489cd1f3a262ca56868f111a561c2d0859b268640da91dd74f22f25412aded5bd06a256bcbd65a0db4e2270c03b99e133be41d499089cd0756519cbb7827506523d0c4e688a12d2d3a0ed3889c300ee6784cef9075264227341d5998d045a652ca148e83341a5de491d82a708ba6784cef90751cde2fdc5fa817f2c720ccc13a81b70366519c7f88e811d164f34a8d84d109a654548c2523b9e862734450923ab41b69c44e18e8300ee6784cef9075264227344509a0c9d076784cef907500ee0eac99089cd2f020ca474195bd33ba56bca8c97ad91425eb2845c14b304e4c5c6d792f308aa422c6d05a71938669c419289cd131646bad38c14b34e259b491c84d533da48e45fa987d282567b64e399ed2f3a5fe2b36c9cd09aa0654b3683e507ce5b0cc3589c920da6144cd991c19f365e52a09c19509aa052caf594f702b602ac0549412a47325cc3fd96e09f1f262c7c74ef397ee2fd44478ef2b4e3462cd388197032a27343fd9238b4e369c4c35918b23821feccd685a129ee1354b4b85970b36418acd6c14b08ba47043fd963d335a462cb0c5a71939269c499589cd0b3a41b47cd9851323569c64e4918b34e227343fd99cf0b2e166c8319696b39f052c4468fd322e22fd48c599cf09aa62eccd6532b845a052c5fa932b09aa11eccfb9994a6571fec8c5932ab32b5d5c4e3999504514cae3459239931648e2d38c4d529ee4746054906cb39f1fec3bf87812166673a7eec45d02961354c73911507ca5b0a847c22d211d3e3e8599238ac331fecb7059ad89aa11ec88a51c18942273276bce6f09420654ba58bf717ea05fcb1c99df33c208b4b5f917930be40049c9969b1dae046c12291c131a652cccd681f29d130ed47445879830e4c8a91ed23d323a543a81bc9c3075639bc03b822d1ca648ec8c59640a477))) (q (ReplayFast.packedGroup 6 0x2fd433599df138660b4cf0974b2fbe30b4c3c8cdf138e621cd38967b2dfe358c5a9967d332139ced38967b1ce541c64e19a712cf608b40a599e317ea41c4c54996902b6574c0a59071138669c4b3d98a934e259ec4e18195139a262c0cb814b20e265a41228bf502b6678c5fb86752e9619ac0bf963930f2271ca089265222a2724ba1843d22e23ab475a899b13422234b75886f258646aaae9c21f2ba65e44c3c89c7138669c4b3d8a89282244544e48ead1d6a4f847b39876a5874b0c2b996c6b2d3270cd38967b045a052ccf19879138e08941108195139a522ca0889c92db2472499e82732a5941c64e19a712cf62fd40c8907102ae57aac3cd8791386272ccb496ff310e3064cf3822d34e259eccf08bf717ea5f6c9e689cd134e266c4d08c57258e0644aab95eb2d525d2c91294550cea19bc03b97c71ac61c447528b63138a368496d9639278a22848f8815b048a6504b828bd3185a36bc8f5981530ca262c9f58e8b205206cc0dd974d2d263b6425598d313ae3eac4ec90f32b264a847b9881b2a323e5c69883150ae63cfcd4b85c50b824f0cb8e52c7a79a2734d38967b138608b44e589a732d2678c82992c713162fd45fb86752e965f3cc549467114205fcb1c94d3151226844cd99df33c263f42d092292bb6065c49d992b28fa05640ad824523d6497cbd28eb91d663abc22094cb2dd653ac9c399112baa486c7e692a0abb7490ca39918b00ee576ac7ec9cd11424394a87815b248651cc8f5918b00ee3ae4d2552c7a44a2712cf1c9c334e259ec7229520a79b270c4e59969045a69c4b3d8bf717ea0654ba293cd1c8a02a403599e306624b1cc7e95211e3e5a6cb4a964f0b02267c4d286e526ea3d74aaf963927de19d4b958fab2281557e91289c4a79b270c4e5906d279a45dcca5922513894f364e582a734e259ec9e6955eaf5301dc1d597a8b2632fd45fb86752e9623dc9b58ef32ba965a64e5814b2abd61e6c3c89caaabf48944e24ed7a07a4b62c3cd225138a61e40ca89cd1316064c0c89053032e052cd3888891dae269c4cd89a1114215fc92197cf2abe48944e28bf517ee19bc33a91f508aa65a4c9890c3105e3decca3555fb0f250a491289c5032a27344c581971dae064c0c8905334e259ec450924313864f3c75790deaf9f270cd38967b17ea02acbe7815921c965a622e9968b0f348944e2814b17ee2fd40bf866f0cea5d2c4e1822d34e259eccef888928ce3b5caab857f28fa16eca9d95f730f202a4b3b95eb048a056caaf9225138a2fd44e198792cee504aaafc9cd133626844c591eb244659d4aaf853b1f9a1d64c82911f218620bc34792d11ee6651ac82c9cd2cf6272c4d3822d278a262cc828a890296228483390df04de4ef4a7380ab22f250a48f8947d271652c4745999d2861557e4e482a729ba497caf099111ea2110481d82bb29c253acaaf5879938669c4b3d9225138a61e40a5946728fa08b4aab88890afe16eca9d95f70b822fd4b4a92b904522734372815b23d645dc9ba8f3d33c65caa95ad695139961e64e1822d34e259ecc3c4ed7b4e22a244e68195138669c4b3d87f51dae4ad2a33c9c334e263749dfd905139969c6d38922513893b0eb798ec3277d527e301870d0ae61abab6bc1952dae27328dcd3432371647695695e4adaf065c4c594ac9dbb129c0db8edd069d3dde7619424ab97275cae583151eed58eecf099df20ea4cf4436887326fa3a0cb1d96d7254725a44e65a71b4e2272a76bc14b0652201cd2489cd09aa0f441f383e51dad67be40389ccb41b16742d0822d2916543cb635a71938669c40a58e6f2c72677ccf09075341a271ccf783af25466474a4f92a3323a5464a339a71138667bc1d283af341a271c1d88e6f00ee08b45fb8bf502fe58e426a84d3139a275cb7584a703da56bc0d88f791cde4a8cc8e89c3045a69c403b99ef075e0e94b1c8bf717ea05fc26989d7094e519c0f6964b341a271c26a89cd2a3206c42f982130326065c4c596eb1f461ddc3be9357139256bc4e38077045a5a0cac683ed22e54d5e48b8f7f1fcd3de67ff8f7926ae245cad9549fa93e45c43bb877d0ef65e744e488a708ba497c88b92010892111c98d900f2f5a27344c590b3331656a47579002a93f4a8cc8e951934e2270ccf79a0d138e0ec45fb94af26ae245c39b924d0c5e4a547bc949f1186229c49f97c0a547270ccf79a0d138e0ec419292a3139a1df43bd90b313164652c8ed91d1ca65cacd3889c333de0e941d79a0d138e052c5fa8bf70cea19ac0bf96391cde677cac491710eee1df43bd89c908ba407c4e4845d1f4e39bc03b822d09aa134c4e689d72dd63ebcaf1826d1eb263dca9d8159008e15cc859898b28523dfc8d09a1724821c3c2e1896d28ed407ebce925f222e229c9008447201e5eb44e6901f2166262c42c94aca03f27344e491710ae642cc4c591c3295a662c7ce8851270a56b48bc8f592dca6402ac4da0d19be5bfc7378c192b9e679cc8e8b6325b6650497c8bd330ca394cb95943317ee2fd433599df138660b4d3899ef1ac60e941d789c7076267848908077045a34c40bf96392b12275cb7595e304f230b46d093eb203e2d4cb4898e9307a4044a5094012c8a65542ce8c572cfa5a1cb8f985509aa5964bed99df33c2272c6b189cd21365ebc4e6880731f55ebe4e197dd20ea) (q (ReplayFast.packedGroup 6 0x6a5cae0977f34b64faab55d0751cde30645b196a32622368477b8811101e358c88589c31a8633dc4e48329138e337c48b978b205e2f9496d994127d6605472d979931e6611cb228ffd2cb269e4b559a33267a2d4cccd94c32b5e515c7a998af22d25f94d34574b9f323bdc4e4845d00ee08b473781b32e96064ca148eb3202a5dec75789c72ade5bf4ad4909334655f0ebe18e6f2d7e462c9a19a70af8706cc19489c3212e3e74be189c9032648b422e807709a20ebc9e799af06963abcc6395f528515f0e03b9a4b1392064c9168187032e11740a5822d2e425f0c7388da1318e5d640f281ef2ff607b40238ed4af8739bc60c81872e42679cae789c91f3a064c9168c2d032e11740a58d63138601dc1168cf71a620ca466f8e7120ea631c1a6950103ca39e40f797fb03da5a7497c8ed5008e01247c88b6305123abc96d97c3279e546c9f583bb1d1208147698ecf31aa590cd0d8dbb1cb65e64c30911b352d692ec729a4a9dab270c03b9075069e0e94b90898b1f3a08b44e495e121a23b54a598e89317e134cc0d917930a20882868d0d124e61c44a324e719316065c4e480412bc20c2c738830f21a249cc102820704064fbc30281f12ad5631e03b89c920ea3e541a69385318e3d62849d0f1212569a6bee9a68b4f336846d79a78ae7f358cb0d98e519be33dc72796a31cde30644e3978b17ca65ccc0a979930c23ff4b2c8da11a86442c725902d205e693cc79964513862724020845d2d7e01dc1169023aba25784157944f22f2408c9c48daeadff5dfc14794c0b1cb272422e98e4b29f271c15394fea1b711740a589c300ee08b47378187047a436c0e581c9038e06ccad884ab20ea5adcca74e739316272c4e189c90ff60ca4453895524425d2e7cc845d029601dc1168e6f036606440c99429245a49c4bbd91f72496084cad791e5267a658acf0ce6f138601dc11681bb0362065c4c59220a1b712f486d59df8e221c14b815a71931642cc9205879b0f248944e2561593265852c3cd87919be271c4e198871832679cae7822d34e259eccef99e117ee2fd4335974b1ce65bfc6b1973f18ae519c817819729ee029405580a90b422d8c96d9941302a5a449ba93292db2254c4e5943f139233dc91196752fbe1a3c346977f315e5e646d08daf327a515cbed8eeb35294dd64e1973f34e259eca33819729ee02a405593751ce55cfeb7f9879138e69c437389cb30d62724446953130a25cfaa33d4672dfe39cc4539a71032a2734544898b12e6490aa33ce73138669c4b3d94f7015602a49ba89c3015202acb7f8e73114e272c8bb898b12e6419a9bac9cd22ee272ab7fc9cb029639cc453974b30f2271c4e1822d310e69c4b3d99e12dfe5e14b72937530f2270c4e5946734e259ec11696ff2f0a052c6b18077134e266c4d08a892d2a315ccf190e52a1e06540c8963929a645c491689c9111a4f9ca4a933d23d1534eb1c9a712cf6272c4e1822d2dfe5e144c5814b2d2a065473988a7134e543c833974b28ce61e45fa90e502b605644d0899b2dca2fdc335867529a6271c8dd92751f9225a44ec8ef310da493c39b872f1f2e5754d1786012931493e4e3924f218a62129bac9cd032a5afcc2f83d1257217ccc6986e526ea245c2b9989aac7369c4b3d89cb138608b4b7f898b02965a540ca8e73114e269ca879067231601dccef99e128523ae4757907506995bfec3c8cdf2dfe270cc438c192b9e679c4e5946716c64b6cca092f917ee2fd433599df305a358c6988e732e9608b4d3899e1015602a4911967522ee36846d789cd2fb6269c9948c57185a6054bef93eb2d225dfca509a8916a659f2739c9cb1ce669c4b3d98969ce769c44d39a712cf6270c11693c5029639cc7208e432d8606544e6898b015643941228bf502b6065c9b18f9918ae30b4b7f98871832679ccf0974b2fbe5a74c0a987919be2d8c96d93eb17a6619481494a12b9e40bcb498bf70cd6677cc1699e30cea05fcb1c94d3138e5e744cd89a1151268849329115139233d46b1974323fe2234a2b8b531dd64484b3e93072c5e4ffcc2a96591f7e4cc444689c710de4b0c9f453319a6201dc99893e7267a52cca4a8faf0b2e418cc3790a720ce5c946d05885b10a5782739ce732b7a39cc0a5819117ea69c4b3d89c32bd6055c94485f330f2271cbce822d043e16849b1947d20e2245c4cd89a1345624f44a89931118968aed38967b138608b49e28c2d310e3064b7f936316c64b6c9f58c5717a6619481499e733c25d2cbef969d302a61e466f94a117ee2fd43358191138e01dcd158d3129aa26840a5821f1b42573c817969329a65824450963aac1369c454485a11ac62fdc5fa866b30f2337c4e389c32cf6677ccf096092392350cbab8ffd19ee4484c7998af261e5964a2b92e530dd5d5e4e489c7014a5d5c4e6910d111a489c4e5898b3056607ca4e89c9139a271c99e9899303e268444687772ed601dc4e5814b032e253ca3e92df139227344e396d92a5a607c052888d0eee3e7c859853b0a46245c7999a251e16671296fd2df0e5e1e34859853b20d152764509066b4572a247ce89c7122e21bc4b9909f290268aca4e894f1f2e159ca5f4e73938669c4b3d814b31523e7c83897db1b424d8c5b1822d278a678c62b9879138e39cc5449a21139233d4836999110de64a4d3f599197ee) (ReplayFast.packedGroup 6 0xca4be98fc925024d4407e89cb2a6248747fb98e12d7954c674b9531138d4d9e0a589ca9fcb20444078a891cde5afc03b822d1d2e0ca47f28e3f1c8e064c941938b111a262c8dc8ef70f02166c29d93b122ba677cced814d2fa53f96408880f151239bcb5f8e9706523f944aa894112921a34bca909726ce3e6411689cb0d1a11740a5819700ee465ca87908f0e222234a4c853b0b76457479993350d4a676ca27929b2c2253cc9c49675245a3e44a8d935b2cb609b4ba1981727f955ae03b977b29f93f965448e6f00ee08b47f281910366262c9104fe5951239bc03b822d1fca2a243fd80770652262cab583ab29fa4884cdd556b9316272ccb0880715123a5c3fd83292ad6434410b820509a6134462b92212b5e271c3bb8cdf139639bcb5f8077045a06c49a18fff0fa61f64d0d898b08ba052c03b822d1cde48acc1f99e123da0124abf5a1ba88a061c61692ef205a40bc7378c192622262c4e5845d029636848858d431ac601dc698987918865a74c0a969131e65914d0d870d276d686e5f2936d27d6686cbbf8eab2942563c7fe965917a666e4d3c9341069e43d41d292dd233e5a1cd3450d1aad656bc74b89c70eee061c4c589cb245a11740a58a890ff601dc1168e6f065249c4bd288a71d5e4d14cc594290fb206c47cc80471eb6595cc6990971f925c8486290d1267a3a7ccb14fe58366262c9105a1bb4361814b035343845a01dc4e3898b08ba052c99e95b532c65adc91599e123da0124abf556b938e061c4c589cb245a11740a5880f15121fec03b822d1d2e39bc194956b030e30b474b89c725de40b47378c192622337c4c589cb32c236843fd88071512358cb5f8d310652085c1028c57205e4d0ca14965b1b5e45a491095ad2b520e447f290392d3a6054b489a9717a66a0aab5d2712f4a229ccc595ad036255bcb7e95a9072255ac7368f99008e3d6c84b97b31f2a5c84c1f90d0aad7271c3bb898b029608b49768fe52ad63e84a3a9445341955aebd98f95281e55ac3009396b41b262c856857334194d0e0a5881115121fec03b822d1cde0ca47cc80471eb64d0ccc595ad03625bf4cf08f94b2c32a2473787fb00ee08b419499c3095a5f1ccb08197030e064c0d8951f032608b473780772f8e52daa8fc9cb28225a349168f5b2a3e5bf4cc954b784265042cc9c98b045a39bc03b97c7095a5ecc7ca89cb245660fccc9551f8ff62a242568e6f045a670c0cb898b032609cca8f9429008e0814cf095af1d2e595ca5b8fc9065266f44e38777095a4ea499e89172499678603b822d1cde272c915983f08ba05d274bca89100e3a5a8d4c33d29fd3a5e4e48e6f0ff60ca44e180772d7e262c74b8191032646a44e48e970322272c0c999e113161fec4e1822d00ee065c9158187281e315cb598e551ca211740a58811101e358c73796bf1a6249048c5893f036260fc75081eb1b76664c6d091931f32011c84b972124e5464e8c98cdf211639bc60c8c2d2026262c4e4845d0296442c6a18cf730f21c4412196c70d6a2d8c2b992cf2d4660bc988969d302a4bdc72d98f32c8a5e64c308ffd2cb264345f2936d27d65dfca2b97e52fba4bcc98b508baeea05d4a9d990ca4833a5c4c589c3032e39bcb5f88a1248146a64e394fd2ef64d6c45391a8b32711740a596832d1a664c023871129ea49ca74bd9e10ff62724a078c5713165acc4e5845d029620446b18e6f13865afc03b822d2216350c67b8c191a620ca4ce196b903663a5cbe2908f1b42076c8c584ab16c630b48dc96a3205a3e642cd93112d3a605497b8e5b31e6591496d93eb2efe422cae08ce119be3ff4bc582a72cb2694c9398711048a54ecca29a79051e3bb4cc380a9320d422ecf087fb1392503c62b96b31cde270c11696b903b630b460c89cb0296423c5b196a326225a74c0a8cf72f32358cce18da11a86442c698902d25ee396cc7996452d7e20444c580770366462c8dc98132efe611ca2b8ffd2cb2422ca0789c3211e604c885978b17ca4862845c9c7241e0a9cbf297dd211567864e58811101e39bc3fd89c32d7e01dc11699e12f8667844e58811101e1fec4e183292e960ca43fd89c91396678486d8c2d1ce63bdc22e814b1022203c6b18e6f13865afc67b8c191a62462c25681ab26ce368462b908f16c65a8c81696ab1cf23f5c95e8fa11c9e0104c72973f138e337c99e8523122e1df4bc5902f346652149098be5260243c4a31831325b665cc92c93eb302a5bfa95ecfd716c65a8c8168c192622270c03b910b1a8633dc4e48d3130f2604c90e89c719be5e2c8178be526024b6cc79994127d65914c0a9799308e3ff4b2c95c926323f2c97591d925e65f74bf2945716a645b2b55c3290ff627244e599e121b630b40d5814b138639cc73796bf23164d9c8478b632d4640b460c931118ae12b46d08f991022203c6b1807719ee34c4b5596a3205a12b477b8d631cde270cb5f8c191c96393cc728cdf257a639466f89c31c9e2724020961b1c9639bc60c96a3262212b46d0845d1ac65afc03b822d2216350c67b833b067a653cbc58be525b665ccb829815349e63ccb22979930c23ff4b2c9022a57b271c8178523122e1df4bc59a4f17ca4b6ccb993eb302a5cfc99e9a33290a43c481c92bd2efe5302b55d0752d560eaccc6976f2a025d3cb4e9389302a36bc97b8e5b22d2)))) (q (q (ReplayFast.packedGroup 6 0x4d3aab3d97d1cde128426a8195138653dc05580a922ee0c942488077029657ac122822d234a5a8449e956712a265f473789c32d7e17cc26a819529ee02ac0549177045a052cc18888d13921174d26915f23d642baab3d80f2ace6104c5f958cb01f02ac05491771cde0654192980f2d7e17cc03b84a1045a052c754915f2e865bdcad794252b523af4d019a1f075e5adc7669266b0631fec26a997d032a270ca7b80a92d42500cc18886510de271cd168ea8b0630654a7b80a922e23f747544fad9f5a52ca730c7511cc13dde7bb834ead4365f4c6e89c2a55b271c48b92aca5532714301898b2e5a4aa449396a1306162fe24f807730be09cc1a698bf1d965092c46c807311a5cf2cbec9c52c02262ccbe89c3064a0654c43822d2d7e58d425080772c96553c386946913925c1c345861d26c246fc8e39a2332c61604c6983ab25823d6c84b89c6ae0f5804cbe963528d227244e19887045a128403b81952a9e592cb5f832509aa5c1c05580a922ee603c24884b5212e271cba283ab34a239dcadd9997054e55ac1c48ea329c55c1eb00997d2c6a5c1ca3489c9138a449438688a10c06270cc4396bf0be608b42508077032a553cb25972113161354cbd821f20f6688c0a88ea328b61b44a0f95e726d60eec47592bf0e96093c7c991cd2f16633c80055e7939258d430184a100ee621c0ca964b045a1b44a0f98d32bce4dac8fa959f11d639943a59171054e3e4ca5d89c6a8b71c34450898b29ea527c4a28f452509425e4e29125114217ccb90898b122e5e2c8a690971f26516c7cf872f2b1a5bdcad98945119a4372b83d97d114258044e286031386621cb5f85f300ee065411683252e42262c26a80a5237a5c1ccbd906d077a46c425080772a9e0c9434589a70b3a658c99e83ab138e452c85e9125346546c6c1d83e5055e0a248d892d92fd2577c7fa89c7128a198448b94f5345e5204a0f56ef854e47d4b77925f07ca591acbed87d114258044e28603225e06544b987fb2e42262c26a997d10de1cec48b89c3045a69b403b91e52f36580489289c4af374534bcd8f9327ae3e7cab587112576254cbf39a2f288a4844ce2597d938e270cd36da6d054e51a44e45a6db0fa08b4b1a88a1032a2714b00898b09aa69b41e8843f32fa49a481390bf1fc243a4ab59323347969b6b1a897311425d24b0089c50c06262c26a870d264669b47b280ab015245dca1e8f57221d50f6450943d33894c8e897822d032a262ca4f86d130bd3d9626a89c5032a08b4cbd9601313a69b64b988a12e922714a35904f2e424494d11853926d669b47c952ad8a4a431274ec5f3250966a6aa78e7e9d7f3afc1a452e197a62f8c5a992e0a18f40ecaf0560193861354b0090c707ca0f9c8bc92c52a3a4444cd4969aa18f1354863519da6c24672b00d60109aa431ab00d60102a2054c1f2848122ee45e40378e9cac03271c116912f032a580426a922f255a12e47b292c526460f9c8bb917928765a6c7ad8f1730be0704afd532389aa431a962c0a925893d9626a8e471c863d92956c22d032a1354956922f225e201c44493232e3664744e295eb043e266c4d0893d12a2254cad59127015602a48bb915f2e86612c897937f2d7d612e7c88f9f065e5e2cc2585f320e63e4cbf1857b27a252449198f3929de50dc0e19210b09744bcb5f537f911217cc08a937f118a23ec47a88f7309651dc871512fb10e270a79ecf3d225d69c648b909ea7fb41749fe560187b613540c69600a1c722248715107ae425264a6352d793925a6496b59a9938666a41d589c3310e07e410684a11e2e0c9403b9962b353269c4b9898b0d162284cd451f3ac8247cc13a843b220d55ae8cb95eb02a245e2d28c32f34a14d4622096ae9dbf54ec76f50bba1762732888c22d22215e0ea2b9782a2ab27242299154ada3392c7288e532da149ce74c8e9324e554a60c88077075666eca1491792a0948c60c384d3246243c4a944fe59cde1fecb5f8e9706522a2440788111fca02a49a887772f2a1e044e38f9d115655ac8c59a70a6a33f9405480ab26a23e747c88ef715124d9c74b85a122ba204473796bf045a262c8dc938b1e86084c7579270a6a3201c1168e6f06524d440c396b903b6436c4e553519396425c61693511e223a5c7f280a5151216845a993670ff64574ab299611b422044403880f1ac6587c194943f185a262c7378c19014a2d8cb5193112aca02ac6d096bf1a6261e4cee8ff72d7a4fb4c70938917ca50646d7936d298665cc8b49705302a5a4cd4b98612cfa5c22a1fc9c7287e511ca61921f17c9511e7f280a516c65a8c7378c1926224bd4ab28cdf205e30b4b59969d302a5a44c09909732c236843fd880715122284a23543f9316559405480ab014a01dca1f81970322084ca14922d08ba4f3c757922123a550fe5b196a31cde306498892f519be40bc4e3845d185a2d4c9b3910b1a865afc6989879287e4e24b3a8f91245a654cb2d826d2b5e5064924900b0fa665049f59039302a5dfcb48901131e63ff4b22965927da2f94a9590f525ba5a1cbee9a74a87f08b4737807703662d8c66f8b5313165afc6d791692442402ca1f8b632d46306498892f5205e6504c0a9691221634c4c3c93ed34ca2f948b653519d2e3f94052888d1512168484b853b2aa2262c3fd915d015620444078077045a) (q (ReplayFast.packedGroup 6 0x39bc60c9a5e9d0730b460c95411dbd3c2e78585ed25096a4ed4992dca8bf45dc7c890e71f3e2654b18945f1f2562b675d8ec12e6151066168be3138a395cb4e944126d93b7e5b192dd321e59f2b91c9c7087e5c8aa76c1872cf653b44e554c9924e5322c7bcc19226e5e0aa9fc0e92a7d60962509824b1db63b47ac98f71dbd44866a191212819458e80894009e4f3e4cb188f269fdf1c0c3018f070aee3fbc35786d122c53ca607780fd3431622603b83ab01b16a069b091d0a0f7270c116819509aa41b48e88e471f3641ec4e4906d1f364d7cc289a80a0f741ec95c871130764b5ad05cda125e6476497552619b424c66b2c930f262736bc6d091692625482e775920aa22734c48859400b4bf2f4c7ba934134bd3e2e11697c6b4fb39bc0d98e972dad477620295b2a87301dc0ed954f287253c48ee5809a1e2167443056fdadfa06c2a3cc32928f15f864e286032fc160f6c1e987921e947f625080771eed43de8b59503324557464e480412ba243da9dcc329337a270aca8cef532a24ee2863c9c9054e431a8f7c047008247bc7c84e759cea677c8fe55a586525ac4ad288bea75f41849c65281a82e4a02b14c99f2c5165d62fc875911f665d49d7948ca6274c4cc0496fab4bf4fac81453ad93964eb4d2f50c1b0c24304d3e4e7f90de39facd4d9a90695575e11695d6b29b3954ca64fdd939606547ee52cb8152391c9654ed79c86392476b55219c8a548278bc22d310e3c5a975d2eb1f16444ab7dd2eb2df64c62d43d2652cf66a1c9305159a2b2272ab20d8872c8144261ed987d22115dc6bb89a0b139948f6754923ca7b74f6cc44516da34e45b2ce2d9c51399446630e9118b5276a4c7944e6d9cda272a8dccea923722732ac6d8872b19502e8bc940aafa75e54be95835b0fa60d2b37d9032cdd6016adc9804a3873aa48e14ec380ee3b0c4e651c9a3922732be6d7cd139967e6cfc89caa443128491089cca4a7494c4e14ee1914a3b82bfcd7f9139943e625c90f913995ac619496b0ab7b61f4ade5569845a55a2be3d8872f8d482e9058ffcb12f61f4c4b5875b0fa61d2b25d8872c955936c43964cb4ab6954c5655f3abe64eb27f4cfe931594026c439008ad7f621cb5f56b1ab5e205cb5854dd81c22d8aabcd8871832679aa64c5372991448e60c9122ae0b6504b829578a7ef1c349fb96e49f975114a4f4ffb97a63fea975d2eb1f9558ae737962ab01f39bc60c99e6b10f621c4e1560db10e270a975d2eb30fa5832ac8d59113993f967f289cc9d2f3a5c4e6540fa81e27327bfcf7f139969c6d3889cc9f1f3e3c4e65107a20e2732a4dc8a113993aa64c589ccaf5761f4bd550c1b0fa4302978d87d25e1693645089cca0f341e44e652c9b0fa4b22ba8d87d2ea15beec3e96fa9f1761f47c552abb0fa4aaab9ad73513996336c6689ccb3af675c4e6507da0fa273286ad87d21a94cfe99f89cca5d361f497459e5b3ca2732c22d845139962f6c3e98bca11b61f484655b3ab6627327a1cf431399437e86f89ccb25764ac4e65481a902273279bcf371399619ec3e9866a20361f48805791b0fa5e42bc9d87d2f25663ecc789cca0a341444e65595ab2a2732ad6d5ad13994b4696889ccaadb55b44e65929b252273277fceff1399434ec3e90d2aed35da44e6586db0fa61b29c5d38b13995bceb7989cca7a761f49e95721ae422732b5ad6b5139959c6c3e9670aabb55744e65599ab322732ac2d58513995796af289cca107420c4e65537b0fa54daa79d4f3139953d6a7a89cca84350844e653a3b0fa4e8a84fd09f1399479e8f389cca1cf61f4873511fa23e2732892d1251399452e8a589cca16f42dc4e650b3a1662732b1ec80f139960c645489ccb1a320444e652cf929e27327d6c94113994f7e49d89cc9fe71a344e6579d92aa2732bdcc68f13994b56c3e92d4b2071fec4e6569b914227328e2c96d13995a8645589ccaacf26844e656019336273291ad87d246956464d39590b2773c1c785993ab2fb5f94a2b96e919ed3cf62b98f3d0d6561f6c3e89cab193553cc64587d938661f4cbe8e6f09425804ab384d500ee5a844e4845d238a052c11683253496271c9b096bf2c9a5a6cc8185f3047239fcbdc95952f3a1a2c3828ff3134e16748a5898b27be20442bc88630d66223c44186d303e23eb4b9753dfb29268cc7c9914d0b624f7c35686b3259e07c4c69818129655e76ab396a113924d84192997d045a471403b987d0942658abdcd97d094261f403b96a11392559c8e2822d064a4d8473f997d1cde128403b964d2ace5a844e493612c021a2c38289a7064a4714c3e9a4b138e16744c584d52296188c9c886251f3620442bc97b910c61accbce81ef08fa45dccad98d09cff4cf4cb156a19cde01dcc3e84a12ace5a844d3822d22ba0c949fd81952a9e467473f53878ae64e1c35956a18b3a559ac3ed87d2acf65f426a81951386500cab396a10ff660c444689c92c7a3f72b50d56732fa39bc4e18325032a128426a94f7015602a48bb814b2bd60914b509403234a6934754933d0756271cbce949b1286603a754d97d1cde5a840ca89c309aa500ca7b80ab015212841929567349a052cb008ea929ba22841168f1730be01dcb5f947d13163a0c9fd99cb20ea56bc4a28fa12b664dac2b986d10d65693603b822d349a56344e4827322ba) (ReplayFast.packedGroup 6 0x48bc0a992c8ad833d1c36d86e7138e245cb6086e5138608b48e89677032a44bc25080772d7e617c2f990a51f92676c93d991f1f4e5854cae4f47a3a23d1c4e39a49244e221cb138703225e06544e1861d045a3bec48b84a100ee617c0d985f322126144301899323964534d13852321fe4b4c31c86ed0de64df482c86430da65c044745a49938e3bec8e885a523953d1e4e591d11e8e0654d244f479386474403b84a10652271c7a385a50efa4b4c1b195b49e8f26548e888052c4e1c0c77d95fd223220ac7a35627a1aa272a8e5d8512f1d3bee4e391d11df63bf440491caaaf755ec72192c8ac4701dcb11962725fa586c87b5109a212272ac01c91730055cbeb979628a3a31c340ca91d113964bd4b3d89c3094201dc86a90d3304a265430e86031e06272c0ca92f52cf6270c8e8982525ea59ec0ca9a452b72272c301832530da3c14bc88f6a9e071b6c37296bf2c963c0cd178e9cb023271c6709810b04b08b4897979121aa434cc2f9825312e12d4bd683e50236575cab591cf208565f660c8ffb202265f4ae24f039e063c047829576a20b611c8825a5da40a2f4c81551d193864bd4b3d89cb23a23b5c86a98510c060c9403b84a1134a267c4e38917045a0654d4086e52f265afc78b9a5d2c965edc73f85f31fce533c8e38fcb229a1b4c36485251fb6484a76bc22d032a052c95c9521015645dcc4b51d193964bd4b3d89c323a23b5cd2091d1064a69144e5860313864bd4a7b986d1dae1174b3d8a590e06667cc7596bb1e25690611681952b7a6902c36d5b9124e4bd4b3d986d305153de2508077064a3c5cd2551d19396691415389c330d63f72d22c19513924bd4b3d89c328d269148e894f6b0db1d3c453986cab73272c1ed92f52cf612dc19290e6a5eb272cb1a89cb09aa625c8978c1917a640ac98892f52b72315c8ef8cdf205e45a46d789cb2f26368426a8195138608b46a18d6307ce0f94c1d956b2d862d8c388814b2a3a3fec984925117c64b14a50969330ca30b4a348cf728ae442cc9297aaa3bf44bcadc89cb09aa06544e1822d23be0f9c1f296c30296054c21484272a3a4104a05806b259651a42509875304a0eacca6837906e668ea8efc9cb09aa625a928c9c320da3e6cba992d6ab73272c88495b9348b27244e1906d1c7e0cc4ba99a45259566164e5917709aa0654c288603330a49440a891df20824b54a2f5147877a451c82791f52a7616e429c981b1f825bbccab55b9ab72187438190c728d2688c7b5c59d139613544e19a81032a08b4c2886030e0644bc86a832530be5afcc4b97b721a669742f983e5299e12d47e58f6b11f248dc46196e72b3e1d2c48b953d1f26271c214951d0a725d14ca29175320d56e64e589c32b7263745b155b993960c943018703138656e4a6489270b3a1504c9d84d531ba6974b5d9516a7974f2cc2355b999ee272c897986b21aa30b48858325138601dc2508d31218e36846b195b92c8a61443018d43183208b40ca81b32a9e42342f99a4b132a271c66f94cf122e4c4cbc5914d27ca4decb2c872f1fce503499698af3396402cc3093eb2f326a04c6a8e7f30f556e64e589c32b726624adc8d43269e34c488598f3139644bc86a8c2d064a270c03b84a130a2180c8638c192d4640b4ca88325139644bc86a89c300ee1284cff5989b1ba2d8aca8ccf71dc6245c116978b032a553c8469a4b132a337ca67914d27ca4dec397932d315e672c97c9300b3ff614430187032992249c2ce822d0a8206548ae81b330be42342f9899533fe533c3aa87b90e9e3e4cca896bb250956e66a1934f1a62442cc7983251396435486389c3225e01dc250861d0c061c0c4e5822d28d2688c0ca81b319ee617c84685f31dc6265448b978b299e4dec7f38fcb9f964a129a7c703139661ac9a795b93312272c907912f183261ac5f199e72b9e4894a348cf72602583cca092f722462f4c9a0598999be66249028bd320554d3e4e5986b0c3a180c38189c3225e4d3c5b1822d28d23c84ba981951c96128403b90d5064a0eacc2f9825211a6534bd997a9132a09bc35785b32dde42a29a7c9cb30d64d3ca6f95a73356537c67089cb2cba4d3c153920f225e3064c3599e73282187430187031386350caff8d43225e47d44938cf731c6512c98293092f3157fe85495ff254e459c332930530ae5f7c86a8c2d27d61674c6a8fd327e1569ead38cf722166012cc4ccf7225e3064cf395cf1386650497c9691260254e4c6a93eb185a4b149848b63331255eaadcc9cb30d661449af8eef2b723f4a725ce4d1c956016670920f225e350c98293092f3166ae4e5986b0c3a1c0cd1154df939661ac30e87033446245c39d90c7138644bc2508077064a16740ca822d29be06cc40c99aaa9bf537cc0256ef89aa5474b77534f939661ac7905805a25e01dc25098511f82245c43789cb032a08b442f985f03661dec2f99805250a1354d2e8fe69e4361444e3891710de1cec8f28fc10e0618747908603218e272c9a79913032a43541929a5d30fa632ac0ccd4308a61164989981928113f4e3de87c11fa55976c3592faa6df4bcc9b7965d2df5431ebc989caa72b4e548ec4e4b939200fc72589c3218e615c8fa94bcae2b5c544e4534f89aa272a76dce5924f95e0e60c93eb20525e0ac92cc191dd6649476d59cbad464c448059940b4bf))) (q (ReplayFast.packedGroup 6 0x4c62c1ec9c327f60eac4e3989f17ca555478b8b63225e30644e590d5185a4b6c9f59793122e1284c4b8325032a48d445396bf0be63f9c81c983d17a66192c4bc4d513953c5e4e589c3313e63744e259af89aa4aaa9fdc1952f0a270c03b84a1064a0d3c9fd99af2aaa3b5c4e59793313e2714846836109aa3c5cc4b95bd35025afc1f2928332ce59c4836922d2cad555619289c32aaa4cf4bc291fcaaab270caaa989f1dae272c4e298dd111a6a040a584d52dca5e14b5f85f3032a500c03b8e4f1caa1284bc98325259a625cb658f772b5e229c4e3915d2d9e267c7e6891711855556c4f89c51dae272caaa84d5032a394c72a8e4f2f0a12844e4845d2aca47948b889c300ee453cbc2807709425b2a8a7c9c7229e1dec3be98e7064a4b34bdb8f5931da67ac8f751e5938655544e4956523ca627c4e28ed7139611740a584d51f4e128403b98dd2c9a08b4b7293932c6a4b4cd14857f2f2e5114d238993321158d6c4f955513962714c6e8b6325b644bc60c89c92aca052c26a822d272630b49f5980f32825e1403b8cf725fa394c72a8e4f094234c4bc98da12c56358c6a1910b064a3cb4b1a96cb2b5e271c66f92f9349e63cc9788ffd30c25e64c6a97df122e4f5a8f2d89f138a272c26a81952806270aaaad62b2f0a55544e18325225e1284796827519be40bc03b8f77267a56bc4e590d5185a442c6a18e4f30264bf47d38e551a625e4c6d0980f1832358c8f292ad28c65a748d3981527d65a44bbf98f32022591489096592b92682cbee97e528ae33d4bfe986726254796bc2955513860c9489784a11e5a56bc13a80771eee4cf44e3891723ca58ac66f902f1dae272c86a8c2d2216350c729981325fa3e9c72a8d312f263684c078c191ac633dcd2798f330a25914905989f138a3b5c4e589c908ba09d44e391710ef663b2905d3d728c6469cb4e93eb302a5dfcbcc94572fca482cbee965925e6501c8ec92eaaaab0c9476b859d11125e144e180772aaa15fc382989f138a2724d2389cb08ba395472784a11eee63fc76b859d138655542bf8705313e27144e49a471d7e271cbc2807709425b7cc288e55122e393cafe91e52b5e4b32c7fd49522e23d6496657fd89aa272ac33c9cb07b61284c4f89c52a0e619cbfe98ff23ad5556bc289c300ee3b5c25083251eee0eacaaa89c7101254cc8e54ebf93925e1403b8e531caa12844e5989f138a0eac13a82a71d7e435abc2c9cb09aa5e12a11c9c92a4a508c87057859dae272cbc283e707ca229c0ca89c3045a627c4e2814b350208a4388940333f6270c4e5989f138a63744e4906d064a62847cd92cb0b023b5c4e5989f138a63744e4907b26be585c37286e70a763b847c95785832a270c116989f138a3b5c4e5814b350208a438894032f0a61ac4e4906d111a38fc7cd83312596439c2c093b1132a14ec9af8f269daf627c4e289c31396135476b5321af02270abc9d7931395627e4e1989f032a4c82c4fd89f23a260d42ce93e3309a12dc88089cb08a6627cc1a859d0e0e4ba44e382a723a222248be9621309a4744c1a91011396114c1ed989f0b3a4ba44e382a7111263d4a9d8f5109aa4e8ab10d3c90c0663d4d0c96210afe264c82a91e12c6254ec35787311ea2674c85598bd211a3d3c8c59354b09b627cc1a859d139647443fa888921aa58848f0984cb06b270c4e5983509aa0654c125101939647444e4819509aa41b4198910130b560d64e189cb306a61ac97489c7054e3f72c1ac9c91386627c8e889cb27c6065426a9402b13f272cc4f98dd138560eec1096c4b13f270c4e5989f014a60ec1f29834b077627cc1d89cab13f627c0ca9320b09b4f24c2689932c624dec3ab959d2eb64daa8bed1d1032e06349e4589f8e0e4744c4f89cb22fa272c97489c72bb20a9c30e91d12efa1fd42ce870711124f24b33857f20aa264c30198510dca1b6435788632ea666144359147226a1b3c331972f2191627e4e4906d313e5a648e05667a3a24d7cb3391d1124e61cab52d6a5222545f68be957aa64301dc1929320b023272467b9810a643272c97489c723a24c84250836321194ba64e592e909aa270c116819522ee65ec8cb8711043e05440a9891725d2270c1168195225e5afcc2f953727a640f42f99751250a229c7f3517789aa270c0559176adf30ddc9235285a3a2264c301891732724a14a2296f8a2ef272c0549177312d54de897822d032a617c4e59537038657acab5815107ca4f4a974c9cb21aa4ba48e881952e8221cc25089170c3a5b043cf9a352efa21b486489850c065f647808f471e0a415c7cb85770d9e50baba0c6032e8212844e58995064a4232ba0d12f09423c04cb7861d23a25d043a895dd23a25d043a8996b138654242508f01122e47447a38fef0e06148c2f990a5345d65ae8e889cb32d64b4c3be90d51e8d57767cb95dd1e16657aa84d0d5139565ae4e585a521aa3d1aba0c9cb25d25d0478290d51e8d3c1648b861d0942689c291864334694ba60ca89cb07b64ba2780cf011e0968d6d1a996b2a113c1648b861d1e0a64e4aee996b8be665aa7a3d1d1309a472a852c6d721495b06b608f470dce1b7c37286db138608b48e89677032a29644e3912f122e5afcc2f85f32e6642947e4927b1e5243544e54f29b2723ca4a63857f31a6190435b56c19e8e270cb3d89cb2d82) (q (ReplayFast.packedGroup 6 0x424473e8ea9295a470c93b90a31389683e2919a0e9e5b270c03b81b71e5a07240e58e90a4ef16744e1927700ee271c1d589c92122470c4e28e7d1d521c0ca0794ad31a258f4ad1939d20961bac9b09852a4ef270c93b8d3123862f8cb068c1933ce271c67b89c91dc64244ac88da11cfa2d8c96d99411d5253eca0794ad1a86568c88598f330f250646b18ec72c8a5fb4d0998111ffa59649b797dd28b258348e192e0a80f59d4a8d519d9392114c1479174aafb55f44e15591ab224672997da552d8a4cbca039333272a5beacacd7c732b146764e191c3138a167403b8e7d1396621c30e822d2642271cbc5919d267a45748a589c921765a0cbe3918920a23aa44e287070422085c0c998512ca647d483c98b4a0a3670c2f991c3138a39f48929051263d46764e191c3138a4c844e3978b1cfa01dc8ce90cf06524e440cb81873402449498f5391938654b4c43822d080a670ad13d72133e941e689291b2a33b28c425693211386271c8e18e7d045a01dc8ce9963281e627c83c4e7baa9e39eac28d429042e0ac488b5533a0226a5a8e1d0911d52470c4e38e7d295a6344a999851229954ce8488ea91cfa48844e191c3138e54ccd13953b21223aa473e94ad31a258f49c8859d29b6148c7cc89cb24ee55744e4940f08ba467411687050652245c03b9963267a2184c0494850b62606ca14964b288a1ae4b639006aa6739f48488ea9295a6144cfa555d93865574848919d1d5239f4a5698d12c7a4e442ce822d0e0a0ca48e189c7122e01dc3bb953322ba2234ced99a333ea4a6ccc58eff26a64ebaaaec9c32386271c8488ea91cfa52b4c68963d27223b84cfa9a272a7655741218e6f045a453493b9221065201dc4e590a30b724674cb28f1b32c544c6b438ffd2262533ebee936ea387270c93b83ab1cde01dc8488ea91cfa52b4b1e832924425a6ccdd985123863e64116919d285266a2ad1c9c307560ca4c8199dca9d3270cb3d8e7d29d15c6677596a4b35f57149305a6b983269ac7f45555808a5de28a5d89f2295417ec4f905eab23627cac8500db13e40328eed89f23b969f6c4f9a7ca553627c95489ccb11b627cc4689cc9fcb627c7f24e97b13e3a5aa07d89f281d49dec4f9276b52f627cd4b4f7fb13e3dfa761d89f1d854726c4f91c8b4e3627cd3851b9b13e46e28acd89f22b15f36c4f97ccb21b627cc8689ccaa23627ca884f8fb13e3e3a883d89f220d526ec4f949aa47b627c91e4ea9b13e3aa29a6d89f269a27329dfd89f277d6a26c4f9a88afdf627cbf789ccb49b627cd265a8db13e6a344e6566fb13e59ba9d6d89f275961bec4f986eb04f627cc135a63b13e698a945d89f25156986c4f9a60b4df627cd3757f9b13e5fe2ce2d89f33895f9ec4f97e713995986c4f96609e4b627c79254adb13e52b2ac0d89f2b02273298fd89f263d5cd6c4f9734b19b627cc665a01b13e6802cebd89f33ad41f6c4f907cacf3627cb3c89cca67f627c99f50d5b13e22844e659e5b13e6792c22d89f308956cec4f95b29e87627c7a150dfb13e437ac95d89f32555206c4f94809e6f627c79b50a3b13e428c4e654fbb13e53eabb8d89f2ee1663ec4f998eb337627cccd89cca0a3627c8285595b13e5652ad6d89f2b594b46c4f92d0aadb627cab658a5b13e6292c94d89f32513bfec4f8efeb163627cc5889ccaed3627cbb4538bb13e4e2ab79d89f2de55b86c4f96e0ae43627cb905663b13e598ab5ad89f2d695a5ec4f9696ad4f627cb5352b5b13e4ad2af4d89f2bd22732ac3d89f2b0e2732aaed89f2ab95666c4f9598ab0b627cac255e5b13e579285cd89f2171420ec4f9082a9e7627ca795473b13e51caa86d89f2a1953d6c4f94f4a843627ca10509fb13e427acd1d89f3345479ec4f91e6a387627c8e15187b13e461a88fd89f223d4496c4f9124b3eb627ccfa50b7b13e42da859d89f216542eec4f90baac7b627cb1e5831b13e60c28d9d89f236567bec4f99eeb1a3627cc6852cfb13e4b3a7d6d89f1f594f7ec4f93de9fe7627c7f9579db13e5e72848d89f21215ee6c4f97b8b207627cc8152a3b13e4a8ab4dd89f2d354716c4f91c4ad43627cb505669b13e59a2747d89f1d1e2732833d89f20cd490ec4f9242aacf627cab35601b13e5802c6ed89f1512273273ed89f1cf93eeec4f8fbb13993b5e0cb81870d59627ec4f89cb138a3b5cc6e89c29daf0c9476b89cb21aa6144aaa8993094266bcb8c85fb2b46533c846837b06c60dd489795fd26f64014bd05719864a272c25097192aaa15fc4448ed70b3a68a4d0c9785064a61444c984a106f60d8c1ba912f2bfa5e843ac882f1e7e3e5c730996f138e56ec03c934722ad5c660ca908cb2df0c94aaa84a132de56d4b8c57a19dae1674aaa88890afe1c142dd953b0942272cc4f89c513925e8422e89c713864914ae1917122c944beaaa837506c60dec76b859d111215fc38285bb2a765e1419284a11396627c4e2853b2f42271c4e189172b8667f4ad459af93961284cd75555aaaa44bc25089cb2f26627c5f28c19138643541928c2d27f60eac4e38f1716c65a8c96d997327d6625c48b8195246a229cc1e98d520725054b5f583db07a272cbc2912f0942625c955989f2c56270c9fd83ab19be2f9486a8c2d1832555478b8b632d4665cc97c910b1a8634c4bc98da11ac65a4480898f31ffa) (ReplayFast.packedGroup 6 0x270c4e389171cfa640c4e580ab045a40048cb82390e224ae426884d3310e01dc75498dd31a23e64b1e90b33316592ccfa972102960ca49a2938d2b5e1cdc29295a91d7a5f54a2296b70072113cc8b5001938666f47cc99f52e4258acc078be51d526374c689903310e58f4859998b1b4267bc8858d311a8639f462b8d6306523064c3c8c2d2a52271c66f8917205e40040d48c412d3a6054b4898f32c8a49ccc3192ef1ffa4db4b2c93eb2efe6074bee936ea0033e64a3152739386272ca9489c70156390c720814b00ee117415880471eb6595493990011f9241d409095b52b524c6cad79003218a3d62a31c9c31ac6640ccf78d311fca39f462b99bd33ea5c84c07987917ca271c74b92ef26da395cc0a98631ffa59646d08d43221658ac66f902f23fe33d498098f32c8a30b4c438c1927d61ddc48b85e71d526374c68963d2166662ccd1807706523f9c9b797dd303a5dfc9e094332072518c83096df300566f64e19887320601dc194822d1d5212b4cde89c7289a3e94bfb81172a9e3f9474b81970eee39a4a9d98d91f32528ccfa90690c02533483058d99386621c1949903337a271ca2681171d2e1ddc256822d00ee553c0cb99d91d426364a248e4d324260fc93697f713963944c20814b1d5250a413991b52a5a55bc21c969b074a52cc8338ee927de3ecc95191c52e4a5dd485386fd29e939a64e1822d310e640c03b944d022e12b419494491c9a6484cec983f1d4249b4aa789cb3082052c73489c3310e12b41168077289a553c0cb97f71d523e64cfa86010d62294435a4e69a85209cc8da952d08720e9477493ef02e951364e18329320666f411680772f8e12b4a2489cb029651347348e8513860ca4c818e69289a66f44e5814b095a271c11680772f8e6374c68963d1d522d4c89e9683111a45e4d198ff3080a56a483a8f5b2d1a50a47dd86011ce944f64e19903095a0ca4a249419227a223499c4e8593921174b4191791d0a270c11680772f8e272c4e4968322f21174c2084ad029639f40208e6b1eb65784c549703083e134c11c83f7080a49acbea4e85a0ea3e54ad4974f2b5e0fb41fd82b1008e3a14c85914524e939a64e199bd138e08b403b97c7095a4cf4ab7996304e645e289ec9c3289a0ca4c8199bd138e272cc2084ad2892052c03b98dd31a258f473e822d1d520294a1a908f2096134c0d4927f30e23e5489e8e69111a42b477b9569346616b42d797d51dae113c30285fd1cbd51364e19903310e12b41949449283266f44e389cb3082052c03b98dd31a258f473e822d1d523f9474b99c3289a3e544468b532162270cc438329320666f44e38e9733de12b4a24944d1f2a2d4c6988fe51cfa315c60c92ef26222f4c7ba8e57302a618c7fe8d43221633d48ff8cdf185a40b4817930131e6358cb2c8fbf0eee08b4ce1941900ee5f1cad7827322f250a4a27913d267a49ec7ff904b0fa62d8c81c903120424b74a2b962f2df942c6a9695a92ade4574d199339048650d401e85ad0b5e134c76b96b70c0a17f485853399386640ccf78d31310e0ca4cde8e7d18ae30644e392ef26222f4c7ba8e57302a618c7fe8d43221633d48ff8cdf185a40b4817930131e6358cb2c8fbf0eee2d8c818902126723b7c96e8be5278250cc9c1533999ea337ca2b910b1a62350cb1796fda2d24cbaa26c9c3310e640c11699c3032e0ca4cde89c71d2e1ddc03b84ad1d523e8ca2696fd26724cf4ad782731ffe50a48308f9933ea17d4b0358b19386621c60c902b262230b4ca0969d203a31045b181a9211d634ec6981b09e1f36849b75033b03a5f72c87c9c325ba643c819567d96a659f2bf7d7e52019662ecd1998ab34f270c03b81dd334e5b4277ccef90a725fba77bc9c3045a01dc8de82732b193bd64e18e7d310e640c4e58d3133de0ca47cc8ef91dea3bdc7548c2d18323c3c29c98b1014a02a45b196a3262246149dc91c322f25474ca495f128454616bc589c6abe32f4c80e5423938636844e48d631a86442c67b8ee331e6591415398871832315cca093eb302a60447fe965924c24dbc229828f2cea67e4bee951b09a61344a2c843b28465dfac58d8b113861c3429c859b1e1e272473e9887320601dc4e583291f323aa411683ab23860a9ca1491971dba57c4229828f1d6e556ca8e9675043e134ca8d91850472270cc4389cb13920a9c229828f1d6e0eac11680771d52470ca148edd2a3a59d410f84d313861c3403b89cb1d525f9c3019221340a65c48c255f1938639f4cf7990313963c3c38698871d520ca48e18f99285208b48cb83ab00ee3b74af88b631a62350c8858cf71392683c77198f319c2483c9dc8d6318ae4884aa79a4b261265f493058b1b41e271aaadc9c3045a14e403b990710a2556c93e55f19386272415383bd2bae090c11d824701ce1344a7095f12bc247d4c584f0f8f0252a44e18e7d310e640c03b89cb06523e64754822d1f923c3c9cf814b0e1a5b6c1d595a3238650a4847954b24f203f49108e7aadb71c34787853f138e5b6c75489272d3642dca7a860328e23cd47aa90faa5274a4c4e35131a5ba591489851c3938601dc8e1539f8e1a14fc9cf51c387564884cdd5999938659d48bc951d333139f673e91c3212249dc75494ad31a258f47bf8ef72db93dfe8488e7d1d5252b4c6891c3138a58f47bf9118a4ef))))) (q (q (q (ReplayFast.packedGroup 6 0x39f484781a91a6239dc62b980f185a3104b4e981519be30645e99a82a86b3ff493094352e15560e121814b2b064214c09845530c636bcd4b58479386518c73e8c571cee337ccde934533ea5c84b15902f301e2f9475498dd31a2640cb1e90b3310e662c6d089cb029601dccf7910b1a62350c6b18c19045a61e46168b6325b6395c9f598152d2263ccc2396b31d263a64aa7977f17a64044c328ffd21ea498496e84552d0e47b4102900cb08f2d8cc2389c3337a36846b199ef1a86640c698910b1cfa315c73b8cdf268a67d4b90962b205e603c5f28b6325b6395cc0a969131e65914c6e98d11d5258f485998873316400403b8329183261e46168b53298640447fe96592f06677c4e18d63320667bc73e8c57337a4d14cfa9721301e2f945b192db1cae605473b8cdf1a6230b45a994c320223ff4b2c8da11a86442cb15902f2d2263ccb228ea931ba6344b1e90b3310e662c1948c1930f24e14a0c952b21ea3f9acefc9c3310e518c0d48e77138e1ddc9a299f51f3a3aa4c6e98d1320658f4859998b122e40044e5814b00ee0ca4116917933be3e44cd48fbb267a16043598f4d0da24184aa19474af073104b259429270a5064a9590f525ba5a1cbee936eb08f358ccde934533ea67bc6a199031a62442c73e8c571cee337cb90962b205e603c5f292db1cae6054b4898f3185a621c60c93eb139233dcbcc98471ffa59646d0964526de5f74bc18bd330c93f9ecde99f50bce6344cd18e77138e245c66f8da1320634c473e8c5733de358c7f3936f20724fd2a31ce77268a518aa1ac9c3139611540a580771cfa08b40528243286a412c26984d1252249fc8a88fc9338e56a29a2c9c31cee337c4e399bd1b42640c4e5814b310e01dccf7910b1a62350c73e8c5731ba358c1948c19045a61e4616978b0b362f94c07962b205e4d147f28e9719ea47fc977915d16a64c049b698f31cae4facb22981530c63ff4b2c936f2fba6074bbf916d18825acc052908f0356658a9a2c9c30be639dc4e399bd122e01dc1949345188206bcb4d8fe7207256b4b6f99fca68b270c73e8c571cee337c4e3978b2c5640bcc07859b0efa148ccde89172002640c4e5814b00ee67bc8858d311a86358c194822d185a5a74c0a969131e64d145b180a5237a090ca1a908f2e06134c2688191035a06a49c698711d2a11548a8970b2b6a472274ad2611ffa618c22e82891d2a0ef4024922d28de0be29a2d9bd1b42358ccf78d43320634c48858e7d18ae39dc66f89c72f1658ac817980f185a5a74c0a969131e659145f29887183261e496d93eb2efe40447fe965926de5f74b4392dd21ea2f4cc324e77938666f46d099031396052c69899ef1cfa315cc6e98d12c7a358cc438c19185a39dcb59981320264d1474d81971f5a3fccbce90b3211e5e545b1859b111a5a8c43093112d3a60547ef8edd320e55146d792e30be64d2c5e98ce1241a5a44bbf9532a5c7270ccde99ef3206272c76e99072a8a36bc73e8c57310e39dcb598c2d1832052c74d8197211e2d8cb5193112d3a6054c098da11a62358c7f292db227e4fac9714edd938639f462b98871cee5acc6168c193206272c0a58e9b032e423c5b196a326225a74c0a99bd3026368469899ef1ac604449c48fe525b636bc89f93eb25c74b8cd4b5907938658f474d90b3268a272c0a581970a7622342cd9001320d3a6e4e18e772002640cc43807731ba0ca41168ea9238650a4910954eb20f45e47c899df320d4d164e18e772002621cc81807731ba0ca41168ea9268a270ccde8d6333de350cc818d31221639f462b8c2d310e306473b96b32026272c0a58e9717a662c4c0a8fdf1cb663cc4e48cf70652065c8478b63203a4facbbf95c11ffa3a6ccdb92609d37270cc8199ef19ee34c473e8c571396052c74b98871cee2f4cc5898152d6630b460c8197211e2d8c80e93eb2efe57047fe963d1fe6526474d9503045a0ca403b83ab1dba350c88590131fbe396cc79811113920a9c22e9001337a358ca7e917931523eecb8199df09a6160411c94e12bc264048ce9260a68b470ca1492212a9d39de4e1990307564004cde89cb029601dc1948e772f3a4d1490e907526ca5d3cad289c31cfa315c61699031396052c73b8197211e2d8cb51902d310e306498895a3268a5584b4e98151fbe0eaccf7832900ee4874a3c963d1fe652648599419337a36848858d311ac608b4446853b2aa24a045a982c920422f4c67096932062458c8089130ab4b272474b845d054e17cc745924b2b494d164e1963d1cee3fcc4e5814b1cfa065c84794992166568c1d58077045a00ccc72888d268939dec8198dd06523aa48e192211386640c4e5814b1cfa4004a14908f045a0ca4c4380770756568cd258e77332e59044e1888d2b460eac03b822d0b4245e47ce99f5268b14ec9409550a003270cc8189cb0296621c03b98dd31a258f4194822d1d523e6405590b333164004aa79345055a5ca29a2c9c31cfa272c055822d2002465c11c871125721344269988700ee3aa4c6e98d11f3258f4859998b2c96553ccfa89c7268a3f143e987d9288a5b1c35a8573251d3f164e4845d0562011caf0946f03da3f129a2c9c3138e245c8008ea931ba6344c818f99310e58f4859998b0156272c0a58077065208b49a291710eee29fca4789c91d7a5954ad796d4a68b) (q (ReplayFast.packedGroup 6 0x1ddc9df967b1cfa315c8de99bd045a3aa49169a1d02a65474c19977904da66bad0ed2b5032e39b4d0e8045114e0be4c7898c524865bb47e48f43267a4a4ab9ad81d2b8a5964c37969b0c06679449398ab2fba5cd486699751f2e22143ac948d11ea430a729c9c3139639f462b9887261a4efcb0798151b42394ccc68cdf18322f8cae7902f237a4bf469889c919ee693cbcc930702a60544a8e9779245a09b49ac915934be515a983c9c31b4234c497e998d19be33dc4e580a51cfa315c9299887261a4efcb0798152f3261848858e531832573c8179a4f260e59144e48285077a2714b90967b071646f411692b52a0239dc8d68191047648b4c6b9555075e52cc25397311d8256a41919779231a3e64ae59818ae63272491683bd138a5cc489d953b23ea5922aaac9c313920ef41c580772aaa12acc3f962caaab27241de838b1396474c1a79555315951064e189cb1cfa39240c895d6b0b734c46d7985b352d66be9ac99aeab975e3c3019082b0ff61fc4e158d793921134c6b560fb10e3064cf3960f32814c364e189cb014a39f462b92fd1f4e393ccc68cdf24a6621c03b8d31337a30641168ea92dae52b48cb95791fe65ee4121914d1ac64c34b2c95cb1386090c5f189c5337a3aa4a568ff32f72453473e957918ae337cc438077183261e461692ef28824db4c0a93eb2fbe5002ae5ccf72b966184bcc981532824beca6e92912575572e4e18cf7014a39f411699bd2dae465c1218be32b8a5f94d2f9456a61b270c4e580a51cfa66f4b6b9579045a465c12192531d5252b47f997b9229a4eec6b1930d24a6572c929998d2949572eae589c3337a3aa4a56838b00ee08b49b78da1095a5f1cadb97791f32679485955cbab964a7cc135029b10e30649888cdf17c65104c0a8bd3205150061218e7d18ae621c60c8c2d2efe4044ae2968733e24b729ddc9c31cfa315ccc68cdf310e30649dd902f17c6271488592fd1f4e394c727925300ee34c4c3c8c2d28024bbca20936d302a4facb4891632fbe5dfaa00d88718324eec8178cf7349e5004c30960f352152964e199bd2dae358c4e580a51cfa08b48cb824317c6271475494ad1fe65ee48a68c571c9e337cc4380771a62529460c9879185a2f4c9a097df30665f74b628885242e2d4cb0194dd1fc54d064e189cb014a39f411699bd2dae465c1218bd3205648145f18c571a62621cc3c8c2d139233dc6b193411386272c0528e7d045a66f4b6b919704862714cde8ea9295a3fccbdc97bca6835f749a098f6b06730b4c438c1917a640ac90293eb2efe337cb43901725b95f7e4e180a5045a4f04a1997df3066418429280f525224a4a94fc9c3139246f403b89cb045a5f1c94f55cb9b424dba814cc2d310e3064c3c902b26da4fac73e8c5720224d0481458279b5e609a8c1ca3907ba49828fcccf525ba5faca7c932eb31b494ccc691f90592460c4e183ab13960294cde822d237a677486f83232852547495a96e0a307270c1d5822d00ee02948c1925323f20b2401989cb337a46f483a987121be474c9b281ab2a3a4ad4b7051f9938608b41d5807723f166364e18e7d075601dc4e580a5045a054cafb803101b2037c73b52539386271c1d5807713960294cde822d1cfa494c8c18275237a5b2c1c5998d21be12ac253951d2a0239dc11d95cb22fe0ab4a1492b52dc139de4e199bd045a089c872967b2dad54064e180a509a6091c872580f832e4ad2d2fce7d18ae30b4d2f53519386272c1169350a4a7270c11680a5138e0eac92959bd9386621c60c822d185a39f462b8077337a679cc07981532825a7497d95012d662d8c0528e77138e0eacad19182b01f270c6b1990333de603c7fe9887183266f45f199e72216272c6988d431cfa30b47ef80ab015202945b192fb27d6518cc799847337a689c4e25847938e4ee4c2392612a8a45e4a8e94229fbf270cc8199ef301e3ff473e8c57310e3064cde8be32b9e3f7cc3c8c2d211e40044e18bd31cfa640c4e5822d337a2714b1e98d127da6374c4393b92e4267d477a8197232e3684ad183ab294a358ccf7980f1ffa596462b8c1917c6573c7ef8077221634c46a19879185a2d4ca2796032d92697cab094dd2d264b7480c98f334aa4c3cbee936ea11f2d8c97d93eb211e58ac889508f938666f44e2870d16c658f4c6893ed00ee6374116908f07565c84d1399f529323bd40cb955b2566270c90799bd138a58f4c6893ed31ba621cc8193b92e4267d477a81971f3233846d095a31ac659647df8c1917c6272c69899ef1cfa315c930936f2a8a59d4bee8f912a3a5f94aa38ffb23aa5064b3e52b393921e04ced92b2a11f66f44e29a27138d611ecde9468a8c7270c73e8c57310e3064ae78fdf30f258ae9a29692a003271ccde9a271389603e4e1980f014a640c80083ab337a271403b8d3131a258f411693ed2e42689cc0899db2fa5603e4e19887320666f45f189c51a6239f462b8c1930f230b45b192fb27d6689c6709011268b2d4c8b65a27af16689a800c9c71cef66f44e2978b2e4267d2cdec9c3337a39dc4e3891719be40046d099031396052ccf7910b1a62350c73e8c5731ba6344b1e8d6306523aa46169345216667d4cc58f9d2e42603cb15902f28c6611c8de908f1f2206a49c28c412d3a6054b4898f32b0650d44e19903308e621ca3189cb0296) (ReplayFast.packedGroup 6 0x4bdcc3c950117a640ac9b693eb2efe5a4c11680772a9e064ca8e8da11d4236ec0cb8d311b5e41dc75c977b19be5284a0d9a88aa932724b8e8ead2cea55248b89053138e5a24c0955499386272ca8d845108965524a599602aa03270cbb38f8f045a621c03b954f337a5b5cb3d8e7d139666340c98191032e3aa4a8080f3235a48b492f94e5341247d486e51ad9386272c7c7822d310e01dcaa799bd2dae59ec0c98191032e46b4a72917120a639644e393bf2851540673e89cb2a02275cc2d91ad213253949328e592ce946b64e18e7d139666344e489c5014a08b48d68ea90c0662acac0576793863e3c116988700ee553ccde96d72cf639f44e5998d138a064c0c88197014a3aa4bb395f90c065a6ca1889c32bf236bc116988700ee30b460c8f8f2d66404c73e89cb1caa6634cf3969d18ae605497b954f138a36847508dbb0326065c698951d17a640ac90293eb2efe5a4c83b8eb92ef6337c8088d632bd950c6a8091ad13ae68bcc2d89c9124e62aca18585b939648b4226925eabdb4f24d4b50779cfa272ccc689c518ae621c7c796b3185a3064cf3969d302a54745e9902b240a4facbbf901325ee5a4c83b8d3113960abcaf68d6330b6272283bd69b1d5241dc86e4ead9cfa272ccc689c51ac6616aafcc9c3045a621c03b80a52ece30b460c8f8f2d66404c73e89cb1caa6634cf3969d18ae605497b954f337a5b5cb3d8da1032667647508d31213257e40a9951d17a659d4815951b240a0aac1578ead1d623ad49f58d63262a618c20895a92efe0e44c0e8d55324e4032afcc9c3045a029473e95f921c939564e18f8f310e08b403b983f33b23a84aa78e7d1396395472680a5337a045cc2099212fee49b40f1998d2dae2714b3d934d29ea5a148da89c31f1e08b4c438077139639f4a7a96852a023a84c1f99d9022e49b40f18e4d1caa64841fe84392966474a8dad1b524c64994a1490991cb25d9ab42c9c313963e3c116988700ee553c7508117032654748da84212d0953d64e198871f1e272ccc6822d00ee553ccde96d72cf62714bfb8197014a3aa4a7a86032d3646b49218153116e4474cac89c8a69b270c0c98197014a488c0a9934d21c93e3e7c789caa0fb271483e87bf1ddd3e3e7c7930d337a3aa4b37819728e55996b3289c2acdf270c73e998d138a0294116989d337a3aa48c3966f124e59eca02984e9f1f270c4e48f8f054e4c34b3480a5337a08b47548e7d331a2714c078fc7212a270cc078a111f8e39f49868f8f13920a9cb3480a5337a08b4754903b1f4669349218197232e5f84229953eafc3270c73e80a5045a66f4b348ea92486065c8cb998d138a62744e48f252fc2180ca3591f525620ef4c0d95d6a12b5a6c84a8f8f13920a9cb8a5095a4863c940cb8603313a465c1de9095007e4ac48b0946b23ea3e8c8c7553f93920a3ca9f580f93864c34052969b138659a4cde822d1d52490cc0796a6b31b270c052814b048639dab32d5452bad51064e1822d310e0ffc1fc81b2ad4366f4b50556d9fe65ee4859872d2ad93e3e7c789c5261a5c84a2089c3138e245c03b8e7d014a08b40cb97b9232e45340709664a88366f49868ea928e55a8689290b89f1f270c73e80a50296090c73b58a5acd266f4c528efd1f1d5446cde8ea92cd25444b509242a4a75c847c956c9b10e306461696c8a13b5c8448b909d1f25412e892988ca61b270c986904b24a601dc05299bd045a4a44a20967b331a3fccbdc914d25756636a20967b337a3aa4a565441938646f4a2089cb331a4c348259253337a3aa49019171245a49ec7cf93bf2b9e52b293dc9c3237a51044e580a51cfa08b4a8e98a91cb249ea901d2031386272c73e9363138a494cb908f9f2f1644947c95203938602948de9441139639f49b189c5261a5474c5495d721ca480c0cb8f9530e207bc9a655cf9386272473e9363138a029411681972166627429f8eeea77f270c7cf89c9139639f49b189c5277e065cb9690b2a77f270c052822d00ee4a44c0989c3014a08b493d58139386272cab396011cfa4d8c4e18fc913922714bb287d723461f54cde8ea92d3653d492186fd25462762727d0b329594c364e18d63261a59eca208e4f3026272c0528e7d18ae663466f988718324efcae7902f33ce2714ab396011f4e494c03b8d31337a3aa4616960f1386272c052930d277e2714b3d8e7d18ae0e2c8de8fa7331a34c425691e32b6e0c8ca8e95d72a0239dc0cb98c5138608ec13c9887095a01dc4e599bd045a3aa445383f107d65e341e481b1116e5674301934d1fc244740f8926f13920c1ca5958c5b18a40a45e9902ab18b270c05289cb1cfa46f41c59887095a56dc191951d1cee08ec986967b2bae065ca80822d00ee5f1cbbc91e3074a4efc4e298c51386272c986967b014a39f41c59887095a56dc19195d7032e4efc4e2822d237a54748d68d631c9e604c60c99e718ae442c97e998d19be494c03b8d311d5230b497787772fbe48149dd93eb2efe51ec4e1822d00ee5f1cbbc8f992e424cfc7c98603210551ee6a18ffd2cb23efca3d89c3045a621c03b97c71ac630646169653202e47e2a3dc9272d36180cc55947ab18b2724916804522be63141ff946d269a07c4bcf560f9b42583cc0a8e532d224bbc3bb97df240a4eec9f596452efe4044c2d97351386114c14283bd014a))) (q (ReplayFast.packedGroup 6 0x4176cde905d1b5e2394b1288e3221e3e5a85bc9c50e1a42da82ec9c70e5e60c43bd891719be358ccde971120ba271c39798310ef63bf4a4197a31f2e5b8c42793d6a0bb6984a2b8cf720ba660a94ad1251f2545b64e19483185a621c60c8b6325f64fac5f18e7d18ae61e45a9916ca68b270c66f8e7d18ae621c60c948316c65a8c98892fb1cae605461693eb17c661e49a29010ad43270ca4189c7138a5e2c66f8be3185a621c60c8b6325f64fac73e8c572d464c4472b981528c666f4c3c96a1032e3fccbdc90b3322645346988b5322da40448898bd3266e643cae289c31ac659647df99bd257652bcc4380771f3e08b475499a3122e5dc4ac2872f2eda06bc94a89c300ee358c116968b2f9a02a4bee958d1e1d4a56948944f1cf6478c9e556a1938e2714bc596a0a797358c93088d92b65643e4e1948316c6621cc3c8c2d22da643cb43500ba9062d8c8058cf71392621c60c948316c65a8c9888c2d27d6395c9e54f879f0e4a52812d9bd1d52409492150799d52271483c90dc9f1f66f47549472a907358c4e189cb1cfa02941169483232e090c5f18c57310e3e3cb598c1930f230b472a977f27d64db45e9902a9cab270c0528f8f13963954c4e9887290608b44e390171fe65ee48a68fc31a6212b42538e7d232e08ec12384ab2c86368466f8c2d18325acc8098c57205e55e4b4e98152d22090c4e2918b337a40448899645240a5f94ae296592dc24dbcb3d97dd2d8a5b24bc792dd2e5a4c0a7e1c9c300ee271c116886f0686270ca2e8fc2a02f39548c599bd1d525a6c92154839caa66f48c58ea9032e5a6c92153b59a624ed419b9482a40b30b4c438c1917a640ac90293eb2efe405c8ea589db13a272490789cb19ee395473e8c57185a621c60c8f8f2d66404ccc699e72d3a605497b8e5b237a34c42568da134ba270c72a84ab094e39f44e5989d13920a9c052822d2e2a270c4e5989d13925764aa29428ae2b465c11d824729c25c52d2eda5d1ac64facbbf988f22b25facb6492dca37b66f475491bd032e51ca8dec9c3313a27241de89cb054e395473e80a5337a08b475491970476091c1d584a709560d048de94e12b7e6454bda89d7230e0a242268e8eafa73f24be95017a02e4b72c4ec9c31caa462c73e89cb014a66f41168ea9331a5a6cb7089c5248659ec0cb97b9256a62747e396652551551e0c881512a8d39564e198871f1e3954cde822d1d5251cc0cb80772a9d39564e18e7d18ae272cc438f8f337a08b403b954f1caa3684cc696d72ace58047b098631d4239f44e5998d28d13a864e18f8f045a621c03b954f337a5b5cb3d8ea11b76065c6988d63264e270c7c7822d310e01dcaa78193337a5b5cb3d81911ac660fcab4819733b23a846988e5119be0eac16391d29ca3270c88598871f1e5acc6168c1917c6679cb4e981530f22f4c815936d27d65dfc67b95c120264bdcb4989cb245a27146dd80771ca266f475494572bda5ffcb8a828f07ba0c8c76897270c065a6c25984bb248652cc95196f306c6350c80697e5305e3ee437e9a2ea64f271c67093272bd9618e4e18f611f1e621c1168077185a3064b5990131cfa272c72a998d17c6679cb4e8c57302a4bdcaa799bd2dae59ec6d08ea11b7634c4052987913924c54c3183ab17a640ac9b693eb2efe5c74756988913863e3c116988700ee553c0c98ea11b7639546d089c91cfa315cb598c2d1832272ccc68be333ce5a74c0a901325ee4c54698987930c62f4c815936d27d65dfcb8e8ead2a8a5472c44d0e52a8a474ca1482c52bee037cc445863938639f462b98871f1e5acc6168c1913963954cc699e72d3a605480992f7262a34c4c319113045a01dcaa799bd2dae59ec6d08d632c8a61ba7b0c9c31f1e621c1168077185a3064b5990131cfa272c72a998d17c6679cb4e8c57302a4bdcaa799bd2dae59ec6d08d3130f22f4c815936d27d65dfcb498f612e3a444c98789c31f1e08b4c4380772a9e06440c98ea11b7639546d099bd2dae59ec7b089c91cfa315cb598c2d1832272ccc68be333ce5a74c0a901325ee61e45e9902b26da4facbbf96931a625c74756905329ca5514a8e530fb03a5714987986e9ec3270c6988f8f045a621c03b954f032e06440c98ea11b7639546d08e7d13966634cde96d72cf63d84c1f95692ece60dcaa4922d2a0241dcaec9429064666ea83bce7d139666346988c5719be358caf6d8871f1e5acc6168c1917c6679cb4e981530f22f4c815936d27d65dfc8088daf20264bdcb4995ed138955264e18e7d18ae621c7c796b3185a30645f199e72d3a605480992f730f22f4c815936d27d65dfcb49967b138a272c1d58d6319be40448b1964530de48b4a808daf2bd954064e584531d1e0f74a8d586fb10e3e3cb598c2d18322f8ccf3969d302a61e45e9902b26da4facbbf8cdf2022271c6b189c919ea60748ff90172b8a4b74b2c94f92d8a61baab4c9c303c655a27b0cf6113855d9e4e18c2d310e30647c796b3202639f44e58e55331a2f8ccf3969d18ae605497b822d00ee553ccde96d72cf636847508dbb032606440cb8d3130f25d9ca8081532a3a2f4c815936d27d65dfcb4995491386272ca8081531f1e08b4c4380772a9e064c0c8922d1ac641dc2299406a0ef270c73e8c57310e3e3cb598c2d1832272c72a998d17c6679cb4e98152026) (q (ReplayFast.packedGroup 6 0x4dbcb6191792d8a054ca8e98212ef24b0496e99dd06ee4554ab04e8d93863a348b48daf349a4d14c4397811b42561c9e492cf2f723fcc6988be3185a3064a418b6325f64fac73e8c572d464c4472b981528c627143868d631ff641f4bde8cf72b826a5a746c9c3349a4d14bc0958727924f7c96797b91fe62714bc58f931d1a2364ac253c993866934698988700ee561c4e59345054e483cb3d8be3185a3064a418b6325f64fac73e8c572d464c4472b981528c627146b199bd1d524f244e19345075601dcac389cb054e59ec4e299bd045a3aa4cea8453283a245c7cd8f9f306256143979179248651748c58e8f1f8e054ca14938b2c9617ccad9863932723dbca22946b0ae6584a747c9c32b0e272c9a282a72cf6114c92f82c721bd3e6e4e189c52b0e4d14b3d97212f16272c7c995451f3654747479025058e437a9e4cdaf22d24494b4d93c924864c848c590df2d96368416382b9352e6184c038e7d18ae621c60c948316c65a8c98892fb1cae605461693eb138a66f43bd99d72c4a33dc81c9a66b00f601c81388f923ea4eacacf8fd11dc26522c03c9c31cfa315cc438c1929062d8cb51931125f6395cc0a8c2d27d640e4c03977f2f4e5c22d26d9bd1d5251cc4e19a4d10de520c4e2978b20f2245cb90873b2cd24d141d5988700ee561c4e582a72cf61c3473e822d032e5ee496790b3229a3e7cac28f531fc23c94cea941d34e2564c8bc96c30be63dbca2e81532a3a06cc94e87ad25960c0c3d8858122ea3f442de96f1292d3c96b3495872cf627143868ea91e4a180ca4f946b1f2e14ccd11989121523f1c8949598a0f3561c4e589c50e1a3aa48fa845320f24b3c8598603293e45248545a4da8d2270c6b19345241e39f462b98871832520c5b196a326224bec72b981519c23feca508be3185a4faca318b531d064754b8c95871396693421f8da12c8a3bac1d58077054e59ec116982127fe5714b2c926126de114cbee941d2a8a0a3c8bc950524fa5de47c882bd2df24b2ad26c9c31cfa315cc438c1929062d8cb51931125f6395cc0a8ce11ff652849a2920f17c62d4c74191d51dd630b49f594632e322714b908bd32cd20eac03b958713960a9cb3d99bd045a3aa4aa69a4d2d5e490c0cb92e72a0267547fc83dd015241fcab5944f1d4e39ec2538337068a0d0492b94e11dca38fcb3499bd10b6526439892a511b2564a71fce3f2d5a0b7ca554e3f9386621cac3967b268a08b4b5783ab13960a9caa68077138a1c3473e95011ff20f7471f80a920fe55aca278ea71cf6129c19b83452596495c9d394e11dce3fb2973c9c319c24d1490795872cf6520c4e2870d17c639f462b8d6316c6621c60c98791d5230b46d7907d1e4a33dcc109039300e442c9ff95c525ce59647df910334c5561ecde8ea92b0e2724d3998871832520c5b18e7d18ae3fead39da73230e34c2d39c9c3337a3aa4a5697b92dae4d145f18c2d310e3064a418b6325f64fac73e8c572d464c4472b981528c627146b1822d16a669cc77c98a5237242cc8c580771f3e0eacaa79a6f2c825f3405580a931466044a2c958d222657146d08e832cb23efcc1d936eb4e7270ccde8ea9295a5ee47f996d7268a08b4c439a730b42166ca4c98a523723e7c8c5807707565a82d39c9c31a86272c9a282a7337a3aa4a5697b91fe62f8c61698871832520c5b192fb27d639f462b96a32622395cc0a94631ac669cc67b988f2b824414bed932134c23ff4930922708a6467415c82bf21be546c4539696ab0f270ccde8ea9295a5ee47f996d7268a08b4c43888d2f2a561c95d85a10b36526499e98a523723e7c8c580772d4169beb6589c2ad43553cb659640afb766f47549186b4e766f44469586b4c339f462b98871832520c5b196a326224bec72b981519c252849a2920f17c630b49f594631ac633dca2c94572b8a5c64b2c8fbf2fba6984d39936ea6a3272c2689350aff35fe43be98a4aa7339f462b8d632a725f6c96e9a88a68b271c9a289c52f165c84b5090b334dd5a86b5089c72b0a4d1448b877b1fd63db44e2978b1dfa54440cb886f27b260c47cf873b2cd259ec4e5870d1ea63e5ca4fc70d1d52180ca4f8f411e7659e29a2cd31268a45b466f8e7d18ae621c82e94331832520c5b18c2d138e2714bc59295216667c496e96872b8a2f8c97d93eb2d464c4472b981528c6444c6b196591f7e4754b9097b9229a5a84b0095670e1a66f4754958b28d245a430192d7293e350c67b910b271e1b3cd03932ea0bb520c4e2870d13965a84b3d89c7122e4a540cb92cf27be5e2c8598f9f0e5e3d4cac297212f72453473e8c57310e30645b196a326224bec72b981519be45b4a508be3185a4faca318d31268a444c82e4f53938601dc73e822d1d5217b47a988c92f8e3d3cb61858102a65474bbc92caa52b270c73e8c57310e3064a418b632d464c4497d8e57302a337c8b689c52e42271c48b8be3185a4faca318d31268a444c03b96a12cf65e2c4e5870d1ac666f41168ea916a64a547cf98310e5e490c8c590b70afe350c7fe910b2cb23efc88793c127ba3a1ca2885ed2c9606c4461819307e20ffca8e8e83240a457cc59932ea21f520c85b8573138e271466f978b2d4234c49a28be3185a621c60c8b6325f64fac73e8c572d464c4472b981528c6444cb90916d29424a54ac2877b0e1a) (ReplayFast.packedGroup 6 0x64f48899a9724c25e3cae28b531df25f945f294c31d065faac9ece7d18ae621c60c948316c65a8c988970517a64072c22d69b19ee42e473e8c571ac6621c60c948316c65a8c9888c2d205a66f439d9845327a63e46a18ffd11064984904969d302a4bdc72d98c3311e5dfccd293eaad8b270c6b196451cfa315ca4198872fca5714b2c936f2fba5b14a7c8b531d062f94bc595caa04b270cd26845d029639f405582b12a1e4092ad0c9c3217266f475494ad1fe65ee48a695a11e8666f4bfc918b2dc15fe64e195af1ac6670c6d097f930c230b4a418b632d4640b4c438c1916a6672c73e8c57302a4bdccde90b9244e223472d91132c8a3aa4a568cf72bca3ff4b2c8d3100ee69341169a7d26de5f745e98917241a3fa47418be52f1642cc9e595849e873d0cb7059c39386621c03b90b9337a08b475499c3138601dc7c59a4d029642e473e99bd2cf65484a0889c92f0e443499e952d1386693473e822d07de09cc1fe98a926b9670eb6b94ad2ff23fccbdc914d095a5684ce1840523a562a6c5491791db53e2e7c589c2b0c3270c03b9a4d029639f4c3089c92e124c84b3d95211f165042990ce7d18ae5fe49908d3119be402ab84cb53138639f462b98871832520c5b199cb302a618467b97092b8234c4bfc967b2cd2623caf99a4d139211740a590b9337a3aa4741992917ca5e2cc928cdf21aa0a9c921925f2f7242ccd1f98f9298a5612c92c9c317a639f462b9887183230b4a418b6333966054c4794571dd6649497e95cd32655c265e9920cb0c33e0c4e18e7d18ae621c60c948316c62d4cce59815337a42e48ff97871a626184b848e8317ca4494cf2978b24a53e0e5a98bd3241b270c73e8c5729062d8cc438c19185a48347c150b9938669342cd99bd1cfa168411690b9257259ec75494ad21664aec4e399e51386693473e85a1045a42e495c967b0b36165c8dc96691a62442c62b92bb19be4a446a1900b281a270cd268e7d0b4208b485c92b92cf6520c2cd8597236646e4b348d312216315cc438c19185a2d8cce598152d4640b497b92bb19be5a449488d4331e666f4c528ea9295a42cc4e3872f33464de49c5891727954a464e19a4d1cfa168411690b9257259ec2cd99bd1d5252b485992bb2ce6271a95dc9c3349a39f42d0822d21724ae4b3d859b0b2e46e403b99bd314a4aec9489887231659a452b97f51cce5b2c73d58a59386693411690b91396685c11c859b337a39f42d092b92cf63aa4a5690b31f3e165c8dc918b310e01dcaa7964b2cd213442698ff322e21decbca89c713920eacca291f2a367270cd268e7d0b4208b485c92b92cf6166c8d989c7314a5e028d9c9c3349a39f42d0822d21724ae4b3d99bd0b2e166c8d996972316680452b98873226453490b807720ca478ca275271a8ae4a2aa27d44f1cf542e62cd8597337a065c85c89c30322065c2cd85970b4266f475492712a22627c45089ccaa23490c8c595112a525414bbc5271a4e24d245f2967b109e216cb009567032e522c4e18e7d18ae621c60c8c2d29062d8c5a999cb302a69349a48be52986337ca5089cb2cf6064c0c88197282248b46d08f8f2a8254e474191d4aa83270c6b1967b349a064c0c894111b4239f462b9887183230b4a418b6316a6672cc0a96a3205a4bdc9a48be529865a4c4e58197245a3e3c66f94a11a6253548899645138e49c496d93eb0b424fdc427885b2c02559c7c88bd32a82595cc878fc92eca57148d19659319a533aa45c9c31cfa315c616948316a66934a618cdf138e33d411689cb0296522c2d093f70b36165ccde8ea9334654449218d31303a3efc6d0972523461ad4b63857331253efe4e18d631cfa315cc438c19185a520c5b18b5333966054a6194a123fe515c77595c52cb25a8c81692f72d265a947df85a113964fdc9b797dd267e479c3009498a22f270c0c889cb0326414cd26814b222e597c0b195f7244549c64e18e7d18ae621c60c8c2d29062d8c5a999cb302a5a8c81692f7349a4d245f294c32d264b6c9f5967b0b42272c9fb814b109e216c0c98191032e358c4e48cf724e25044916845d311e36847c790252f4a34c48c595c1222659147c389c719be515ca9c8f9117a65504b2b990f1f92571492696590e5e4dbca4c97dd0c02479aa9cc9c31a6239f462b9887183230b4a418b6316a6672cc0a96a3205a4bdcd2694c32d26272c6b191331b5e4564aa095389f0f270c0c981911f0e69329a4c9c32cf608b4d2689cb0296522c0c98191032e059c9a489c924e248b47c7902523163e1c4e1967b349a08b4a4189cb0296522c0b381970322064c9a489c9245a3e3c698925f24e230b45b196a3205a621c60c99cb1cfa315cc0a92f71cb6213c2cb8d63138e337c80591132306270c4e39a4d109e216c2cd85970b42595c7e4909ca30750a47cf9183311a3ff27c3d5291d7253f29a4c9c3349a59ec11689cb0296522c0b285a127ee213c42d96012ace064c0c881971d525c84a4c8f9f1f224d244e389170e5e3e1ad26d483138a1c34d2689c926e24b5ad26c9c3349a4d14c4397811b42442c7468ce11a620eacac389cb054e483cb3d8be3185a3064a418b6325f64fac73e8c572d464c4472b981528c627143868d631d524cdc7fd94a12022458cb22860328d233dca2c9a6128ae57142bf91592cb23b5c229941d2a8a)))) (q (q (ReplayFast.packedGroup 6 0x52cce189c72cf65d5486a8da12c02559c6708e7d18ae358cc438c1929062d8cb519311045a30b47ce819123e24694a3e95eb1b5e01dc1d5824522d24a2474596b9271606cc25384ab2c8644744e48cf7327a1174153994517a640749f58e57302a5e6497690f11112661cae8928b050a44aca2b52ed9cfa315cc438c1929062d8cb519311203a395cc0a91691b5e57845a9920ca513270cbaa9a4d3386271cb3d814b23e245a46d78e7d032257aca41947d21aa3684b00956719c242e462b8d63310e30645b196a326223aa48f591f508ba05844e48cf525b64a2444692ed1f9a395c89f8111305a46dcbb4981516a6408493855e199ee5e644e490b9349a358ca2b95e126e64a2a88ed9bd1d52490cbdc91691b5e368485c8e7d18ae358cc438c1929062d8cb519311185a22349768fcd2f2a4474ac988650c061a9434e881f17ca585c6218d3125b614ecb4e93eb21662d4cc0a94632efe4e64a509a8930d26a4abaac9c32cf6670c4e39a4d029642e473e99bd087e5d544e4888d2cbe06441ea906f2bd60584d43565f938639f4d26814b2cf65484ce189c72cbe0f4c8bc96c3222e4392938d79924e1670e4e199c31b426184c438077349a052c85c8e7d18ae358c60c948316c65a8c988822d1d525684b3d95672c023fccbc389c919ee2f4c48b901d2e0a55b48258e6d1c82390c055994b0562011c7ad9507204a5b0ca8793f719be59a495194571a6268c4878938722165874b8897771f715876bf2900d1a8658742bf96e3216a633493998d29cdb270c825978719ee39f462b98871832520c5b196a3262256847f989c917a6407472b98152ada623cb829a4d029659eca9099c330c201dc73696751f3a06449c491f12a8e51f4b2585f319be515cb5289c3122e368403b822d1d525a6ca40909f1a625b14d2c98af1e0e4ecc9ef99c4a09755b4c438c1929062d8cb5193112f0e39f462b95a11fe627245e9901d2e0a245cd26845d19ee59ecce1986102965a6c82595af265a65fca2b8cdf054e0b1c92f597f938639f462b98871832520c5b196a32622407472b9815311e368403b8d63045a30b4b5292612b8a3ff4cbf8d3122b269acc5798652a9e4fcc5f2504b93865e1c67b8e7d18ae621c60c948316c65a8c9888ff317a6407472b98152ada623cb8299c330c201dc6b18c2d2096270cad08ff32f0e2724b0095673386618403b99bd1d520eac90791d3325251ccbdc9844a097337ca2b96a524c257147fe967332fe34c48e99a6b076261948258be4aadb2f4c5a9920cb2ff66f4754886f28e665fcab6578793863fccd26814b2b4259ec03b90b9337a22343bb9787292a40cc22e99cb054e497c16391d2b397270cad08ff32066245c6b199c31b4266f4a4190b92f0e618473e8c57310e30646168b6333966054b51902d25ee59ec95a9693222659146988777111a52548ff8077045a337ca5096871386520c5a98e7d18ae621c7418be50e1a15049b8978b2e42643439792d0ad0f5a1c8ea95c522b259649b797dd2d361d648e997892b5e0e44996834f064650a4055906533b64fdc9a993fca853270ca41888d1cfa69340a5967b2a425804ab390b91cda50a49c4947d1f9a56ca819c9c31ac6670c6d099bd290642e4bc398611cfa315cc438c19185a2d8cce598152d4640b497b9a4d02965684b3d8ff3256a5a4c88996451a621ddc446949500ee40cc4e18e7d18ae621c60c8c2d29062d8c5a999cb302a5a8c81692f7262a33d4cde90b9221a21b4bc38d311fe65684b0095672cf6670c6d08077349a052c6b1822d0afe4f8cb1f8be52986623cb4495a12cf6520cd2690b9337a5804ab3910d10da15fc0a5933f2d8e270cd26822d26395b1eb3092a30eee3aa438896c71e7a5f24a108f5f284e247c4ec5689a1ca089405594292d1244cc7418daf275940ce7fe91d32cb249849b79033056a0b1ca7252b596a62f4c9064ff393865684b3d99c330c2621cd26814b217239f462b8c2d29062d8cb51902d337a3064116918b1fe65e1c69899cb302a4bdc95a89c3185a520c5b196a3205a621c60c8ff3339639f462b981525ee66f485c97871a62462cad0967b33863684c309a4d0296358c1168ea933ca270cad0967b23164094d26845d185a520c5b196a3205a621c60c8ff316a6672c73e8c57302a4bdccde90b92f0e34c40a5952133863684c308d63045a59d473691eb1c9206449c48cdf2ad651f42f996911f06444cb229a8d349a4cfccd090b32cc16a367fe965926de5f74b438e8317ca4dc4d4659e59b5e5a6ccf29169248664ac85999a11f065a4cd4b52b5a62a444c95a933f263a598295acd631b4259148c599bd1d523ff4b2c926126de5f7495a81972d36490a95ac9c3349a11545a98e7d029659eca90822d256a02acb3a91eb303a2f4c906531db25666848594ff3b49a052cad099c330c23fcc4e195a12cf6462c4e49025349a117467b98870956129c73e814b2a42670c6d0986118ae30b4a418b632d4640b460c822d2cea39b48f5931d1f3a39240c89389025e337cab591a528fa06bc5e9902f048a590c620901d31624c049f598152efe5e64a2b97192d8a34c439d923a9fe7270c67b98870956129c8c596012ace59ec6d09a4d1cfa315c6b19483337a08b47548c2d1b5e5a6c8b49243032e3fccbdc992b234a0914b2198451a62) (q (ReplayFast.packedGroup 6 0x3e5475d8ec52ebd3b0e4e190b9138a052c11e822d310e061c8c0807723163b0cb7996d12c960e240ec81c71f025dd2795c9c3217239f44e59523111a590c8cb85a11d521c34bb185412a965aec35593a529e63cac83453a5897e42e44e18e7d232e590c2d089cb2a462234386954b2ec61aa42a096b527364574c6899032c7a0ca405480ab1d5201dc11693a5344e4fb44e391c333324a04b9097d2a32f42e44e18e7d1396548c754988700ee061c11691971f6a1c440e289c5036e462c91198d12372166cc5389c3217239f4116988713963ed44e2818700ee465c0e281b7244667bc0e783292a0607441208237230256c41c4833b067a689cc9a58a79392629c3549220a447270c85c8e7d310e061c11680771396465c0e281b723165b82908c9c32172621c03b8187045a48440e289cb2172270c73e822d00ee5f1cb218187232e168405580a922f2488c13991f713924574cd8952cac8742e44e18ea91cfa590cc8189cb045a621c0c3807733de4c94c68963d065245c4aca90b913863aa4b219903264a272cc68963d0652621c0c3822d07565e544e493510efa45348598f9d3316470cce48f5b1f214d464e190b92f2a272473e964332064d441d5822d310e061c8c08077139667bc194917124fa66ec85c89c31cfa590c19499ef13960eac9a89795139249f4ad1952310a22164c689171231646e478a95512d72072c0e4916b235256c2b5cd0b91386640c4e58e7d030e08b48cb89c9310e568c1d580771ac60ca4b5c93652172270cc8199ef221634c46a18cf713923b8cc798e7d310e568c1d58c191396548c5b196a32622315c1c7833d329e2f4c7ca901d022265049dc981530223ff29b2d36522f255ac8bd941730865dbcccb841922dd66eeb6899bb2a9e592cadd99972ad607641c484d329c556564e3877d0eee453485991b913923e74cc5938b2a9e3cb4b2596d30be607140e581c91eb656c47c8959507120a247e39773044a0eec268971721da11347e791432a76643293ec9c3217208b4c438187230201dc11b8241038a07440e781b72b620e2419e9934af2b270c85c8ea91cfa590cc81807713966344b1e8329030e08b43c0979521663e74cc591c32c9645e40e29196a77342e44e19903139601dc992822d07564ee4930954522f23e44018927cac87272cb218f1913921e043bf8e4e9e333aa48fa845d08a627143018f191ed2393aabec9c300ee55f4b915643ac861e043bf8e4e9eb7270c0558f5ab25f42e42698241325d590e4e190b922e239f4c438187045a590c03b900931be076caa7917b2316272c85c89c3310e061c1168077037617cca8193252302271c1d589c92d2e08dc12094e123f600c47c8828904de6a2a8fdc9c3138e0eac8fd92552e8656bcb7b5697a172270c0c3822d232e45e4b4b88a726b5402685c89c31cfa08b4c4381872302590c4e380771392483c67b8ee319c245c460c8c5720123684a20903b1396548c5b18d6317a65a8c80e931132826054bcc9247138642e48b896432882272c11689c9138e40ecc43818723020eac03b947f2cd262dc85c89c3045a27244e3903b310e061c8c083ab00ee45c40ec954d08761104744993f1f2a55ccca796f5068a40d2c5bc1b72a0653c41a28337316e53fc92b8f95050a5fcccad8eb711fa50acba39a17103e218a923cd3126a25dbc0ec954d08763a24c9f92471f2a0a3cc728daf1ff645a4a2b90c0aedf270c85c822d1392271c81d9171310e01dc1d58187036e53c48c5976f006655ccb7a91faaedf270c85c9887030e08b403b81bb138e4d448c083ab13923e54bb78285327e09d4d1b917f06ce3adc1b28031285658dcbbc5441a172270cc438187045a5b448c596e0a01342e44e189c7030e08b4c439009288240ecc4156438efa1dec727cea91c9d588e4e190b9045a621c0c39181048208dcb1184ab2c855c8e4e190b9030e08b4c4397231f6d55ce4e191712b5e1e1ca7f554da172270c1d5954d2ae542e64e590b9337a3aa48f88f8b111a21743c0877f216652b27c5d69b138647c4cde8f8b1392670c4e39a4d2d2e5a9c8c58077075653f44e190d509a62724c4399c3138e13448f899bd2dae08b4b4b918b00ee06dcca296a70756553c1539a4d029639f472380a91cee08e48f954fda9fa09bc8e94f8bad36270cc4380771f16670c4e399bd23e23aa40c88e4521aa134426989c9349a652c0a58e7d1832520c5b196a3262208b461696972d4e5dc4bb6918b1a620444ca28bd3203a508c4e482a734960da4a3050d59386670c4e389c9349a11748f8814b337a08b486a96d72d2e5a9c91e918b00ee4e2c8f589c33386271c1d58323337547ae8bc8e8b23d547c64e199c3138e47c4a9081971f1e66f486a8ea92486462ca9483ab00ee08b4bbc80ab006249f2a90c9c31cfa69340a5967b2a42670c4e391f120a65d5486a96012ace338485c948328fa5b0c8999139111a3f3488f826f21be447289cc9c3338633844e391391cfa315cc438c1929062d8cb519311349a052cb3d952123e2414cb618bd3203a395cc0a9691185a4facbaa913322d236bcaf5824528fa46947d48da1139233dc22e920f34425e6492f8eaf1d723acc2208fbd19ee2724d268e7d18ae358c444998725165494bf84fbd9f7a2d4c9064fbd80ee0eac7de95e1337e0d528f8c9c3349a) (ReplayFast.packedGroup 6 0x3064cf38b6325b66504c0a8ffb311e5e64b8289c913966374b3d81872ce64224be38d63283a49847fe94d51a625434859969b34e23e7c2f98f0d2ad550764e190b9264a3f1c4e4964313965e64153967b08a65074aa29178ace7270c85c967320be39f4c439643045a53b44e2978b00ee061c2bf90b32cc25cec8c59838af335a6c85c89c31cfa590c11694ed138a271cbc5979900ee59ec0c389cb1f8e2724b4182af2ad63aa40e2964b29e2462ca9790b320cd5e667e397c713915a0e85c89c32d06368473e8c57310e3064116964333ce53a45b192db328260547e38cf719be5e644e397051392272cb3d8187264a358cb008f9d1c920544cfc96e92ad636bcb1191692ace515c8ac928b1a622224cbc97b92cc5559e4e190b91cfa08b4b21988729d22d8ca768c1918ae3feab00c9c32172337c7e38cf71cfa621cb2194e916c608b4a768c1918ae3feca2b89c5138e5e2c992917906463e7c4e589c91ac65a0c6d099e725b66504c0a97992e0a5804ab39169290256bc39d965b1a6236bca939159352e342c686905f0afe1fb480d9110a90342e44e18e7d045a061cb4189c7122e621c03b94812d36337c7e38cf72c8653a45b194ed1832315c7fd9457138a5e2c99291791f3e358c8858da133ce4b6cca098152f325c14b0095672cf6669ca1c932d1fae5c64775960527be4a8cb34938b331e34c4ad994991f265f9447a900d28ee3cc46a15605a172270c48b969b265a39f41168187310e01dca40964329d253b44e2978b1f3e368460c99e716c64b6c62b8fc72e0a27244e596012ace59ecb0296f7312a564ca4c8f930be623dc0d994771e62350c7fe926107ba4ed4bf75111a1665cea798c9c3217239f4b2194e9045a53b479889c4a2f342e44e19643139659ec73e917922215a0e7e389c92f8f42e44e18e7d045a01dcbe39643139659ec0c393252d065474b6156e9a172270cb2189cb1cfa59ec2d094991f3e44427e3d0b913863f1c73e9643045a53b4b744fc7a172270cb218e7d2cf608b40c38fc729da2714ad585411ddd590e4e190b92c8639f4c438187045a3aa44e59523232e168405496b5242221747be90f1111e22344e493c5295e5db485c93c51d5252b435186a70d5207140e381c92ee65a6cb708fe1051e0a24acf88e7238a547445991f51f1a4a942e2975d1c9d5db6b4d976ca78b42e44e18ea9030e08b4c4381cb2d365db2a57d0b9138639f4b2189cb232e1684908885d111a27244e2823d295e621c11693c509a23b0c0559779025a052c22e99b5246242e40c3828506da0daca215231a462450c75481872f965a6c0e4976c9d873b0cb705211938642e4b218e7d2422272ca9191970b425ad48858d431ac6621c60c8b632d464c446d0822d30f2315c19499031a6245744e48cf7230227145f2823d278a052c918845d25b61344ca0970522866054c79964517a6619489b95c11ffa596482289c3217245744e48e7d2302271474b91972fd245e4745921113961174b2185a12d6a0ca4918822d278a134411e814b22864124ae385f321e20b94430924b267a3b0cb5896f6a08b41141479312afd3270c85c8e7d232e590c4e585a12d6a0ca48ae89c9230227149188e9708ba08b49e284d1047a052c8a185f305124114b4d90f110c24cf476197e9333546068ae89c92c86465c8c090b9138612fc79b828f1cfa272ca91870d31a2640cb1e8329015202ac2d08077344e5c849f689c733ea0eaccdb8539295266649ed8fc9243a03f493c5181a172270c73e89cb2a461c34c68963d232e168403b964323023c1c7848573344e5c849f689c733ea0eac29c94a90b8a3f24d4c5181a172270c8c089c32172640c1949643232e1684b5a988700ee061c1168fa12a9e42e44e18e7d1396548c299870d31a2590c8cb85a11d52462c91091b90d521714791861f1fa9553eaa78f2d2da54606301969b22ba2724c8183292c8639f44e591970b425ad40548ea9045a621c0c3918100ee57a49b591f52b3e64bc8cc96f320ea477485c969b1d524dac3018fad0d3e3d14b868f96a3bb48840d9964b038a072c0e4977321e2218499e834b2b5e4774ba18eaf044a1344c919a271386271c1539574a0eb42e44e1838b310e01dc0c3822d20ea63247d2918b1e924882b79c9c3217239f44e595230e1a6344c8183292c865ad4754904521e2218499e96f322b646e4354942c9d5f2844a8e8eaf26d145764e190b932060ca4b218e7d1396548c8cb85a12d6a3aa4446915d1e566a1438697630a824e6caa596bb0d521aac78e89c3217201dcad8822d047a4f140a5923108ba1344b5b94f3138642e40c3822d310e0bac17480412ee667248c590f8a9e705d4093813120ea3e84a794f1d9e3a42e473e89cb2c86465c2d096b506523cac9d29a849e3b53cc4938f1cab6342e4b7990f92b616a164e190b9045a271411e93c5029648c422e84d122864124d4295c69e57270c85c91970b42272c8ae80a901563cacb3a90b9138639f44e598871e56548c5b18be525b63064c3c8c57227e44dc5e99864a27f42e44e18e7d232e590c2d092111396548c8b48daf1b42358cb5a99031a62315cc438c1916c65a8c98892db227e6504c0a8cf52b826a5ab3ac4bf138642e473e9887045a27149e284d12462052c11e8077030e59d4a6c9087301a5adcbe28e633336))) (q (ReplayFast.packedGroup 3 0x36846b198dd02a2526ccfc915924c234c4ae2966923365d24c05986932ee6082c6ed0b91386637499291789ffb270c85c8e7d2f32590c4e58fc71392358cbc58ce1310e53a45b1822d29da306462b8ffb19ee679c96d9941302a483cc4794571dd63ff4b829719054e55f4a0e9260b1bb42e44e198dd1b423e7c7e389c92f32483c67b8e7d18ae621c60c822d2c8653b4cf394e916c64b6cca098151ff6623cbc58ce128ae3bacb829719138a358cb3197992a8a272ab31d15924c234c47fe9663220e14e485958ddaf163f1c4e489cb2f320a9cabe578b938642e473e98872c8653a411694ed138a5e2c7e38cf718ae) (q (ReplayFast.packedGroup 1 0x5e64907964313960a9c73e9887183208b4a768be333ce53a45b192db18ae5c1467b9941302a59ecc3c8bd31ff6623cbc58ce128ae5c647758ffd2afa) (ReplayFast.packedGroup 0 0x42e44e18fc71392)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00800000000802000900000000000000004a000000820100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00800000000802000900000000000000004a000000820100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00800000000802000900000000000000004a000000820100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 59, 85, 87, 90, 156, 159, 173, 183, 219, 229, 231, 234] 0x4a00800000000802000900000000000000004a000000820100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)

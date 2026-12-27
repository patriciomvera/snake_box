import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee19c31827) (leaf 0x107607262))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844f891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14624c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd4da2246)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61ec39833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb5563234)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xecdd2254)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba36c6989b)) (.fork (leaf 0xda1ac2682d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3945a8a5)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x11018f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba24c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1da394628a5)) (.fork (leaf 0x1021e434859) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11f88e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x12620c09803)) (.fork (leaf 0x13a26c4681d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xfbdf03de)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c63857)) (.fork (leaf 0xe21a433849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x20238440861)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15a2744688b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdbdb035e)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x126645274))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7)) (.fork (leaf 0x1762744d893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ba36c6a8d3)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2744a893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe65c5388)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xcd593242)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xbe15c0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x101dfc260)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c23827) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xa213c2684b)) (.fork (leaf 0x15629451883) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3ac728ad)) (.fork (leaf 0x11e23445883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd85a9248)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e639c728e3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb956b236)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x10ea1b)) (.fork (leaf 0x1422644a889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xf05d9256)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xde1ac3384f) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da394668c5)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a228448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe3dc024e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x120890)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfedf63ea)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 11 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61b435863) (leaf 0x134838))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023c4768d1)) (.fork (leaf 0x10e18d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x12689c)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e63ac71863)) (.fork (leaf 0xee19c2b837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11e88c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x79072)) (.fork (leaf 0x17627c4d88b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf85e925a)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746a89d)) (.fork (leaf 0xea1cc31833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb155b2b4)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148860))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1298a2)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x2022043f87d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd159b244)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1422741081d)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1528f4))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x103e003fe)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x20230440841)) (.fork (leaf 0x1c22844e821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15224444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd65a5348)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x116a2b)) (.fork (leaf 0x1e61cc29833) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11b806)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13225c4a889) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xee5d53a8)) (leaf 0x1da374668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b634c6589b)) (.fork (leaf 0xe21bc3582f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16224447889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe2dbe24e)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc758730c)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1322240c809)) (.fork (leaf 0x17a2844e88d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x12f82e)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21a433829) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2d452825) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdcdb2362)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e639c718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc05792f0)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x5a034)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14c868))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12d82a)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xee1d439833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3cc728e3)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe75c738c)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23a472869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xcf597242)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13e25c4781f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x102dfe3fa)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb215c2a853)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15626c45883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12581a)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21d439855) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2023fc778bf)) (.fork (leaf 0x13e2744d893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf25dd256)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ba36c668cb)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a626c49883) (leaf 0x14685c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x128820)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xcb58f240)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xde13c1780f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x150870))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xffdf83ee)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c64859)) (.fork (leaf 0x1d61ec3584b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ba36c4e89b)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19e27c4888f) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xdfdb824c)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021e43b839) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744d895) (leaf 0x14d86a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xfadee25c)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61dc39833) (leaf 0x138840))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb355f2bc)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xeadce252)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x2022043c871) (leaf 0x140850))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xde19c17827)) (.fork (leaf 0x1822844f89d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x105e04262)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e6354698c3)) (.fork (leaf 0xce18c23827) (leaf 0x132834))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227448821) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x18628c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd5da4246)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61cc31853) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb6565234)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1101f7)) (.fork (leaf 0x110197) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xeddd4254)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be36c6989b)) (.fork (leaf 0xfa1b42682d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3ac568ab)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x12223c46889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12789e)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e42c839) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc6d8623e)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x18620c21803)) (.fork (leaf 0x1422744a88d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xfcdf225c)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d21c434867) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdc5b1360)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc39867) (leaf 0x13b846))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x4e01c)) (.fork (leaf 0x1762744d88b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf55e3258)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021c434851) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a25449815) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe6dc638a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021f43d83d) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xce595242)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xee15c1b817)) (.fork (leaf 0x17e2844f88f) (leaf 0x1518f2))) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x1025fd3f8)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1662ac51883) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13623c45883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd95ab248)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13a844))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xba56d236)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722844c889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf15db256)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de39c678c7)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe45c124e)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ee3bc738e3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa213425845) (leaf 0xca58d240)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xda1341680d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xff5f73ec)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 14 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ec35863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee35c5b897)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2444788b) (leaf 0x146685286))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdf5b724c)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc357f23c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf95eb25a)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e61d439833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb255d2b8)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e2644b893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe9dcc252)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d638c658ab)) (.fork (leaf 0x2022043f861) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd1d9c336)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4e899) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1318b2)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1bc33847) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xbe15c27847)) (.fork (leaf 0x10e1a1) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19226444809) (leaf 0x141852))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x124898)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722644b889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12b826)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe21bc3382f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14224446889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe35bf24e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc8589310)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x19222424809)) (.fork (leaf 0x1ba2744a88d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d21a433849) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023c4778d1)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdd5b3364)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e63ac718c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc157b2f4)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x6604c)) (.fork (leaf 0x17627c4d893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf75e725a)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61d439863) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc738e3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe7dc838e)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d239454869)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x122894)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235c69897)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xbe16c2b853)) (.fork (leaf 0x16a2b4528a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2444688b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdb5af24a)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d639471863)) (.fork (leaf 0x1ea1d439855) (leaf 0x125643484))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xbd5732e4)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x5)) (.fork (leaf 0x17627c4e89b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12c8a8)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1be36c678cb)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2644a893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe5dc4250)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xba13425845) (leaf 0x121812)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xba1540e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x130830)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23646a899)) (.fork (leaf 0xe21b43582d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2d4568a5)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x148689288))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe05b924c)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021e43a859) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc4d82302)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13a26c4a88d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xfb5ef3dc)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11de34270))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb4561234)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x149862))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12a824)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14622c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x123896)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7a0ec1682b)) (.fork (leaf 0x14227c4e821) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x106605262)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1dc33863) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xee1cc1b833)) (.fork (leaf 0x1422744c821) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x18624c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd55a3246)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe618c29833) (leaf 0x11f637270))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xb5d64234)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xed5d3254)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba36c6985b)) (.fork (leaf 0xe21b42682d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c5b8a7)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x11518f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe0dba372)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e434839) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc658523e)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x14620c11803)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xfc5f13e0)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee3646b857)) (.fork (leaf 0xe21a433829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xee1cc33863)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19a2744688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdc5b124a)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21dc33857) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11d88a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x87)) (.fork (leaf 0x1b62744d893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf4de2258)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1be36c6b8d3)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe6dc6250)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d239c728c9)) (.fork (leaf 0x10617b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x151872))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1025fd260)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xba16c2684b)) (.fork (leaf 0x15629c51883) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13623445883) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd8daa248)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb9d6c236)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x110a1f)) (.fork (leaf 0x1722644a889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf0dda256)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xde1ac3382f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1be35c678c7)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a22c448889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xe3dc037e)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1ec3983b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc9d8c240)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ba2744681d) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61b43582b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3545a895)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3d479873)) (.fork (leaf 0x10f18d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdedb624c)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13c848))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc2d7e23c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xf8dea25a)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61d439863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e2644b893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe95cb252)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x2022043f879) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd1d9c244)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x14227c1081f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x131832)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 13 3 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xba15426845)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15226444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x124818)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023846f8d1)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12163b272))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb7d68236)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1422644b889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xeedd63aa)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21bc3384f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x17e2ec5b8b3)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1a224447889) (leaf 0x14585a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe2dbe37a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1ec3983b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc7d8830e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x15222414809)) (.fork (leaf 0x1ba2f45089d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12f8ae)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d21e434867) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023fc4087f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19a2744680d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdd5b324a)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e639c718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x5b036)) (.fork (leaf 0x1b62744d81b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12d8aa)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13783e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de3ac738e3)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe7dc8250)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239464869)) (.fork (leaf 0x1021fc3d86f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x122814)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1035ff260)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c698c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x133836))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da394668ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12589a)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x125643274))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xbcd722e2)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2744d88b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12c828)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13683c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3ac668cb)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1288a0)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf61cc3583b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xcbd9031e)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x420740c815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1005f93f0)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be36c4f89b)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e638c69873)) (.fork (leaf 0x19e27c4788b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xdfdb836e)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021e43a869) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc4581300)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422744d88d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xfb5ef25c)) (leaf 0x1de37c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61cc31833) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11a804)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16e27c4b893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xeb5cf252)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x12622c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x123816)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844f89d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x105e04406)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e635469893)) (.fork (leaf 0x1ce19c31847) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822844e821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13224444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1e61cc31833) (leaf 0x139842))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb6d66234)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1181f7)) (.fork (leaf 0x117197) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xee5d5254)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be36c6985b)) (.fork (leaf 0x1da1b42682d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1722dc5a8b3)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14224447889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe25bd24e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc758723e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12222408809)) (.fork (leaf 0x1ba2844e895) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xfcdf23e2)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21a433849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19a2744888d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdcdb224a)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1dc39857) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5702e)) (.fork (leaf 0x1b62744d88b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf5de4258)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021c434831) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3ac728e3)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16a2744c895) (leaf 0x1478de))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe75c7250)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c72869)) (.fork (leaf 0x1021f43a83d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xced96242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x105163) (leaf 0x102dfe260)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 2 (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba35462855)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1a233c2884f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15623c45883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd9dac248)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbbd702de)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x2023fc778df)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xf1ddc256)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde1ac2782f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1a233c668cb)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16626c49883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xe45c1380)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ee39c718c7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xcad8e240)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xffdf825e)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61ac3184b) (leaf 0x110619268))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x14227c4e89b)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19e2444788b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdf5b736c)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea394718c5)) (.fork (leaf 0x106a0b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc357f2fc)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12e8ac)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb2d5e2ba)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xea5cd252)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1d632c5586b)) (.fork (leaf 0x2022043f841) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xd259d338)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227c4e891) (leaf 0x153876))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x105603262)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xee19c2b847)) (.fork (leaf 0x14e29451883) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1922a444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd7da8248)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d639c728e3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb8d6a236)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22644b889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12b8a6)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe21bc2782f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ba354668c5)) (leaf 0x1622b45582d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a224446889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xe35bf37c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x120810)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13a2544681d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xfedf625e)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d21a433829) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023c4768e9)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x145683504))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12681c)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfe1dc33857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11e80c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x72064)) (.fork (leaf 0x1b627c4d893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf7de825a)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb0d5a2b2)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16a2744a815) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x129822)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de3b47586b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd0d9a244)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e27c4781f) (leaf 0x152874))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x103e00260)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be3646b857)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1b23542c855)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2444688b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdbdb024a)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc39867) (leaf 0x125e44274))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbdd742e6)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x85)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf3de0258)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac678cb)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe65c5250)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xda13425845) (leaf 0x121892)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x13a2540e815)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1308b0)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da394568a5)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x10d18f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe05b9370)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021e43a839) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11f80e)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11620c05803)) (.fork (leaf 0x17a2744d88d) (leaf 0x168eca592))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfbdf025c)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61ec39853) (leaf 0x11e635270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb4d62234)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12a8a4)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x18622c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd45a1246)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844f891) (leaf 0x154878))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x106e06262)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dea7facf8d16f13fce7c68b769fe33e345ba4fef9f1a2dca7f6cfb116d53fae7cd8b149fd33e6c5894fe79f362c427f2cf9b161d3f8e7d38af29f433e845714fe19f422b827d1cfa315a93e5e7d18ad29f572b147d58f97156d3f7e7d58ab29fbb268c29e4fdb933e14ba7ecc99f0a593f2e2b8856d1f953f5e4278a5d10a53f560478fd3878a04427e8c80b1f9f21ec4264fcd8b661b8a7e5c9a5008603827e4c3271ed13f1e2ff860113793f164d7872b11c623227e1c72b11c61d527e0cf730ac6200c2ad4fbf990e3ddc6444fbd8d5a1abc35886b31ede1fcc3fa89bc9f7706dc4d34fb98222395408b4fb780ea01ba7dac8ad115e3daa781caeb15da3e4e2b789a89f1b2dbc7ba8b709f1f2e345c78f9d82aa269a7cccb7d13ea2dfa7cacba917563e460c389a69f3f2e6c7be8b9c9f5f2d6c5ac8b2f13e22cc27d9c0ef16893ec67d88b55168a3e947d88fa91f362d547d98b05162a2c9c7d88f9b1f4e2d547d98b57167a2cfc5978b3116462c4c7d78b029f4b2c644f78b1a9f672d1457d89e315f93ec67d88fb31f362c5c7d48b091f4a2be47d08ae91f3e3e447ca8f991f3a3e3c7c68e2f1c5a29e27c6cf8d150d3e3e7c78a949f3b3e7454f4f999f322ab27cacf9515793e467c88acc9f3f3e7c56d4fb39f363ea47d38fa11f462cac5968b1916362c545828b0715f62bd45718ad51f663e5c7c98ab5156e2ac45528f0315453ece56280fd157d3ec67cd8fa91f4e2d045a18b2f16623eb45938b15160e3ebe5798aeb13be2bb27d6cb31165e2c644f58b1a9f573eac5508f7115453eae7c98aa49f372c2c7bd8b0c9f533e9c7d28af69f4f3e9c7d48f9b1f2e3e4c5638ac915822ad455b8ab1154a3c045514fa99f462b5a7d3cfa115c93e967d28fa31f3e2b627d2cfa115cd3e8e5678f7915a13e8656e8f7315bd3e7e7c88f9b15953e467ca8f9115753e567cc8f9515553e667ce8f9915393e767ce8f9f1c5a38ac53b4f9f9f1a2a127cecf8f15253e6e7c88f9715713e467ca8f9115513e567cc8f9515353e667cc8f9b1c5638a453a4f9b9f1a2a0a7cccf8f15213e5e7c88f93154d3e467ca8f9115313e567ca8f971c52389c5394f979f1a2a027cacf8f151d3e4e7c88a971f263e547128e2314dd3e567c68a7c9f273e3c5454f919f223e4c7138e2514e13e4e7c68a7e9f232a347c7c9a115113e364ce8a7a9f170024515800a9f130024514800a9f0f0024513800a9f0b0024512800a9f070024510800a9f030024504800a9eff00144e680069efb00144e580069ef700144e480069ef300144e380069eef00044e280029eeb00044e180029ee700044e080029ee300044df80029edf268c4cf89b89edb26844ce89b69ed7267c4d189b49ed326744d089b29ecf26640054f65932e002a7b1c98d00153d864c5800a9ebf26240054f5d9262002a7adc92f00153d66496800a9eaf22340054f559116002a7a9c753000d3d463a880069e9f1d3c0034f4d8e9a001a7a5c74b000d3d2638e80029e8f1c6c0014f458e2e002a7a1c71500153d06389800a9e7f18f40034f3d8c76001a79dc639000d3ce631b80069e6f18d40034f358c66001a799c61500053cc630980029e5f18440014f2d8c1e000a795c595000d3ca62c980069e4f16440034f258b1e001a791c58d000d3c862c580069e3f16240034f1d8ab2000a78dc55700053c662a980069e2f15440034f158a9e001a789c54d000d3c462a580069e1f15240034f0d8a8e001a785c545000d3c2628c80029e0f145c0014f058a2a000a781c51300053c0628880029dff001c28780049dfb001c28680049df7001c28580049df3001c28480049def001c28380049deb000c28280009de7000c28180009de3000c28080009ddf000c27f80009ddb000c27e80009dd7000c27d80009dd3002427c800a9dcf002427b800a9dcb002427a800a9dc70024279800a9dc30024278800a9dbf13b40044edd89d6002276dc4e700113b6627280089daf13140044ed589860022769c4c100113b4625f80089d9f12f40044ecd89760022765c4b900113b2623380089d8f11940044ec5879e0022761c3cd00113b0615880049d7f0abc0024ebd855a001275dc2ab00093ae615480049d6f0a9c0024eb5854a0012759c2a300093ac615080049d5f0a7c0024ead84f20002755c27700013aa613a80009d4f09cc0004ea584e20002751c26d00113a8613580089d3f09a40044e9d84ce002274dc26500113a6613180089d2f05a40024e9582ce0012749c16500093a460b180049d1f05840024e8d82be0012745c15d00093a260ad80049d0f05640024e8582ae0012741c13d00013a0609d80009cff04e40004e7d814a001273dc0a3000939e605080049cef027c0024e75813a0012739c09b000939c604c80049cdf025c0024e6d812a0012735c093000939a603680009ccf01ac0004e6580d20002731c0670001398603280009cbf018c0004e5d80be001272dc05d0009396602d80049caf01640024e5580ae0012729c02d0001394601580009c9f00a40004e4d804e0002725c025000139260028023000d391e0028021000d3916002801f000d390e002801d000d3906002801b000d38fe0028019000d38f60008017000538ee0008015000538e60008013000538de0008011000538d6000800f000538ce000800d0005) (ReplayFast.packedGroup 6 0x40ec4d851878ada15c48c2c9a501d227440725183896245a28c0c45702e610ea7d5c6430c923daa7f6c9910a613ece0f481e71ed13eb64d68f131e2e1e5a7cdc64b0c9a3daa88ec45d22393ea67b8851a9f4f26b43ad890f0f413ec64d4868b14821a1a7f4c9a912a618843414feb8d5e1a8a7c6c8030ffe3daa7c7c11513c2046a7cfc36b06ce26ea7ccc85114c221328bed17d1f323e7c7c78ff517163e347f58fe91f623e9c7d48f9b16d62d645b68b191f5a3ecc58d8b1916b62d645758aed019a16e44d24fb395e62c1c7d98b1916b203b457d4fb3962a2c0c5898b29167a3ecc5a84fe99fd22c8c7f68faf16713fae7f68faf1fd62cf45a98fb116d93e667ca8bb4a2fb2f1c5e2917d1f322eda8becff5170e3ff48028fa39f2a2eca7facff51f463e845a9917d1fd62cfa7d1cb691f422d345a28b6716b627cc5ac4fa1a2fa2cec59c8fad22ff3f9c58f517d9fce3fa45924fe79fce45f48bf8fa11f4645ec7d5517f9e062bc28bed15d160145ee55f9109158145e663c8f8118f545de6598f7f196945d66608779198545ce6b383c91ac945c68b889af1b8e24746e25171935a37142238dc6a2df26bc6f891171bdd3f8e7088f891c2545b670c8f8b1c353fae7f48b291fd645747d48b049fd33fa48b68f031fc545b68ae8b029e072bac5768f0300f626928b5cca7053a32928b4c1f31355459e8388f6b0ed221328b2c9a912a6189c3415163934e114c8af905522c305240e281bea2bf269c0e4804920a5457657d809115f9456e5ac8b5b0c0a180c7b75159935a1d9443485230f31455e4d381b71d0e06ea8aac9ad0a5221a484b51539ede3dec7b65151935a21a44d685290ebe1e628a7c9b112a619844a1514d852a0b2413d514b8e521e82891d123126612528a4c6b10d5e41028a3c7e9137945163e487d30a72450c7b787e11379450e3ef9138a283240452f88faa27f159c346513d8d1226a289dc6270d1144e63f28f6ea26f166c290851aa26b0c2c3ee89aca26736a42128daaa26344b4360907ca25f1a044d4512d8d8a1b24820512b861a0c1c7b65129810e3db2893cc3118661b344d44fc986463f22892c1fd1355448e88b89aea24312444d8511f86b23acc1af511d8536104a88dc17b0882068a88cc89911363daa88bc963135144562fb8f6ea2271ba437689a5007e038a888c5df1349443e8168f6d007603aa886c15103e5442e3b587711ed5442602a89a6a20f02cc05b8f68a20b0f8c1f08f68a20710f421f89baa02340441765101839a269a87fc8c5135d43f648889aea1f736a44738daaa1f323e444e89aea1ef09540b79056a1eb10744fc8416a1e726ac0a5820703e943c643b887f137943be40a85b5109943b63038609137943ae7438f6ca0e3205483850e992f241844d550e78ebe3daa872c8130ebe213a871c5a3102a213a870c83b10723dba86fc9f70379437645388a51ed5431e19683250b3e431a86dc7610f3143665f18bf8a1af220442c508f92d6423a858c869216143564d3908513f2414a869d07d0f35434612a811aa19f1904866c61f0c2d3e166ec8f851bb542ce43490b2a197280411750c9849e4222863c75910a9431669c836f1a75430e12e811aa1830c4c24850bf9a2e349285ecd711f0635ca857cdfb215d42ee12a8114a147428c4d650b987a6122a85bca1b092542d635489aaa1671d6484150b18b521d644285095a12a3812857d0951c0542b647088df137942ae4b78967137942a63b18798a14f26b47a78f530f2d42964d3840907fe06f2851c7b50f5e1e6a850c96f0e12266a84fc731135d42762cc855aa13725b44de5099934e115c8295097935a1e6452b8796a12b37fc7c38e00a12721a4841509189be21a43ac9082a10f2044843508f92e626f283dd07b134942363238900a117168c2ec508983be08b2843c80f1ed542160e089a6a107167c840c88110a141fe7958f371edd41f63eb87d9137941ee2ec8a370bad41e63e58a570f9141de4d286ef20c941d620c8a0f083541ce405887b10ad41c64098f6aa0df1d6c47e506d8ec623f2835cf87098d41a612a8236a0cf123c4d85065934a21a42d485d8a0c70aec15a8f68a0c3269c0a984531f7540ce1629032a0bf3dd4336861d0c2d41760a98412a0b726c4336905992aa24fa82bc237140a08c282ac36d06d23db2829c1bb134d41464a7891f1329413e7c5892b12de266a826c9b11296259c822504b8d7e4102824c6f30df226f2823c7cd14aa1f42822c9431361410e45488ab1ed541063ed87d51edd40fe3b989270f9140f62ee89a4a07712ac2455037906240da81cc86310b626f281bc8351edd40d62f089a4a0670afc7b4503180ee1a0a817c9ab095602240f9502d823e04847b6502b935612b404681f2a05325944aa8492a04f12b424550258ff21ff47b550238916408619583291ed13f2e2b68fcb0746269280fc49d0d0540764d689a520320eac7b4828105d5406e18e83191ed140664d283ab202f01d40705015934a0eac03d80e0a0270c8418f8f689f9f1fdc7e7501185f60bf47b6500f9c4238c27dfcfbf192540367df8c90a0173efc64750099f7e3232803cfbf19153e7e7cf8ba6a00b3e7c5d250039f3e2e8a800cf9f17413ffe7cf8b9e9f1f3e3c5cc4ffd9f1e2e5a7fdcf8f17293fe67c78b929fef3e3c5c84f8d9f1a)) (q (ReplayFast.packedGroup 6 0x4ab662c8fbea55730bc62152a9985a310a953cc2f18894a966008c16a547300c60c517da2fa2fc2950d17d17dd3f9e5a48ffe9feb3fd47f38b209feb2c7459b500f9c12403a7f9ce07201d3ff67048e0ca00b381c706529fa53e2f627d1d29f17ad45f694f917d17b540068008bbea53f4a7c7d190051ffa3fcc7fa8b88a53f40045e1529da0022f02807ce0b201d42566fe9094a2df37b48b7529b9bd645ba8e7cde9239d4a666f391ce9f0b370c7c252979b823e128bdcdbf22f545ce6de917a9fbf36ec7ef4f979ac63e5a7f0cd611fc142f66af90bd22e635aa85ed0bd1aed46ae673916ba2ea334a7f8cca31fe13fe66508ff89ff7327c7fd51779936400a8bad00722ea45dc64c916b195145de8bb8cb6a2eb45d46624fbf98d23efa806cc672019402e632900aa2f331848045007a52a401c8bc8c5f235631ba8bcd17918f94a566249293986a4a4660f928f98124a365fb928b97c23fbe5e68ff79f2a2ee27ffcb5f22b93e568b88f951ffe3fdc5c08b5d1fdd3e567ca8baca2e32d1c7f1cb1d16653f965588fe4a2db2abc7f2500fa01e45b47f18e16a2db45b470f500fa01e45c47f18e14a2e345b470e4f859f0a375c8b88dcc9f0b3e146f0517ba2f637548b88dcaa2f73e146ef4fdf9fbe374c8b88dc89fbf3e146ee4f979f2e45cc6b74f97a17a35ea7f0cfe122e635b27f0d0bd1af13c0e78191731ad13c0e85e8d749fe33fc4781916b19613c0e8bb8cbe9fe345d46664ff99ff23fc48b58cae9fe345dc65e4ff9a2ea332a7fdcffb1ff245ac6564ff9a2ee32ea7fdd1751991400e8018ffb22d632aa7fdd1771971400e8ba8cc69f7f3efc80191ab18ed400e8bc8c84a01b403480191ab18e9400e8bc8c82a017402c80191ab18e5400e8bc8c80a013402480191ab18e1400e8bc8c7ea00340048018ff3170a3fea800cf95176145768ae90011ff23fc45c1515d9f2a2eba7f2cfe522ba3c0c7f08f971fbe45ea8a3c6291351450e45086210cda48628a2c6ad0d621acc35791450e7e3dbc29c87cd2286451a944c9ad134a00fc07180e105d2276c8955023936212a481152879eea06040a6813ea50b3ddc3b487430e3d4a0e7b9855f0ab541be48b906ea29b3ddc8a652819ee602a4044806ea26f3dc489b50cd9eea433293fcf73011a01ba93ecf7300ea0c54037527b9eea05fc0a7813e9f173e2c4cd509d9ee6427293cc97512f225ec82e89aaa1433e2c850527784b61c327e1cf7f1f85429e4d88953113e24fa8e6cf4f135a3d4c8e690a6a4eb0d7c5078360a4e716d43338fc0a4e30d8c4f0835ca4df213c51d8856a4db26a43458a330d1149ae4d88495140a123a934cf7b014d499e24589b0a4cb12544d852638d4e26aa930c6a31355497e34389a8a4bb1a144d4525b8d1626a292cc6a51355495e35089aaa4ab3e0438c52539eee1c7a928c8c7135d493e7c3898ea49b3e24274524b81ca2692924c5d91349491e2eb89a4a48b176c4d252439ef6165a827c87f209d49067bb827aa47f02444d18582a47b3de42aa523b8f4226b291cc79f135948de7ba813e9f073e0c1e852359efa18fa919cf7300dd48c607489a4a45f03844d2522d81c62692915c0e7134948a617589aca44f3dc40175225837a269a911c2e9135948867bf82b2a43f3df40b5521d8372269a90dcf7900c148667ba8616a42f07dc4d5521583f226aa909c1f5135548467c0826ea41f07ec4d5520d85e626b2905c2f11359482617689aca40f23244d75205919626ba901c8cd135d48063cc89aca3ff3e244ca51fd8f3a26b28fdc943136147e67c5899aa3ef24f44d851f58d0626a28f9c8c3135d47c64a289b0a3df25044d851eb927e26c28f6c48d13613e967b9855aa2ff3e2c2774fa18842109c4dd51cd94b21e727f9cff3239a2d8c5ad8b591f4247345b18faf16b22d6c5b285fd168a2d2459a917f1632031c58d4fa1824e26928e6d1cd1f422d147d291ed239a47ac8bf8b37163a3f948ae8f031fc23e5c8bd8fdf155e274c55851eda39a26945988b3523d645fa7d2cb2f166a3e948bf51eb963202c458d51e984a208e2870cd3921c234ea8f3c35f20aa0dac1b381d503ae26ea8f2c8650b523f5a8f1c2c9059e3da28f0c4b102a644728efc0c3017e3da28eec9a50dd215b481e51db909a296442951d9934e051c0e29084a3af09740268110a3ab22043ac87d0a3a73e2c26b84eea3a3240452d88f8a2f745ec5614fa19f422d328b7d16f1be9473e8b78df2a39b3e845a74f039e062bba8aed15d15fd472e4d6803d1cba0bb28e4c9ab011e09748b451c7935215ac8e151c58f3626b28e1c9a90d621a1a8e0c907121a423a8dfc459089626ea8deccf905fe33ea8ddcc310d6a30ca8dcc9a90d5e188c34551b7935226f48c686b30d0d46d669c88371a7546ce12d83c90be2044a8d8c86921ca213c3b28f6aa35f3ee47b64eb7935a0bac75b82eca35b3dfc7b651ab98da096c63551a9987e31046188c33184a281c60e51a799f21f7467d51a58d3e26aa8d1c2ef135946864d280e113ce037a8cfc153083546764d584b1010e45a28cdc9112281465e82a9196a33321dc4265197861e0e741a3519587420ec48388fd6a29741048a58f6ea327031426e8238a32306fc4d3518f829e269a8c6c94f129626f28c5c5650ac226941d080e0a31320cc41789bca077) (q (ReplayFast.packedGroup 6 0x4902a21c90f135d51064d78283050243fc48789aca87f21d41d689aca87b00dc91353e381024f8aa1dc255134d4f6e4d6904127b63dbaa1cc41308360a4c74a8f6ca7ab344c6918d3127a950de4d690411ede1cac91d54358956125a9eec24f27b950ce1a6834b21e950c61869222a85f2f740ec8bdea85b30c435d8c32a8572f2c80454299a3a45766968d3e9f5f26a492e8a3d24bd3fd67fa8faf22b9509e4a989a8a84b01e49885423a2da01047f2542199b233b2a0fcda911da36aaa0ecbdd039a2f7aa0dcd3906ee34eaa0cc08f0221505e25984a923dd50566038c0ea82730c435e8c329f1724a47c55411922e23eaa07c9af112e1cbc48793b2a81b0a64209540b88be269aa04c2cd058e3da2a03c1db03ba3da2a02c2490461500e45c91f4a8031f3452987cea7ff08f40b78230a7fb325484f8c96a7f735641d88d5aa7ab4b0482892c31aa24b147f093d4a7cf1ab49f3537393561abc9b953f9935a1cbc7d353f78ac63daa9fac07b0ada48ba9f9d2191ed54fc614c90f49e733ce489e53ef84ae4fb622d917ea7d711344dd53e984aa04429f3c6b313794f966988d42a7c701c491953e1992a0a1c64b53df84aa4f760c2822ca113094484453db8e5647f29ecc90b122a26f29ebcfab11f54f569648d85279636449e9cda11b614f463a489270fa54f3e1bf8f6ca79b373c22f8dd0a7974b448b99095253240148578ff2a79308f487b53c78e821c8c44c9252a78b1ac47b753c38d62490a9e0c2cd058e3eca9dfd1c5149e47f29dec5631f494eee3589258a77326b48208f6f0e563e9a9dbc6b10af249629cdc9a5135a149c8e2939b1e2e28c488853b58ac23e929d9d0ff1e72480a9d8c22d13fa08ca9d7c51f1f514eb64d6890f27571cbc9d4d2011e2a48ea9d3c5270bee44429d2c9af121e223c9c953a3935a14a448d9200a74315f47d2539f935612c40a991c8a73b03141288110a7373c5c78a9244a73347d4794913ca72f1fac3f389bca72b26942fa856720794e4e4d7933726954d4e8239352a7234cf44d5538f83da07bc7dd538d811e0d629c5d267095a26aa9c4c0b501723da29c3c6e7270b4d6c371538390be21b48565139a2721b1c3659382a2731b0c36586cd0d8e44e44de53838fd23dba9c0c923120e240a9bfc72725094df64d68441007e48a290bd21713ee48529bdc0b501724c529bcd32923214dde31288ed23e54dd625484b323ed4dce31792629ebb24a48fc4f579eae3d744de537183be4cea9b7c29d105a0d627aecf591eba23f29b6c92326d724244815369838a454a9b3cf5f13794d9675b9363a622068a97dd0410d724bea9b0c5231f514d7e390873724a54d761de80af07314d6e32286411ed54d662928fa8a6af22c41ef89b0a6ab053c91b535382a612c48f087d10f9a0a7422f8412a6a33df482a534f8b66269437485f50ace21a481e530da3be4c329a6cf6f20821cfc3e9534b935e480c902872b0c4a3dba7a7d2051e9e43fa9a4d14920824d1e312925ca68b224c44a8f6aa6871c8c92953418dce4cfe32386e2a297452c4d6533d8aee1ac485a8a4324b14cae449932aa67702ec9845339839e075482a533791c623947b7533587b20f4c4d7933392a647aa997c473265d4cc67c989a4a24b26ac90789e52249437e4d390df20a54cbe98391eaa65b191c4888904a6571c9494253298496097c4dd532785024902992c033017205c4913532385324902990ce811cfe499a98fc6e303be1c144d5531d936212b4933931b83ca078c7b45319838a072482a5317829a48da98ac3dd07b63da2989c19f13f60682988c1c503923db2987c0c5261b0ef41cc530b8f1a1e4c87f5309849e08f40b78238a60f445c4d7519b8c8e466a982c9b112a2225c8f55303806a062491352f38e861d1422983d725e54c062d68fa4a5ff0b441698f68a5fb227c4508f6aa5f741f435b9040a5f3227c97bc74124a54bd61d6886b135941468628d429f13219c7c486f920a148c64d2923113ba48b2979c4b102a2104a978c07924954bbe6c58d9ea5db362c6cd4f039b02357478152eb9a7a3532974cd1b1a5d4b9e68d8d2aa5cb33f46885175a2ea33a2971ccd519d145de66a8ceea2f345e48bb52e1986e312a96fcc3718a14b769458c20a51b302c61052959816309a7f7cfef17f13e567ca8bd4a00f2eec5ea50039f2a2f3a804cbbb179d46ae8b591ab19fd45ae8ba916b19d545d68ba90092006401c64e5175a2ea335a804d29320124a546315293a5224a4c6265291a51e4a4461c528fa5164a3c611528ba5164a34606528b9fde4a2c5fd4fef9fee3fbc5f24ff79f2a3fdc5e84fb79ee638e48098fb69f2b3ffc7ca8bbca5b738d47198f71009e418c01752d99ee602cc03a81dd00dd454e18687e30fda0c1c8a950cf9eea228433c90cea5af1c442c352d59112150a969c993130945be4c985849fc7264c2a05171932218327f3c4b707cd3fd67fa8fe6a2bb3fd45a4915d22e22d827ffcff51ffe3f8c5a54f859f0a45ba94bd29722dd4a6e7c2929aa5a34a5c94d52cf9b4e36da966cda51b6d4b2e6d38db4a59336946da52c79b0e365a962cd871b294b0e6aa8f96a58334dc6a452bf9a6a352295ecd371a8d4aee69a8d46a573345c69352b799ea342295accf71a114ace67a8d0aa56333dc68552af9fe233827dfcc571f7d) (ReplayFast.packedGroup 6 0x31048d48c1b1849567611a89e90459566e0609226a95f2004a5751079ed2441c91355998a423ea2a09c3c911023ee2a16d42d28263dbaacbc42b13755656400959390ca213a886c9ab09624432ac8c0bd2b11563e1158c46ab1b30c4a6c8c32ab1708f40d151a3935a468c5059208ab13022c9195587815202ac7b451cb9d6e472c7b655859aa236847f09583a9de3642ac0c29b24e155fe375891923fd55f65058342aaf7114c209557988a6106aabbc5b70b6a3daaabac11113ce044a9aac18126a955ce97a8861068555c637391f4aadf26bc8a391f2aadb02447d2556b8ce655a64bc8946aacf0a7493855658ed2494c3a0874524e1558e1af8a0d06b9427e143909f135955860a19250aabf0d1c4ee8340aabb05348b45427a84e26baaa8d551135d556e047835eaab31ba42b69248a66301ec998555788825532aaad4871ef23db2aa9c66912aa251aa98d531134d55469288a3f2405553e3398977128d553601f81a0a02326b415c9010aa97053c209554992aa47d2aa3c74724a555164a98946aa87227ca9c5541934e48944eb9190aa7f16a4a9ec869109d54ee4d683ab26f954e63af9342a457269401d83ab245554de48b8904aa6b243ca335473935e3dac97e9472aa674bd4430833eaa47548c4d45531809254be12e8fbaa0ef26942949076aa5b22444ba8946aa5726a40a191f512a626baa94d51f0349549e37386ed034554960478112aa4719a48b25521822a39b4088551fa28e26baa8ec5b720e1544ea898fb9223e3db2a8dcce51a02340c8d38cd125c5546625584b523f5545e4d6872f121e48ec9d68f511edd4e862d793a0a93b52740f089aaaa2b25dc8fb5513823e021408b5511a45e39cc916550f9362077c813550d811e0d6288ac5f52229542e4a989aeaa13068474681a2aa0f1d64a82c86910a1540e0918125137554061888299264d53fe7608f6ca9fb1db4a7b527d811a49f2a7dd4771ffd53e64d69223142a482aa7bc8810b66213274cd2f507920e0c42b4e9f9d3e3a648295001934e05240e29224a7ab3df47b75423850e26b29e5d09f293e494a9e6c9af279a368c96794b927954fee9e693fb2846341c68a8d0127a93f967f28bcb134e2edca0e900117a62f9a948d3cd27954a5e9e69296a5874fec9614f03a8464fec7814fdfa79a3f7a85ed3fb21794a767f2929ca2f34f848bc4ffba7c23fea9fecfe527fa4a446284ff9a7c23fe2957d3e1255d3e8e7f28fa2a9eb3f948004f95a7fa3f947ca529f9fca4a7a8b5cfe527c24ff48b55175a7fa3f949f09174a5bb3f949fe92dca51f3f949fe928ea3574ff47f293e123563442801d3fd1fca400a949cfe527fa4a4aa79d3fd1fca4a446254fef9fca4ff47f74ff79fca4ff47fb4fff9fca4ff47ff4ff59fca4ff47fa528b9fca4ff49458c26a54b4a8495252a3a5424a8a968d3cd25a13e169e68f84a5374f3494d517ba79a45ea8b9d3cd22e54b1ea1192c6a58b508c9624fe1a7f63f827cbd3fb1aae3e5aa78d4231b0553bea118d84a9db16842d28f6aa9d721cc8ff54e982a248daa73c5af102a2132a72cf691f92538e14c8358a9c305fc0c18f68a9bf054c90754dda352301460754db920e24344de54d98d961b1c7b754d79352196ca6ac6b11f61534e11e817b0341534691589cf2495533e40288071ed55336229814f1f75532e0578116a99333e48a98cfaa98f0af41618f68a98b26c4339897923ed4dd69ba84b1298719cc4d554c196b617f45ac54299a324314a1454bf935612c40a99212a97b0614a5dc24f046952e66d88db321f636646ce54b79b52521c6d554b5a7fa3f945e58feea96721942d3884ea96321ec42c54af90c2213aa56c9a7049e52ae0a99190a953198433489ab03c2529e1278236a94b46f46768ccf19b1528e84a9299215e524aa50cf9b11f1527e3ab875d1ed5527633189a8a937245c9eb54998d6215dc93054978eb623faa4ac45708c61d8c8b6c90f120545f637389a8a5433f94950917d283a2f228becfa322f9508e6be93571afd3f965be89af228e2dfa9e6d3cd134d4ff69fe8fe528462694295916ca7fb26b48b680451fc94f869f093fd13594fee6ad8d5927f650fc4d254939c1e403aa48c5af0af63e92a47c0ad04aa4ffaa46c9b112ee228c822548b82f6114421d548985361144209548791da23ac7b7548588be114c47e5483874e0ebc4dd5481830a061c47d547f87660e629e4c0ad279151f64bb88a3128d4dde9bb89aea8f7117c2298902a8f30a4c1b49270a8ef2d6c0938b58a8eb0e841cc54738e4643faa38c29b07720d8a9dbd3b7135551be0279468a8db225c4a3546b867a0cec92554698066489aa33c9af135a3dbc9a5872b1ea648eaa32c9b112f247ba7c9cf930ada0d12a31c97909660d8a9d3c9a50bee149c9d39461946249129ddc9ab0aee4eeaa2fc9ad0fe2242491d53a7a74e2692a2ed45514624d1aa2dc031008e489aa2cc9af13523be477d862526963cfc89e545788a610ea84ec57b2139503e4d689af281e243c9d69436a0f7269437b852920f53e2e4b98f8aa68f26a43579346a8ab26a435786252279514e3a488dca8a324744d7544f934e054c3e887d32212117c7dd544d8dea1bec83e544ba38a3d349005449934e01444d3845d02a6060c7dd54478dfa05bc1184f37a3ea3cdc92f5445852e)))) (q (q (ReplayFast.packedGroup 6 0x213a926c49b24995afe4d2803924615af6b358f4f1e7e3dbaab4c80b2ad15aee1b18e7106b15ae625484b323f55ade1ce830f07315ad618783171fad41664d8880120b15ace4d8880b23ed534e01f94d2ad63167437486e2ad5f226cb005415987e46a48dd9414ad5b226c8cd56ab936219cc4b991eead53254c4d456a7885a10bc7b656a5a97a27a49ee56a399f21fb467d56a1987a3014946569f9b123632aaac42f2aa95a76430875910ad5a6e7bf8f6eaaab10b4aaa52159356094490a8e8922d15a66745841cad2f55dc8ed5695ac7a47d2b49c25122d15a460a9957aad1f502c493966ead1b061c864568b8cda19bc7b55689a8da26bab43c5a71f6952be3b194aead0b16d47cd547d8cc251f2b41c76d1f9d5a0618b91f6acff269c127818520c159f604783bd06b1591e4d888972c8d59ee62e963d18b54a7e94f8bcb17a559e668783171a1959de2d29360a7e74bf49f956758b463f0278dcf1b1e663daab39c897135d3ace7578eb30689405e7608ebb068955ce43092f52ae63ae419f5389934a3da49c49016ace30a34920566f89564172a37c17d28dd59b64d283ab007e46827dbd5871f6d59ae4d7925114a24812b34c5ad0b623daab33c1cb038e26eab32c9bd0d66256492f56639c7238d498a84ab02a2105ab30c903148a23e2b2fc4df030a08e2b2ec3bd1f71596e5db900717ce2fa4a0e8bc92011596605d823d2197432c11855939f1a564a8fcc97d23f1595e4bb866112a651b2b2acf371edd4cfe382859d267d594e7cd87052ca3167437151b59a7e35048da8d2925cd593e18b83c9143a56ba7f8cfa926c23fc289bceef226d59364d687232745592e1ea83d72c0959266d6917aac8f20047fd564583a2075c82a51379f5644dab21cd01237a546a7f8c04513594b1e11789ed04693fee4a892faa7af24449eb52a792ae493a955d2ab254e30c46198c29183a281c60d54ef935e254c87f5369862e0c3c8ed536790c2200442c53518eee23ea7e2c9a912a64e62793d2451e4e492297dc9b123d629348f854a7830a529a99ec9ab267a411c82092fb0c5e498c46b88d520f1445e9c989af266e445c5208961240e3f143988f6f26a20d1a7adc9b1135e19b43108953208a43fc9288f5b26cd451e31391470c4a4da40d25379934e0dac1b3931926f146be7e483bd223e46ba9c6c4ad27194d269a489a8a5874b0ca774f979f2e53ba962cf972589402e8058ffa9f473e8c5f5529fa53e2fb2a77d4ef258d4f86a778d929ff33fe49f08ff119c559067fc8cdeac7f3fe466e4fe19aa63f82b02c0c92c0958f64d486fd048a2692a11c66b0c8e1b9c98f56039df2580a9a2c73b2689575e77995d6a7973bd4456910b2796508c929563b9002554ab09c86f2c2557eeafd89a8ac7326c433490a6a93352644d5546f815651baa66c18129995176a2e89a8a88f1ba4a2356378dd21bf40bc8230a8870a044d68283288648ea9e3c761278d4dbe259936ea6ff224c9bf537189ba4dc29c5c669136219ac32d938aa5f3203c97c56358cce158c98056338cd226a2981c2c5260558c644789aea33f12ac8cf4fb79c663edaa34c04d28d1569e1ed95a6ac5f0afc1ea9500a74320349d053d58fc644ac3f693d4aa87204caa155979b5236ac8999596a6ab0f5c9aa4fa58cbe15742ba8fa4a4ff0774064832724fd4efe9df89acac5b3ac475f8414ac57199430e8641243158a633385730aba4c02995c7ff26553e46a4e8f910dba08b2b13d09f133e1cca803d29d200d4bc697889a4ac4b020c08b56238e4a2062af9c65f2be558863bb87751ed5587e4ba91f0ac3b1cbc4879200ac3725548f7561992f247bab0bc3d507ae3da2b0ac66923d5584e2b6960eac23149c91c560f8e5e258440c560d8e5e26b2b05c6f722c958266a88fe0a0b726c4457905aac07580c4d7560780a2489aa32c9b10ff625543309464ac0b032c7b45603a66e189492856018c424862affc9b109ba4482afec95f23fd57ee30c86af24b557e60ef9434abef1984ab455f589ba56ba897c9a9225e47d2addd5bb135d57ce2b195a8abe3013486855ef877e0e62af6c0c9246557ae4d280bb29a157a605e80c11ed1579e08b89d70231579696192c4abc7334466c5469815605c4a345135aba644d44dd55e19fee3fbc86c941d1791577e4478927265942f669f94f1a9e2353c85e50bb80a642ea90bd217135552e65ad812d16b1524e4d78d891b1a368c96792d1212a524c8579299297245caaeec76d11022132aedc95b23fd57663b695aea26b33e489a8cfaa68b4d143909252abaf4464aeac72524a5574e67d8cf9061257468d389ac9e0733e450b8cfaa5d74bac78155cf9376113c0e59052ab9b1dd47cd50e78eca439aae5c5b70b6a4372ae4c64b114e23e2ae3c88110ca216281fc749207d57160d489d5034d570e093860313495706ad58f6b0eea2132adfc5a30ac2197cad455bd82ee05e47b454d1a9a22692addc627122243fa897ca47225d3af675e8f6cab7326ac60d91bb184a30eaadbc4530832283cabc55b581924bfaa7dc9a5166253eaad9cdb122e545868b089a6aa7b16aca9e55b19fa228e483955af90ae28e442655ad88263ad420d55ab901220347b555a9901a15fc7d255a7863e569614082b52889568e07c9230ab4300d4914559f824604947d0902ca353) (ReplayFast.packedGroup 6 0x34c496090512bca582496495832fe736846d897f1a2e6528abf7c9b12d164162bf6c13313755fae04791d6afd30204919520da41a26b2bf3c88f22d95f9614e95d6afc7581411c520da41a275490557e1a52645e2befc0bf01160442beed2c92b064f4e9e99290a77f41049df57db8a4e4712becc88f124e45b2bebc453134d5db66d4976d1b555f56abb9682afa74bd4bdf57d1a38e3dbabe7c89726595f3668f8d2d218a34fabe5c5b3110246f2be4c24103455f1e3189600af8b0214af35303809a02ac9815669acd23dac29d8fa8aa6f228ca9b578da4be4974b1e978caa6f191ca9b57c3af8626ba896d12d22615f0e4b093a49fc73f8c29954fba9f63da2a3ec95528f94b6e01a92daaf83023caba57bf90f61db442b51bd90c21d8c42c5175a2ea45ac97291bd199d5ef697192e4af770c941d1930eaf73197432f8f6aaf6f26b41d19228ac2b26c44aa9614af6b1d8c48257b398625cbc61957b191462554a3e89ab2112094482c949d04595ebe095837324d15eb6b4989aaaf570c941d1935caa6f1d6ca9b533f8ce64cfabd4c0c527bd409e1929026af4f02449de57a58c4e44bab4ac9a91ed6269c32e86212d2a43dabd1c5a921115e86789903caf3f26c425493232f3b3ecc933579b90ca492297bd10b0e4a226497b57998e4a4bdab24d2c92b065922bcbc86f0e5e4802bcad72f1ed95e4e487875b12095dc63fb9770a29743c442c56499b4236346d88d9d2c92528a9dfd3bf0a4e452abc8c76d2b8d5e3e8ba92e4a18f2204863578daa3e069abc5c5a70a464922bc4c7cf145e1f4abc3c96128b95e1629d9360a13b197c84e53fb8fc63dbaaf0c23b048e08c29e6c7f710f62152a02c23b28095a7e35886af27ce1f847b754fba042453294cd299215d5c26b8494faae6b5cd49f0969f27995ca6b9497092bc1524eb9a9492acf359e4b9a93faa96b5ca4b8494b4a5235cd494852e5acf24b929fed7092e524ff295cd679257142feb3c90be9f2b5c247ca5175ae125ca48ba52ddae125ca496e528fae125ca49475003ae12400a949d7092e524a4aa79d7092e5253ca7f7d7092e523fba7fad7091fe94366b9490d8a5175ca4b84928aa54b5ca495252a1ae524a846008c18a12b5cd484a50afae6a42babc1d6791a255e06b948bfeaeff5ca45fe577dacf23452bbdcf9b1209412e88595d6aee31db4bb85131a262412c83e57799362499450191eca78b1abc9e2577790ca16a44275775806e4b6abb9c037244d5dc643285a9296146ae2d486e2a2d75ca4b3c970922d64b94b9b91aaa9475cd494d94a2aedf501c99d576dad4e3deca43556faa3e4944533956eaed7244432388faaa9b243c4d6945112225532bb4c9b110024c12b48c4b12d215d9ea05845311f15d9644097638eda2142bb0d7292e12400ca0e90d8aebf128c2579666a75f14d49d7575da51a5d6e96f967aaeb315ec85a57579362254cb0a5755a8a24812ba9ca1124455d4618b880106895d3e487889711f55d368f78a692d015d2e14c835cae935a744d657479d825d1674b8f6cae871c14ba0c65b26815cfe72a8e5921a9396e73d8e5b1d795cf61e1917eae77225c8b64e919d2a3a440d45739828a050491b561b93622004b0d54c3895212c4a6189b0ae6f3c0c67257359bee12cc6fc52a3ae522ffc95151a9985646a2b99c9a90faa1f6c82085672c8b5cacb985339a67259147cf5731a07a28b481a4f399e7e3ce2b97c6b5041626aa7d6c9ad1f5a3c5c52d9238ae5b05d44d3572ba3ea41fc92f572997e652745fa54dd9356307461494dcae4f367469f96e8ae4b560c6d057238ed21dbc7b555a187565682b90d2e32e3f4b848bc52d9811a0c5496c571d8b4e21a43b28850ae374b9c975571986c227941b157179862081c6195715817605bc11e94a8ae27094406293b0ae23269403c83ab29a15c3e128817b047a02b426d8238ae1b01ccac84ff7ae122d14a3b8ff6a4a73dacad59252ae1712b48e44fffae123ffca7d57099632031c58d56a198223094b5050c1895a4302b49c08f2d255c1eb1f8cf0ae0b1d843b38f6aae073da4b80c08d06b15bfe4d7890f2405530633286671ed53ffe7ff8ff529822d12aa5d3150536552a96bd31524f53d8632592189e473c8c34b8f61247e260c96b8986ad7f269409096beaa1b12c4a8656fd86da021493a56fbaa3e44bab7cccf9225633eab7bc08f2dcd5bd6062953cade759ec61d8c4eade333e49ea8cfaa47b48f47b756ef86223da2b76ce931ed95bae18996deadd353c46c656e786b228641ad56e59cf23db2b6cd6d923ed5b8ea1494f0adc304ac7c156dfa0aa51e41af80851ed9402e432900aac8745dcb215655a3865952b6ec33f1cee0d1a805c56d103159eeb3d900aa2f359ec8bc500dacf64032956d67b25593efeb3d8fbea2d759ec8b55175acf645d28d5d67b23555b6e1de830f011e49d47dc9054adb329248f855c78b3e571ab6bcf6d20aa0a141a256d58b3e21a442c56d3860e1f32886d10d03b626aaa6cc4b1010e0d72a28d451088e26b2b68d6d129b21abc89256d19ede53643589124ad9f0c441459240ad9b4bd43b6908307562692b65c8a32d93249c48156c786be0d741e4829d0fa55b167438e85034d5b0e127822ca44f030c0269226a84b0d1c1a1828528495b0624c849b2ccd5a1e43490e32d0e)) (q (ReplayFast.packedGroup 6 0xc9425489ad281616a4432903d24920114789916f1e2626b402289a90dd215b44b083250952196cb2a872d2016287c7a88f4b28e25e443b6985b0f9e19348848fdd1fc63f628b7c9ab2f221db4c2d864d2cfa3f6414e85332bae45bc7cd8f2124e5610698890d4a54761d4a0592a3308226ba951d2a330ea26b48f289a5047a00fc4d794fd04a2023c8f289a50eda02b425889a92816616cc1786e10da21b74c2f81df1fae5a4c0ff92f5140e4fd47d852a3935e26a4c3a89ab23ca269411e80ad176e53d494f92a32f02301460992ab183630a48dd8c3f255a5c24b2d977f181e56e462a900d1ff22cc432d940b308225844d68cd12c7e47c467294fd30b633c45a286d1256251dcb9489a7179651548e3928d283a4fec96f92931a0a59ec8bc977d19b2590c95c97832fe947c622e89a6afeb26a48f289a5007e1db432d8d4b281636e44b0985b2ed21b847eb92f527ea615c4818897111e37946cc97f4b0f70774a725305b0ce30eabf2c3a305e961d6c3a89a92fca269c0b789a5047a26c405694a9260a26ba91ed115247961d6c3a97e530f53af675e8362b0f726a4c3d89af1362416c258940b2ed2225c3379621304e47c443295952966215c78d83c92bae023cc25587bac8e26ba7e4c9130df653aab7dd4c7287940a61499270b0eb5f944d59647135d618e1498f6cb0273ffca478b2eafcb5f94c0984dd03be5c4ac09d813134a4f244d35813b0265f94c3189ab09ba61d4a059029018a5beca4e89a702de43dcaf0963d1f9242bc4d74fc982de116c226886f135215b43ad83250952502c935930724be45247e4829d0f9e4424b0293f9135d3f267e490f4adf74ec412a89a69f930c949358ecd135e0c94ace836309365ec2814c9a9064a12a41fe89af2b3a49c2c09d7e5064a26b4c09902903ce07a47e494c726463eccbb989a6a0535f9426e80c5276209544d35813935a5f9419284a907fa0f6c1ee9813305a56f4a639773134d618e22e89a6ab3b287cb0957e5afca077c25489a9134e05bc127876d2b3a1db40ef84a9273e4f244d29863135d5676b61959d046a031c4d2963d0ada219442a83c9011e4e7c05e80c129c64c54a7490292df561e65ad812f16b1613e04896c6a15f1d8cc3bc89722d95f96bf293c9134d5fd62548d892fea36a41f89876afcb26ac3b684a9134a5f944d751cf9f0a3f7c84a91cf1ffa42bc80757e593522584432856d2fca56bac31c9a912c221942b695f52fcb52cc42783c9309a5f94c315823878a608ac31c8650ada258439288190626618ac3ad875309e0c9420684a92cf9613ea05984f134a4f244d35875b0ea502cc3c89aeaf630ecc4dd5875935a61d426e8325081a0ffc25489a9018a604c7e497b124ce079ca63979f2ee6269ab02c4dd064a12a493381e703d25814a63943d2f3d605e7789816b0f31db4bf35877862659b419c9270b0eb61d49e489a6b0eb26ac3b689a510ca213c4d789a90ada2584995984caeeb0304bba587390b621dc42b584f8eda26a42b688652966613c42780c70b4661cc99589aeb0e73dac78d89a71e5e43dcb1e89af12c247d2ab6c3592a260a747be90410f9d4fa69f486e12ad961c612a8238b0df04840e4921aa89b15ecb1a57ed96b204c4bf65131935244c4a26925eb0db4e449b98f6eb0d713748f58955136159964d4856d0c0e1824b3289a8b0d358f492f5867a3763072970d2e122f1619603a9588b0c7287c1b1539d8352547c87f5139986244e46195795840e5e528f8c9551356269c8f881df09ba5c4a8f8d1eb23e25274b8a84b5134a5e441de808f2d2606d49ce523f84ba0442790cf21247d6186047825d2ae9617e37089a71f3206d41e493e8b0bb3984917585b8eda609abe4c1c72f9161669f08da0b0af08f4b9686d12df65532c2ad1091fb9614e11d8238b0a333e43f38cfaa5c3601c970584f90ca23e442794b30b464372c26c0c70b46169cb4a57c78cba5f1a9fdccf919f65a8c9fd564399a2590c4d657a1af424922c25c29d2dcd61264d38bcb283a4a3aa8dcfff27922cbac0dcbb7134e2f2ca0e981a9e075e0c781951ab08f33b4c105825a6ae6092c22d40b112e1d6c8b65843a622599c1d996bab083243cc1e87630b6a16dcc1fd119120560f64308763109d604e1de9812b0770c3c7cf9274acf333948d39678b0730c3c7cf8362b06f092411b5825a2da26bac16c3bd30593f260bc81771f926094ade583598a64032c19c8b31b5560c66d496a71b5560be9828ffb293a4e7c4d3582d89520ff4c119314b0574f84a4957b7935a00fcbdb54e389523da481094e29d7b5aec72e8ebcb0532f9cbbf582791fa299c47c5673a8a259cc480560581925814c12d4c726455c0e7e497029ff726c444b8ffab0470cacc09570186565c02c10cd012f05607e01f958a9fab09747ea52838aea4a0ac0ec8612aee3f5ac0dd00921b160661e4838d10ad605e2d19592b02b0bec910581381160d629dfc86f277d60463ad97d8b01f05348e4580d8c5e239431286af2469602e8ef9588b01343646085807a1b24a32c02c30f3007415489458019fbe4b968e790aeae435c8497257ff99b633b2bfecd012f063472b3ccced2cf15fceac18de52fe55fd66948d232fe944a61b1835f051e44a2bfdcc4f2cf55fe686c8c11184953fe1b196bb29fd5fde0479214afeb) (q (ReplayFast.packedGroup 6 0x220c8fc5883946a42d2c40c951222561fe5ad90ed16b161f62b48835103152ce256955aafeb188487f56439356603e25681e3301d4a5694a9304a52751549a3963d25bf4cc48d04ff3aa123db2802d0051fe55ca6adc97faa3e3102c1ff9266a3db288c8f65709856e57bab49d7752b4e3ecabccc8992f3161c611e816f30e1617e7fa9008b05f33c4790cd052f015c0e1929702a5cb02249194f859b1e36746d991731f0a40149728ff2a97705bca5d4fdd807e0e8c91751939f66464ab31d3c524b93d8644d86710c3618ac7b055618cb65ac2b81c4a924cd5c06c1097832d464b8cac6971e9fbf363c6ce8db322e63e1484a900f25cb4b947ef8daf2d7736249764f4b999e3d2a72dc3131f3e0d7aa93d86324e1444e448954ea41721ecb4e53239a66350abdbc08f2bcd477e8ef91d69e9745dc8d39820a39f36b48e7560593565dcc7b4902f83ca40ba7aec97f1eb94bde32592f71f3540be4d5825d205d5c9eb938dac9ea336a4aaa8daaa2df25e4a36512fab4e40647b452b9a7c2524a7fcc625246951161979444a84b0eaca12554b9c7238d4aa552d783ce38e496b4fb79c7238ec7db533f8dde4cfac0bceeb302d5e163ae859b2f094d167778ef326894ab69568ff89f7f3efc7fc52afa55a4aba7fecfbf255d425684a8ffca00b4254802577daefa4ae2c2bd77d1a455e06bbe8d209f473e8cbc0529fa53e5e02806cc5520195dfe5f4977eac8b59144d25733ae662692805d00b13554efe9df89acaf771374bdd50c790d2431abc6cfaf2f195bd63ac96f4ad8f558cb63531fa93a4c7a78dc8012f2154de4939536af331fe4bcc578baf162692bd1c0c72f455c2eb8589aaab4356844d6570f83be5c3aba6d74d1361430686089b0a26f3bac89b56039df6580aaebceef2bad4f2e77993caa65f4d5c9974fada6ae0f92afec6fb2bf95f1e44a97c6a13b158484e52db81564b6aab7d56f135d5cc6b9889a49e273c4c7d656cf84fe5b3aa66d4cd134d5d1e73e97469e133c2478d5329ab06524abbac1792ee945e601c81210392012490d4edd9dba45e2c21c86129613b4ea8194caa3e718848f9524185124902bb9c2c32ee555b60f181e5298d50c601e9430a77b05c40b68f68a9e753cc8bc577382e25dcaafec8712bf95fc66d88de52fe14fa63b688f8a41f45a4737920eacf730ecbad5305a60a5a829fed3fd2cf53cfe0ef825123255566aac89a4a3e726bc487872f21fd5e264d586310cba49829e8c87b27a158a62d185a71ed558d67838f6aabb321ecaec53d3a5924f4abbcc86f12265de286cd0d925293b7660294f2aef31becafe544d90c21d8c42b559dab0636346d08d9d1b6236b48b991cea547223c4d75615ac2a4a8c4d89845135d45768ae8fe0b0eb5afc82a52a3ac2a4a8cc3a89a92b3a196c4d589a713f25f2c805584fb07e609aaced59d135d51c60d389cf03493f967f2977eacb7596cbbf57839a065e0aaced61530ea6114ace92a3064a51c4254984f2c2a61d4c2292a3064a51c4254944d0ec65de4a05890f12062264bf3872f1352258419284a91dba1324c13972d1f36269c2b196352c52113422e80912f1247cc8205779aef2502c487890311321cbc4d48961304e3e6c4d385632c6a58a422e809123e63cfaa26c9a9281626aca26983f0ec6609ac27c3bd09ba4994c27808f066e49d2c27d40b13521d8cc278563307e609ac27d40b09520c94a38984509ba499c48780af077a1d8c4818899309e609c7cd940b13521d8c4d594d70952609c4d3845d0dc208649f493bd22120244ab64f3fa0820cdcb6351f38c4a47cc79f925caf13269cbc496c7053a43d41ac8ed31d820f241d998430f9a4ca488490d4a6ef4ddc820584fa816243c4d49845064a51c4254984f1356502ca26983f0ec6609ac27c3bd0ec6240c44c984f24ca609c1928f9b0d9e4ef4048833724e9613ea05890f064a02bc1de87631206226476e84c9304e3e6c36789a7277a113404892752bce048c7cf583f921e192c3269705307d51c6a059357135e243c3b18902ab3b61d49519615135e269443789a90dd215b4a05984512c2567448789b1062612a4a38875b1206226c44c94ed2492148ca6091191e6e5cccc2793bcac2b61d44d4961530ae26bab0ac9b12c2a225c4d75857a816616c951985730ea269c89789f92e5a45bc4d68f51064a502c3b696051e960e341c597b728a2240c9ab889726464c74026943c9e971db4b0289a720165e44326972d135a00fc1d18325095226a47a5889722323dcc939962901220d6488f829d2f1208f4a8893d52622482c0d483932642531a7a5c76d2c0a269c326972d135a00fc1d189a912c20c94254890328a25edc911839305860af47a5963d2226549ca848e590dd258f41ca838b2226544472d8f6d1d625c627a5cf4b0e4a575c995829d2d765c04b81931503c64c5c99095612cc64e2ca8f8fc52aa93d2e4d38f9b1ee649cc12794c70122078c8b45605864a4dec1cb80b9072a5edc9919451263a225c4815857a25e26aaa94d3112a5144be8b789ad30ea502cc2d89a72e5a1db401f92a3074626a44b080ad047a1b449fa912f30ae547c48181a926ae225c0d896049ea311744d3516fa54645bcc3a500b89520c94b3e8299077a023cb8581e303ca477c8eb94e4a09719348258f9aa2df26a44d286e90ada) (ReplayFast.packedGroup 6 0x26a29bac5b720e216d497e9374b377254c4d459b98b6a16dc97e9374b36f26949258eb3205966d63919546b36719dca4853a7934a21a49d359b1a93a077c82259af853a1d241ae59ad936219844bb9044b35704941db8116b35341848c88e572871669e13e9670b34b4c14bfd59a3879221ec1af554993521b9caa454f7ae4653dacd0d33122fa47d2915c9a505020a14ac38f6d205a48aaaa2c6692a893e0e1db8f82aa9355244d45165a2ca26a2ccfd56912ea55e44d550ebab0e3da40268f8e9cbb3974875599d934e3db49888e892a81666e4d3817308a651e48af9999934e4c447b681492a81665e0a9825d03fd663e4d29509331d665688487c8b32753f4325864d20e16646b629054b31f40b4918598da0863dac8389284b2c739d4cb1598b934a0714988902d331301e4a684e7786da39dc1a15987a6325092c89d1e3322566060e29980b30b4564a77862120e1660e8389656b303051c8c8597f92a64bf44a358a3823e628a8b2c6690dce4592cbec08b2465654e0e281c926220a4cca94fb781163edac32d58728d261947b4597baa3e189c0d3552d92a6202ca9659798e0e413acbbc9ab011e09748e49512b2eb4e6479c8f6eb2e75ce4b6f50a9935a243c8545971a0da65be53588fa9f7b26c4254931524d5648ec9187ef1f7965b6b1e823d249165ae4d283ab2a2139de73b8e6b06bd39ee73d8e6d06bd581e7b4906329c2581ac8bc9a702de645aabed57d0681658e73e957d32c563c694e89a717962f4cc785969981e53746159414aa0b1d8ca8259679c8a38fc042905506bd5e964d486f72f4940f64d2856d10ca40f2cb2c87b0eda1d243e459639cfa39d41a0596186220a64938595f86da021408f9268b2bb136c8f7595b89620d92cacd02d29a159a688596689d37442474d5957934a26b401f951126c9655604292751cf6044aca9d4ff21e94c167ff929d17a660a4608928b260a26a2ca8c29907aa5a42ca7c2992a1965366d894a3a2e6528aca5c9b1100247aaca4c52912361962af7c3a12bdd651e4d391912b5a4c42ca2c91111f561f6437987cb287234c6cc53f78c424fdaca0c7db2c215a86b50900cb0cf4a3cc3357c5823e5f12a79cc1d29e548fe044923eacf334a4b3c593f9ed24bfc913593d968a51dc801593b999e62bac12c3d3304964e63a19342b20f26c483891eaaaf70f4cabd542f97ba2f7c4d3942f320d64de04885eb022147264d58147239154564d886732a2964d64bb84b31356023c88f530d861e4c32c99c31706d2557ac98d0552abd64be7d58904b25b0d7c1e487c8b257072402590deb25326a44a9925ca49f463492759278ed255daaedc8632bb5522e220948ab24b5c14aeb8f6aad7745ecb5d8daeb2474f9c3f88fbcb0871d64c2151839356054c8c1520b8fee482a8c9c2552325434e4d6875b21a53a6e74d8fbab1ef096cc7b59218b665d0ac40c8013101647e85f92bab23b09848bf591b85220bec17c5919828e3db2c8bd667232164560b993110385644ea378f68b223547c98b53aba75626b2c87d51f25ad3a6e74d9224b21b26c43349058b21726c4334895531ad59463779650ac3326c43399618aaf3054cabc5909830a137c21d590783a63db2c7fcebb31fd64164d799039222225c87f5901885610944dd58ff9d5e1052c7ed5771f3163ee12e9060abe716d4af958f990fa16cc8ed524fa49e26f2c70c18931c163de7ce8fbab1eb051c0ff58f393560974c7358f1a83a60a2c71c05304ba638ac77c1490385495e92b9261149626aac76d62110b14e8e4d690e7274563ae3b695deb1d3129c4dd53299a3e3624be68d2d29e23514b0492c5265152262549488a15b42b446e573d894e5cf2c73c9ab0956054c8b454df935612aca6f58e588824602a15d00728565dfaaa5c4a92a95638e1e297c0ab3b34a4be6905129e23f84ace58e183023da2c6fc3b90731637602983bf0fba0be2c6dc75b2ef7243c447977aa52b30146079295135163662d99764b1af47bc53691eaac4b047cb12542d815e097404783bd2a255a86c0d96a0a567339495b92b319f233ecb518cf10fc658fca1698d598764032951d4512546240ac69c3c910a160beb1f982eb1a33f8cc2a58cf8da223e2c66c90f0eb6240ac65c6e111f163263ff8803318f3e6cc2d58c5807e0e8c916588f8eb226ac32d988eb187149c92258c19cc208e27fbc9a516623fdac5fcd052ef962f643d87c8b0ef1d6cc3b58bbae3e46ec4d458b793524b74c5b58b9a34e3342c5bd1bb2e3d62d63ca8902a7ff02ec9ff4f91818a09547c858b389b620044d8560dac1a4802c58c1e9017a4ec2c57cce5234e5ef2b4fc7df2d3d62b616097aab1573dfc9e25097935a21bc2919096ab73303cadc53bf935a1d6c9df5445858e5112c54c2932441629ec188db0a01f15dc85a5095a12a403ac52c6e92355628e0428118b1433eccc38589fa086553ab2fc2d1072a3eccb2f589da93a19a49335893864a624ac4dc62122795fb6bf68b5ab0cf5d6cc3393fcb133403495657e5807e5f92c4bc6e91f61625614e882106c5624e1de94b2b1235274a2e588f91021c149c8988ea1af16cc86b588fa0824d34c46c539208d622e69f8fe0b0e302b4c3855ef815e57bab2cc17b2cb16226b208cf0a5030794940588784864932ac4d0212b1153ee88294fab10b))))) (q (q (q (ReplayFast.packedGroup 6 0x5c4eb898393071e39544d884ad22424c1c72989ad05860af498e89a7072a26a498a808d246649f499889a5250e1ba491f865b049e460a943c16f2d855c4e2588e53135a5c4c1618e55134e0e4c1c78395250e26bc76089a912a619a40469233266248fc374927d13493b06a63808f1352254c33481531d821ba4127923f230607fc2b096530d6a204cb1c990f22793b0699d89a4a47f26a40a9923ea4ff20549da523f849e497c8c186b503fd4a1e0b796c2ae2739541c99713072a0e2c72989ad057a0b0c72a9287071e1de44d784b1112e269c91f927f134e023cbdb940b124e054cccb8e791d8205bcccc527fa7d2240c325864d2e5a514483889a7011e5edc91f99971cf249fc724829332b549fe4d3825d011e460c3398f6d2622666410389a912a65d5cbc69569305a4cc4b9c927f1ed13b0614984151d820d92729ce55250e269c1c58393071e0e543bc8e53247e5edcbf5808f04ba46bcb8984b1135e5d3c85788972fb25cb4a0581532306665caa086731cf26674a1c911f1cea25e4b5951af9ca6269c1ca838b011e5fac72a928707260e3c3bc89b1095a26bc93397131ceb4d5c48789a704ba633447d940b0c961934b969161262a0f74ccb8f73246639d47cd91af2b564f1ab19c5b3269e4e9c9d2536b92424daa728c0dd0341394e4d3816f0962395494389a707160e4c1c783950ef25b0c7298e512c660e544d392871caa0e4cb61938d0ef23a04838888125be269c1c98e55267558ce4d8926722424c549ab89af121e23ec325864d011a2204919927d066a269493a95ab2da94b7eb6a89a49d03192cba789ae9d5b3aa47568412a71b1de4326974f135d394e1c98e55250e0e3c3bc8e53271a269c0a98e81049e3eea9c6c9a702a612c493398252816093c7dd4e539362269c0a98e81049e3eea72ad2871caa394c72882c3135a269c0a9824f03be3eec74089b09cab0e4c1c794071d5a543ca0382bd135a4a1c4d38ea91d5a417485789ae9d0361144d75929a6ae52749838471320d5f2e7c697cab2b748fc047905532b54176a05892709624172d04c2011f3d4a1e4d38393072a0b44169928705a60b441c9838f341226c41e9931ca50f501c9ee59ed8c42407a91fc25d2cb96826d0482d305a2501a979c9272f2568264d78779072a269c16089ad341206040a68f75070a4bccabb923f101621ec42c8869135219a4a9684b1266a4d5422999ed049e651acf6c9a500f267b4a68919101e6437a91fc9a90ef20e3c1c582cb058226b4d048385247e0f5c4d392873252211c7405929934e05340c0992912a6269c0c0814d2eae0f8cb85954f1ca964a69ab88911ca93a064a989a703020534a8f8e811caa2244b3588e3325222444a98669053a23449c69044b253249ca8f89530cd21f4c83c87db22125b44cba9085325258f4374818f25bd39564d384b108a6651c0438e7d06bd48fe12789a6b1b7249cc6d52f3a5e6550ad04c2c1135a0b2c1c58385071e0e543bc92ff24fa023491989a7266268244d3808d24664cc40b989a50b5221a4af3923f1caa442412e8f732c6626a4374978b341621ec43f8847340e54347f489aeaa1b3daca8687cf28166604b6d5a0b934a21a4bc5885920e23fa44d75a09811a3dcc440927d2c6626944d488692daa1ba4409824f2f163dacd048705230568264d4864b2d613df682a9718aa1b0a743a0950cb40f26943ed87d90faa1f5c04789a90cd2681c99885670ada41047be905506be52cc1a184b3260e47bad03c9a9134a5cc4b22860723193ce64d489af0c4a5a2c97e8f392cd568164d2811f00e25342b2ec08f2cb9680e44b9756b40326bc44889532725448e25991229e973d2c4d659ff9efa4382b76d19133ba5bb2aaec9ab049e5572c6bd8d7136167f637f91fe9f8b26a44d794670c423f12b2cc4df2cb158d67989634a79f39d47359212a83734eca0d93ceb3f719a44a991fab31f269401f998eb3f326a44a9945ca387470c4d459f79352254c8a186210d1e44f2cfac04b20a567ce4d3825522bd67c688487d0a1470efc0299520a6c316949b08523214567be4d381731ed264fc026819921a967b60c7818d245d4bc608f92f09d67405c7598418b3d726b4820875b2fb64ee2cf4c27f2ce1679e51691fcb3cb3e74ca481cd2a81470e2b391c2acef1d9c7cd9676b3c711048d14e71934e061422b824f3231484612681292421646686f91910096646273ece7d1ce207facf0c927111e5982cefc8a324f167768c88e571f75676e2d988811f31572e49395cb27d165becb788fcb3b363dccebc9fb243967561b68342b3a7243c01f89acb3a301d4ac859cf824e17cace6c441303d531644b976aac3326c4405961914d25312b05c3452662582c4d4594b92a2652a940c0752501548e9989522b10b1c144959884b3970eac01d96d6b393189c4a99204a823191ca0859c7901a5762ce2cd332582579496492d1212a4a648b999c39b623684ac19609338343146a1599f86220a041a25279924e1db4b30557b9c7a38dc81084ad06b166fe1e483bd10a1485690a8f6cad335a6420959bd84c23e7a9bac5a92aee4dd4cde845307a605cc2db90710b6a4bf44d280c7337e0a743a1957ab37f550c4d683ab135219a4cbf99bf12f249e4ccf89ab1d6a0974cc59190b37f26941d5831328f2662caa059bd92a6) (ReplayFast.packedGroup 6 0x43847bc941a9db726a44aa856d24bd3a7674e8ed11db626ead18c293345f0da41ae5a2dadda05247b656d591021d64b6a59bdb37a26c2a01c8b7280568aead599b4b4533c744d3575d9356306c8dd975cb44f12a41899478b44b0c4c8f55a2393523ec4896895d123253aacded2fd1d8f254c931595987426622c3ac07300fa48caab5c9a922325e4c7d89a19924624a49f356a980923e3acddd8a105a651a2c84c2c1321167b6983893524c954664d88fb323d93c764d78f1d2a315e8e7b78f7f262148564d489530c4248548a14f1d9e3a5e8c4d586df0da61b842db99ed25fa5474cdd99ed2a3a202c2d489a52d52095418b86df0da624d44d486213336686489e59bb9352254c3109143229e1a5489e5a19ae5e657acf6c0c70b52269411e96bf33da61c42d996a904aa0c5cbd19a1908a61b7c36c817b13620f4c0f381e9135266ecab58f9d029261d4cac9479104e20a48d259599eda40b4caf972f21d6620ccb0556b88a656b4ab550dda1ba26c2b54c4a9136212cc78e97a3135616dc97e914f135167b678e9a190dbe031c370821509b6087411289b10b6616dc2d4880b2a3a0c5c97e89a533a267b4b5496b8b3db3dd44d2845328f267b47ba956b1f3a450c4d459edb0ca0f5414c99612d3261d2ab5c4531d5a3da4875804d023e6452a8cc9af2a32136c4d885b50b6e4bf4bab89a8aa3326bc22986df0da6031c0bd951913620f4c2d985a9134a0954c3889a903ce07a418984a924ca66ecab58125074e43aca688f77266267b4abb556bb432114c12a84a923a616a44d29871135205ecb6082550dbe1b84ab58f771d5a6564abb556b9f66013482951d3878e474acaccf9d2d5d66ee4d88313095249944d2823d2d7e0954a3498a12f3e4584b67833b3311627e220903326394dd69988fb0b373294491c5519935e5464bd189ab0dbe1b4c37085b50b6e66e497e89a912a665fcb008621242966e62db907133724dd40a989ab0292114c1e995770b6e41c42da92fd313e4dd40a989ab0292053cabb8f770b6e41c42da92fd0b52269406383ab260626a48098f69337657dca3c807532b1627e4d6954333760a742d985a9134a16dc2da80c7313e55ac20e831328f2559c8169055263261d402480392436090c1208f8f1d8e66f290ac69522795466a8c89aea1e73ab4cb0814930e954662da85b725fa5d5c4d457a3b4321b7c36986e1049e5e8c0ef81db03ba16a44d285b30b6e16d44d489b1135e4bf44a99757208a498ca8c951d062e51e4b008621011e654434e913d21d643cc81657a3935e5e8c36f86e1135216d44d885b725fa254cbab90452a3a580434e939eaf47031c0bd84db26125e8c4d25a19818e05ecd0c84db242a077c98497a31349688622484551375687e4d4856729ad46068f19180b43b1f6c82350dd87a6136c16882d31f665c0a90ac9ab3432136c37085b50b6e16a44d2987103ce07a490a9033135a437497989aea42b686426d85a9134a26a4370946931423ddcabb97c7135d597e12a831309b60ef4b2f9474b26b12cc4bb993532ce4852d0cc9a9135e16d44d885b720861b7c2d489a5047a16cc36986e112a65d5ccd69045108a41c442489ab2c021884c71862d11b623647f493993431686e8758f69341e40b2d0cc7d326624104b3689acb42f66ac4dd4eb78ef21d644d68441007e3adad0ad30708de47eab40c3252d01684e4678d98ac1b26b4430960cb4235cb4a05992ab41f269c0b8825d009a4762d06c9af0c4e24447a756dba9c24322a86c51d0a6e3ea2948d1c31edd670e68e8d332582579496499c32521485e7369216b40f228cd05c92711f15e2e7778eeb25bf228c49394a0a3ef10247dd561f92ea587c52491f6ae036084b8087e319f13a06a78938da18a34fab52d4072d495ace16595ee9ceb19149ac599d9362225c8a757998ed65e628f6c9b123da4482becc84d2b5e215c06392f533115a269839688a34b3e740a991a4a35f12b4047825d223e044c73d8f6cb2b704b4934590f8b5221fca8355ef863657ba850c92b214166264d2902d33123db291fc4d5247d428644390a0a957269c22994aab3cf26b4cf3923a9d8340d4b988045135948fe1dd917eb1d31284c745129895a44a2943c049134d516ea2d8f68a63b05cca2b4e539c8a38fc18b90552ac5548e1de96b69f473e8c5ee929f29ea2edc4ff8bdea60b12cc4c14fd9935a01147ec4fdb934a01047ed5361a6c226b2cc2d985135d5756ae695d4b23364644d35867b0ce26a2949d45d2525597e169965ea7fb3fbc9fe56538ce6594ab34cf9b2cd167de33a99f69fdf3fbc982593fb1c264fac99c801326566967f799a4a2df202c8b756779dd659da8bed17d2a456726ce489aea5af202c18b9966b26b25d4c9a58fbb1f6269ac95d92b134d6606cc089a6b273224cc9c59b5912666d2ca0d9411359610e3fb9842b18b63144d258e585726392951c4412545621e1d798869fbb3f744d25703ae0626c2ab0c7052ac159ce2209672a9d30f740f194e8a16f26c485b9266a4c726c48fd8a6523d54a061909280b2bf01e4caf53e3865607a405993e2b3672054cd958839356620c931593784b664daa37c2cf28dd3f264a78fc8a88b0f6ca224e359c6a4b5aa0dd41b1a715ec6bd89838ac3f587c4d84e55934e05bca5655d58c9a3e6c3258f8d2ba9)) (q (ReplayFast.packedGroup 6 0x4c42d7ecf8d33a95a767c6969cb5f768ec8065a2f9d5e68ba903d207135d5d764d48c05252a077cbae57f7afee26aad7ccff51ffe2d142cf8b30b5ef26b44d2803f075665ac8e555a1935a0b14ad05af58e0e4f9ad79d143135d6bc67b6905505260d1c75d90f4b5df6774a1c9190b5db655c0b68171203952d6a5a8cd8ab3b34a468c8d1d1a66670496294291fc2560c965959cb5d72694ce7924aaf375e6c4d25ae99fea3ffcd73cb4521662cc2d72c75921ad3f46abb8fd0aa971174aa55ae3ab4e3da2d70c7390e42494a9e6c865279962464369a7eb3db26c485b99ed31216b7e6148c3eb5bb26c4254831324d56b6e88c9944b5b369fc429880d2c4150ae063942b14c65412a61c76334fd5d4e4879752acc726a439588b92cc565ce67291a7308d4a1e4d881df35156b5e1138e63134e6b5ca1783c906265bf425480bd01826b54111821b32a6435407e928732e6538ad6bc9af112e088c11389af1cc650bc1e489a735ae26a44a9975729860c5c96b947935a16b5e9cf86732816114c44b985b0c9a192cc83895313516b564d7822326ae030405e93151362269c9cf876d0ce66b4cbb3864d0c96641c4a989a8b5a726bc06080bd262a4d5c731821b044e50bc1e4916133e66b4c18b975713516b4e82a96df24ea03f4d675ad1b3e66662d67c3fb08023eead66ceeb13521ba4a6085610c4a47d2d65c7010dc55d3618b83132e996b2688298e4b58f5174d0f8f6e9efb0c3c7be511b839200f488d5a81b18e1db48775aa3b5462692d54c869135a40cc9935ac590ca6a9e2b685e2a85f50bc4d38223273d50bea1789a7015a2694d539357135e031c33980c5018202f4b0b876d21de2144426885f062e204c7cd976711f66b14d5487010e0e6a04b5c5ac5b14a26a2cd9c6e92ca61584cd9542fb54e26c41ee83db2bd1625e4d48669312d5b1674996c52249445688a942ea3ef0ffc8fb4e53810e394ad61cf6d050a4882d60c0fd02065b9ad5fcf9910ca1ddc7c68852b57b26ac25697acb57726ac25697acb573249c3b68902b56f1d8cbf3508d92224232bbdc7632ef55ed648797b4b56b427cab75ab392ee5eb2d53daa7134d530ea6196b8a17342e44d85ab1936212a485b5a678dca699ad57c4b3095a47ea760c147038a68f2d53c0c5354d465e7bf8e491c862694187839d050a5b5c8cb89a926624c1c3748f3723ea4454a8f8ec126256ab64d5808722d226a425984ad33f56aaea8f9312b54f26a4111822b135e031c3b6884d354e225c4a986692d7243bc4098f9b2ece0c5cd54c21b044e458473199f32dbe415408199611f76463caf45aa7936212a485b5aa5a1de6632813d02713616a8ed0085f5285d687629c9a1ca75f4ebc9d25753b3a65144ba989acb543243c4d6890f111e0eacd4182bf34e96a7e02581c9038539be4d5815333ba537cc738e6f3459480e01e81c903453a4e7478e93034d55460a9910934f64184c13561fac3e26c2ab7d56f2aa2480ca289312a85f1ba4a175a9d9ea6679ad46da8d134d398e06280ad134a57641158e631016088c4d884a9216d6a6e78887d2b533191c8d55a978dd2687ad4ad5bf1f366292d49c9a73523014cd47c9a7029e6a3622e8fbaaea75d4cd415a8b936212ac85b5a2b935219a489e524184fe4902873cf6b21ce68aad44cd3906f634eabcbd79713596a1e230917eb50b3e6cd3a5a83a8a2674c91451ff921a1bc4436894d23fd398e73189a8b5032524a6d4e639cc6269ad3dd10928163eea731ce6334f61994ad580ad018a57644d25207a40629049034e638436088cd3d865b0cd226c47b88e62b4ff2144531884eb4fb189c32c56ff90d25bfad3dc9af1d8e0f741ed95e8b4f356acaec57c78c965f1ad3bc28524193b1e76389b09cc74c5473198e6b4eb249c9f45a73aac226aac02c3b930095bb6b769124b4e31db4d0356518c8e5942d35c76d34d569be998957cb4db4154abe5a6bb326681aa17c5672e6165be48b996eab1b41c4a9f575b9dde43548849676a8571d8ca9e4e8ba1e2217c42857858c9a5e12c8cd33932313a5674a8e8b347967d64d381c933e94a362b093a0a1031d6484054b5a96a30149468fff28564a544d4975b27fa5eccac68f7f285d69a6291961cb4cf1c0c7e65a658eda676ad31d09f240569863bb8fa8a5735824a788f972571567eacf84230852540a9ffc25b0e0a4ffad2fd6b92dbd54d6a9a89aeb3ab01e4cea5a5d9eda4c4401c958ab4b729448e25a598ec65d3acc3d9870345487690e818b1f755c2e4d5814d2e15695e4a989aeb4ab427c4d7933711224942d29c9a52c7a00fc9175a5199da5c06c10970119f568febd99a3eb49f3684965994cb49b3ffc9818b2eb3531f247ac87d0b1c3269c0a9845332a2021cc7099a8b49712c4a7258fb934e062402698faadff439c42856a7ad4e5bfad24c0af018e2132d23c31320aa0d9282ec9a705324172d22cf8d303942e625490b8b48705f4162943cb48326c44489756b47f46ecac689ab1ef25c5c7b64e759dd6439c73a596f8ec665bad1ec9a723222764842596f8c8e65ba8dfc813102a41c47d593509dcb134cb9e57ef8eea1ddcbf754e791f6539c7da4ee79dce3b948df973cb477077cadcc9a9180a56e2d1ccf6b0e82494a81dd49d0cd240ea763c8971d8d68de4d2811f2e2168d60b7981eb467) (q (ReplayFast.packedGroup 6 0x6a964d3939f13566a94c7195770b6e16d482189a90b522694493876d1f362414b1d9af31e5a26bc4a99441354158eed5289270b6e16d482189ab31c63e6c2d489a526364c0c4d697b5135d430e02490c2b1c716a44d28ef51eee204cc71931ab54b26acd5288a3124e269c12e963b062616cc2da85a90eda4fa496f89a50db63ddc409874325025a249e5939f2752078cd0d563b91466a94b1d89a8b54b6a942d489a49fab014c7ea5aa5b54a25dc4d595cb12ee5c2c4d355cba50224dcae599272aee3ddc8158f69134e4c0c4d69939135d6a964bb89ab2056572c49b95771eee4c6c4d398e3aaee4c0c4d69927327226ba815d5cb12ee26ac2d9893714da031c81581e303ca55dc2db87751eee4c6c4d397eb31c6097487583c9077a3a64493811f10ae6a943a196c927961e243e99451135a683c019997ca05725dc9cf89a6b2fb44ac9115977864a50b2ae5d5cb135e65dc31089a8ab97192cae5597792ee26ac49c893314da031c4d3825d32ee0794195997d205626a47ce90310d9e4862cbbc9750b6625dc4d380c702e6136c4d78f751dea3bc449b84b332ee636c4d6844120665f5c21d59779356269c12e808f090e0f842398485220a65dcd0d9749345e4ea2ba4d7eb26060f24ba45977877a65dad9dc07300fe0c740ee95ecad1f5a3c4d35b21934e093c0ef81853641675e4d3845d02a66ccc12e805333ad64c61899930ac0734a4a144ff3850a11047f95b0fb61e26c2bced79d13614e3668c92e9271968064d78953112268047b78a512c056b2e32d86e535956a6ed4d87c8b67315ac358883524856cde4d88fb520b14e464d5865b0e0a4e42781cf033041579e3ac8813327139ee0428e7b2bcd4b8e06385a904595e0ec1097832e6e4b8ad9ac3cb08b245fad99c9a700a61174a97597f92ee65fab03cf69006e581abf1ce3b1c721374bf15b3192a647b2d97c7231ed56cb6040835cb6570df41bc9666b6530b0426c843ab1bf6a44c6f580b9c7638e4c055b27934a159c83b5b2580a64262d91c1731c9239147208453333152261e99488aab326942d49558a22326c4c868a6d2c355186a309110b643269c4d584532cdd6c7e2598975216d6c761df80c506360e62ae1cb5b16b252e4ae196f0b63741547b6829306c544ee4d486f722756c669ab949d090e4ccad8bd40b08a6609a972d40725c96c56a1f839d2ec96c4e4d5940b134e0974c79815302166c46ceb8fbab61f0f4cd455a4fab06693ab64c76d2d915876b0e89acb61b225c4d75b0b89be523ad84c16f20d16c1e44b9140b6070c5c1b49718b3db65a4c1a51e5980a65a2c59c4df31664792760c9a702de3b02bcdc9a50b525e6a86dc90f0e46436a811c9ab07a659bad42ceef1dd66a127aed3e735ea3d72c29c24930a5438e43490e2a29b0f244409574a88715847cd55a588c25cf2d69cec1134d6ace2599ab2b52302b44d289af044650bc1159a911c7a6b4c22e89a6b5a71f0c3d987ad35a60c44ad289ad215e21a4a21914c9c7b38f471b89b107b6408ad48c2270436269cd4895e89d6b53fc20e52538e8e494acffd9ff283559be4d3919f2cde3ad4737512391225512926c23f0996111492652b586263da47d999d0a5634ac495a973719e157bea0495eeadd712a4b755785a8a25422741cc0532d1546e24c849b13754ffe84f8285215226ba753c8810e865c8c3e450099ffe4022baed75d02de269abaed75d13516c162c088850be55d76bae81df13555d76bae8a051ffe2cbc5989b05015e3a9cb1e86e921ee269a753db052eba3ffc5978ff5168a3a9c9ff89a69d4f269cbae9b051d4e26b43ad951b1d0652740ef8ff5168a3ffc59889ad2f0a6294434864b21ae0c4c8389123095226bc48799ed33d53a9e7ff8b2f07465dcc7d9832f057a4c3ad82d75d1ffe2cbc5988ff5168a3a0ca4e9af91102269ca8d86e90e0a6c147538ff5168a5274cc98fcc9d4f5d8c753823d0ba2689cd6e89af203e547cae2931136063ec2d82cff5168a6be47ff8b31110254144d65b038d6a657abaed65b30365d72d80c0db1f1d50de1999960b027604c4d65149935a1abc8a49436a777014c1df9574a24726a48e1912327753d4e44085b3134a1604ce79230a63f16a443d9506a43740b4acf95bd852643d2cedc11f010a0472c09d041286f5f6ca1b4ea7aec65764ce385d510123e6c8d5552f934e054ca974e83a6ae3a0c24184711d4e604c7f29a3b2eba606c7fa8b451ffe2cc459799db135a269ca3484370ef205c47b89357304a26bca05890f11f6192c434859d11025d8cbe596d5070a56acb6e9a2735a1676e4d394690ef200cc2ce804d02e238cc81994c72eca676c97a955f2dba0cfc06b93a9263256f4a2882d91206486ca059998a75339247219930b4b726bc39588e3240d6506ca087db0a4e696aaded6dd067e4c4406e81a2b0270f6c7d94ea79d4e604c7d995bd2cb6606cbae5a3b988e68ecbfd55bd8ef23ffc5979469134d604e7538fb3302656f47f2975cb0272cbc7ff965b30365d72adece331d4e427c23d9357293a077cade89a91356269cc0d8ff51ffe604c5a28b3104321ba402690d52752220498f53a9935226bc4d6890f10d2481c91d93a924023d4c9e285cf1f616bfe7578eb906c56bf65e99828a63f51a47b8859d08e2120cbb982dd263e56bc3259afd050a) (ReplayFast.packedGroup 6 0x59dac9cc757327156e6adc98f116623ffc94e929f2cb64f2cc0d9927252a6262c78d8f1134e3d244d89b1319a216ccd7497430ec6191c48b824f03be05bccb7930909b641b4cb8941128164d5cb375ae9b1e264844d558f1ab722cc47ff929d253e63c4d749761324d6ba6adc8b311ffe4a7494f98f127966264bb09294a3cb21f4ad58858b2df2204a17528b968a51dc9455af3aa0e0f24bdb55b99e9226c4adc84db35e66c4c668996f0b5221a48405af3968a5c3c7fa929d253e269cc789af330e230548f29ae8a43356acc7c59b58ebe2024cda596f9e9226c4c5695b8a9631d64a5855b99e926c4c66889a72b721d8c4d884dd17963e8ccb79371136165be4d58c1b35e665bc4d58bcb1f466bcc60d89b109ba191ca08921926ae63c4a0a92ad35f65c0acb7cfe530e25054d7455b9b6263d245e58fa3134e095405685a913623344a8288690ec60f24d3f884f062e56e4d8985a919a22204a8255b9968a3fd4c7893cb182a56e40ef84ad2f6e023ca5981212a26051c0ff8c052e8e65a4c4c92953036191ca08996f20de4d5cd2655b997963e8cc788c1527966b7cadc9898b5d36bec9565a4da816467ac56c4d931595c5e44899acaec32f2c4d38b4528ee5d827a4cf49112e26ba7a4cf492e2e69343239ae92cb25c5cd26864736263344324864335f2311c5e58fa324de2cc47ff98f1279630547df9835180a65a2d74cc4717963e8cd798fbf306a6b7c6028c12b49b2f2c7d19a4d188e6ba4d2690311e596ba6d798fbf306a6b7c6028c129e5b311c5e58fa3362633447968fbf180a60d4609996935d263c2818d6591e916936d898cd11e925c5cd2698f117963e8c60a93cb20623cfcd898cd11e925c5cd2698f12f66245c3b1890528163f3437386691796269ca9b9921168a51dcbb08b3135321a6cd2b91faaa6f269c1279b1319a23d24b8b89170ec624149818927011e6544a039182a0636b7cadc98989f9b269c0c28bcb1f4663c460a93cb09b63f3412781df20626484a9b9022a0632f2c4d38b4528ee02b48f49761166216a4a8280d907925eda7e6dadf2b72626279fcf490176137c1609522b49b19a47fa8fff168a2cc42ce80ad2ca217c4a8284df0582548abd9cbcb1f464f2cc93929531315c5e7a48bcb1f46269cd898cd11fca4f2cb8b97b317963e8c7f28c1527966934b8b9b1319a219343258fe5252a606c7fa8fff168a3cfc5985a4db1323014cb457b3ad4244dcc4c97b31e3a3fd47ff9a4d168a2cc43748fcd0be254141d182c109be40c4bb757b3b0364a5289bcfe517963e8c89b99272432606a79fd0712da93d265e58fa31e922cc47ff98f127963cfcbd99b1319a2539c44b89aea9cf191c8874f3fb036649c9569295201961aea67986aaf672f2c7d18f4916623ffcc788c152796311c7df9835180a65a27a4cf4936263344d2c89aead432f2c7d18fe5182a4f2c4d58c1b35be4864b5092ac9e932f2c7d18f491fca30549e597b31e92269c0ba971736263344325864d2b1a41c411e8f3f340626babd9dadf255a56e4806558d8ec65632b8bcbcb1f463f9460a93cb188e3efcc1a8c0532d13d26d898cd11e92191cd7c86490c8641c4b6a526f8ec621a4838926eb5f3311c5e58fa3168a3cb47fa8fbf31e260d460a8c0532d13d26d898cd10ec66c4c668974f135d4f661de9860b3db4aaccf6533fb06a3efacf6d9ed1f7d443e48b933b8ec623ea89bcc1529b96c4ed8992af226e2edca7a929f180a304c7f299689f9b05bc11e80ad29523f32d89d137176e53d494f92a1255630146095137a26e2f2c7d15137a542301460992ab1ffa4abc6239969226e6c4c99d9b131362443c99f8b451fea63c299dc9ab134e26c499d91270582137c1d190312edd4cee84e89aeb6276c4c26e933ab6276b7c4d4533b83be4cea893c03503060b0c913510f96623ffcc785137a26e311c4d4910f224d44de5988fff31e1449e4d898f10c8e3fd45a285a935be077c90c8c1d185230fc6188c33224e1b0cb87876d2eca53f489b9b1310be4fa447e93d91e921c24a6098a4a21f443c62389a90cd21b9cd6f8b45015a0eacc788fff35f22cc460e8c29187e30c461991272e2e5ecc361823d29ce3adc62390830ba245944d754e7910216cc323876d35325d9489b870910be4f64a73510f9fea63c275bceb7221e45f44d757d79fea4a7290ccff51ffe2d14ab08b30a0630c8c9ae5927982a649a815d3f50d19649e60891a8a13b225c8cd51378a7644da99dd33b134d6be632d86e71fea3ffcd7c8b4516621c147e688810c821914838909d22cd572e1e9931cb5bf26ac60d91bb35bd4ea603c80eaa7974a8460a92aaa5bf228ca8a5415982a30a4a0a5aa1968a51dc7ca4f2da5424aac6028c12b5e7306c4d592a125524aac8dd8c07182558ee7ba814f02da0f748859b17328d63feb1698ff24455476161951cafcf249cbf3554f847a3f72c5dd28f317564eec9d89aca84f33946768f02aa3b0e8415e803f27116a9619295f8a35b21a42d49a7ea9e761d47b659d9934e096c7ce99d8aa8f16d4abb96212a8d6a1e13083cb350d62eec5d94f2a9df26bc48794eeb0f352e4c3c91ad22b5410ed1488a320866a94a8e94272a9d410e493876d2b9166e682099b93025638e0268fbaaa6726b48fe91c5213e54ca8bfc455078e45fa8dad2e92369)))) (q (q (ReplayFast.packedGroup 6 0x1ba4a8598970c421584b105b779dfe6802cdcd9b913596dd6a8f950baa1668aadb9c40d08226c42db8d6c134d96dbe4d3816f26324352a8dc6e92a363e4c983925eb6db1de449388f8b6d76a4462354b5968a33444d68f212e92570ca5a5b698106047c08d5b67a5ea0e8442b5aab8ffe5a527d7c9a912c23ec47d79aab24b95f4e50997d2b6cb26b4434890f33d5430e7218e41205a02bc8615b63807226bc48789a703924c4c0d4843302ea4502db0c86920e26b92dafc9a70eb6609c0ba90d4b6bb1d5c97c59e3b3c626b2dadc80b26195e069ab843128a24502b11c80512a2588ab90c801128d5c2618d839d2e1168fed1f9720b46768cc6c65ac5824e6b12a52cf21294a5e02daccc252ff5693e6cc92b11a624314d275b579a62693e95e8d432bca5824d275b55894a127c4dd57c1877a5f02da9d60325716d46a1492b8b69f4ba48da8d451fc24b14d27597d8e866a6aa8dc3472abe0d044d29331287e1ba492458d7a0aa0c3c1b25043a086635a91bcf69262a48dc758c1b320e9659649399649d5f0f2443d808f223d3aee1428ebb1d5e26b48b69ab726ae12a487a4ebf8b660e8497a9764af93392472198cd120626b4a2899d3050a0eacbe4922306060c1475f8eb1083e116ca8d9930b07f616c326876d1c8e392443d95ab10ae213497a85b52aee4464d1c983f0e82240c84f89ad0fa65144ce9997ca42f39e490b5b4d8c9623eada5c77907920e2c4265b49847a03aada3d3bd134d6d16250849924d53936d6f8c0732d16a9e3749aa6b52f6a5c4d451239ed656ac3a39538b2734c1c4a99adcb31b1374a9b597f9cc24bfab85d009300e5c7c67297bd2b8645aa864c18528ad445688a89a4a9ef3bcc4d7530d90d252c2da1d7bd2b39550e78591fc9de73bcc3a19543135a0e7416084db3685603ec07930cb6870c6c9874ef3934e136c7bb8eef1de63bd48389b4329ee06140ef90c9135e57a44d4970b0cc265faa7bc9af1dea3bbc83890430ed22134da189a71de653dc0478fd7331a427c7bb99391352448c4bb98f3135a4bd41e482c52fd639342209228b68726ac7778ef520e226a4b2b89aea36b46d49c65b419a3a347cbde8d1910c23342742c14f2ddf0c54b774e879d0e3a140d2526188ba3cb28fcc92523f1553eaa789a4b6634c1cd985333a66626c2c8dc45d00a60efcc8d501b9ed2406cb3852f98e464be2cecd25933b24982d9fcda911d236aaae8c44136515f3669497ccadf35be4ae85b3db17e5cdcbbe56f7853612c41e296f6b45f3664ce257499e425e04b9bd73719d93ee60478fb89fe31ddc7f84eb7a93a077c82c89a8a9cf200418b90b89caf269c0c294ad1cae59fabb7d40b134e09740a9804936216a6692c98f724ad5dfe4d6967323455aa609096a89e531edc3d8923aa5f74bec8f5949d273d3c7e78f8f2924ad3ffe7ff977f17964022a9bc0c504aa08b27e6c6b51f616c46d8889a6aff730144d496f32ff646ec60e9806af67269c7dd90df04be6cac9885aabac7a6aaa79fc9a92f3253047b5862124d96466c8c89a6b46753c4d198d3e9e5b269c029825522ad42aea0e9828b2330db41b49918a31b463485591faa0635074c03552584ba5492937c1c9038a6012746d9cd1d1a555a814d31120526be6988837106ea599ab2cc28536564882c71c3130952114c12a818523a6079c0f498e2aa634c6ca9858f393564c6cc79582389520a6cc115a4d80f24682837c4a9078a0a6cb735415895268c2ab8d26513524c1c3139570a9bb6aa4a6e582b9b12346479097bd257a4e34af28d33338253c4b04982aaec326c426d9286b45b4024c03553184ba54c473e5329af7a4ca273ec4a9134e054c04794b303fe447c73e9a2ca8230f2443d96ea9fa7014c7e9569fad3e4f12cb8c72f10c248ead74dae9134d638ec71906da6726ba68c890530292012482a58e3934e65849388f690822638ac4cc87b101a21329a1c9a90ada2584bd2549fa93e4d0a94ac9ad0a5221a48e2592787920ef48ed581b88a664529e5cc2531a9619e0a99074b3db2004a26585d9cce61727facff52efe2f2cc2f52a5a54a67b299fd00735524aacd6f933e9dcf401cd5492ab29ba4cfa8cbce47232d3d4e3828f52a75f1d9c9d75535aa6a26b2d0dda1b134d64d64ba9934a2931ac48a44f95afae3e52bc0cd072f01615e6839856aefb341cbbe52b19a0a615ab20d64125614b96b208cf2ac7f58fc958500d987a4032bfdcc3d2ff53e8e7d18c14a5433e8c950529fa53e304ad54d29f1829401e94f92a09fff3ffc803529d9ffe4a727facff5200d5546aa889a6b5c36b847b55663916e598ab37d66f135538ee71d9aa8b52b196cd4a4e6f9cde269ad2ec16f34b9638604698e0b45b68b44d35aa589ba6a92719ce3325c96c7626e9b1c9d4f3bd47534ee19dc23b9a90aca4d242968e6b919a389fdf3fbcc335b21b64226aabf1c1e92fc5596e400947cb64b6c944d35b0390166c0ad66cef335996a0e4879a82b297652c4d84e539016394ad29c6e934a567eecfd89b0a5e34bc44d258f18b5254128e9c25923a555fe4ae957ea5e7223c9794e759dda39d2ce8c31533a13c8e2598f22b407680c4d852dfa5be26c2b6cd6d913616ce62bc9b38a1b7436c4d6580b864e602ad91db23134d5186a3089a4a49b0ea492659fd922a21b4cfe56779dde) (ReplayFast.packedGroup 6 0x4cc412d910933aa39ac73997310bca044c3ac99beb12f625cd67940b22866df4d6781af038a07248b88f0b04b61ba4db893072caa096c884972f0e0a6e0422d96c0ae5f06bc12d89ab095a077c9075655a6225b5c7bf933124be5954b6881df1355450e4d889af3406204c40a98c6b59f6df44fd91711e024424c7b9acf136226bcd018813102a41c47cd9142b59f096c8849b1136fa07140e491711e161ba4db8930736524c44b6b8f7f266259540a989aab653126c12d91093622071c0e5815313561c14dc096c131d20f1ccb38e632a416dc6dbe931904b644241a18347050a4c44cb18e6b1ce652fc3828f8f236650bac4bd89705026dc4d945b81810a04ac1db8112b65326c412d9109299a12a41e995e909b6690cbce5897b6fa4c64db889b1135e45c47858f010dd244241a38f93260e126c24c901f24be188422089fb0392096c229906113561c149e28f7f3332625cad59b28a1d326ac25693ceb6e3096c8849b7d13f626bc4a991711e026dc479590e9096607140e48f0b0b5241844d587050d226154b6f853f07920ef47f6950722763f62dbfcf931fd16dc6dbe89af12a6442426d89fb038a072412d94cd08a641841e989ab313e45bcd1399992dd601cc1db83c736e16df612d910902de4352c5ac77b31696346c688fd8a2e31ba48b889ad36fa6dfc98c9b8106896dfedbf817504b6442486a5b7f8dd245c44d69b7d10d26dfc4d89acf2e5e4c641a289af213e55fcd2c92392212648cb3f89aaa4731d6491c572f82de096c88490d4b2471c1cc915171b6fe26c4d6785a904b61ba4884917126625cbc78394432a364c1c8fa8f2f1e8241c406780d723d63e3c7da85e72601510eb97817504b6442486a572fa2e24cc4dbf89b10b521ba40b7972f2632546c983833d23ea547c4d7960b1fd2510c81a91af1ca25144d01889726a241c2a21d33104b64424a21572f82de096c88490d4a2e36dfc4d89acf34ae45c40e481c52dae26bcb9789b104b6225c82286911356021ca5f517184b644240b790d4b65b192cd964f2b936267ec8f7881525f96dfe3749b7f135a6df4795931937020d12795d10904b605bc86a5b7f8dae6dfa7a0d3311e82492481a885f1e1a1794795917120fd394601f8e50b6ff6dfc4d7931913f607140e49a73359e656c0c8999f29a6616c12d86e91ece23c4aa889ab0e0a1acc99885a922121f04491942f1f1e035c924903510da43b2a69d4512281667e88496d7068a667c16f8e352bd250f40428fb329a5656edbf951b135e6b3c2d486e92212656c998901f0c4e68e478685e520fe3dfc9888e6b1ce646cca1790d0b2b76dfca8d89af263227ec0e681c5039269ccd6785a904b61ba4b6b8345333e5cbc84f995b22024d5c44b889b14ce69f42549a390ac24464b108f71304e3eccbce9a7b0456463cc3a8f68a2034c64b97995b135e4c1c4fd8f410b521ba48849101347219fc87f92511ec61ba4c2d85a91ece536c42f995f2489534e9198f68b473407c81a951f007e08f49895b7f84b644240b790d4b4e71ba4d399b7f135e68e4a8d9319038a07242d4825b0dd244247319a4329a64cc4b6b999f1f665334bf454d3a60e110412d910929a63c342f2972b1f1e3dfc0969310b4e726b4dbe9a7326326e041a25a3982e6096c88490d4b6ff1ba4dbf86d734716dfe4d69b7d34e64c64dc08344a0cb21a42d4825b221241942f185e5024e02b47c75a7382e6096c88490d4a2e361547bf853f262245c4739860aa35f0374aab5b79838a0724dbc91aeb47368e4a8d9307135e11042d4825b0dd24424d3993312886534ad39da392a36126424d81c50392096c88496d702e64184d399896a8873c342f2972b1efe4c447358e73236650bc7c754d3a03e40d4a8f862729a5656e042995aaa374c642d4825b0dd244241a18347284a4cc41429035262217940968e6b236650bc7c75a3982e6096c88490d4b323480ccc85b85912a5802d67dacf370a26b4d1c86e9370a26b44349acf0b52096c88489af2152436c3b1909f235a546c1a883531f62510cdbf5a39936216a4dad5b7f89ba398c1cc81112e2669cadc2dacf370a6b3c12d9109135e6dfc783864b02ea16a437490d52632546c84f8fb10ac24464d1c5b7f82de26bc2d4825b0dd24424db790d536fe546c0e481c507b60a147b69375260e6deadc2cec7135d6e0e0ba90d4b653114c1e99b292bb16df643485a904b6442499890650bc6033c06b85e51f1d6b3e36b9aceb65b41c4d015897b2aa0f1c1db9666b59f16a412d910936de546cdc0910904b605bc86a85a936de546c3748281050a26bc9889b7f26ae6b3cd6a9897299a114cd219b111ed21014d965897a6ea4c1cdbd89b133f6625cdbe5b81935a21a484f90a9135d5646b75876d337d4dd69ba8342b6ff442412d816f21aa16a4db7951b050a4c444d7828132726dfc4d799392212096c0b790d5050a4c4414086e9299a1104af49a431ed201ccac8913d22760894107951f21920b849895b7fb6f626c444b99fb312e6df68ff88970b52096c88498272aa223ecd3d89ab120e463c3828701211e57a4a90885f337d6dee884825b02de43540e281c90dd23ec489e93310ac2547c3109a6d1c6a5884af4955113561c14a909b79878e0edcb6057e9b4865fa47b4510184b642343138911281619648809052b12f)) (q (ReplayFast.packedGroup 6 0x3d9e6028c0ea01b602480655fd8cca192cc525a23b1d2196c4d5815304b61b543338665221226bc885d10b362e6c42db4c0af36d144b6374912d344644f42b3862520813d163ad974ea27f44fc7b7503db042615adadc5a936b563464729206a3cb21a43b191e4a5ab243c88c88faa35b1d8c8d64e6b8f5e1f1c7355327857a4c9a7ecd5d9338e2024c6350879e0e192c843584799f6611aaadcf6f1efe6b42d1fd4c9347d403660e8c252cea40328b7c95322dd5e6e25283c132395dde2588496a94b6224a5251059a720e0469d590d99b25d22dafc40b081e3eea8d9d6c12db96d66c049b58a3e7602486c5559a2ee5e0a9b3c5ef168947760a9845d3621611e6729846a1d3072498c834734da0a148749310b66f43540e496eab4471ba4d11547d900251f2ba4d2e52e91642e4d894cf321559d660298069f273e4c80f59c39a32670ac9bc923121623f296fd2df360250644d54f239e461a32d80c3c9077a56ba9a6c8ef2699586e160839d261d45c6ad5930cb1d363a43b19170a0cb12a4ccd5171b1d245c4432856d0b524424832961b062e6c04189884f07920e44c9b9675366d586e8b898e90b522194b0d85e50e0a17b48ee89ab26ce55644d8561b82de63a48b888650b52096c3749109337e586c2d4917110ca15b4c749065337e096c374910923e626bc397890f2fea46f4b0791b3103e1f04c0898cd36be4d5c2549952ac3726c4888961b321a4d9c259882b26ae46ccca990d4afbf249cae451f3a2e216a42b698e920ca47cc4d7872f121e679cbfa87ab23795fd64d7896110063e3488c97f4a0cb1ba42919064a3e745c443285a9337e05bcc74825b221211048f997732fbe1364160910528ad47ce2d4856d0dd2605c8328f012b2626bc4b0911923e563a63b698e9062e45c41879776b6030c5c42c58e9935a45c443285a931d26c042f285ed23ba1db41d188650b522142d80c76d0dd245c42b6910904b663a4d80979b1e0216a4432955b30aa14fc7f68fd90ca24b5438798d1207a3d14afe91710b5226b42208f670dd245c42b6910904b663a4d80979b1e0216a4432955b30aa14fc7f68fd90ca655227b3c9b1321a56549ab8453321157f6afe88fd1ece1f044919277285e59947c7554989b615b4374954923ea4c1cd6758e9a2e216a443298e90bca1c142f685e7354e47744d596751e026cdc3b69558b1d345c43b698e9365a26b42d4917110ca556c12d9109337e630cd7f82c3057a5f7c1ca8f691f1e3dd4d628f0131a261547c6853f10b23fb43e08fd90ca223f2d7fc16f35fe45c2c61d8c309ba4c3ac61d17102de6bfac74d769135d556643285a926e22142c68cf010cae6342d62c8650b521ba4d629558b65b05cc12d9109365a1c1483089aaaab73c347859aa6b65b1db4d9651b384b60214aba91b3025a40f2d96d17110ca16a4cdf89ad088205cc374856d359a096c88490d536466bfc16091cb2ee26552d7fc8650b5266fcaca8f99109e69fc4d889ad04b6442486a84a932aa071498887c1223e0a4cd7f808b1d7a4834a6698c9135d6b3601f80452f355336a669032a2e345c41898317340626ba8b8d171359a0e744d6876322e26b341ce89ad07120e1c1c19b2d2ab663a42d49b5ab1d326b44fd943f0b52096c374910931d226bc48798c30e0a4a344d5984f02a669eac61c9ad0b52096ca0c993713564c348a495bf104e6a64a05984eaab745c4d66839f07360e0cbaf9b2cb59b6b343b1955ab293189cca458e9936227eca1f825b22124184d6789ab135e4c1c3829a1f28aa6c04c7498c32f45556e8b8943f365a4c642d488512ab626ac1e49a7f038a0724ac896df096666744d7555b8b5212c4aad5acd8eda45c44d683a9074a6cb4a1f85a934fe21441e4975f838a0724baf96de9cd733ec672982eaab769fc42883c92ab56c060689b00b1873c34c6159858f461eac4285b2da212096c0b790d49ce756fc8915acf936212a41e99264b12f1894b355171a2e23c04c4b89ad359e26c473989af365a6962739d10922e23c04c4b89ad359e39cccc29319038a0724983816f0b52096c83089ab135e3cacb0c84b333365b7c04283bd2e6166160b7825b21a939ced6789b1312e26b47399319068e427c4d7890f3406225ccc24e7382de096c88490d4b3f726c444899fab59f45c4785825b0dd24424d678e73135e39ac9839acd0e0a470ca2e8f6f1efe4c44dc0845b2d816b3673593070dd216a4c4b89ad135e6b3ca05886904b644244d584530ec6613c8b68561359a500c7d39a232e66643c38497c09cd71ba42d49897135a39cc4d79acf2632502c43491711e1639ac1a1834726224cc47bf827f1d76603c9e28fb09d771d8c75d580f935612b43ac8eaf10a21364b89980e9ce705bc12d910921a939ae1b68e6b06856b3e0b7989722e23c2c2d4825b0dd24424d889053135e6b3c374825b221205bc82989af22e23c2c739930722fe4c447bf929104b644240b79060b59f6b3c9839b2926223dfc0a99290b59f26b44878763263221a41a183471cd6427c98899e70f5e3aea948c9ab28ba4a428bfce7304b644240b79b2920a563a624d81c703966e04b6098e9099e45fab98d9a32a0d39ce37485a9312e26b412d910902de414c4d7931910d245c47858343266239ac9888f7f1ce6096c88490609ce726ac9e28fb09cd7) (q (ReplayFast.packedGroup 6 0x4b0482892b92f9a08640f481e7041e088c0b78f8f20c6542408f8ce52df25ef29fbc76d12c25274400889728da25ccc39938136a62434aa993e70dca1c047e8913d24be471ca2a93f726be3dbada9c8970eda240c47d87bf0f8243bcaea55f98f461ebcc1353bb81224eeaaa9d1c12aa54946cba9250b0cb61c44d24fb79f6e0c4caa595a720c66192da7cd3325826d3aaa1c9112a855996d489308b70702b4984508da11a6e0cc13508d88a605cc0e15b69a50209740a984ab2ba25dccdb4908d262a1db49f4817521aa5f2498855d188a60f4cae853519e0e4d427d1c7b90f8e240abbdc9272ef55e46a1793089f9b1b9c48d9a7cb307223c49396972f696a664d5865b0af21ac4d4c4fa5ab563e92979d2f32f8e3baccc151cd9ede47349a550278dca1c0435692549fa33c1c78286e2aad31d64323989925a94be63ac92f92ad222847e84fe3980a5e3ac4cc5b53131550e373864734f95a5e43d8f070c9656ac9e39696aad3196c4a995689e233c44aa15487a90e4d2ab7dd357112e42dac21d57730853d3eb358f4f32e957460b995d0a64b0b4c992537b934a00fc9bd83dd02de08f480c96faa7574eac90098551fc63f6a843c1df135e421c4d6890f02a63f64884824f02de442c192875b2fb6409c85c93571205421e0ef85a91fb2421cc209a23049e054c32d86e922121b8c0c39b1121aa116c22681c7249a3e7cc495087b082688c4d786e9210e3f64731865b0dd20c6cd4583db09565dcc98a8e3301124cc47e69996adf75bec98a50878cb625e44a988970dc6421c4a3510ba212502cd885841a21226acc2089af0cce19940a986dd049e442ac20c9ab3082688c4d581df0956054c1279169241e3f64bc897711cc626ac0ef84ab02a6093c8b4920f1f455e46805853b145e50bcbc88fa2b083093c0ef8153095644244d7816f34f65f6c85b9b0f26ae6332bc8d5fd1f1a5e427d1cfd9135a0e7418d824f02a6688c88498a5030e476486a82391f7649340ca9311031a064c22d91cb050a53a4d9594c71cbe0d12b18d45d30253f66d1191092bfa3f6432d98a51e0e061c18996311f4663c41e48255344e5bf4c204fa39fb22f2cd1185a92e823f947d19665344657f47ec865b314a3c1cb1884a90626061c884815303be093cdb79b1121aa57e41fe9270abf36a2cafc999336f15996d6f8c1b2cca688cafe8fd90cb662947839631363e1f14d48954b31e226b4ad398232c0d599667295fd0cb6629478396310eda59948628d191a520c4c95092ab2376352cd8f8d990dd2442466892af135e3624da983d31b723d9c61298d525665c1c85f92bb2bca4f4cb1884a90b520c4c3b6818708e641c4a1a943f04aa689cd808e7730814f4e6f29a1f27a644246d483ed07d250ecd8853d3a7a6560cb048d431a623c84c8693fb2eba6cc4a2e5b53862658c44d689af17964a847f28fa32556334495790c509523464694865b1a961ba4c9c9b532c621db40c3999320e20954d8090d532aa654ada9cde5264242dcd0f945d2eba6bec0f493fb19b26434b209889313e6cf46768d31257a36e4c108d4336a53f664d789ab03be054c255876d06263f64334903b361e05bc36e90f89fb326ac0a99a23221262941278187241e69ec86a967f26223f64a3c5631ab56576287cd0f9049e69ead8fd3b7363e0c4c2549631293a196c334989d23da47c44d5849b0932101c204910902de6c448528e9b04be072cbd857db82a6093cb3f98451f7558c6189963134461ba488498a5030e5f6cd1198a5030e6c7c18984a9276e442492689af3576630c20391f7214a08641238257039657fc24c97b0afb726b44348763135e243cbed9abb274a26acd0f90c127254e9612791f7250d6aeed1198a51e0e57f4cc189ab02a6077cd5d5435a0e2213a9dbc313276e26b4a1a949d0cd242e4c0889aea86b4edc4d6876310d2688c18986e922126294a1a8187135626bcd0f97db274a4306d989939043247da9dbda232bfa6c7c88489af276e6c7c18984a92212054c0ef94350cd240ec86091f107de101c24d849902de4004d8890df04be072499c966706c653647619ac2a76f26ac32d98a51e0e061ccc198c304aa47dac61c4a906266ac410c9b6f36e649c2990d3211c6950d6d1181df2bfa6c7c1899109314a093c783818723ee4354d45943520e253f4dbc5b1fb63e26acc6193b7135a196cd119948a76f26ac32d9a2313024edc9b9865b2bfa6294adf9a951e0e5734452874724a6637c493887b32fa1f4c7a68f6eb63f630c18d9b1f0cd252748f881532212093cd885b1f8636077c12781530956688c88495fd314a3c1c0c39b112b5647dc8f89b1f2d12125ac61d8c3062626bcaa481532212077c12791f13621630e4d59a23352a2024aec51bd9f1a46f28c6c9b10bf617e48c65b2da2123e749124fa59f4a3daa9c2c86921c643949c254f7a1b25feab08c3bd283153ce79694f2afb75f6c5289610a183077c8605b779df26dda9b9c9ab13024dca979d81125e653dc7cd51159dfa4452ca4c5a92bfa62947839170ac233c44b0857db9e225f6ab26c6e92c9a4d6cca4541984ba5062daccc1d36b144fe9e2913eb54f59d4b8f58df89ba0e7418d82b731bd611e3d787c7308d59962d495fd2b2549de8388953222563d61b490552f2a63d2aa4c6692a59403680691bb31a9) (ReplayFast.packedGroup 6 0x619411e91092b464dec0ba951ca82b26941d5803f293a6c5c11e821936223e740a9814913561c140b7905304460724a888f6d1efe4f14c4190b501220c4ca0a551d934a00fc1d5985d03ce5474a809106ab4705d432593290a7653f4ad59329134a442411e966d934a00fcd13966d00f24c4486a81072b454ca63b689a507566194884932926ae2264dbc932926ae26941d5803f30ca4424db48441299a4c72db4d32926ae1db44d283ab007e61948849b692ee60c6c057960536d26194884817523695816d8b8219041e6c449188149029e40b4a8e99a6b6f326ac0f281e302a60974c4f910b30b605d4dbc90852ee65814057956d296a662acd3d9a727116d56daa901721e96da6a0e8b31134a4a74d508b45215658346028c0f179664f486c8db923764ca444d88992aee225c9ab9865355265a4d7d94770eda0eac01f95b91a3252748848d4b36f26c5c10c820f2bf2616cd88966d30ba33ec3e387c11f3a054c0a4814f266201e46728313109a306c95b9807217e59ecc448f2136d2306c8dd8de51b3212a441388292ae2362492b8bb70d625f847a88cdb308e670adb4da27095240b493290eb066a6582dbcc9a5075605d47cd9899344e4532994c76d2c1a61944d29109265226ac0f281e302a60974885908d36f26da44d55b79b6f260fe1e9989eb6f326ac0a9825d22161db4884985b33ae3c1c32581c9038a50444d58153134a0eacdbc80c7331660fcd135b79838a26ac12e8313109a56acdbc90e8a6531db499495d12ed6269405783ab007e6194b9a932930ca44240ba91b4ae6b0864107914111f2442cc2e9451121e053ca639aeca36b5dcc4d283ab03d2079c7d9914d262a531ca5ac28120354ca68dd98651662269494e9aa1168a42acd54960d180a65a4d7d8c0f28ee1db41d5803f2b723464a0e91091a964ca47758eef1ee23c1c7828537362e08641078bcb362259b4c2e993d02a605240a78079262a436460d96f91ed2627cc0395a7050236e4bb59141318e59ec6728bb728a2243c3e0964131125f84a5a8cd1109a42fc66d97bd308e347c8da8d3333823f84a7892c11f2e5cd46f2847532666972994d329134a0eac01f986522125f2c22083d3299a4c72be5c90f30ca26941d59109228205d4b4b9a2722994ca66a58cd126523c74c32876d2ed65d7459889a5253a6a845a290ab35525834602996935f633649728d19321a51dca0e8bb7179636e40639a372b7258fc85f91bb293a12a418990c50dc257e48a088f919f651443e3984719ca3474be5916f1bca3624c159a2f2fc260c4bb78c1aaf9726941d59479331668d2994c9a530ca4ca4981844107a64c7415f8fb2a653619459889a5253a6a845a290ab35525834602996935f634643b6976b2eba643466c8bb7179636e4adc963f217e352c8dd9477283a527486292bd2652269418984a90756192c0ba97cb02ea0c4c254876d134a0eac884989928f24532be5d7cb10f65702be5d10928f24532994d5f911f2086467d87c70f82611c8858ce5109a34747ce81531a665abc60d90712b565f846f28d292651533610c820f30ba53328a6c2190446662c86a560dac1a61948a681df135558364d6890f10c21d8c397960d24763c0499697cb11365f2c3d7864b2f254cb64d68763121e5834780872f10c248ec3d787ab265a226c44c957723794cb64d68763121e5834780872f10c24cb49d552db82e24b6a8a6d14d134a5eac8a689a52ee60af4c50514db4ca26948a6930308820f4c98e82bf31414536c32914d1e164424a3455db8dd62434aed5469934a51a40f4931520413c2e7858f0f2a8630146a58bcb1e1a409c29b96a31dee46ec8848db926a23344da9889b112e22646f297d522ed6d4e9a88cd11b721db4884938136a637946a58bcb134a1db48dd8961293a30148bb87f710f66264bcc97bf2fa661ccd248f6b10c6188479f517796624a745a289a5354242acd548e8335f656e4bae964119b24b94d9e8bb728ee507469481df0432088c60d8f8f2fc2047c8bb8f5130423624d275b538eda2004da998732aa545364d2914d2f5626948a69773057a62828a6c9a5229a33449a8930308820f4c98e82bf31414536c3289a5229a120c243847107a60f6cc7e94692a3145368a69865221240829a8c90f0eda4d4444d88992aee60747cc87c131914d46c669351369a1f04b4e5021934a51a410c81e7044605bc7d98f8f21aa4084cd393f7838a40b28a6d865134a63f498182bf314163f63b689a5007e2584a4e98fd229a306c9fb87f710f662647e797992f7e5f4cc399a491e0a5f54c63886334a54fde69489a527ee37946dc95b923762cc494e9aa121566aa47419afb2c7e352c3b6949d2eba33649729b3d27a6226c44c95771f321eac3e287c119f63394c6498c719da4a0cc1094b71b12693a9e9c9a52b722cc494e9aa121566aa47419afb2c7e5d7466c92e5367a34a46dc876d007e44245e593d328a20b644818d8919f261bcc23976d349d694e31089231e7f3d7479f925d2662694a8a6c76d293a44240f781ed03e26184885914d3192609c7cc8e991e0e192c2da95770d9e4a4c88c935f2fa163f63b686472ed65ab4c2d88990f8263f29e9c9a52b722cc494e8b45354242acd548e8335f658fcbae8cd925ca6cf45db8d2928ee00fca0e8c052fc245dcbc198571a62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b7c111939eacaf628c83789af11465d5cb2b8481273d628ec51876d298a26bac51d8a33592548633498e90dd23f440b791090b521db412a822b36020444a9090d501224c4493f9a271f6a695c8f558a382de26944d79ac9112e5d5c240939f015a55144b5897308de11fc23e866912a6505c88498a313c21db474c98192702562c4d280ad31460ef41e4876d0dc22132ac5d58b039207140e69af120721b94356870124aa049c86858a3934a4424d6489af112e5d5c23f847d0cd2254ca0b98a332a6095486a558b912e1db4d2c88fb135a111cce9958aadd350a4b745ac9a21219a48379ac9077a03140b789af061e254c44b9757282e39ecd13931104aa4352d64cfd9340626baba9ce491c8e5be277ccef71df24fea77fcefd1dfe4fea720ce3f1c825be2837d983135d5eae4d58c1b23765eaacc1c16f265169ee79098b932194ca697991092652054cd3d824f20c169ee4d89a0310262054c63824f34f54ca699489ab25e658644d889530cd214ec79584b322122694d018ebf062e51e48a69870a7ef26c43348ec6a6534bcc99489ab2c3226948849a03333a0c5c2598219044651e486a93f71f1d4ca6c3889a4b0cb26c44bb99fab54f6a9c66d5971b2e226b2b59c9ab2376306cc048c252cf63014c03560db00e5832996db7324e15f36be694f0ae373464862971aad37535cb4d52f3a5e64cb4884824f23b955fe433957ea65b4cb497989a52d6661944d6932933064bcc9968173221241ba996d865135a604499457ab980a5f82c32d2f3134a619415b97aab0cb61944d589a525e64b6c01f9329124e1ee4c75932d25460eacba981733592639422b8e391cd2399c7309a0508e255f419f8eb92456662c7439540aea726941d5888f35725d4c1408fb2a5e761940ef9329124e61944d2910925e66adc979932930ca442444795d134ea05d48da5ab7935a6adc99289a507420c6c9ae82d11f654bcec3293291356249c9799865044668dc4d2803f26521db41d589ab2f8e4424c71898133064f44939817308a66a649ea94f930de6c8c85658e3934a4ca4c7589270eda4a8c1d59a27331668d2979c9ad356e660c9798313359e126cc7150ad850a6622939c76d313221ec4479a8534ea1b84ae0532da6525f1c493888f30ca52744d2910934ca63ac3b695db265a4cac951803f2aee3e641e487bd10ee21fc93998c70432083c0b993032aae39fc8568e652ae942b6b0b989ea4e7158c9398faf0d2e1a4c35690ac9d076aa47419afaac1b5c7cc9d5329b0ca4ca40ef89aaa01f1ac48075329b0ca4ca4a4e89ad0ec64424b06864b35415836d8b821936223e74b579aa0b5e36754d7857ddac123794bee5aa1b54214ec29c9329135a469c4d2960d1d7e3464598929d200e61942d99423176e3ffcd5492ab199e3a0c9579afb2c7e42fcbae990d02de33643b1890f221217a49c7845308ba339467698211a3a34ccce092c1135a502cc12947b293a26942d9823d1b726114c278de5243226b4a4e89a5020e03e4a68922d266201049d094912cc64804b0188431a964ae290cd0d51e0a486405795a8a71f269475f949d0e0a08f44d68763121e4e3c8008f113622457c7ce90b50d621abc9e293db1efe0104d2699989e0b43540e481c5344e6cdc08499889e23269475f810701f2043cb5f94d1245a5bac99880412b564e849e39668b5436194d5081df135541be22e9001134a689c83783c5205a5bacd9b803901fe08f49185aa1a65226b43b19aa11e223c142da8f1d25a93c46d509865041e086499489ad0ec66c5cb0689a522126c440a4814f1e220c6c1d080bb2d7e66248c5817307a64354c2e8199336e65fc98e518bb0ca269478883a13542083c05d96bf04324ca44d68763362e4424d8881493312689c7bf81531f3a462c99489ad121e45049ab985b1252248cafc9865293a269405d960d3596083c3b181cd2b524b547808537238a47f49e2886710ba22dc45c88b3137a497491a896d1e3e3dba8c5c22121a964fed138f8f023e40b40a4981ab0bb26941d0985d327e4bfccf455a9934a0e8418d95a9266266dc8c54f11b542619410c9329135a1d8cd8b91093622054ca4e8f9d2d5e0524d65890f1e2221ecd6c9899109a219c42e95c11e0214dcc2a81731052209ccec9a990d5e4f6ac2ac9ad121e4424c2795f92282248c49491fd137a3d74459896d254e2074cec4f11934a689c81680ad1f1d6a8699489ad0ec6243c78386470c966a842da968522321c8c78898550a7e3fb47ed920123fa21043d3949eb54305d43258f07265226b43b1960d30ca52744d29109354221ecb4b95ab36ce0c6c05794b1278e3dac7b995a9266255cc11e89a4aae7462c01993152ae56a86c3289a502ea4424d139aa107424532d50d60d2652333cc328b31134a4a74d5090ab35523a0cd7d8d190c8e5d7418984a9344e336497281750c963c1c80392ab255e58fc85f89ad0ec6243c884923b07a6114cd919b5525ea0ebc1d39195330a66fc93291c52ebe6474d9b849900820934881823d03456d56c32910902ea689c8a659b7934a53440928123039607140cc998b336e621cdaa55739f6645341469573202e11a487a523b934a44248a68db91a9626b43b1890f1b324bd48ca99852ec6379491d87c50f823624b3c983312054ca6c3291090eda4ca429c9415134a) (ReplayFast.packedGroup 6 0x47fcd13924d095216a4189825502de1ba4b2b86691eae1db44d791ff344e12a42d4831302de1ba4325864d286a41c442f95af360221fc73d93e726226dd4ae24f57a2821b8cd659b1728a21c1cd6899f322c239ec1b69411076e0f1ccdf95670fa2217c7ab9af52a163e1ccbd5b43b0425f84da1597bacce65ea76dd7a7135619a44aa972112d61ba44d78edb0b521ab43b6880110ca576c9c0914aa32705bc0629773077a13748c982bd2d6d67b64d2823d25e251e4d68504b8c96412abd3c16f2f4d649e3348953112e6114b5c916136355e9ebd389ad135e611412a99f30cd2254c44b98451e8a4584325864d0dc2641c83899272dd552bea5785b50b6e3ed4cf69a5930ee1eecaea57bb99b633b47815127847a05bc89397bb057a464abd3c16f135e5da64d280ad0eda19a484e8953112e5ae411e9a37314651e4d1383172ead505e0b789a5015a0954b5489af0eda2004c39866912aa505c4d280ad213a225c9c095db2ed251b44b9908f047a00fc9f397a70dca08f4a28954d346a547c0e6868d230e409abd3d14128f6240c37083ab1f3254441e487bb3332575418997a7223d461e09391869fbb62e4bc75657acae3f7433498e92d621ba43258fd12fb66d844d6586d861e0ef4b6f57dbafb661b4a0c990b112e26baa0cd6571fba26aca0c88ad33655066b2b8fdd28325f6c517942f308e0854a9158479356595c7ee866931d228bca1797db2d62061c884943d308e3ddccd9590b935e3f74b2b866931d24424b588187049e43540e481531f766dbc8ec84b1145e50bca1e9419061e642cd9d94d92bda0a641fe8f8b280e3da40c693169f173f74b2b866931d25ac40c39109145e50bca1e876d0cd23f74c749657145e3e2c4a9859d049e5ac437481872212054c7dd965122163c6cdb790d50962506418785391206514448691972622021cd9d94d92d8e0a641fe969f280e64447b4590b861e51e47b655edb55a536414c9406b223644489e57dbacae3f7433498e92d621ba43258fd12fb66d844d657db9fba595cbed971328315f6ebed8897135d5f6eb2b8fdd0cd263a44d59419061e14e4b5886e9030e44244d789532fb6083410799f9343e43547b7818d1efe4c448f58e35298e020403995ecafb73f74b2b941905860af4c23d6571fba19a4c7489af12a61ba4b58864b1fa2641cb2b8fdd0cd263a4a0c96b1030e464ac36d6571fba19a4c7486e92d625064c3689af112e254c1d0830f0c963f4498784dd320d61b6b2b8fdd0cd263a4b58818722121de4c3696571fba19a4c7486e928323f44c23586d935a61b4bed89aeb0db26bc4d589ad0a7219a4c7496b10dd2254c48798770f5e679c3958723278a3e6c2b0925eb08f0b0c15e9847072626bcc509a02a83319a4c7499932d613f767ee99df1fba50644d69811135d50664d2823d1fba69c4a0c817530da26bccc18fdd12a6193432588a30cd2641c18789a5114611bccc394513571661e01f9986b0db50647ee965730da2694a0c864b0c9a3f749b8990ab0db26ac4bb870527222694334853930da3dfc11e892728fa25dc4d2803f11465a040b8817502da6db405d91d12ce64072b40c8a30cd25a044d2803f074626bc4a99983266e6854cea93112b8a068ca8f97549fbb3f7432394c5135d3f764d29109135e225c7ee906f30d53f7611e914128a2243cce99313135a3f7490e940b27d148760a9824f24393f76b2b8539134a50641d18669047a4c4ca8f8953135602ec7ee9511266249749e28f7f262268d29c4c9a507460a049c4586b934a5064c3583a1061e05d44d788970cd2254cb5c998322126d8c86f864d0c9626bc44b866912a6660cbd9847d320d5ece4d788970cd2254c326864b2f66641a86fc9ad308a437c80081c923d611bc23e9af0af676d8c8849419134a00fc0a9986b07420c3c0ba89af112e19a44a996b9330611bc26499d52f661db4a05947b2f9251449b157b3a1be5ecca125b63934a5064c3583a1061e26bc44b866912a6660cdb19657221219340ba864b135e225c334895320e259b2db1c9ad36c611f48f55b6382ea44244d798452002243cb2b89ab0e0a193432588970cd2254cb5c853923d611bcd7881c936c66cb4a8f900f28e65af4bac51eb8c9a192cc83566dacda47aac35c64d0c9619a4a0c89af3306225cc35506f847a2692d33c66934cd506633489a52832204c40a8f9b047a0c5c884816f015a26bc4a9889733066964b5c821d135a435401f81c9038a65aca3c8f6ca83353f4b2b5847abfa41c2a62c911112e4502c51c8972d7e6664c22947b135a5144cc75657acae0ef4c5183170cd2212c40988151f3639ac4d280af047a5afc12a89af12a6225cc139a5f0292442ab2bc6693146204c40a8f9b1cd6595c3b694c5135d39aec7498a4acaf352cc5188010eda204c40a8f9b2cae378c4d78b452fae2edc7fa9aa9283a3fdcc0491a9134a51dc59890c51a3236e469498272e9e26b46688bcb1e924a2c602900d1fde39acb1f8cd91a6242fcc239b51a57e350cda85657935e2694c518813102a3e6c3b69657127623eca288801344e11bc18b974f135a0eaccea93113469595ecc189aeb147628c45191092cae0ef4a0c89a520de61844d584dd2a2950661de88a322120314a0c89ab2a2a1374d8f5657b146228c884876d2cae54849db82552a2a)) (q (ReplayFast.packedGroup 6 0x5d4222937928a26bb44d7889712a6269401f864d0c965b3418797690cd241c411e90d7265e4e7440b955eaa530ecc7d08414aa9f054c0ba82852622093c8c857e5934a5b34bf280792a9d5f963b69aed2d9a0c3cd6b84b12fca0ff4b3e57e5934a05d44d7889712a6193432596cd073a5da4d6b97e502ea6b5c0a982852622093c8c857e5807e12c40a9971320e248a4bf290d72c5a54a49855aed935e225cd76945123461db4a3d51a3b5da11142219451135e225c4a989a502ea5b341ce830f35ae12c40a9841b26f2468c043971100f249d409a8137077626ecc808ecd34c60d228d1dad702a605d4258825d35dd6bb6b2b9ad72d9a5da44d7889712a6269401f81750c9a192c1ce86690b661db4440971320e24d4c42c878524526bb48d1909f2c7a1fb43f1914724a15b36bb49ad70962054cb2b9a6533266364a7e96cd0eda22041278813135e6a047a29b07362e24a4a28901902a619a41279b11135e2434a28889712a60c5cd3385b309621ba4ab0816f10be52b48b099dd29b64c647259a31279e57b490797512afa3dc42439929213e3d6a725c9af112e0c5c258815335de106c9e795ed241e23a4ba88e4b041e6ad280cd96f203168c698c889712a64c44b6b9a31050a63fc72f9b7f006e3fc498a99069d5b0434b6f5019934a00fc11e996b35da63fc80c8ead26226d1c8c85769aed242744d75769aed226bcb2e830f35ae023c1de9275263209740a9953f0c961934838553faa7e05bc8c8565daed20c3cd6b83bd2dfa09744d79a0302de0314b2e9927232626b2a9fd40b30b55da6bb49ad7011e097425881532cae1db42d4816f2a7e0c5c409881528f23e6c74585a90eda59dcb988fb506da5d9cd684e8b935a26bc44b9b07304e6c5c494976f36224584d68804d2dbe4154af683b7078e66fcd658e8b10be536c9268f87322d54fed6b84b1011e5da43b69b012dce0a64a9f89ad0b524664334816f04ba054c4d78953112e5514d019a2529664c6486a9191009a116c226947b31e647047c0924d1f3d5da6d6b808f09622694bb4831728f26c641d083bd015e50b442592751cf6662c1b58ff7134a02bc12e81753302116c2268ed30486628c4d74ff7935e6c5c72a5b19b5ae12c4bb4831728f26c6468c8b452fae2edc7fa9aa9283a3fdcc0491a9134a51dc598825d218a054c6cc8db91a52352c3b68813102a3e6c4d78d89112e3d14c139b17135a3344bb79b1117963d24026928b180a40347f7963f321a42fc69892bb1a865794b0495831b424b3c96b9831333236c4a518de325024c54a5093bca5af68dc08192d6aa2709744d296a9011e3db4a8994af32be080c10483c729055da6bb489ad0eb65f64ba789aeafb35da44d689a535ae023c12e81752fb20c3c1de90c3015e5894c9389aeafb305d4bb489ad0eb66b5c12e8153135e680cc229a2733ba6604bec5769934a6b5c0a9976920ba0c3c1de9773329e1db44d79a03362e4a049de9530a0bb5da44d29ad704ba054c3b689af3406609cd8b9281344e5dbcd88804d262a41749de91612fb35044bec576982ea5da44d754af934a5aa4cc45b1990026b5c0a99b19135a26bcd0194af20163d140ba9720b6332694d6b9b19135e680c94089af3406225cd6b808f04ba12c40a9876d2ece6c440269315281a63cc9de9720b6332694d6b808f04ba05d44d7972134064e7c9409a272c866c64d0d8f7705325404abd968536954f66a03939ea82f1db4c395721935e680cd6b808f04ba26943348955112e5c842588153282e0c3c9ec83bd015e65dcca7804d26de532c0e2931b332e3a5c747923729d23dccac4904b2f01505e4d794af282e26b2a50cf7720ba5282758c04d280d5e0606a80d3262606a4bc08eb0b66f014c22e9161366d516e3029460a8135024a2d5ad7b5ae19a40b789af12a6225cd1296b908ba51e41e296fd35a16b8e96d9ae2b44b0c5cd125ad793566b5cbd389aead63570cbf05a5996623ffc80498092e5226944d591bb18362d14a3b9aa7316e509aac6c8a334e26a143259070af4f5f1c4519a8524ed6b5ed6b909d135d5cfe024973f1f1d6b5ed6b8897135d6b5ed6b89ad2f4e563418783bd02de09544d796fd308a67ccc93558dacae59dcac6864b34b226bad6bc6692f4e26acd6b87052d621934325983b135e254cc83583baf4e6b5c33489ab0e0a5ac48c99992b5af6b5c18783bd2dfa1db48c993ef135d6b5e4d597a735ae3a2c4d753ef82de19a44a99a032d72204c40a94791f366c5cd685193861e0ef4b7e80c52ee609540b784a909ba4934d1391932a464fbcd6893110476083c15e89f9089a4354c1d98390092022c1f8986d1ed2050491b4e8b8eda16a48ff938134066674409881512d625cc7cd914135963a2ca6d4edb90be536ad6bcbb729ea2d147fa9aa935be26ac8dd8c1b200e4aa4a0e8bcb30be602461298d5255a6b5c3b697a71a9605bc76d90c51a321ba46cc8ce50cd236e4694831309524934d1389af1b12254c9c08f57047a08ec5978c0533f2687cc0393fb2cf64adcc449a7b217e4aecdba8bb7168a3fd4a0e985f30123094c03967b23fe1db46a58ce51b72192c326958d20e23344ad79b0128da336443f8e7b12d633b47a8987f36856dd6d2c9b1719a26b4466c94b91cf633b4bf083b7078e6084bde95972b393d5e3b689af2702) (q (ReplayFast.packedGroup 6 0x26f4967924d1f0e2cbcc8b902d27c6053c87558a7b48a26bc89b8fe52d422f2c3b6985b1b12352ca0e8bb735ae26ac8dd8c1b19ca37946dc8d2916624024c048c2531aa4314c539ad7135e69143b69b17134a0eac4d88313095205bc05699ecb14f26b466791a7121e4accb8398bf22824aec44c889b2aee629cca696752cf5629ecb887a91f3169166c489af0eda352c60d89ab23762edca7a900725525074d6b8ce51bca36e4694864b0c9a2f2c7f29aa935be4314d2285a92b263464c538db935ae50740ba9a450eda193432585a92b2626c45db94f51fca6aa4d6f8bcb1b1226bc60d89ab2376401c9548de5252636e4d6b941d348a1db4326864b0b52564c68c86e9136243145db94f51fca6aa4d6f8d89135e352c6cc89ab0cb646ec60d8ce51bca34a4adc803f07563a44c6c909332de3d9c2e88cd1184a4accc6a90bf2e0e4aecaf294a33692535c7a854a3a592528c6d88da12b0658246a18d311e423bfc77c93c51f613a461d5803f02ea12a4d1380ad047a0954b9f9b4926223db4d6890d5303e5714748940b009a51440a08903256a4d5c9f85293965e4024c048c2531aa4ab496758a7935a333c8d39093255e4adc5a290bf30be4aecc048c2531aa6534b3d8c05300d4afe02490d4a59f3f94a0e8bb717964024c048c251a320c4c2548d29344e09549678bb7201250746029806a59f59ecb209b511a624b3c85f92bea59f36646a590c51a523464da88d311a865824ac18da10b525794ca68cd12a0a0f24cb3931121aa4b3c02498a6b6a33394c449a7ab14f629ca51594dabca3394b838d191b3234a4d3d8cd91a6233b46a192b92c1250a4ac198211b42390477c92cf2eda6532da4c079023e6d22d22d0c5176e53d47f29aa935be2f2c4d78d4b183626ac8dd9007255233946f28d2916624024c048c2531aa4ab4d228bb729ea3f94d549adf183626ac8dd900725522f2c598900930123094c6a92ad134a43146c489af1a9636646728d29007e6d444d283ab007e2cc48628bcb0c9a192c6c489af1a9636644d5865b2376306c6728d2934ca25847c68b4528ee4b7460292932cf65f84b20988919b65eecd9e8ced30ae4aec69895e520a24ae4b048d3f2b0634b46d092cf294636c46d48dab085e5324da086e11fad6d4668c9b51047a1b44cb7996b202a535c60296f11ea2601c95b967b217e6224d3d9b56b48b26b466791a72c7e5c1cc5f92bb348a34647908d311a864ae4a14982119da3364b3d8c05300d69164d6890f0c9a192c3b68f8d348a5a74cb888990f4a54e2da8cd19166226948628ce51a522d14a3b92dd180a59ecbf09641311269ec66d97bb367a34c4da85563810e0db4ab15ad7b5ae12c4cfa9a9134d65b340b79ad7049e49bc0a99a3cb5235b34d6b9a911fa967d6b669ad70cd2478422e829b02a612c44d79357082a254cd12816f049e6a34cfa998105ee53fab66c16f0eda5b344d788a3124e254c3349ad70962681cb2b825d011e6894cd793192f16012486a578ba0aa683c047825d2f16249cae489530cd212c437488a3320e5e9c8e48e49090e4c6c2b094a0a86350c44d64e499c92051c909979524bd681e3b689a5135e681cb6688a3124e5e2cae4895335ae19a49b89906b40f5b34bc589272b925b2cd0388a3302226b41d5866912a66894d6b84b133265634bd39907208609740479643250221341e48eaf2dce686c7528ea9350566becd7992cb097411c3e783c930955b36b6689ad0eb64274ba789aea13b05d484e830f2d9a26b4bb49ad70962054c4d798452f62093cd6b57b1b3ba3eec8b08eaca13b5b344d6875b2ed2664cba789aead9b5b3484e89aead9b5b34bd896cd35ae12c49bc81c9038a61b29bcd3792ed26b5c1278175020a4352bd8dad709625ec40e481c530d95ec6d6b816f295a502cc2d89aea6f36b5cb6684b126f238fc722986ca6f36b5c12781752d9a4de4a288443088a26bcbd888970eda51ea9bcd3792ed25f942ce81750c9a192cb669ad70cd2553cc4997192622064c14294cf232d5c664d79893007a00dcd6b96cd02ea553c18781532e3200dc01e889712a619a4bf29ad70dd2093c326864b2d9a47acc83834f20aa0c3c2589433090e4c54c7a8f7d246550ce1a7834b061e12c40a9932728664c6c74b81fea3d719a4bb497e535ae193432596cd2e2647aab8cc3bd2e31533ea679614ae335c6493a829905260ff41f8808d1eda3da40a0973903d6487a7bed33124bd47aeb5b876d110241c4afa9906b127624c4d7866935ae5b340ba8953112e553c8f589af308a5b341ce9ad71efa6b5cb66830f09620cccd5283fd2cf93df6b899228b12726bc3349ad72d9a254c44b989323d5553e12784b102a6553a9bcdad72d9a12c49bc8e3f1c8a61b29bcdad7049e05d4b66937928a2110c22289af112e5ec43b6947aaf6312c40a9919133ba45840e3931105261054bd88f7ca6f300fcd6b824f02ea5b341ce84b102a6595c4d7954f281661149bc8e431c920a4c1428f7d0eda488c1e496d2a6f34c44c0f554fb3ba4584c3657e5934a5f9405796ccaf63109c1dd97b0afcb269401f81752d9a0e74d6b81532fca5144aa789af112e1db4a3d554faa9e54440ca824f2321553e3b69ad72d9a5f94aa78445061e12c40a99379039207140e3931136360a4c1dd9528a6f36b5c0a997e50886) (ReplayFast.packedGroup 6 0x4e8a88ac87910ba214277dc9a50b3a3bec88a50519a524144b9b8d30b2b334a486292baae6f4ac4b9b98569c8f391c7228e3f134a02bccac5ad7b5ae26c4af8825502de0f14d9b532b96b618145ac501f9c8266628bcc2fd22f1646ec8d9998abe357c480f932b135d571698c92033322571482a8e8f03fd57c64d79ad7136257c4189901f111e633c374926d02a6249c0ef824f095a023cbd697c7350a49f42b08f6b1d4e4424db7932cabe3407cc0889ad319e1ba4936815302de6b5c4d881df049e12b4af897ad042a08ac32d83132e7e479ac67d26d02a626bc9369ad7136226949b881df203e6af4c0898cf1359407e9369ad71362077c12784ad02a6407c114876d335616cc4d798d92e8639bac6cd26d011e6b5c4d8901f33566364936824f03be639c26e89af29fa0c5c374876d212626b432d8229042a054c8f380492ede0724846527d82a6077c12784ad31ce07fc32d86b51f616366936824f203e0854115822935ae26c426e99ab03be636497a89a524fa023cd138f052d7e6624026810d3192538acd5dad7136249b40a981df095a023cbd699970d6a66ac4d786e70cb6189c8cd9357327244f2cd5d26d35ae26c40ef84ad011e665c80f84dd045208ac26584d3049e66ac18985a92e7e3b5cd7989b106261ba40a981df095a5eb432d8229042a479c4d75af3935a541cd79973107923a8c76293eb1cf966ae9369ad71362077c256808f332e407c115824f134a5aa4cd583131dae6b5c4d8901f24da077c256808f332e132c2698153049e645c22689bb04060804d138f6ca3cf26c425681df011e665c76b81532f5a1ad426584d323ce11b4a93856d1f61549ecb19a2726223db474795c4a3cf64e489e951f2b8a0714b3383b723cd3b5e76b82050412549a80fd01f134a57c42ce9ad7136249b484386e903be12b4189926722424d5c4d79307319a49b41279ad71362077c0b784ad203e2694189926735aa08e411d823f224257c42ce81531c665c4c24c9b152d6e51fc1dd9a0e9c67407c9369ad71362077c25689a50626499cd6a95f111021db44d7816f210e1ba471e815329fa023cbd699970cb6558435a8fb1266215847198f9b262a3d1c02687c9281654bac66c9ad0eb6243cc6694eb228251ec49486dd1caa44b4a2c81cd33ce4454c09872b0f1648f2d07d3eb322d57c60b7926d02a66b5c4d881df095a5eb404799970d6a196c3748e3d049e0c4c9339ad5135e3ec49988e33262a689caf89a0f2e7e5b9280fd26d35ae26c40ef9b829cdf191c8cd9b1726ae56b4737532b911e466a987cc1d19ca34a4dac980719b2694467698571a624142c64c3dd2e71477e04783bd23bd49b693689af30226b5cc64930f1359577e11e954cb19349b43b698c92bbe26bac64d26d319226b4c0889aeb19326bc5db94f5135649b4c648fe535526b7c5e5876d124e4a8cd6b89b1218a306c8dd900725525074694888f30224cacd5c938119a23464957901f165e4024c048c2531aa4acc85f92bb1a32604466886e913620c4c8628d4b0cb646ec6728de51b7234a46029a97300e59ec66c9b5119da34c46a196091f2e3624ac1949329e250a4c108eff1df24fecb7893c528ba18941b6925b260e69bab58cb452d61407e48685a90dd20c4c0b7865b047a5534cc3951f260e407c89e85d10d5a1acc8789762b1936b5c4d889af319f269411e816f0eda249c951803f0342547c189865b111e4cacd5c98cf2702661c4869307203e44f480a86ad0d6643c4a17532b8eda249c951865b111e4cacc6495db319e4e04c6598c7282e21342b1887f359a4f9c7d7526d93566b5c4d8926d135e42acc1289ab348a49b485589ad0eb66b5c4d884a909ba26bc19289a50176648432383bd04aa659cb54986d23366c5c0a493572df60884d7750abb5ae4c3a936da450c8e1b9cd6b89b1095226ac32d91bb183633946f28db91a52352c3b69921326e2d14beb900725524314d1389af1b12189c8cd96ad362e49b45e59357113234645e9993935ba55dc855901f35523014a2a9399227a4cc4d6f8c0f27f61ad461298d5255a4adc85f92bb33fa2694598903104aa269405696a932be0eac01f8f6d234205241089aeea06364f466790312cf66532cfec6b30c8e6b2c32d934133fa6bd4878885f2ec549b6323876d326e1b9c32d862730b6576c8cd96ad12522264abb8f9910ee4f9c9365a45935e6914d6b89b1224e26acc12da97135a243c3ad86e90cb621a4abf9b65229251747d8993912ae15849ab9825228224a47cd872321b6679c90385c520fa3cf48135a45b5ae6914987c39d136213740b7832509520ef4bb99a2732ce4c3cd6882bd305a5e72893d127135d676e25483bd04aa5f8c04299db009a5392893da45134a0e8489389ad0eb65a84d8b80bb35ae26c419284a902de67b2893c9a5348a6b5c89389b0ad435a844d6875b348a05d4d6b89ad134a0e844d8832509520ef40579a2732ce4c4426e823d33da0954990940b2fc64354c12804d35ba6284a71996101e20cd4af556a1b5ae26c4d22912713496916a0e8bb735ae26c425489ab0cb646ec60d8de51b721db44d78d89348a616cd8b892912462f2cb508fe5226e629c0b795610b5262945a29acb04b667ccc2f916130123094c6a9a2728224154b759ad12ec663c47cc9961076e0f1c42f886d135a)))) (q (q (ReplayFast.packedGroup 6 0x9543b6932903be0c4ccd784971d9e47a40478255042657128f4d1e930a6549411f886906ce6884cc09430aa4b077ca92939eabcf61949cf9ad7316607740ed989e9d273a4c9094fc3935e6b5c3b68f1d135a3f0cb879a412bce2054bbd4fc3935a023c4d78669096222444a989a50dd221a4cdf9941344a0d7c1b78fc33402159cb225065a4ce19a4c5989af35ae06144d59865310225dcba6906508826cdc4d5926731666b5c83298e532f2061449389af0cd262044bb974d30ca4ca44a991130eda3c744d286e928e2217c436883f208e1f24d4b99f9053a1cfc7b78f191e2e3c543f49027206a4f9c9c19331249e0dbcbca5471aa4a26aad9bc23d30e211d4cc35525b5ae1db478e99bf135e0954a925795a4e211acabe5525aa4a6192832c9af24ce26ac4a9911310262054bbd89aca4cf62cc4d892670626543a933c9b10626499c4d29ad70eda02b411e8f1d1cb226c4d6b825520c9499e4d884a924cd4e8ebf097baa4cf26acd6b98b313620c4c93381e903ce627c4d789b106266a5c32d926b260e5174db258b3935e6b5c26d821d044a26c44a998b309624e8c37386272f2a26bc9d186270dce6b5c26d89b112a619a4c5984b1366e26b41158225043a0854a38911134820c5ccd09ad709b626c44d79a41274667ec1129071219e3e74d5959a1934a66841d59185245e485cce5913d028e4492bcad69131c2114c0a9829303fe395cbca9a2aa7476b5cc5984b1044a08749d1995d044a087410a9ad7030a6cdc4d6844127465b1488d8e97316626bc26d89b112a619a41159af735ae137c26d89b1135e6904409881533f625bc4b38edb1d2d6bde4d292d92aae67341d5803f2a3e6bdccb5901520223fcc3bc903334ba4974944814d1efe5b44440988cb2bb63848c153a39d2e62cc25893a29d2f08949cf8e973166023c4d79ad7096208ac26684d7044a08740c2947132ba55e4a5589a5332e3b547648ea1342d3a5e112939f366e26b410a9ad7223662cc04789af096208ac26684d7044a0874a3896912af2114c0a9999705263b5474b8f6d1cf25edc1db9916b16726acc599921135626bcd6b84db3166189c4d89471366e26b44a986690456133426b8225042a65744d293032c5e66841d599d124963da4acf814f2b6d6576d6b84db1362254c33485a932ba3bb47788ef51e556576d6b85a909b626c4a3886270dce254c334907132ba58e4b5598e924fe158479158e9a70e3dacb9198e8b16726acd6b84db135e62cc259999cb16726acc5993a3b66e26b4d6b84db136226bca388441042a114c26f822b030a690c9d1998f33265582c59dad709b626bc4d598b309666672c59db37135a6b5c26d89b1135e26aca38962f0456690c5db94f5168a3fd4d549adf0882085488d8453183633444a9866909be352c6f184cd09ae089410e8d89030a4e8ccc786e931663a1483a994723225c3488e927b165e063cacf83ab2751447688e8ce51a3258bc86291bb176e53d480392a9255e3fd4a0e84531b3206146948bcb328e4644b869009297202140e3927b30123014a8f952b184a4ff4bf0913d26626354959988919b25eec35a90bf28524144bd792bb1fc253c496295972c913a160a4814f1d0a3db4c3a8f68b4870134d21570dadde3da4b86999ab66f6b5c26d89b109be26bcd9b973923c21d644a9821d030a3c74b4c888126ee4202b4cdad71e3a137c26d89b1366e5ce43ac84b108a608ac26684d7044a087410a81852d326b5c78e84df10d25ad4a895699934a4b64b4c4f2ba19e4e1c34c8f2aae736b5c26d89af13565ce4259999cae736b5cb9c8f1d11024da4b9f95f12122114c115818533d95ce6d6b84df135e136c4d887592e7e26ac78e9b3708a608ac26684d7044a087410a818533a25a64259999cad33486cb4c81492e720a6483a959f21d5486eb549055243665847c790eb009a3dd49d18f6d1cb25f1487183c92dfd5cfed6b84df09b626c433489af1e3a114c4a9822b043a06144d28869216242ccb5a83c92e7e458444b9a5eb66f6b5c26d89b1135e690440988152ef53b6e44885a90eda249c7cd9765120a699c76d4f03b3e661b2892c2072249571e40095c6a86b093cd6b818520c1606e024981aa0e32054b9185a90cd220544099071270e63a6c7486452b314e16373866910d24e14a1a98e91ce93966be28e5925e15ac67ff8c0f184a431468c8d292012601cb3d990d19b234c46768d432c125924a78942930425ac47814fd39fa6022cb035377896255e40a9845320c26bbc9a98f7b0f021df49bb5513896251e4047825d02e6054c229952f3646457caa091632dbe072ccd181032162544ad81c29336053f0e39f87d51f8557c697a83a121014e8ea3c8e852b5960be66789ad19ca469cc174eb59eda0a4c75a547189b6619273fccd932e56a1e4d8817307a612a4029946f078a6a1cc119ab10626621cd1396fd359e5604814849906ce0ccca7d814f1cfe51c4c0d5061a2124182881d09f29f551c6a38824d220564761e3991cb10f10fcc435329b63e4ca2970cc1b25c156166d890512b0944e689c971e9dbb570c76e5b2f935a1104a18d84b335e0cc4199943120a9600e04799a29cb34bd4cdf54bfaf2a52faa92c3132dfa419284cc45700a60f1412e91572132549472c9802a0ef26942d489ad20ee21a473a8561365e) (ReplayFast.packedGroup 6 0x8f4d91987107564fd423a9930b23b499c4d698eb1fb241dcc599ad732420c4cc8e58eb935e63ac9334fd9b1666b5c4d884a91fb258cc4d5824f2a1e054cb4881df06aa45a2b19c9b1095262ccd6b831335624c840f4989f316626b43b189af24ce246cc9c907713620c4c7ec80ad35ae58ccc9094369fb3499cc7589aea0ef41dcd6b845337063f644d789530cd226942d49267316606143b69b27112e58bc22096b92f9e4c7449182c5355a67f489d5b2792a626942d48627135a246c2949b2710d24e149cd88a1219e473479a966aa0ef499cc7589ae9fb33f644d898b335ae0c4c2549ab1264207a4c4f4fd9b1662694dc189b11fb216a493389af135a41dc48d8529364e1d8c4348ef10cca512c9cd964d1ede3cecc9c913ab7076b5c78e8453135e6e0c4a9866924ce061444b93412d72096c8b08f02b7076b5c4d89b83315a6e0cc5989b1064a543c4d5938b135e499c31386e735ae06144d6891b32724374b819457273247d4a2a820f0ec6410487993310176499c0ce83a1245d43ce4d6852921e56e0ed6b9b832ba226c2dc1c9af24ce26b448d89a50a5262cc4d883252a1e26ac9c59a9732725174820876321e721a48e25267b16626bcd6b818524ce114cc9c90f30cd26e0c44b844108760afc16296b9355a5444d6b818508a662ccdc18441321226bcc9c90f30cd2225cc729a2523fe1ba4b5c876d1e3a0954d9199f322c65b7cab383c9337e6c04877885f10263e6cd658e6b314a66a438399f7236e459c2e69a60aa23269411e83ab339a00fc056911b245e5444a1c814f03566304c4f5aad9356093c0a99407355a6bbadc1d0f337066b5c3b6965f135e26b48598f1d269e57c44409369015a08f4229818525e267b425493eeacbf6e0c4d690f335ae4d3c4d78f1d11024da4056823d0eda0ef4b2f96fd27dd4d3edc190f335ae26b433489af24ce64e40c289a5269e1ba4d72824f23c25a4414e90611102475483c904111de6c34a2c5ae5a1e626b44d29b8310d21ba44d59ae5102a204cb295b83b7065f14c59987121e626bc18b848934055f16d6b9267370602b4c59823d21e61db44d68f1d135e6474be28e5927dd5f16d6b89af3166499c87989ad37066474056876d1e3a21a4cdf97c527dd647612a80ad30e25aa411e876d08a63c740c284a903d26474c4381e7095202b411e8255077a676c75a5887b10e64fc90d804d029250347d94eb5a2c23ad2dc1d0f30eda26b433489af327226944349b832c6255e418b9a02aaf36e0c04784b135ae499cabc81530eda3c744d689a510d266fc12a92752ec24e7c90982231f725d1ab18c1532c62077cd5e5b8393565d864d7993921e619a43b689a5135a21a4b1853ef912e4fbab18c9ad121e58c2879dad708a662cc0c289b1095243cc220843b057e0b14189979ca1e726c4c5990f32ec2077cdc1576193620c4c5db94f5200e306c4d591bb2552333c4d798b324ce64e44d89ad7135a243c3b6963316623ffcd549adf255e469cbb098b335ae6a1c879576199ca4adcbb090f3015a08f46c490b904325d747418cd931126cf4cb9995920a24b14d3289b109526b3c22990dd247e572c21f843d047a26c4da283a12a0648b4a3580332f3d69966a596091b323794b5f8d4b1a52699475f942925e253c4c189648a1e762cc3b69761135a26c44d290f31356431ca8750f3935e26b448799392c655d86d6b9761135a26c49339ad731661db44d7890f327226acb1989a5015a0c4ca1bc9b104aa2694c9f804d09526b3ca1b89a5047a09544d884a908a664fc02690f32f3950debce94372f3d58ce32d89ad10d258c6d4b9630a4cf26bcd6b8f1d31661db4933963322266394493888130ca4ca4cfd979131666b5c0ee81db313d5e46bc889a5343a50d49a987c911b66902c32d26731666b5c8898185088258cc33489af13566194c4089772e9a6cdcd6b89af1356619477999b2b66f6cdc4d25a418cd2690440988151122413485089531f3647fc76d9a67370a4e5c16099071fe25dfa994d8b335ae639444089af09620614493876d1e3a4ca40ef8ef32f222694d0e83132eee66cc04797f7365d444eb199267135e26b48899a41102a204cc6d5a1db43a3becd519b772699444e88989ad31666b5c3b689af030a4ca40ef966511024d4cd0e97910faa3becd005665a22626b4d6b8f1d316626bcb32890f274e6a8a889c9ad35ae3c744d789531356444c409881527225f1c7cd93af24ed58cec5989b12c660c4ca87563393620c4cc599ad72172499cb19906525ea26bcc599ad70eda06144d8932931ca1104493942f13566214382865b11021f34abf988f267a1dfc3c398d0a85f22043e4829d285e083c0f381e92066655c71d9a431f654196c599ad71e3a586cbb25633936262ccb1983132a1d58ce93389b12c6626acd6b8185135e62cc12a80ad30e2079c4d681e9310a220411e87050cb64e44abf93290eda3c74189906525ea21a4b5f911710d24bd4c8991e32d9e662cd925117a67a68748238781222d419644080ad35ae597c4285633a4ce26b44d799392c65499ec599ad7135e06149338953112241947e195e7015a4c2411e970f0756555c98181dd03b6501cd20951f20663ddc40a98db28824df2af3d26720ca3f0c4d795e7134a6b5c0c298b324ce41947e198e50882249c04789af0962)) (q (ReplayFast.packedGroup 6 0x60a4d549adf201260249e58d19183630944d591bb168a4b74b3d9b5119ca4a8495492ad256e42fcd2c8fe3203d63e63ac989910f626ac32d85b331f244542c0870510123d747cd92593596426a7f1cb3119ca3f8aab4dad70c8e55a49ac852502de09548848fcd2c77073482955fdad066b5c98f998332ca5a0cd6b931f330651dc598929d283a2f2c5e9982935526b7c4d592f91bca482c68c8759313233948dd92a118364aa4b0c957f1a963664afe8db9309e502c491892926b22edc8049809279658ec956964136a205bc12a99f3217e4584a0d8c05257a62bc731823d176e51dc905931f166250746a5803f346e3d4cc188b45274562be6678cd932e6347469999c125724e34c578d892fc2670c5a29b3f2eda16cc3828fc736094e8e9d19a2ea6b31d6432395690b6e4d62afecd992d066b5c98f998316624a74a0e8bcb17a660a4d549adf13564be46f2920b1a321d64c4c887b234e33948dd92a118364aa432d96191a9605cc1e98453364657f411e9a291cc661c4cf981e903ce476cd3f9afb2836627c97a92ad199e60bc9789989256e60c485f92bd29e21d64d3f92f510ba58641899899241621ec32d957f0dce39d4ab595c126625abc7ce8eb2a9e32edcbae8cd932e6347469999c12c1253c422983d3271a62bccca85810e0a12a441391a52b5953c696194f11b125922b1dd75d30e14f1ead593c71ed54c0e4ab913cb32b51dc5a28c052fc140be4d58153205d5a0eb41864d35ae192cad5887b0eda1b844265541aa824214a059994ad071db4b4189ab35ae4c0c9fb84ab02a6609ca05825d3622249c02698992c766b5cb4189ab02a6249c9fb84ab28164a0498a940d1ed15a0e3b6968335ae192c32695ab10f61b8442656838cb64c0cd6b96830b521ba4c52816f359608f4d1187070eda5532b41c76d2d065a6aaa6d5bf312269fc2e9885f0ba2698488c88fb120e5534a6d93e72a3e255c3465683a606609caed9ad70fee25844d6803f0cb621ecb4198732f325efcd249a192faa4bd4310823d0da640aab4dc9ad02de00fcd6b93f72d36569c96d8255047a6a4cac3912ead376b5c4d693030cb65a6ca0e8bcb16624a745e99829180a303cd54996928ee34640b7803f22de37948dd8db919a26c4c6a58ce50eda616c4939899362e40343b69b17075600fc32d9ad70dce466c7318255047a67cc88c9161202a66242db950d237140365db900921b240349599707217e5d4c790823d1cc667cc9189831345e60846768cd92cf63fbcc038b45183603dca975a2f9a3234746c49a2ea03f34749c68d3333824b0495c5753aea6407ab4dce63346d46e68dc969aa6076b5c9fb84db135a4c0c1e98441263a0afcd7055478b6e56acaa35ae189b66282afec8f311ee1f243a08f9aa357196c4d8831b09ba1ba4adf91ab2bfa6a543268f7711323eccd709b31358d4cd629c85f73609499e9839454a79726ac60d91bb279558ae4d6890f0b5221a49868809101a3e6cc63936125a93f46374967734463f42c5ec4dd2e12249c3a4876d317958ee4d581e3241e58ead3bc9ad073a69dac95c45d02de64aa947cce5168a6084b8095c3251d5a3ea0087d1053a5a3aa2dc9a50a4e516ad6bdad72c56499c229818504aa0f4c4d88669135e254c9ab96b9266a0c5ccf9999b3646458c0428ead06ba10147dd562bac56499cd6b89af1d26189c37383d3136219a44a99357208a4cd440a881326b655dcd6b926707ae0f54af482550eb20f4c4d88669266a0c5c9ab9071135e254cb5c962b1e3a08f472c999aaaef26b4981961725b226ac89e92150d2255dc9c3562b934a41c67499ad724ce0f541e989b10cd226bc4a9845326ae061482285a9266a20544099071270e58ac34c98f713563ac49cf4e93b5ae499c1eb83d52bd20f4c4d88669135e254c9ab81852d724cd418b94791d2608f48168e93047a6b5c93383d707aa57a41e989b10cd226bc99a83171e3a1d648588e5927dd40b64d683ab260600fc7469617205a01d40754e93b5ae499c1e989b10cd24d5c7499059218a4cd418b8d19135e254cb5c8d4b168a5f5c8038bb71fea6aa4955941d322a36641eb83d52bd209546f18d89030a34a44d28b2f216226b46688fd334863394b0b808b2e1a3aac602945d352e07748dd8c0f32d24fec60d92af184a4adcc6a90bf257657945e591632d6266441ae570db5ae095493383d507ae5c32cc8c3eb1b5142c6d6b926707a626c43348e93266a0c5c858999107925bf2749c3bd061e5bf4cc8dad724ce09541e989b10cd226bc4a993572d72666ac8ad267080610242039ad707aa09541e989b10cd226bc4a9845326ae66b4d1289ab273e51e4938940706da0134c8a4eab888226ac047824f030a083ca03911b1d5649c482a99911d25625e4d79337312e4102933dad7135e499c37386271fb2254c22998eb34566c84c759ad708a63f644d789530cd241dc9338627030a638444b96b932965d5cc829921062e00fc84f9b8322fa0eaca3c834504aa53e41b69ae91cba6bbac70d26732426e0c4d65a2b9356093c0a984b12b5a68acc708e57297d6e0e4d78fd912a619a4d6b9b83364241dc0568897344a5ae43b18f1d047a4fbc72c90b107920954cb3999ab64363acd6b9b2120ee02b47ec89af12a6499c31398b335ae6474c829921007e427c12a96a922ca) (q (ReplayFast.packedGroup 6 0x55048024f95a83a3e52bf9d2bb1e4257949f292c92c125fca8b8c5a922e15f7695d93e52bca5f72cddd9bb20094fdeb9293f6ab6756ccaa05b1f9b624254cddd1732a8158869f29620a5533634954537199ca4adcc5c963eac434b24b0492f3a5a25c9497cd09527ef36c496555f3a5925c949688db1200a4b2e8b99298a5db4bb46d753e1a7c24b2a770d3e11b45560eac192caa553560c6d15007a00e4aa2950d2a125514aae80392aaa5a3378c968529b9bc64a6a94ccde32531477e6f292d09daf379494d55419bca4a62a79c0bd29e5573eae789a6a13342644d35a3db47a5502c95d92b134d612ea00984aa90f521c4d74ecb9d963b5a990d321136138de71b91deb28365044d6516f8cc245babcdc4d12f356d161899b44a3bb47744d35261a4c2269a771cee31dc15296a529b50a92f249ca4b4e479c8e57ccd6b93f725f24bccb10937113555886be395bf2c414bce9798e47337657cc44792f935ae6c7c4d6890f369a23ec32698bd336a448c2ce8763369a4792891d1232b5639cca6093b51356093c9dd58bd8b82170c86d94ecb63f391cd6b93f72be64be426e9ad71cc66c7cc5e52f3abe66b5c9fb92f932ca13749794f959f2a60a2723dad727ee4be49b8876d25f2391cc089843135a05bc8bc5811a5f2391c1d099bb2be626acbe3888f35ae604449389ad254600fcc6d98270c9a0e4cad593d12452482484f937f27aa551c7d25843b3766044af958dbb5ae57cc3a4892727ee4bcc43d87c8abe757ccc6d977135ad519e9d99466abe76b5c9fb92f926e266ecc6d9ad7135657ccc2189acabe74be4d6b93f709ba66ecc6d9ad713565e64af989ab35ae66ecc2198daabe757ccc6399bb14be6b5cc6d89ab2be61fdc97b93f733064be4bb983a3015e576c88c976b228251440b7823d31420af4cab55db924624a4af987f725ee21ecaed865b12c23bb42db9a6131da6b2c11e885b207246247e59a1912da4a9c92e88b511764502c21d799308657cc44d920ab1b7636c0b79ad700a608f497c93f704aa1374bf19a8f2bdd45e622e82b722f2646ac6dd2f935ae4fdc9b898daac57013498a59cfad82419ac6dd9bb0eda6b5c97c89ab0cb645bcc6d85b30e0a673cb1593352ee646aace7d8db135666ec2d9823d35ae1604382865b10f64be41d093f709ba398ccc199cf35d661c4c629231266201d40f389ad008200cc9d08f6924163ddc44d9668b1b726accdd876d35ae4fdc97c98db2c565dcc26e987103d24c9cd6b85a910d252c4404880d1f364b54b3b8fd10cb66102993d31535ae56fc32d84dd1cc65c24bb8887b0eda5dcc12a816f0dd23ecc7bb9a951f36688cd8b916133e60c6c1ce81e703d23ecca639327050259c414e920d33321f44b6e926722a5636ecdd9ad727ee4be4c6289ad31b64be4d6b99bb27ee631468c8b452fae50745e58bd330526aa4d6f8b31327a60249e592a1183626ac8dd92a9255a1374c3896b32c8242fcda88e47015e08f4b5f98313306079c0f4816f28ee196c8b78de51b3236e46c497ab25f202bcb5f8e470cb666ec3b69ad710f64fdc18d86e70c4e2444323919b2d5a5d04c9b9acb290a4d5c38399991cea0e8401f9773298e669a73ac9ad1cea55fcad5885910ba6bd498189bcaf572edcbd58cdb1e9664ec68e9b4eb18b1374c3881e703d208f40b780af06360e8401f9773318a4e24a63931528ea406c07a914ca4171db44879b4d24164502d1fc42d11d610bcd1f4e7f935a333c73f58978fb6625acdddad727ee66ec9b892f8ac33159c7d859bba5f26b5ccdd84d927ed66eecdd89ab35ae586497c831b07424d72cddc9ab35ae586497c82d133754bced8f92f2a5f34be4b419ad72e1e4fdcceb876304ba21ecc4c984f2502502c0a99b112216013498a968f35b2192c905c64d278d6b663b1890f11f64b5444d85b734c21e0cd6c570fa5f26b5cb8793f6b1b71d8c2db85b50dc24b5297cdad72d061d64c4c92f9336a636a97cd68335ae4c7c598929d283a2f2c5e9982935526b7c4d592f91bca482c68c8759313257f4a3b91bb2542306c954957f1a961174a378db9309e55a44918929176e63e48048b4530124b749e58c252cf64ab4b2090bf36ce6704d6b89ab2bfa1174029961925b640048bc954b078a3edc254829b348e3994d7159c1999e643466c816f33826dac11e99f325e260c4ce28d1d1e963014bf059c1a83a2cc494e8bd330522edc8049809184a51dc96e967b199e336468c98b71e96347469999c125824ae49c68c0522d567166cc8d8933896d9e3ac989910f60ec4db39763101216dcb4292d4b66b12941309b34a5b700fcd6b96832b4e4b6c98f816d2bd208f4897546fb5ae5a0c3ac931f2bfa26acb0c817307a651bcd148e6304aa6b841899a7f364a0b2492092f5331557f6b419ad70eb26264afe99b531b557f6afe94772d066b5c98f8b31253a50745e58bd330526aa4d6f89ab25f237949058d190eb262648d38ce523764a8460d92a92afe352cd2c95fd35ae26ac26d9618b4b336e4c27940b124624a4ab48bb7201260249e58c25255a4adc85f98f9168a4b74b3d9b5134b2563c0b7825533e64584a0d92bd1fc65074598929d17a660a45db900930123094a3b92dd2cf668dc602983127453f8e6678cd932e6347469999c125724e34c9d8c052fc16966598929d17a6) (ReplayFast.packedGroup 6 0x26ac8b7866112a65ae49998317229e4154ac0514f82de4982c82c9ab320a4f244d889771146453c4d75905935e4f244d59647135646ec60d9905176e53d48038d9919ca4f244d8941d1c8e311c68c89af1b1245bc69490c53616352c7fa93c9136226bc44b89ab0cc24ccc18b916f12a65ae43b69905276a08f40b7803f07566a9c7a499cd2aae3a34220937d33c6472c98c94252a3e427c19e90ff11de02b491780eb33f239b48a996c69e936a9c66893c913623d24d858d4b135e362468c9905176e53d46cc8e47188e3f94d549adf306a4dc485f8c05136226ac8b790c51a524aecaf28bb729ea3f94d549adf306a36e444b8d1919ca303c8f297291b5236aca0f9b5119b210bca6493e519da5824c1097251a3a4b3469692d1217a54227fac9ad199e469c7fa8ffd256e6aa485f8bcb35be4aecc2f98352bca6024c17972927ca39fcb048d1d2e4a34b496690bd1b1a36746d9929b212a4a648bd92ed25d64b9cc9d971f180a601aa84d50921296a9e1d593c913623d2401f9b0b135e225c4d5866126660c5c8b789532d7236243b68d19320a2edca7a8d99276a33948dd8c1b1c8e08f40b7941d188e469c4878ff5256e51ecd5490bf17966b7cc1a985f30125ca4da89aa71b726734aab962f08824c64a8f94ef213e5304ba882f5262201d4b16814f035a441ad53cd4b218a34a495d95e527ca5824b9292cd1796617c9689095253245cc6d98d9d1b1a42f46968d1d354e65cad85d3c9136226ac4d7916f361626b444b86610eda243c4a996b928f63c0ad85ce47279226c44d589af22de43146948d891a3264145db94f51b3208f4623803f1e926c2c9e489b1135e225c4d5866122de254cb5c876d121e51ec7815b0b99a2301494f9adf306a4dc485f92bb361626c444b89ab0cc2254cb5c916f0eda36e45db94f51fca6aa4d6f9835218a34a44d8889719ca05bc607972936a233649f28ced258a390468e8d2d31165c9496692d1212a4a648b98db11b5236ac217986d2f0b072495f4e4182de60847208f0330da5e14a3d4f0382de09548b08f029feb3fd4d738ffeb20b4f244d599051ff626bac82c76d279226c44d586611c8e26bcb6b9905086a523ac82c9af12224f244d889ab333a25ac4b993b50cc21db4b6b862712a6641484f953b1f12225c9998813102a3eacbda8923341a4814cba9049135e24449e489b1112e254c31392050cc21db4a3d90752d723d3c89e8ef70d6a657a824c6f30caa412442e90d2b2eb4f244d888970cc21db4b6b9333062e2444a3d89532d72391c1d594c132ea10d4a475975807e4f244d8862712a6198411e9075015a65d477bcef71ef25554ade8f6ca57f095495f53b5a79226c44d593b5114625dc8a789aea76b4f244d593b52c8e26ba9dacd19276a10e46dc8d990ef233949e489b1135619848dd8c1b283a391c62389af1b123b1c69490c5240626b466791a717964a847fe92b7217e4aecbeb839327695f5e6a597d72dae5794d7e8bb735526b7cc1a982f27ca5824b9292cd25a2425494c91731b6636749dd8d8ca4074f244d889ab0cc226bc76390c5112e4ccc18b8d2912a6362468c93b5087236e46cc877919ca391c6238f4924060e4c9da52039a965b5c5db8fe529ea6aa4d6f983526e242fc95d95e524063344b83981f1b5236aca0f842f29923c849f296092e4a4b349689095253245cc6d98d9d1b1a42f46968d1d304233b466c9729180a303ac0fce47188e4f244d889ab0cc21de49da8439135e5b5c5db94f51fca6aa4d6f9835112e34647a49371217e36246cc8c0523c9480e1d5803f047a05bc17382db05c6480cc0f99872626530419a951f262259ac21698a8a77742f46968d1d1cfe5ca4c04985fa0126b9cc2f56219a524314b1057d7a53a6b9cbeb53f7a1662d128f2cbb729ea4a7cd6f98351a3236e44d591e51a523f9486292bb181e57949fb56d7adae26c29dace47291d3fee4d888011ff55b5e44b9944aa134a646c691731b3a36ca901c2e705c6480ca8496d7298301e41b68344a51f6224c0a5945b28a19244d88953328a190cc8355b1a9ea4a7c5a28ff5254a65a4c1a9371217e303c6728d4b1362617ca7b9b5119b24af467695e525924b4484a929922e636c4b92960927ca4c8c6948d1d2b622cc49475183a93a19848c14e73a9ee39fa8f2c9b112f247928dfc643237d4fdeb9492c936a24fda8f2d1e513616a4e12a9a92a3cb202cb6c5903a13e26bc31389533205587e4d8880b1146587ab10d2bb2c4157cec4592c52be541d60a4842f20e94fde96893e5212a58249fb5015a5324252a26c9af289a1cbc48797f4b3774af485e95e51b1a4b346ce8db333756c7eac18d8d23be3b84d8f53c99c8e4f227c2d2cd1f0969b69989a6ca39f5c946d89173257a42f4af28d8d27c236748e751f98e16220c8fc5975b2ea4f1437b901524b9578e6dc9172b4171db4d05552dad1654b2a82c59f2a095d1613f8f6cb17b45ec76b5727aeda67fcb934ed79dae62f2b37d40b2cdd56b689a80830412665a8cfc1530956467cad69744a5634ac4af19736b02b62fcd9e95e3a34e578a891d12330294fb61e393eca2470de41be89bab46736646d88db31b5236aca0f8d9d085e68cab10d5e52c41391e72389aeb1df4c44c778f6ca5e74b2497952f9a5a24be2cdad41d35f966ee8ef99bab17b))))) (q (q (q (ReplayFast.packedGroup 6 0x68047bf93111ce14bf60a99488b61f455c85d84db361d3c4e4d689a50a4e3c4ca3055f792a6202cadf95f71dda4bf28abc9af22ae26a44d5916f1f45455e85d84db062642e2bd4d1ad35ad3b6685d89a9135a3b6426c89a5134e5ea42d49ad710164c3276cd0bb1d3f0c6c26c90b8a11726942b0908aa36360d48d853c98ec64f2285dd0bb1f470c4c254968d934e014c12a9b6f2b0152560b7998ca17726bc4d490bb22de675c4d550bb935a243c4d290bb292a269cb468fa309ba05bcb6180c901966a2aa4ac8690ec669fc47d85a70b464462b46d0bb135226b44d289ab2d1a269c7d19494ad1b21a43b195bf34fe169c96a549582de663285dc9a7135a269485d94951f4642ec26e968d0192032cd455495aa0a50ac7ea5a8ba62a6a2a85dc187217634647d18c47199e306c597929d135226ac8dd90071ffa2694cc695bf135a1d8c4349a7f0b4e2f2ccda9aa91c9a60d4b1f90bf04aa014c88c9495285641a474f9053045a3b64a0e819722be455c0e58c05176e303c8049729300e3364c86971f1e963474c0d92bd1a9658247cb8fa31e5a26b43b1890f12062f2c4d2942b045a134c4349a7f168a311c6dc8d8922d643f4d8f9a131b5545ae4d68763134a21a468c8ccf165e4ba48b5829b20aa2d6ca5c97ed0b763db421391c527fe0c0491050bb9f4626940c389ad331a54127d1c9a91f466b5c4d35561b5ae269a7d1c9a7135e675c4d6890f134a46b418d89a90dd226acd4b865b1f46558473183bf04aa42ec85184dd02de1d8c43488fb11fa226444d940b366253b4a2a945b2ab53e8e4d589a513523e8c326865b352e26b448786e911ea44642b094031f62679c3579040b12f4ba487ed0bd30b24b348ef90952a8245cc6c49a32acef19343b388fa9d034ba47404fa3935a243c3ad8fa3369a59dc8b8581ba18a4c8a95ed0c525796c7e95e90bd2bca6c7a86dc04d2a5d489691289a6b4d326b4437889911363dacb829a68a44b07240259224a21f225c4d6852910d2443c3b190db21c63eaa71fce3f30355c564dd9263876e396a914c3b5245157ce66c8e7f2be54b664d58153049e12ac9075295935a1d8c48b9294a3635c1cbf956e9b0425ba28dfc917237e443aa82c87d2a095fce68c90c52fe5489e0c99226a39f34b48e751579a7234ecd44941b0702455c23095ce9dd74a7c955568790025a1a776ceed1dd6169c8d8522987360e62af9cd291a3a4144af95709818a5c22d81c7f72bb156ce6c68ee11c8e66ec8ef8d99200a43ecad95585ab0a45ca729d7bb1a3957ce69695f2a3073394bdd98212b8662eaa07d40f13594a6e6c7929aa81f1d6ca0756bbb6a25f72b5ad6b5337e49d2b0dc30f09be586a94dcd99259a36746d9929b212a5aec94c5a9f9b1e3b8297cd3f719a168ce6d890fb34654f869f092f89fbb33947ee916a9c8f560c96690fb1b316c2e40595d89fbf4b347ef53c992765a1a8a7cd1926e2453a853c9b11026429ac82d905279226c44009b0ab20b26bc9e49905049e26c444b8e47353e021c4d884b12306394c9995a9f82de391cc828153049e1174d4f9ad3351a3db47239905279226c4d8582f73605391e9e489b1135e225c4a999051c8e08f40b792291ef61db4d858317102a204c96c808706da498c493992f2e2a43f4c4b89ad007e0eacaab94c12a3e69543f699e3206610e40ed94baa1fb4f244d89b0b062e43f43b689af112e254cc82823d02de5b1cd5780ad29515c564d793c91362225c91497150eda6c2c40a881324c6249cc978bb729ea43ec4a999ad062e43f46a58f7b19ca34646c48e47320a093c11e816f188e36e4c3b96cb1fca26b466899d32bbe3b9ca6e83ab2a3e60d4a609a5526e25c1c84f8ef9217e3c84ab796213286054ccd8919ca4c748a403c823d24c648a4b8a90fd06da641404393c913626c2c18b84b13346536414c829d24ea391c12781530eda3dec4d7889712a608f40b7890f28f66c4488487d10fb64104a4393b330ce427c3be94c110a20ebc06390cb046e10d476f81db1f5a13847f384e2a4c726b401f83ab015a047c0755715a79226c44d7889712a66414b8a9263266647ec18b84b3010e0db41de835ea4534f244d889af112e6414723823d02de1db4d858815102648a44d6803f07564f5c49399df088264bc88d8ff326ca568421c82bf2d49677e9eb93c9136248a44d69b0b062e43f43b6990533be5b2ca289a35262212c4a3c592f922264ba9ebd229135a0eac01f9905049e05bc0a984b127ae110422998ff262252aa9ebc0ad135e05bc11e9905049e4f244d888970eda48a44d690fd3616204c40a93d7176e2f2c6dc97131b32334418b90c51a32254ca5496a9208a22042588153011e51e49889085347a04349b756a9b20a391c1278c051b1250749e48c472d5260c4ad85713b20a12c44d683ab007e1db49e489b1135e225c11e97132c5948a64d7890f0eda4f244d89b0b112e0c5cc8290fd02de51ec25894ad28f24c42d85d3c9136226bc44b823d02de6c2c99950fda79226c44d7889712a608f40b79b0b24c558b60a989ad02de58b40b790fd320651ec91494acac5b4d94223947b295a4c44b169a76a453066c9145b0b815a52a2ba5cf692dde5d2a8a7db51217e588295fd1611ed94b2e6ce90951b664b2ac82c16f320a072495f5905b20a4f244d889af112e) (ReplayFast.packedGroup 6 0x26a4a9b89a702de0954d929b33293a26bc4d589b112a60f1414d931928c5637669490c527c9427eb8d929ab45b5074d16571b9a525c6a9b0cf9b135a1d8c4878869318e4d8496a544588ba26b4a228297213e6372ca2d81b2c1236649748e8130b243146c499baaa6f26b44d29537328a26a4cf39ad7134d679edad89b0a7c358247cb8d8927c16376c6e99e6a7c3363477093e11c8e43ec9688d992595665e04784b1332d6516ca289a8a2a326b448d872322a14bce68e92c522ba4bca9ccd3a716893fa64d3805304aa0f140b792612f0a6d7cb6f5463912e518ab3acb2f2012507462396752e3d3ce62d389ad0eb221a44d889af12a6429c7b58f390c423fa49cc85bd337165164d289ad2a6e26bcca289b136ba202c98685a70b465a2ccde5945934a26b44d788692a6e6514971875932821d644d884b1134e093c4d7816f10d2254c97d94ab09be4c64871939f011e1984ccb96b5214e1ad406385a7294d4bee3ac89b10962269c4d7816f10d2254c857890f112e502ca569319273e023c78192fb0cc25ad48718813018e169c8348f6b2c7a18847a752e3934e65144d7816f1b124b8c4d3816f36654b8e4d689a7049e08d44d292e32d8612c40a990c52a6e507460299dd2cfe52ac7279319031a4d54b77964b3006541aceecd29135a469c6728c47199e2cbc94e89a7179666d4d5492ab1ffa4adccb498352e0e62fc95d8c0f0eb226944349941049e26c46dc90af112e5f9ca0596f51b32677440091bf2eda34645db900929ee57caa53d4a71ed658f4c4d564b849e08d4b61964b24f5518e4d89045344a518ab8bc9b112a65c5aca2d537136226ac33089a5135a26bc4d3816f10d2254c6c48763121e225ca3d96b9344a5234ca09b2333e651e47b68f7b28ba4d2aa46c9a7283a43146948c47199e2cbc94e8bcb336a6aa49558ffd35be60d4b1f89ab2c8e346485f92bb1362254c330948d1b32225cd1296b9135a1d8c4d288691b7265145db900930125ca4c8693e5258a5a3473f99411a3a4574b928e4725a2425494c91731b625e14bb6527b88a606540c6843b24f656d2b25d64b27b94f0e2b385f527856cc6d989454a897512c793939b1edd4d2e4d789ad26963dbc3959a9cae7b095cb9e4f298ace4972bfac9ad135e243c434961d0e5e148cbfa53ad8fee4eb2a9bd537135a2694794817b09b6269cd91978504aa4b8ca0895069e5354dc4d687591e52269443490731352269cbc28255273e05bc33089af33f226b43ac973b36ca502cd138f7b257d4f264d6875927924a54b3091bf0f5256baa9bc9a51e5254dc4d689a9134e6d6cd6b4e3d934e6d6cd6b56779a3a473ec0d96091a5243148e757038cc267e44d75537935a1d6c79489a7135e243c44b948133193ca64d689a9134a3ca4a9b931f35ae269aa9bc4dd2a6d6d3644d9b4caa6f0c6c85c89a51e5226b43ad9537135e243cb8193572cee6d348b855379e5226a4d6b89a69ce740247394f299e5226b4a9b8759134a21a48418b45135e65046a58d89188e469c67289a9165e4a7471e84db1b725f9c4878d9920a2094484b8d19236221ecd3f942b2bb2671cb8e880925aa56ac88c8fab1e125cb44d38bcb2f0a18849b6916d176e3f9482b941d33fe24a48049aa92c7a3014c048f4f32d24a94a7b895712ba60d495b8e7f36a261fc85f8d1d257a62ecc0d95e532765824c4b51b1934e3ca4a9b89a5135e38f426d89a9212e352c6c48ce5134a26b443487592fce36646dc9941234e333c5978c051a32311c94e8eeb1ffa4adc85f929f1a522f2cbc299b52eda65a48d85097935a26bc487875910d21cbcc0b93f9212e69a4a2687a922d95e160b79784a0a338f426d89a5135254dc4d68759062626bc4878869328226ac8a4905110f669fcadf942b2bb25c7496a89a72b5644647978f331e6243dc8b698832c7a24a47d88f4f266216f42b3930712ae2574a9990a9277241f445e8f431ff141464d38f29135e38f426d89a92a6e352c6c490c51a5233944d691a7188e333c4d591bb165e4a7460d90071ffa4adc4d288690eb25f9c6cc8db93282301494f9adf306a5c1cc5f92bb2bca333c6728c47253a4a7cd6f98352e0e05bc5e599b5181e5ca466c8e7f20a25824b928e4723be4254aa091731b625e14bb64e3d9c7a6ac41ee89a730fb57a412a93b0a2bb34a4862915cafcf1d6cbf3553789ba269c0b79536a75b26b443789af12c21cbc48793ad34d261f4a334f299e5242ea7eac0c70b3e3f52794c9a702de6cca85dd0bb1e5226941e289a9135626b4437856d053626b43308955100226bcb07946d06260dbca314f29935e26ac79484db21764f7c74f89ab1e5226b4a73983ca7bf26ac79489a5018e16a426d93df134d3a7e4d58e9f1e53269485d89a91e5265c4adf8f12b2e326944d490bb1e5226b4487876332e21cbc8ac977912c215b4ac989a713525584a4a55939f32605cac98f5534d2188432e89031eb23d949f3925c9e5326b4397886f0ec6243c2d19a691e52240a789c9ad0e5e25844d2886f0ada243c7899a6921fe4ecc31090372e0a2064b0e8523204942ee4d790bb361e455c4d68ed91352136c4d289a721ca031c2d493dca1cb269c22b84db134a21a487294bd2f52269aa5ed4bd049e0614b1e9099101657dc776952d2045426618984ad2132558c9d3939525fa)) (q (ReplayFast.packedGroup 6 0x3ff495b9707317e431495d97031b72366423c89ab2376306c50289a5134e2f2ca0e99b5347639fc68e915d1f2e50146a593c92dc62edcc2c8f8520125834b8d5405934e281412a93ed02de5e140628f0330da501487b844d038a08fc86a8f9f009a65847d95703ac8e54dc4d2848908f226a40ef9703135539360ef89ab08f21224b81c9a704aa26bcb819b651ef6666ab23d6472a6e26a4a4e8ec7135d591eb238e4d134a54dca4e89a9136226b4b43875b03ba076cae38e37134d591e4d58e4d2c8e26ba726c9af134e39340a99537135a07740ed910f1362516410f821730ee502ca569b11263212c4047804d2e9539364d789a7283a34a486290af1a32311c597929d179666d4d548e4d306a60bc9f289ad234e339466789a9135646ec60d90071ffa4adc85f92bb136226948878fc91b7254dca4e895330ee225ccce96b92816248c494896b30fe4fdc88789b1135a61dca059537293a225c4d489532d72269c7818d4aa7ef4f84b718e7f2e5260248018f0327ed443ea2c9537221e076c10b81dd043e63ea908c1c704064842887d10f134e366469490c5215e34646238b2f253a2f2ccda9aa91c9a60d4c1793e5135a469c6728ccf135226ac8dd8c1b200e3ff495b90bf2576516426f8d4b2c123e5c4d29091168a26c4a9b949d283a6c8c4d78c0533f2303cc3c9729200639fcc0396e32e3e6164c9d909ea0b710342059270a8b3269c0b794591362416c3fd89ad215e26a44aa89a50ada54dca4e94652d0e3f243ad91ef135625c44b48a0122620314cf889b10ff654dca4e89a912aa47bc85789a5135a3f244b8856d12d244c4a3289ab0eb62214416944eb3e320ac41699f12c21416e4d389ad2a6e416c0ee81db136226a4a2c89a5293a5a1c78d8e379c6e0ef40479a4aa0b7269c4d5816f135a1d6c4d889a9134a3f24a9b949d28b225542b6886f1002416482d91ef2dea22b4b14897304aa216411894471e6e497c8e3887732da5e84b2293bf27ce1e3ca2f545993622694a2c9b0b316e26b473997e7135d39cea9b8e73134e06140ee81db140263ee258808f31f6458cba54e73b16e26a44d59717135d443e4d489ab2e2e26bac5bc9b1134a5164d859459135a26c485789a5316e36e48628d291a96346462391a719ca333c597929d134e2f2ccda9aa925563ff495b90bf25763014cb48c0f306a60bcc6e89af221e4f845db941d1ce65b8ac5bc9b1134a54dcca889ab316e26bca4e99f8b2a3269c0ed81dd31f665447b458b7a18a34a468c89ad215e469c6728c47199e2cbc94e89a7179666d4d5492ab1ffa4adc85f92bb1b322694a2c90b3168a352c4d58c1b1c9a60d4c1798dd2c123e5cc5b89a5135a21a429489a90dee422c3ac9537293a245c79c944ab16f2edcd91941d30f262dccd2993b1cfe5f34b8d9859253551664d789b1112e26b448789a510d203143ac99411352254c4d38255288e54dca4e94591f8a54d477e85672e56491c2919906a15f26948579b332ee226a4d999ad7134d5a1eb4389b0b667675cd995687a0b21d8cb435b33935226ac4d290af0ada26b44379537293a26bc4b0872f121e6ccc9a393ad21521d8c8ac97f50626584c1b79517238e1ac479285bf24ba3f0442a8621079264942549894a75b2694a9b89a9215e26acd998a05275a5692d99d647135d4eb64d687632b7e4eb2857d0af2a6e08948579537043e6ccca3190af2a6e2814a4650afa15e26944d694631352269cd6b99e72a6e077c4d589af134e6b5cadf89ad0ec6243cda691711dde4d82857d537215e077c4d489a7363a4f044d78d892a0a2d14a0e816f135a1d8c4d2886900a60954a4e92612f0a43540e598ab134e014c12a816f363a5e14930845d135254dc85781e703be26bc4d6890f27821d8c4d28869293a031caf4939b052e51141e29a46b15743dc11f8197176e62ac9e08d4b188e26a4a9b90af03be2cbc94e8c05253e6b7cc1a8ccf1a32269c5e599b53476643466c89ab2376306c80498072e3e3d2c68e981b2c126c74a0d9b351dd63ff4b1f90bf28c645bc4d6890f0ec626944348db913023664b928827105666ec8b58854b1571174029829b078a6504d23c9ab0952691c048808533b262acc775445904e20ac4295505935a54144d253c1934e031485790f72a6e26944d68763135e243c4d3816f2782014c12a944521aa489c7d95b1d9f4642baad2c9a702de0954ad283c500a60c4c0f381e927820314d8e9229280a0e7cae78ee9093212841b5983932ce0a3c14a9311281242147b68e951d1241aa99dd8dd257a346468e915d1f2e34a469690c52dc63624ad9d5b3135d3fa67f48d98a15f26c44d489af12a6518c44b89ad121e54dca4e89a510d21d8c76390af267641144d3972d09666894a469a111402558cd698fd536366014c69548d935e54dca4e89a91d8e3624a465463a8c6478c9655103818e16a487b51e387a62694a9b81e903ce28148f1817b135a26bc4d38457121e440cb9e89a903be26acadf876d230245bc88c843f368a67cc4d2953703d2079c88189a903be26acadf89af293a26b42cf93a70b0252244c090e734b65e22a44c9ab0b0226bca4499391f3a51749a585670d6217d4a4c8823248567ce79699f304aa014cd9281992cce566cdc094fb2e8a3da2bc4d3c52f114b2e7d19462a2073dc48819158a8c7) (q (ReplayFast.packedGroup 6 0x51e4c369311029236245e58b2f2012269c94e99b5301242148628d291a326aa49558ffd235260d4b1f90bf2576366486c8b451102042c9b79a3ca1b32cbc8048c0519ca54dc86c97fb19b2643467698dd23064bcab46c9b1135e254c44b96b9344a5a32836d06d134d582e4a99a252c15456e4d389b122b65274330939ea2b726bc4d8889726660c5c4a996b9121e269c8ad875b28f626940b78c47165e4a745e599b535524aaca9b90b3134e26c44a988972d72243c3ad947b1e0542ce6a590b32d0e438c43490a7168a09548af9479333250748b096df297202141b683c9337e400c1ae95672e3a58a4c048621235260d47df90ff0c42225c4d386f70c86679482f50ff976e66944d88897121e1d6c6cc8d8921fe1dfc3e987d122163e741fb93f31b5223cc6dc914eaf1f26ac60d91bb2f1d456e4d389b12a6e0a6c22e915b293a2924336866f0cc25c144d584b102a6093c8f089af241e45a420a944926ae05bcb76808d244a10b4b0b96a72cd65d3c3c687910e4619ec33e8f092491456e4d789b112a6225cb5c9333062e5a32a9bd53722b6077c4d29647135a26c4dad8e4ca2b726a44d5915b1c9a2694b2389af2c323d849b05619935e591ca9b89a913562694374949d2c314d864d695bf26c23bbc9e3515bac8e26944d68e4d22b638f426c931e9c7b456c4d289a92c8e54dc7268e3d135e5274111821903d2079c4d586e929aa269c4d681730eb6243c1e98313235a4bfc8648869087e67ac8a494551ec23ec4983856124ca127c25299ef24523ddcb33975b1ed538f64d289ad2c8e38f44d4515b934a3934b2389ad36b626c2726d64713526b5c4d35647aa6e591c0ef89ab1c9a456c8aa862f130245444d75155935e45546a597971b123664726941f199e42bc6728c47135254dcb2381df165e4a74602929f35be60d4b8389a7179666d4d1d8e7f19b25cdc4d689a5293a26acbc38d191a3a606c8d38eeb1ffa4adcc5f92bd2c123e5c964945d260e2814b928db11dae45cc6dc83d335b94556726915b2a6e591c0ef89ab135e526c4d690af234e33946238ccf165e4a74a9b9647180a3bac7fe92b71352077c94f9adf306a5c1cc5f89a7179666d4d1d8e7f19b25cdc8ad89a5135e4af46c4949d13563934bc38d191a3a606c962945d283e5e5c8dd8c1b140a366496491552a6e591c0ef89a5135e52744d58e4d28ba4c1c18d9797140a6b3a8aacdb923be4014aa091731b625c94adf9155176e68b4b8f993b25d24314c45549b8c5e26048a8c8e5124e223ca295155935a243c3ad915522a222dca4d5797aa6e591c0ef89a51c9a52744d599f9135d39364d7915b2a6e591c0ef89ab135252744d689a50eb6243c72689612f2e4efc8e185c9367139367268db92ef226b485791a719ca311c6678b2f253a54dcb238c051dd63ff495b89a903be4a7cd6f98352e0e62fc8ad89a5135e3464c1792bd0eb636244d591bb18362814a4e88692c3265044d3963d0dee438487b8bb72eba0314d168e7f1a965c7c68e95e53276606c9748e812c1256caa6ac56729a939364d690af234e33946238ccf165e4a74a9b9647180a3bac7fe92b71352077c94f9adf306a5c1cc5f915b134a26bc68c982f257a3624726975d1cfe3474c0d92c5176e5de4487875b135646ec60d81e7140a5274434887b36ca5864ca091491ef615e44d39a2d2c7a4384b8f993b25d2622c87b8313018a57a46a583e11d0236347708e47346662f4d9184532f0a3db4b9399e91b32260481f910933b13936a9b964703be26ac4d4949d134a1bdcb0cc9ad121e1d6c4349b6522925862bbcd5371352591c0ef915b135e45bc4d5515b934a54dca4e89a92c8e077c4d5915b2ef226ba8adc9a7135a26bc8ad888f121e39348579497134a54dcb238a0510d21d6cca081df135626a48a48c47165e4a74602929f35be60d468c982f1b725c0c8d38ce5199e3bac7fe92b72e0e62fca4e8255301a2814327975d1cfe4cec6a584a928096036c0693b91dfa159c5a28fb120f6511cbae961ca2b7269cb2384a91b3226944d69537140a21a4857875b135e65040ef89ab121e26a48a48d89188e2cbc94e8c05253e6b7cc1a8d19305e43147268db92e0634a48d38ce5199e3bac7fe92b72e0e62fc0f3949d22b62d149e194b72fba50146a5515bac8e12a46cc8d29135a42bc8d38ce5188e333c597929d2a6e30147758ffd256e26a40ef929f35be60d4b8398bf218a3464c178d89135e28147268db92e063bf4a0f97dd280a352a9e1c2550ace15dc9e18fb106de511ccb095e89dfb09544d289ad2a6e591c5028869215e1d6cca081df1356243c4d49149188e2cbc94e8c05253e6b7cc1a8d19305e5c0c8d38ce5199e3bac7fe92b72e0e62fca4e93b91dfa159c8ad8fb11f2a511cd1d961d818a39fc6a5933aaef326b4bbc856d10d21d6c4b0890f2c3a4fe48a4925f2692497429185bf0fb21bd43108f8d2c2620f48a55a2d934e2f2cd164e4daa6e591c0ef8313134a5c0c4d58a05293a12a4d6789af260e5174db28f7b134e0954ccd5703935a5c0c72697e7135d39364d495372c8e39344d25703ac8e5c0c40089a9134a26b4a9b81df13565274b7a8955135a21bc4d390f72c7a471ca075703a15e311c4d495372c8e077c597929d180a4a7cd6f98351a3260bcc6e8d29135a469c6728ccf1dd6) (ReplayFast.packedGroup 6 0x42fc95e8cdb135646ec60d89a5284e3474c0d96091f2e43f49748fdd1052209c7f59878a447269cc6389a9134a5a34ad79b0309ba21ecaec816f04aa1db41898d4b09b636e45029223298627e422e8cd119ca6b2c0e28825347956be597929d176e3ffcd5489a7283a2f2c80498092352631c623983525564ab44d497292c8226ac8dd8c1b02de0954bc2968d09ba1db44d283131a96136c6dc84d3099628146cc8d29344e3e8c8628ce5251e3624c4492bb2bca56bc597929d176e3ffcd5489a7283a2f2c8049809235260d4c448e45306230149649a2d23be5c7c84a8cdb2f765614aa055afa8225bac7b699cf2b5e0edca5c9223018e167c88185a70b4659d45a2823b35563014bdd8fdd2b2e4ac4ace59cf934e27e425494112dd641541db92712ace0ff4ce79a3cacdf269c0b782552d1a1db426d8a05304e6c5cb37968d134a13743b689a72f0a09540b79b1722c25044ad78b2f253a2edc7ff9aa9283a2f2c804980923524aacc638c47306a4ab41898d4b09b636e426984cb140a26a4a9b92e5295a675caa88d8919ca4dc460294f7251e6224c8b99c728362024d818d1934f64af4a83859f0b4e58a45a2911925aa5ee4b008cd10c563364c3c984934a14b964d491bb2d1a269426e876d134e5e1412a816f362e4584a0895af165e4a745db8fff355250745e59009301246a495598c7188e60d495683131a96136c6dc8a051b32306cb9496412446031c2cf85a70b4659d45a2911925aa301466d8cd125ca6cf4aac92b1257a6aac68c91cf1a3a506c4049a7930365ee4b0096091f3a18ac7cb90fd362261e497480531fb959be4d5902f2cde58aca9755079b12352cceb8ce531123464d3d92bd2bca4584b4689a5282256bc6cc95372a0e2144668943f19b233b468c9161283636244d381c733ae41b4ccb88250fa24c8ca0f98312b2e454c73c8f82a6474b248ef90952a8245cc6d897252c124c8c68e98212ba65be4b609962ab5b56b4b7c5a51b4a23474c0d96092fe1645e4d3815304aa05bc8b097852dd6665c1db8ecb322d6aae2b689613555488e597929d176e3ffcd5489a7283a2f2c80498092352311cc1a92ab255a5ca4b208c1b2f0a5a3412a816f22c250446a59537134a541c4288f9919a250fc68c8cd9321a42fc8e79acb19ca569c0299a932c3657a482994f336120a1417d81950326488ad65c9a72f0a506c597929d176e3ffcd54941d17964024c0491a9188e60d495592ad2e52590468c90bf321a4af466c8c1b2a6e3014d169a511a3a606cb048d892fe33664af290fd2e4a4ba49669a3f2fe1473e95e8d19176e5a346cc9537165e34a47d198dd19ca58246c48f972e4a3014d169a511a3a5b8c8e78fdf347e5c6ac63c9a702de0954b4684dd0eda269426d89a935ae671caec88091f36631cd8b9acb2aa254bc02694df205e4c54bb75acb9352269cd6b968d09ba1db44d299c72bb220247cd85a93122136cc638929124669fc42f86e91356196cd659a19352a26f4d11895734c1537e4918929338e57644048f9b0eda16a4d3f885f31221ba432d9acb343226f44ab9a618eda69fc7d8913d0b9a1884d309a78aedf26ac0a9825d09561db4c2d9b1703be5dbca6f920f233d618ec3198d6a98721a4a6155998b4e5662c0bc76d1222137426d981722823eac3ff88992b5e575c3dd8902a2831db4c0b9adb0a421db4c0b891111fa4504d6d889b0b4e69843e09abea9170f4ca4552e1b5ae269aba4c9a7283a6d44ba499d725c2336a763dad7134d6c0e26e9b02a2470a14891568d935e26a44d8968d1d8e1984a4e939f134d6a264d38d3b3512441440d9667347944364d58251011e443425883bd273e5dccc3d5a3f9b5236aca0f9a3ea9170ae4a45562390021c94b11836f2ac9690e0609a42ad1b5a344d39ad713515a36b4689a8ac37269c0b79a932bd2581a947cce5251d5a364d389b12d1a5274330939ead1b26c4b468897135d5a3682c968ca7b34f644d5568d93625a34b0d876d32066c8c4d788971b7243146948d19165e4a744d38bcb336a6aa49558c4722b633447fe941d176e4024c0491a9306a58fc85f92bb1a963394a9b89b112a64e048fd995119b2643467698dd27c25b8cc1097012b865ae44d3985117962cbc5db9009283a2694841886d180a601c60e908f33f21bd4a6a93faad732d146029848b2a350746238c0529ed6c8ec819b2332a2269c8628d291a322cbc94e8bcb336a6aa49558c4722b633447fe941d176e4024c0491a9306a58fc85f92bb2c36352cb468ce504aa54dc6cc89b1134a26bc6c48953112e5794b5c9a25333652e48e98b45334a3364c868ced31ba5824b928c0533f262ec8c194c92f7a5b8c84f51d3b646269cbc296df076e0954ccd808508a6474c0b7916324ea3ab408480fb029e414cd2181cb2e9601ccabe92691da23a74b3384cd0461640e8ad9902a4eb269c12a816f2f0a4584d889055021a042c93a5951934e26acca8939eb20726c4c81876d135e254c44b93332dae244485391fb341a56ec40a99c92c4e64bc7d58f5f0e6a24a49699305134e06144a99a252d72269437b82552f0a458cd91960b2dbe50fccdf92152c51586eb4689a704aa54dc623915b19a226c418783bd2c365bf43b68db928f254dcb0d876d2dae26baa3ccbb7283a05bcbc289af12a6225cc1891fb2d72)))) (q (q (ReplayFast.packedGroup 6 0x95426984cb344e120423b847f08de26940b7978532c260dc71a814f31923db4b6f905528220edcd8092712ace2004d1e9963031a599c8359b0907e2040cd885837934e5e14a9b968d04aa134c265966f090211dc23f846f134a57a4c1b8f71344e269c0459875262266644fc844d1cb63e7c1e4956734793dc67b48f71009a4354db781c52dbe6c04400881510264cc4abe52b1a56259dacb0c9a704aa0a64cb0906d36de1134d609b02a6634cc4b4a5723ab5621ecb91884cacdf26bcb37968d134e398cbb989ab205e4a1c0ef9a8b07b60304b6d5063862612a40f381e9134e0954ad3845d00a60f1414d906329c23cb486a8ebd05f166d64d382552b4e53841169a932bd15dce4d491bb2ee6352c7318c47165e4a744d38bcb336a6aa412a966f2d1a3664a9b89a5249a05bcc588c0532d24a94c1a961b19ca6ac49b8949d03be079cd1d8c1b307e4a3cc448db91f7a4c54060804d288e43dcaf090d5287a53540cb8bb7345a5e6468c81c5249a0954254831327da3624b9b8cf92ba65be416a82d723654c56d58968d1f663ddc4d382552cde398cc58931513522694bb98b2f1b32352c8dd9537249a586c0f3983f1b723ef4adf8c47253a2f2ccda8c053476077c60d949d2f0a1db425493ed32726d146c493cd1a32540406392bd176e3eac89d876d3122609cd3f885f34314af6597929d134e2f2ccda9aa932d260d49529371251e6d4495e95e519ca50746cc9537345a5c7c66d94271a3a606cca296092e4a4b348ef90052a8245cc6d891332eda68fcbf68cd127323f72a80cd892a6e5404b469b45134e59bc12a84a927da3ddc6dc98b12c3633946238b2f253a2f2ccda9aa9180a65a4c1a9889254a4dc4947816f249a46ec4d2944721ee5784a6a91352e6e68b45db8911032e3eac86a91092b3244647b588ff28164332bccd79912c24f32a05d40b1f3a5032b9bcce51b325c7c66d94272e6e4af4af28d1d30366514b0497bd2e4a334496682db05ca477c802954122e636c48998f512b2e3e7c1db96e0a79b1db49e6856d30993ef66728c47253a269c5e599b5355209546029969306a68ecc4492a526e24a3c0ef8c1b316205bcbc28d2909520c4c86293ed1b123ef4060804d21ee578486a819720522edc0429a2d24c65c7cbee8cdb284e5cda7decd89218a0c4c2548d291f663ef4cb0836d066e60c4b5d5ab1ad1a269c12a966f1cc662c49d880c1262a6ac2b0dd5a72c355dceb3789a7018a5a34a9b816f2ee5398e4d489a72cde5a344d29ad70eda398caec880d10123e6cd8b90db134a26a44d39ad71cc657644049a953446196c2d4968d2cde1db4d3f885f101a3e6cc48831710f61ba4a9b94df352e616c1e99a430882522c86494010f920afc39e95191f664c1cd989a611ede1fa4d7a50db935640bc0ef9a8b0306436a731d5372d1a59bc4d389a935ae398c0b79773934e5dccbc2831b04aa12a41de952326420af47b495192f3a3ecc04598753016618c19a916107fa0d92b5dcd192d7559be4d7968d09ba59bc26d89a704aa1db44d29817062624444d486f71a9636e426984cb140a05bcd6f99c72bb220247d5948535b6169c2908fa934fa4424b1d5adf934e5e14597929d179666d4d548d192d1a3664a9b89a51a523e8cce79ad7218a3394d6f8c471b124cfcc1a9371217e4aecaf28c05181e5ca4c4494a519a2469c43497f330625bf404299bf24c608ec88154a59a5234646cc94a519b2637467696092e4a4b348ef90952a8245cc6d88db31b5236aca0f8d9d085e5324b745b03b06e3e7ab37d66f135d498e254913324c6565ac1bc23b306d56be25494112dd641541e295670f9159beb4684dd0eda269418984d3099628144d49537134e5e1412a816f2cde56bc0a999cf3606576443d8809318e440c78496292c7a1884d5e8825227a0714d1e513db32e1ad489e8fb1260e69b2c63cb2f253a2edc7ff9aa9134e50745e59009301246a4c638c47306a4aac95695af33ae4dc44d2968d140a132c26984dd06261db4ce79b031a3242fc60294f736a24af40a9816f10f60954aec9a8919ca36246a584db1b7226a4a9b94c319a23364d289a2d183a52b40e28825347952b6597929d176e3ffcd5489a7283a2f2c80498092352631c623983525564ab4ad799d726e22694b468a050996134c26e83130eda673cd818d19217e3394a618cd12e0e12aca5696f92b5a08ec90854ad9e424af40a9816f10f60954aec9a89338e3624b378d4b09b636e44d4953719b252b4d28940b180a69fc40499d7134e2edc59789a5332e209441488270d6a1f2478396352b825ee4355936730922d6cc3c85cb0b8e57eaa56d68d339e269c0b782552f0a52b4a9791092a0d673e25589a702de0954bc29917332e023c22699cf1d960804b8a55afacde2cbc94e8bb71ffe6aa44d3941d17964024c0491a9318e311cc1a816f04aa5e14b4684dd0eda26941898d4b09b636e426984cb140a26a46cc89ab18365ca48dd95af3606576443d88091a32488c063859f22063c24b149675168a58f411d8f750c423cc460297492836269cb4695372b4e581c22e89a700a605bc12a97852d1a54dc4d29b1120a653cc0e5828505226cac89183ed1f420fd483383a51f25506ea0d8149038a2094d1e541ba8362cbc94e8fff35524024c0491a9306a4aac95697292c82) (ReplayFast.packedGroup 6 0x3624af289af2a6e49341899837134a5e1460299f923e64fecb798f2128426374bfe96091a5a42f4d4f971b2f7a5c2cc5d8c1b16b62d64ccb9917026604c476593eaa55354dc4d395231a9643146948d19165e4a745db8fff35524aaca0e8bcb201260246239835255a647c6c495e5135e33949269837134a4aa460299f92de64fecda8942131ba5ff4b048d2d217a6a7cb8d970b1836077c9f65a0bb06e682c3b699e1135d682eb7b9837135e5c5c447953734165cb44d39823218a34a4bb28d19165e4a745db8fff35524aac62389af306e5f9c6688ffd2dee1db44479a0b2d92269ca0e91f9121a2f2c8049809306a58fcc8f8ce504aa5cb4d3d95372e2e493418990fb1b1246ec2548c0523e65bccba4942131ba4b14db78eff09525014cc64eff9a965824ac190bd1a5a3bfcc038c1b03be422426999ceb047014cbba83c504aa493418984a908ba608c77195a72b025bf4d7c8f69029e070aa91c25509ba0314a91998d3162079ca635b6f820a04040849b6f36e60d6abb2c9af0eda2584b7b89a510ca15b4c1b9717111e47e42cf9537124e2204d0596c92eca3e6448680c52e12269c8a290f71f2261a2d3dd8372dee596c4d289af12a6269c3b68c47283a2cbc5db8fff253a6aa45e59009301260d40b78d190cc254dcb8b924d0626362495591f9218a34a48dd9a271f465e1467292ad124e2204bf396cb180a67e4c8f8cd128a224348f99707228a5bccd3d942131ba4b149e184dd2dbd4f0e6a596092786134c502846f29925ff469690bd353e5c6cbde971f300e306cccb991732c6416c2269a091ed94f0e4d79837134e54dcbf38cd12dee5c5c7d18ce528423014254941d1a3249348fc91bb188e26949f681df03ce306c9e1980727f65c7c77f97bd2e363a04d4f54c9aa6e53244d252a9a83a30148f954c9a9924fec0e285672f19560eac192a923bd5bdec1b96f72c3e26ac0ef939f134d47664d5824f02de4764a9b924d03be60dc0a992d936e64354d88912b26220fccb2c56f793565bdc4d584b1135653743b1984d306e26c445189a51f924daca9b8927316a5b243c396d5011e269cc259109273e076cb63824f36dd5b1eb63830f062e593cb77953d2fd55b564d889a510d260dc2cf88812daa518482388130bca14ecb45904f23196136c2689a6a9bb5374c1b876d33c226baa6eccd1134e26ac6239837165e4a744d28bb7283a3ffca6e9835221a352c76e8fd51d8226c445197ef1a323b9cb0498dd321a6d645e590089dcf3b044d38edd306e26c445195371dce0c5cb6c84b3062226ac0479775280e5bba773cb2f176e3ffc62389a71dba26ac94e8ee719a25374c1a963f218a34a44d28ec11faa4434c1b89b111465fbc68c991f1a964b0c7f497249d8354dc76e89a7135649341278ec1062605bc22e91dd32563b94c8c82f722513b768868d4b188e2cbc94e8bb71ffe5374c1a89a7283a334467297071dba26ac0ef939f134d3b765e590091dba5824602930e9dbb311c597929d176e3ffca6e983519ca5c1c8628d291dce58fc4d3941d306e26c45e5900936b25084bbe9a711a9630749618edd1356023cc1b89a7049e26942cf95dd062e054c2589275081a416cb73810d36dd3b765a28edd1356023c4d8983711461db412789a510ca41644008eb72fde3c2442b96d93602031c7bb94130966475cc9a955d062a3da276ecd191dba34b485e92d0a3bf477caf1954121296a7ed4f89af1b1243ec72392eea21b269c88695369dff5ff47298cfb1dfe44e2968c9af1b1243ecac192a925a15fbe4d897ef2b294bbeaf192ef252d5c964d78d8921f65c94ac192d09dbb54dc5978e531dba5ff2729cce51ca54b4696895e32029501ea03955c9dcb11641298ee4a07b40f4c5c9782b0436084c5c8fdca52f4a5c6d6980121296a4e4d3817f3525578e6d895e2a5df363497758019b7260028efcdb923bd4b466dc92d0a52f36e494b58bfb17e4aeabbed77d25756026c0491a8af075e0cc2b4fddaf06347ac10d8211a3d45d68ba8fdcb52b6a549704ee389a63b8aa45c4db29155c2626e9708af37116cbcd52ada55a4dc27ccc4dd1f3160dec1b968d134e61364d581df273d3b8e12c8ee2b06f5a34a9b9837309a59bc76389a52e126c2a763c9a9309a60dcb46953730463b1c83199b4b09b26a4b37984d22de26babc2d785134d61364d4984d135e5a34a9b9837249a59bc76389a506261db444b89531222269cbc293ed290251ec12a847522c25e949a19a6cb09b26bca9b968d2cde60dc4d48ec72dbe352c5978bb71ffe311c86284a91a5246ec33089a519ca4a74c26848703d2079cd1d81df1d063014cfc962331124cfc9b88d19302a69ec95d98dd2c123e5c68c8c1b1a9634a4c1b8d992a6e2cbc4d38bcb2f0a68b4a0e989f2e3e36e466d94272dc661647ef971b30f23914c188d89256161e66729537165e2694a6498792f7a4be4bc7584daa6e5a34c1b89a91d8e49349f6562392a6225c189876d0ada2194aca962330994b1e0bd92c7344e0954229987d31924d540a7818d038638fc88495aea7db12a44d3978504aa05bc9f693b1258e6584af498c91c6a053cb75818d02064212b6fc0c52a460af41618fb3276209544d35837934a5a34b37983709ba6c2ac1bd68d135259bc24089a7273e26bcb3789532d1a54dc4d39ad70eda)) (q (ReplayFast.packedGroup 4 0x5a4cad39a932c364984bc29b73351a4354c3e95e9202661d47b683f9038e072c2699122adef60dc493876d24f21d2443d9a9b32ca4424b7b949b134e05bc8b782552c3e26948fb9b5f304e3ddc40493452bea4f147b78313216e159c990979d293a3ec4af49636b04f60dc4d3816f24f26594884825536be47dcc1b89270eda49e43a4887b35366594b7b916f111e587c4d295bf1302609c1898f072c6a49ac7b597b928a64c1c31088e3266e4f147945279a4f260dc44789aea4f360dc93c96f7306e3e8cb8b89ae9f473e8ca9b89a702de548c6a58bb7165e2f2c804941d0eda596c9268fff2dee46ec62399cf18365fe4b798c051b1234a48628b2f253a2edc7ff9aa92556269ca0e8bcb201260246239835255a3394c44977d2bca60dc4d790fb34162d14b7b91bb2a6e2694d16971f2ffe40f4c6e96092b0642f46968e53304234648ba970b16b62d649958cd10c065f0ace7c31303be673c26993ecaefb3394bbe98bf3172508281ecce52ffe40f2b2dcfa3306e269cb7b965b34162d148dd8661135e5f9c4d286b10ace3decd38972d12a61db4b6594512f1a689c98857e7b06e269c4d797e719a254dcd38972d2a46352c95484d3140a339462389a7283a2cbc5db8fff253a6aa45e59009301260d4b8390c51a52346495592ad323e) (q (ReplayFast.packedGroup 3 0x690cc1b9717135d690e93c89a72a6e690c93c95372c5e4f62d6bd2791352269cd6b84db2a6e572c15f82c51f6660dc49383130ef24b1aae5c9a724f254dc22084db2b9549e64d489af134a49e4c1b85a92dee675cadf97c7357269d43269722b4eb60dc4479a74b5736ae4b7b98372c3e5c24a9b59d79356675cd5cc9a7306e223c93c96f7134a1ba4cb289270eda21ec3a49ab9350a688cbef9a9b2b5669e432d9a9529364a149af88bf118244fad3cd6f7306e587c4d2888f24f26a143b697df34f2269ccb2979b27a244248ec56f7a4f26b5c4d35279935e49e4c1b961f2dee269c02995372eea05bc9268255306e) (ReplayFast.packedGroup 2 0x4d49ad7320a269ad6bdad724f260dc4d4953709b6587aa9bd8372a6e26a4b0f9ad6aa6f54dc93c948b32ca0f4c93c5965a4f254dc4d49965135626bca2b82c5057e3eccd6b927922de42dc1ab90b8a8af49e44d3817b2a6e1104a2b5965a4f260dcd6b9965221259fad6bdad71352)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800800000004000000000000000009000a000000810200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800800000004000000000000000009000a000000810200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800800000004000000000000000009000a000000810200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 59, 85, 87, 100, 103, 174, 207, 219, 235, 250] 0x40008000800800000004000000000000000009000a000000810200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)

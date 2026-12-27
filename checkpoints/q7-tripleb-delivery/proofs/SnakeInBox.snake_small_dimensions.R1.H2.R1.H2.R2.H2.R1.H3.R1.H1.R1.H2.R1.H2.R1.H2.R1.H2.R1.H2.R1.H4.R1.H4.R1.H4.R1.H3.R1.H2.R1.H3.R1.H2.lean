import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61b43584b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x17a2b44e88d)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e23bc758af)) (.fork (leaf 0x13e23c4580f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12681c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1dc33837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11e80c)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62744d88b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xf85e925a)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f23646a899)) (.fork (leaf 0x1021c434851) (leaf 0x1388c0))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb0d5a2b2)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e2644b893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x129822)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e63ac71863)) (.fork (leaf 0x14624c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd0d9a244)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xde19c17827)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15687c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x105603262)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1b43584d) (leaf 0x13683c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17e2dc578a7)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16626c49883) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe35bf37c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x120810)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xba1540e815)) (.fork (leaf 0x1ba2744d895) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xff5f725e)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x125643274))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0xb8d6a236)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b22644b889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf05d9256)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15a2744688b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd7da8248)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x63e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x133836)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(finish h)⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xd618c2582b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1722dc4c897)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1a224446889) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xe0dba24c)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x11f80e)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1322240c809)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfbdf025c)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61ec39833) (leaf 0x12163b272))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb4d62234)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12a8a4)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19226444809) (leaf 0x141852))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd45a1246)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x10960b264)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc35867) (leaf 0x13783e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3946a8c5)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2744c895) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe65c5250)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2022043f861) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x121892)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ba2744681d) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1025fd3f8)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ea1d432835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbdd742e6)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5602c)) (.fork (leaf 0x13e2744d893) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf45e1258)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdbdb024a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xee1cc2b853)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x10de14426)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea35462855)) (.fork (leaf 0xde1ac2582b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1be33c4f88f)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de3ac5786f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdfdb824c)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc357f2fc)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12620c09803)) (.fork (leaf 0x17627c4d88b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12e8ac)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1e61d439853) (leaf 0x11f637270))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb2d5e2ba)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xea5cd252)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea39462865)) (.fork (leaf 0x13224444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd259d338)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622bc1882f)) (.fork (leaf 0x1be27c4b88f) (leaf 0x15787e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21bc3384f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1722dc5a8b3)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2644a893) (leaf 0x14785e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe45c1380)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xcad8e240)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ba2844e895) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x130830)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1d432835) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbbd702de)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x85)) (.fork (leaf 0x1722844c889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf25dd256)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2744888d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd9dac248)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xde1ac2784b)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10ce12422)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 7 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ba36c4e89b)) (leaf 0x15a2a452825))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x12e25449883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xc758723e)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2844e89b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12f82e)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb6d66234)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x10ea1b)) (.fork (leaf 0x10d197) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xee5d53a8)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd5da4346)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xba15426845)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2b9))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10a60d264)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c23646b859)) (.fork (leaf 0xde19c2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be36c6b8d3)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2744a815) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe75c7250)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e6394718c3)) (.fork (leaf 0x2022043c861) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xced96242)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xf616c1d81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1558fa))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1035ff3fc)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3546689d)) (.fork (leaf 0xee1cc33857) (leaf 0x13c848))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbfd782ee)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x73066)) (.fork (leaf 0x13e2744d81b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12d82a)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xdcdb224a)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023c440871)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1348b8)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61bc35863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da3345688d)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe3bc758af)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdf5b724c)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xee19c2b837) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc2d7e23c)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b62744d81b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf95eb25a)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11e635270))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb1d5c2b6)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe95cb252)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3b472865)) (.fork (leaf 0x18628c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd1d9c244)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7e0ec1782b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x105e04406)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21bc35867) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3ac568ab)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13a2644a893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe3dc037e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1101df)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xc9d8c240)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xea1541a815)) (.fork (leaf 0x17a2744d81d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd619431823) (leaf 0xffdf83ee)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21d432835) (leaf 0x125e44274))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb9d6c236)) (leaf 0x1da2f4568ab))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023fc60881)) (.fork (leaf 0x1722644a889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf15db256)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd8daa248)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xa213c2684b)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x10c611266)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee35c5b897)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1a228448889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12781e)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc658523e)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x19222424809)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x151872))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfc5f13e0)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61cc31833) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb5d64234)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16e27c4b817) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xed5d3254)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d638c5586b)) (.fork (leaf 0x11e23445883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd55a3246)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2b5))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x109e0c264)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b235c6a899)) (.fork (leaf 0xde1ac2782f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ba36c6a8d3)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe6dc6250)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d6394718c3)) (.fork (leaf 0x2022043e879) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xcdd94242)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x102dfe3fa)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21dc33857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11d88a)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x6704e)) (.fork (leaf 0x17627c4e89b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf55e3258)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15e2444788b) (leaf 0x145683504))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x20238440861)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x10e615428)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17a2d44e895)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a224447889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe05b924c)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc4581300)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x18620c21803)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xfb5ef25c)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e61ec39863) (leaf 0x139842))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x11a804)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xeb5cf252)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19224444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x123816)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1328b4)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 16 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde1ac3384f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc5b8b3)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1288a0)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023846f8a1)) (.fork (leaf 0x2022043f87d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xcbd9031e)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee15c1b817)) (.fork (leaf 0x1ba2844e81d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x101dfc260)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1942a835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbcd722e2)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x87)) (.fork (leaf 0x1b22e44c889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12c8a8)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12589a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb215c2a853)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x10d613424)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1b435865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17a2d4568a5)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e638c698b3)) (.fork (leaf 0x1a625449883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61cc3585b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xc7d8830e)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xde13c1780f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfedf625e)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xea1cc32855) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb7d68236)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1422644b889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12b826)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2444688b) (leaf 0x142854))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x124818)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xea1942a845)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x2bd))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10ae0e264)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c23646a899)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3ac728e3)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x10e195) (leaf 0x149862))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe7dc8250)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14622c41803) (leaf 0x140850))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x122814)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x14227c1081f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x131832)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3746a89d)) (.fork (leaf 0xee1cc2b837) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc0d7a2f2)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62744d893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf75e725a)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685508))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xdd5b324a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023f44087d)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x110619268)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d61b43582b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ba3344e88d)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e2bc4788b) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdedb624c)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11e88c)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf8dea25a)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f23646a859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11de34270))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb155b2b4)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2644b893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1298a2)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da39471865)) (.fork (leaf 0x18624c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd159b244)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x105e04262)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfa1b43284d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1622bc568ab)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe3dc024e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x10d1df)) (.fork (leaf 0xf61ac2d83b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x120890)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13a2540e815)) (.fork (leaf 0x13a26c4681d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd619431843) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23746d89d)) (.fork (leaf 0xf21d432855) (leaf 0x125643484))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb956b236)) (leaf 0x17a2b4558a5))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422644a889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf0dda256)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2744688b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd85a9248)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee19c2b847)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1338b6)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61ac3182b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x17e2dc4f897)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3d479873)) (.fork (leaf 0x16228448889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe0dba372)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be36c6785f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x11f88e)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x15222414809)) (.fork (leaf 0x1b62ec4d893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xfbdf03de)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61cc31853) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb5563234)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xecdd2254)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1922a444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd4da2246)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2b3))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x10960b414)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1378be))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1be35c678c7)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x148860))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe65c5388)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x2022043f841) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xcd593242)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x102dfe260)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21dc39857) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x5b036)) (.fork (leaf 0x13e2744d88b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf4de2258)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e2444788b) (leaf 0x145683286))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdbdb035e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1b235c2c857)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x10e615266)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61bc3584b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de33c5788f)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14224447889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdfdb836e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021e43a859) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc3d802fe)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x14620c11803)) (.fork (leaf 0x1b627c4d88b) (leaf 0x150870))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xfadee25c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb355f2bc)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xeadce252)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ca31452865)) (.fork (leaf 0x15224444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd2d9e33a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x720dc1a833)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x107607262)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1bc35867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc5a8b3)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2744a893) (leaf 0x1478de))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x128820)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023846f8d1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13666527e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xcb58f240)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2844e88d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1308b0)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d42a835) (leaf 0x13b846))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbc5712e0)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x7)) (.fork (leaf 0x1b22844c889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12c828)) (leaf 0x19a31461845)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12581a)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1a233c2884f)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x10d613266)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 7 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be3646b857)) (.fork (leaf 0xe21b435865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1be36c4f89b)) (leaf 0x3483905a0a814a28842024))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13625449883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xe2dbe24e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xc758730c)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1422744d81d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d439865) (leaf 0x13a844))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11b806)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x110a1f)) (.fork (leaf 0x13225c4a889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xeedd63aa)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13a2444688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd65a5348)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xda19426845)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2bb))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x10a60d418)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 17 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1f23646b859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3cc6b8d3)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe75c738c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e6394718a3)) (.fork (leaf 0x12622c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcf597242)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1422741081d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd219422825) (leaf 0x103e003fe)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3546685d)) (.fork (leaf 0xee1cc33837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc05792f0)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x2102202402803004)) (.fork (leaf 0x1762744d893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12d8aa)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1da394668ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x146685286))) (.fork (.fork (leaf 0xba15422815) (leaf 0xdcdb2362)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023e440879)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x10fe18268)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 20 1 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x17e2bc4f88f)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de3ac678af)) (.fork (leaf 0x15e27c4780f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdf5b736c)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc357f23c)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x11620c05803)) (.fork (leaf 0x1b627c4d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12e82c)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb255d2b8)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe9dcc252)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1da39462865)) (.fork (leaf 0x10ea1b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd1d9c336)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x106605262)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be35c4b857)) (.fork (leaf 0xe21bc3584f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3ac578ab)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2644a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe45c124e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xca58d240)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2844e895) (leaf 0x153876))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1005f93f0)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1d432855) (leaf 0x126645274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xba56d236)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x5)) (.fork (leaf 0x1b22644a889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf1ddc256)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15a2744888d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd95ab248)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xbe16c2784b)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x10ce12266)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 7 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ac2582b) (leaf 0x114621440))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x14227c4e89b)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1a22c448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12789e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xc6d8623e)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1422744d895) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfcdf225c)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61cc29833) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb6565234)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xeddd4254)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13623445883) (leaf 0x13e675282))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd5da4246)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2b7))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x109e0c416)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe6dc638a)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d6394718a3)) (.fork (leaf 0x2022043e861) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xce595242)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15587a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1035ff260)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbf57723a)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x6a054)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf5de4258)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15e27c4888f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdc5b1360)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd219c32863)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x134838)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61ec35863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ba3544e895)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14224446889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xe05b9370)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1ec3983b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc4d82302)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x12222408809)) (.fork (leaf 0x17627c4d81b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xfb5ef3dc)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61ec39853) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb4561234)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12a824)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de3b47586b)) (.fork (leaf 0x15226444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe214427811) (leaf 0x123896)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1be27c4781f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x108e0a264)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1ac3382f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ba354668c5)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe5dc4250)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x202384688a1)) (.fork (leaf 0x2022043f879) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x121812)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x4207c0e81b)) (.fork (leaf 0x13a2544681d) (leaf 0x154878))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1025fd260)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ea1d432855) (leaf 0x128649276))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x4f01e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf3de0258)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2744680d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xdb5af24a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xbe16c2b853)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x10de14266)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee3646b857)) (.fork (leaf 0xda1ac3284d) (leaf 0x115623444))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da394568a5)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e638c69873)) (.fork (leaf 0x13625c49883) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe35bf24e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf61cc3583b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xc8589310)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2744d895) (leaf 0x152874))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xfedf63ea)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xea1cc32835) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb8569236)) (leaf 0x17a2c4568ab))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722644b889) (leaf 0x14c868))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12b8a6)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2444688b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb615429843) (leaf 0x124898)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4e899) (leaf 0x2bf))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10ae0e41a)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc2782f) (leaf 0x138840))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc728e3)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x10f195) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe7dc838e)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e63ac718a3)) (.fork (leaf 0x18622c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x122894)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xea1941a825)) (.fork (leaf 0x14227c4d897) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1318b2)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1dc33857) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc157b2f4)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2402803004003004)) (.fork (leaf 0x1762744d88b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf7de825a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdd5b3364)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023fc4087f)) (leaf 0x1101a1)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x110619430)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ce45b44f9d9e722d9a7cdcf3916c93e6679c8b629f2f3ce45b04f2b9e562d327cacf2b16953e4e7958b489f233cac5a34f8f9e562d127c6cf4f16793e2e79b8ae69f133cdc5724f879e6e2b8a7c2cf3715c13e0e7a18ac49e7b3cf455a4f819e7a2aca79fcf3f154d3cce79f8aa49e932a5c7a48f3315113dfe7a48a849efb25a43bc4f7b92d2186a7bcc96d0aad3dde4b4853a9eeb24f429b86dc9ee725bc04b8f71871203fa7b7c7f7111221427b6c6a914161a9a7b5c2ed1e093da64ba842d1ecf098c1564f658d5a185433b4f638bda17bc4c24f61820625ba7afcc4d1e26313a7aec7d90fba26127adc96f12ea012415a8e1702053d664b780ff1c1a04127abc8bd117e3c1a7aac9710cf21e5433b4f5392e219dc50086749ea32af455f8f2f8a7202144bb4f298aaa026c4b94f2b96823c445a14f3996ba2d7c79ac62712e605044bc4f3196f22dec796c64312e13cee5b58f1916d93d365968b2b13762c027a3cb1501ce2c5a7a7cf4f164e2c5458b8f411e9e3d1479b8b271e8e2b5c5738af91e9e3cdc7a18b271e8e2ca45868b0f16022bd45728f4d15a93d0657589b715d93d1e58b8b15159a26ac5674f4f9e9e3d1c79b8ae91e8a2b6c7a08acb1e7a2aec79d8f2d1e623cd479c8f2b1e52377c6ee8a4a9e533ca452c4f2b9e56299a79ccf3914e13cd679a8a7e9e633cc45474f2d9e5a2a7a79dcf3b15593d1e79b8f451e863cf479f8afd15fe2bac5768ae715ae2b645668acf158e2ad45538f471e663cbc5438a89150629dc7478a749e8f2a5c5488a9301da3d1a7a7cf371e8a3d0c5888b1316023d2c57c8ae715b23d365628abd13462afa7a5cb0115d626cc5764f499e9229cc7868a749e933cbc53b4f478b8625ba79bcadd1e2e2b7a7a2cf431e822b227a1cf431e8a3cdc7998f2f15322a6c5498a8715122a0c53b8e8d14e93d1679f8aa89e873cf455b4f419e823cfc79d8aaa9e833cf455c4f3f95423c545514f3d955e3c3c5584f3b9e5a3cdc54e4f2d9e623cb45464f319e6a3cc453e4f359e723cd45374f399e723cec6ee8ddb14913cee7948a569e733cac5324f379e5a3ccc5454f2d9e623cb453d4f319e6a3cc45364f359e6a3cdc6ed8dd9148d3cde7948a549e6b3cac5314f339e5a3cbc53c4f2d9e623cb45354f319e623ccc6ec8dd714893cce7948a529e633cac5304f2f9e5a29a47978f311baa374c5204f319e52293a797cf2b14b93cb67968f2f1bae37545214f2f9e522942796ca5f1e5725ac52d4f2992ce2932793c00913fe002a792c00913fa002a791c00913f6002a790c00913f2002a78fc00913ea002a78ec00913ae002a78dc005132a001a78cc0051326001a78bc0051322001a78ac005131e001a789c001131a000a788c0011316000a787c0011312000a786c001130e000a785c96d12d22602784c96b12ce25fa783c96912da25f2782c96712d625ea781c00b12ca0022780c96100153bfe4ae800a9dfb25540054efb92a6002a77cc95100153bde457800a9deb22b40054ef39156002a778c8a900153bbe3c580069ddb1e240034eeb8f0e001a774c785000d3b9e3c180069dcb1d7c0014ee38eba000a770c75b00053b7e3ac80029dbb1d5c0014edb8ea6002a76cc75100153b5e3a7800a9dab1d340054ed38c6e001a768c635000d3b3e31980069d9b18c40034ecb8c5e001a764c62d000d3b1e31580069d8b18a40034ec38c0e000a760c60500053afe30180029d7b18040014ebb8ada001a75cc56b000d3ade2b480069d6b159c0034eb38aca001a758c563000d3abe2b080069d5b157c0034eab8aba001a754c55b000d3a9e29080029d4b147c0014ea38a3a000a750c51b00053a7e28c80029d3b145c0034e9b8a2a001a74cc513000d3a5e28880069d2b143c0034e938a1a001a748c50b000d3a3e26b80029d1b13540014e8b800e134c0024e89800e13440024e87800e133c0024e85800e13340024e83800e132c0024e81800e13240024e7f800613140004e7d8006130c0004e7b800613040004e79800612fc0004e77800612f40004e75800612ec0004e73801212e40054e71801212dc0054e6f801212d40054e6d801212cc0054e6b801212c40054e69801212bc0054e67801212b40054e6589520022731c4a70011398624580089cbf11040044e5d8726002272dc26d0009396613580049caf09a40024e5584ce0012729c2370001394611a80009c9f08cc0004e4d84620002725c22f0001392611680009c8f053c0024e45829a0012721c14b000939060a480049c7f051c0024e3d828a001271dc143000938e609280009c6f048c0004e3582420002719c0af000938c605680049c5f02ac0024e2d81520012715c0a7000938a605280049c4f028c0024e2581420012711c09f0009388604e80049c3f01b40004e1d80d6000270dc0690001386603380009c2f018c0024e1580c20012709c05f0009384602e80049c1f016c0024e0d80b20012705c0570009382601980009c0f00c40004e05805e0002701c02d0001380601580009bff00a40004dfd804e00026fdc025000137e60028023000d37de0028021000d37d6002801f000d37ce002801d000d37c6002801b000d37be0028019000d37b60008017000537ae0008015000537a600080130005379e000801100053796000800f0005378e000800d0005) (ReplayFast.packedGroup 6 0x110a82fc9710d061a34339505b9b3e11bc6d050498f92282c3e3501f9b5e3c8c6d850518ffe1d8c3b0505d8d42197c34f502f806e3cbc817896f1e52417482889711c2a00ec6ff8e011bf637f4437901f204e1ccc0fc817312e61d1c8248ff512f141264b788910a0a4112828cdfd1bf638046ff8037007638444b8902b1c2a41447fa8978a0bb40bc4b7905d209240bc4b7905b201625c282ec97506fe415a822d04512dd416e6fd8e151c0241344ba831d056610b44bc50599d8a3b1c337505790de15dc44b8854a0ab25bc34386852089414e4ba831d056610b44bc5051a09a402a827c86f2075402e479864120154136251886f2075410e4b785052085412e36a86d31e0d4126817896f209225d44378577112e0dfc42a50058ffa4012824d02f12de3ca401b8f2f12e200ec6ff8dfd113e21bc80a8577204e1ccc0fc81fb02e625cc3a385050ba1411e3e788f70f3541162e88a170ba5410e4b7873f0aea174277cc973207a1bb477c904192962612800c6d10d9e3c1a80fc7210aea16d2817d02f1c2a38046fd89a91fea25e2804c57d0b6940be817897111e6190448388da9d7f3afc75e86f6a05f38547008dfb205e3cbc804901f1c2237f46fd80991e1a378c4d49001134e25cc31284a310de404c78387ff10b63c344b98971007200ec47986251e0e25c43cc879b1dc21eb47ff50019ec2128c437903aa05f26a47fa8978a01b25c43cd900d0f5a1ebc33186670d453fa63128f06a01338547008dfb201226a47fa8978a013407c6fe803b013240247978971007238047868de3012e25cc7f480f510de085c112862512f223cc8098f070f321e6c3b48ee1205e1eb47ffc64111c53fa601b8f2f12e2384401d8dff1bf637f44d4902b90de40ac3908fe8a00b1fec783501f81323cbc7008dfb012e26a480f84a3207e40ca80fd01f1bfa37ec6ff8037007638444b88f2f1352380401c886f2056088404b89730e8a0264786903311e64014437897312e23ffc39487330e6207e40bf86f70dda252c77c90310f353ffe43789710b6a21343cd87ad0f5e3ff2802cdfb1c02026404b89a91bfa37fc01b803b1c2225c4797901f10de40ac8198225042e40244b98dfd1bf637fc01b803b1c2225c4797803910de40ac3a288f3200a1ca4399873103f205fc37b86ed12963be4818879aa00b38046ff803912e23c344b98dfd1bf600dc01d8e111e5e21bc815874511e6378c2d99021202625e4479886f12e6400c3cc879b205e3c1c367860b200a1bda81fc03910de25cc4b88e11007637ec6fe903b02061d14110903f1ffe1e6c80086630cce3db281fd03d007200dc4378971007616cc75b88f3200f1e6c8039020a07b25cc37b8a2d0ddd40ee2bb90399122215281bc73302fa07e2766ceb71d9a3c2a81ac69f14461a827fecffd0d3d40ce7b48978a0631f343e78984a05f1d9c3ff876b12ee216c1cb82d506b60d941ae82fd07860f1420d83e5130540b6785876f0f2d40ae0fd8f6120531ccc813c5b5142e16ca812c7331fa9408e4b890210c1e18547838f0b0ec61e62810c9710ce2288c337501f806e3cbc4b8803b202940767608f069ddb3ae47e68f0b1dda1e5a80dc9451292261280cc3c713ba0f2280bc7c112e940563908fe8a00f3b347e64efb943e400a7e1cfc312ed400e3088f070ed21e62804cdfd1bf602646ff89711c2a38040ce81910262025c4b9900912f23fb40fc820101ea3fd4801803912e2380401d8f2f12f237ec70a8ff51ff221bc3128def1e1a378c24f90131e0e1ffc42d8853111e23cc806500992e238547008dfb201203d477d9007012e25cc804874501ea25c40988191033a026401c8e15007637fc7008dfb1bfa3fb40fc84a312f23fd4437900111e61e6a77dc8f30c8225e48058ff4a01b188c4b887990f361f343e78fcd201a1ca43988ee10b3226144a3870d12523bec2b7501390021b442be8522a0230f6c4f183dca01f1fdc444885aa01b25c4338867d0cdd402e48388da9fff19943358f6ca00340047ff5009826206440ce8dff1bfa3fb41005007826206440ce8dff1bfa3fb47f750059d6e3f32801c8f30c82241c46d50018f5a40027ffc9731e1a379442a885b0afa1ffc78386cf0c763ffa800c9731e1a37947fe869f0f5e215442d857d0ffe3c1c3678fff8dda245c3044ffd8c76288c35087af10aa216c2be8ffb8ffe3c1a7fcc4a31fef23cc320890711b53fd64ba8ff313c20ac27f9c2b512e93fc6791848c9fdf08841004fed92e21c843258fe69fd71d9c3cc4fe990de160c2da4fe792e213b447986709fcb09dc1388f049fc70f0c1e58e4507ce3c227dfc2811f7d3f864b9894d0dd93f7e78886c50c1e18227eec6c51fb724f44914fd9841205f40fe4fd79e22183c32386089fab05cc1004fd3840227440fd4fd1866a0cc47844fcf926e23f44af4fcd8fa21f2c7854fcb89d61f443ce4fc9873211627e3c883111626127e0c8311f813f16433885f13093f0e7da88111f8320d47854fbf84f63c127dec10d021e3c227ddc2f305e23c127dcc9730392270c0e24fb78f8a25d27dac977101a3bb44084fb385c60b7c7824fb185760b047844faf9ba237827afcf5f18b13eb67af8c569f573d7c62a4fa99ebe314a7d3cf5f18a13cee79d8b769f4b3cec5ba4fa39e762dca7d0cf3b16e13e7e79d8b6e9e73)) (q (ReplayFast.packedGroup 6 0x25cc3a0803710de00ec84e90830b3e224475e90aaa10700dc4b88dfd1bf6380401d8e150072408c708909520f225e47fa88f310de420c2ef85770b7542be2d385dca15b177c75e85baa1573f343cd50a9856225d26ffcdfb2046380470a8dff1fea25e2853cbaf178539965fb81d517f137fe01b803b1bfa37ec7089095204641e401c886f1bfe25c480188f31cca190476550a591222172851c2630571428650485daa13f1d9c409509d90de399283cc10712dd3afe75f8972a0e320544bb4f799dbe3c1a732c5770f3616dc2ef8fcc9dbf3b7c3cc5023a12a25c401c8e11007637ec6fe8f0d204625cc7328f7920f623cc845907111e61d0483d850520760dfc1c1907910de15343cc8f071dba241c80b507192ea0dfc437857710a93de64b9862312e21ab44b78e9f02120e243a289750c823db281bc57d10022162845c9710d5a18ec30586749ccb408c4b880390076399483d908b12ea0dfc437857710a9422e4b9874120760e0c83c886f0a8e23cc8414e6592e223cc8118dff1c2237f46fd8037007642544b9896f02121d14732803912e23c341c48383071e25d44378799208e1e6c3e68fcd203a422c75685431d563aa42d987290e661cc481b81f9208205fc37a86251e0e3b843ff8920a1173c346fe8dff006e00ec01c897112ea21bc3cd87cd208e25cc6f1902521161ca43998731208207e40bf86f30e1a26144858f78a11725d43cc89731d9a40f484586251e0e3b744839016a083251c82050258a4a404a766ceb71d6616ca80ec86f20393de64b190310f35410e2bb90429d3f25bc1108108a08741ec1bf886f10a9408e84a8e111bf637f4811897520aa41ec1bf886f0aee2152843c9710d0e1a4433950979b163c846c650239bfa37fc4b89003212a00e4708803b1bf63c3481189711e2a415484b897111e625c483d85050e7e15d475e863d1d9621bc841509791e641ec81d8f2f12e240841c189ef10de425c3cc8977210e3a1c30a861920863a7c126908902e611b47bb8305034e14f418b81b5098e15647bc508790de421c841502392e237fc6fe90231d9a1ccc80390249d9b37f46fd8e11212a415401b803b10de409a801c7210e66401c812503b90de40ea843d07b1d52421c07e90889d7b3aa475885dca00f273c0fc505592de086c084502392e200dc01d9014a05333fc19b8d00a0db04244b750959c0241bc70a8dfb212a3fd44bc502f9e16384e3b78814a12b42547098dff1bfa00dc01d902f12e200e470a8f151e1a41b46fe8dff007225c401b803b212a23cc814506d91e621bc3cd87cd12e2411c4b9906d21121d1484990230e521ccc39881f902fe3be43118fcd1d6642643795023a12625cc83690890e8a25e44b8908f10de1e648109023026241544bb879b200e40f475e8f350c463f3475885250b6e400c783876b08da0e5c83083c3078a10741f28ecd044a085c4c1832f20e20c6418d83f907a9426e3a087451ec142664a3894b2061425e3cc89710a6614b47f5876f20aa3c2c78386ad0c7619d2766c57712dd401e7599006a0ab1e6429990549e5325bc4d38102a05341b48499089134e25bc2828891043e411282ac52d1fd61dbc783860b1e15408e4378531204541b643789710e4218f4765906ca12b38048378e151bf642544b888f31bfa37ec6ff8037007638444b8906f205621bc82a902912e61d147948dff1c2237f46fd803700763c3401c906f20aa21bc3cc8971205640a44b987451bc6026476687290e661cc40fc817f20261e6c82387cd1df218947838ee1120e3ffa766cdfd1bf637fc01b803b1c2225c4837902b01ee3b32794c96f1e5214144489044a12b3fd44bc509381323ca44b7509199b633aa847c641120e236a814c9a7036e25bc81481f8a11b34cc78f8d349d9b37f46fd8dff006e00ec708803912e241bc815896f134e3c3478a809912e6089c43787991bc616cc81090130f361f2c766903d0c4a3c1c77086411d47241c47150859b56421282ac037007640544b8507792de0884081507d8dee25ca80ec58310a941be70a8e011bf641bc83d901d12e241f4826831d20ee25e283ed00b20fa415a80fd01f1b69421680f8db2a0d741ac4bb507b913e0e2c4ba501d92e223cc80e507f8aee16da80ed06f1bfe37f480e873f0e96422280ec971203a19048378f2901f241fc83d803b1e1a41e48428975204219cc82a837f0aee216446e8ea31dc940768378f2901f237f46ff90871bf6380470a8979063a41da772cee52039410e82190790e964222845c9710cfe1a2c33950238a56408a75ec1311d7a40f40b981b308da069a844c1fb139a07da843d04320f21d043a5897302e607da83dc5a10b5241ec50385d8a10325c43909080a10b167c2d385d6a1073f343cd50818c963b2e4b886731d9619c2829c64b11bd41ee2d085a90bad416682c8970a0ff41bc4b8907f20de41ec70a8e011bf64134829507fa016415c83ec37f12e941ee83780f91e5225c401b803b1bfe37f480a886f204e1ccc0fd874b20f225d41bf9056a0f3227c2829044a0ef25d421682b2a0eb15c429150738942415a838c7991fd61dac4bb846d060941be4d4896ea0db160c2db879b1d623f32835c30713ba0c22834c9710d5a182c33c50678d5e1a9a832c6af0d662612830cf2120c1418e6af83eb1ac1418620d83e3084a) (ReplayFast.packedGroup 6 0x45b28bacd811b0610ec4bc5173835226fc0d65171886e10a44c1516f997a0b0c65f516d9e1e0b8c884516b97ee1c045fc516999fe20dc680516797ee1c1c5fc516590de214a8b1cf591e1145861438852a2bf3c6c784515d986644ac618515b980a301c5fb8bf917d6274c5f15159997a1f4c65f5157a12602548aac6ed12e5454e4698922a2a33c4c16b90fca29f10c44bc514d84c60f7a8a5c97705aa0d8c18550f99f9a43e47855149827a1cec4b95147926e24c44c25145a08226144988924a28725d4139838521ad450648388d6a27f241c4ba513d849611b41e1513b906620bc4c25139848e0f9c1e35137849611741e15135890a445a899c9250fce25da898c973039a071a897c4e50f3144b6323864d1e0d44ae10f822712e61d1c4b74f8d831a062c7824f478aa617427a5c2b312e93cde32d865d1e0d3d161d0841f07853d0e1ec8978a1a710e48694f4f9e1a13627c4c6570ca23c1a7c5c7ed0fd23c1a795c96f1ec226a40844f3986660cbc4c14f3b997a0b4c65f4f4990aa28d44285127a24e3d2479d8f391f2a2d6c7958f8b1f123d3c7a18f451e6e2cf45958b3f15d63d2c7a38aed165a165c55f4f47958a2b647a38aed15d62cb45958acd159e03942df896e9e8f2b9c56a8ae515f62c347a38b229f133e2457a8f8d1e9a2c227c5cf8d1e9a3e2c5868b251e9e2cfa7a4cf311709449e5c38b969e7f3cc45c14f959f2a3cfc79e8b25224e3e2c5874f3f96763cf458f8b15162e2ce459689bd16553cf68938b0b16123d2c894cf8715e1449e7c38f8915ed3e1e7c3912722523cf479f91251e9144a67a88ac2a24f44345695125a24a25bc54985071521449654890331525448e61f8f1d1881448663c8f1b18f5447e88f896f1a560e3c694511f9a5241ec695511d9aee23d46bc4f839b823c946e1511b9b923c9c6e54f8b9f122bec7c5910d1e8a2b5a7c4cf8922363d447c1511ba21a2b5288ccc6d12f209946355117837e25ca88acffb10a1444e1cb8fe2a2232fdc0f28bf8a21f40047fd8920a21b2b348498acea2172cac59685f50be63c2a884c07b00dd441e43784e30f31441649389290ffe4002881c4ed10de1e62880c86f09da1e6287fc93b0d82249a87ec25b050a08e287dc4e70cf143e63b787a0a1ef21dc43a8984a1eb3c4c13c8241047143ce29886dca1e315cc27084d8a1df1fcc2968522a1db1a8c7638e9d1e1543a64bb90e9146e204a875c96f1d5e3ae42e950e9901625da763c69f1d8e1a8a6ffc973090a37fc873c9731ef2023c7844dff92e604e46ff50e599fe3404814884312ed438e4908a37124d3dae1748f6aa1c307244b950df9c6638b40d350dd91b2289c47050db92de163486cc73f0ba1435e4ba8fb11e1201247fa50d58642395419350d384c60f52868c8b5116e3c1a867c67312e143364ba83892197013c15650c992de175485990c78bc23c2a862cfbd1e1200fc07150c38306057c251821b03ed430609e81bea17f05d403750bd87ce0fa478450bb817a030478250b992ea0acc15b899b20f625ba85bc7d70fc23c2a85ac977102228c440950b392de175475585d0a16325e471f8e4707b53af60fc820313aa1c62841c80d12ed427622e83a108b137fe0e781c69ef306fc0e28e3f1dc307447845059907e2114785503f92f20e7c46b4edf834e267c0d5500d84c625d282ec97904b20f9c81bc3df13820f62773c885111e2612819c0550a1225d2811c259067e0c8a6fec5f70bf22612805c52d0b693fee4008ffaa0df25c470a8e011bf641bc8058dfd1bf641bc8118e151c0241344ba84070561402e8058ff512f142563ff88529c2315dc42e4dfd92e223cc6fe8dfb1c2241bc4b8902320f225bc08189a712e6426c83b9093007200ec6f78f0d1bc64254251849f10de40cc3cd8ee7206e223c3d687af20ba188c3128fcd204a3c1c3ff88530b3e403281bcee7204625bc6fe8dfb1c2241bc83c8103134e25cc84a84a3007240cc437909300763c3442d903710aa3b7c2cf8f070c4a40fa7fec57d1002214a82dcd9f1b42416c49f8976a0d31c2438189849dcf37ec7008e150072408c837896f1bfa384483c8103134e424c4b9909b212a3b9c01d907720d225c44b984a310de3c346f189750f321e6c3d687af1ffa41643128fcd204a3c1c7708ffea0d300dc8118dfd1bf63844837907912de040c4d38973213600e470a803b1e2a380478684a31dce21bc42d903720d23de2819cdfb20de380481950959bf641bc4b88e151c02423c7fa89789dcf25e4851c42d214541be4b888f320dd41a64b9862512e218ec4ba90691d9a3f34785879f1dce4122821c8bd11b141be837904320de408c1a7903aa087410c4ba505588da0c0a77cc70d130941be4b7906f071225d2837cf0d007600e48118971211e41bc84584a310de224c42d90371ef141be01c89711e1a37f46fd803b1c2200dc811906f1d3e423c4b781091df237f46fd8e1120de415277cc9730e8a128c4378893208e1e6c42d90370f9a3f3476f8f07200218ec3128f6d0d5e3b343988ef92082284437a4ecd9d9a40f47548eab0b65408e6fd90231c0238544bc8ff5120e37ec7008e15204625e47fa8dfd12e2384484a90790a0a37fc4b98741213a1ab431186410d5542766fe8dfb1c22425481190791c0238544bc8ff50a0a00e44b888f31bfe))) (q (q (ReplayFast.packedGroup 6 0x32ca891d123224144965fe8c10a4732ff460b4f8f9f1e2f9a920cbd117cd3e9e5e88bec9f472e345d14f319e622e727d4cb8d1739490e88c9243198544668ae9119195d45768ae8fa91f463e9c631515da2ba32627d4d23f1f524904614523fa47a48fc609523da47648f45ff523b9f1e48ec5f44f8f9f1e48e45e94f8f9f1e44945e24f8f9f2e3e3c5d84f979e623e5c5cf4f319f3e3cc45c75277a0f62282924cf0f017a01e40c2806ea0eb1ff42958f0f0d8e153c83a50259e1e150c812505b914e1dea7c1c95b114944764ad85fe9f0f25642fe4f939f263e1a886cf931636443488e8b329f3f3e4c7cf8f8316394916922905aa12f425c9245275a48a4922939cd5b1ad149c66ae8d66a4df356c6b3526d9a8a3542935cd451a9d49a668d8f80a4cf33f4687526599f6343a931ccfd1a19498667d8d0ca4bf336c676525d9972333292dccbb1999496665d8ccea4af3e446514f5f983a3d7a92acc1f1ebd494e5fa8c08a4a32fcc604524f97ea302a7cacbcb17b9449e8938bba9f0f2c6c7cf4f939f263e1c5794f9395de2c1a7d7cdb91f5d3e766db8fae9f4b36e46de4f3f9b6e36f2926d24d1749449e9269127174d3e867d08b90a49b493479f8fa51f3a3e4c7ca8b58a49b3e845ca524b9f422e4a7d7cdbb1f5d407e6d6901ea0b7367482d52499b36416a8becd9922f9491e6cb917ca12f35d484b52459ae6425a7bfcd711efd447e6b78f7e9e6735b47994f819a4e3e027a8cd251ea14236691908d223e34b2846d08d1a6d490e6559119a2ba32527c8cc691f213e666338f989f3731947cd512198c23e8a8aecfa722ba448462f911918dd44868908c7ca2bb321c6444f5f985e3d7a7d6cc2d1f593eae6158faaa247309c7d44fa7a4823e9c8918c2522ba30d2891d12318854906607923f97f648f65f2923b979e48e65e09125975a3e3e5cd8f979e622e2a7cfcb3122193cc688e8f311f3e3e5c5a98b2f1f1d3cc67988b7ca23b2c647c1caef16053e165418f84a2372a047c24faf9f5e446c7c18dc6a237446c6e74faf9f5e44747c18dc4a23b446c6e65097a12e362488e8d7ea12f425c6c94f7f9efe361c88e8d7c9eff425c6c84f339e66361488e8d7a9e67425c6c74f819f02447c6984f81a11a34ea7a8cf51223e34ba7a8d08d1a713e467c88f51223231da7a8d12119093e466438c909f333e647c8911918e93e468908c829f33321c6474f9b9f363e6488c8c729f3344846404f9b990e32327d1cfa31f3644646384f9ba24231fa7d1cc8719153d7e7af8fa322ba30f27d1d12318953eb67d68fa322ba30ea7d1d12318913eae7d58fa322ba30e27d1d123188d3ea67d48fa322ba30da7d1d12318893e867d08fa31f262d5c7cd4fa19e622e02886d10d1f423e647c88b54a21b3cc45bf4f859f0a44347a88f811e663dfc892507ba0f60e3c4b7513388be11c423691329ef33de44b950bf9e1e024485f52379e1e14a429152359e4a257a919cf0f00ee01ba918c97908f2453287ecf1321f943ee4b886b121f543be78790eea1e33c34878522f92f22424483900d07bd48b6787809500dd48ae78790bea4533c4c120839b0471489e78f883d1161489678881530276049a793cf2712c5402e2bd900aa0a33c4c82852239e1e41d2809cf0f20253d967b289709fab08247ea5221927622e4491521f864e278c194510981923c3c04982db02f6442290ec32b13520c9290dc5b7141e16f290cc8531436216a90bc1f9138a07f290ac3691e4a108424884a4a4271d24793890b113a258a794cf2920f141268248974a4233c5c058520f87aa25e2906c6f512e5482e3788972a4131bcc4b952078dde25ca902cf1d0ea9480e33c8970a4030c0c4bb51ff9e261d82790cf21121d47f67918956a3f71f044ba51f99e4a12928fbcf170add47d64098976a3e7203c4bb51f19e2608e28f7c81112ed47b63e48974a3d71f0c4ba51e99e22049a8f3c30112ed47961828976a3c70c1c4bb51e1861625da8efcf1f072947761848976a3b73c6431c51d99e1e01ba8ebcf0d0069475678d826ea3a70f5c4bc51d187be25e28e7c3dd12f147361ed8978a3973c640a851c99e42110a8e3cf1500c947167888608a387070c4b951c1838a25ca8dfc1c112e546f678e822aa377071c4b951b9855e25d28dbc67512e146d633b8970a36719c44b851b19e4a257a8d7c2b712e946b61568974a3573c9c4b151a9820225ba8d3c0ff12dd46962eb896ea3473c3c29151a18bb625ba8cfc5d112dd46762ec896ea337174c4b751998baa25ba8cbcf2709553d061f683f1130544a64b8864111e619d28bdc4f112e13e4e7c9917b166a3d345958b2d166e179c4b78b1716362c148948aeb01a62bb279ecaeb0b222bb28bdd17b1e7a2c5c58a8f411e7a2c548bd919722522c1c5778f85221a3d447c08f33224a3dfc540899715053d065808b051e8244a28cbcaeb01762bb28cac1730436080a8c9c8690b06214a8c8c28505163c128c7c979090a25e409f90d2a31b033c0658f04a31725bc114804d01fd46265d486b51755461e1d28f04a30b3c9c24c84aaa30704144b751819e1a140c26c517f907a21044c25125a24a2a5279ecf3d163d416e82d8da4a2fb416c6d1517b9e7a2c827a8cf51158144368868ad0a27f09f4139913f11ad45e64b980970452445a8bbc0d502f6) (ReplayFast.packedGroup 6 0x36fc7d7541b9f424932979d2f312ed50662c3854d2345505e272912f1dd61e6aa0ac42d0831504e2c584fd257d50467e690b71fe9503e8c48b88a81b25e4131940b885a483aa04c04520de475a869d0d312f1501e21e842f11b550161b783751305500e0ac815b11b150061bd835aa7ff21c41b39218a7fb25bc2c3854d23414b4e9ca92d31e114fee4ba8fb71d8e3f329fccf071f124fd29fbd07b111a0caa9fac58b09fa3d3a9f9c259066248729f8c04d00a225bc4488974a7df0d9c1ad4ea19d423a3c78353ed818e031442953eb84c60dfc19553e98b0e162c7835335a66a25da98bc9710d62190498b53e7a3e24eec130897527cb241c8fd4e8d9d1e3a348cf53e3929a24929f0c94d090e0caa9efca0d0b6d4bee4b9854725f54f762f185e513094f6e4b785df0a8e46829ecc9770eee4f5e29b9082a7ab283c83850c992de3c2c27c90c8a7a725d448385051f1243b28d2c96f0bbe151c8d253d1a0de010c8eb53cf885e1062911c54d24454cbe1bf8975120e4cba9e6c8f31ffd4f2e46a8920a79305649e3c22121114f1647a879aa787090c9dd53c192ea241c28291faa77f1e6c7758798a77b13b44b853259e0e3e2430f9324a77709748f8504592de154c8224ec99d921a829dcd0bd20214c7e044931ea76f11cc22d8458a76b17ac2f48984a7671ab431186a8a7631ab43118f6ca6673f3499953af9f9a3c2c3b887a0a6634cc43d053ad85923c229d5c47b08b13d964b886ad0c2a3d945029202a753106c4c1531d84324c729c4c979090a4e229d3c6ad1e154e9635786a2a7471d948ff538984ca4e229d0ceb11d52466a9cfcd551ac54e764bc813707d240429cdcbf70e162fe27f8d31108c63fc29cccce3221b33cc6824f4d8a9a45527c9cf931e9a44329cbcc9b19613dd630a872b1ee94e564bb807f066a41aa9c9ccff068a340298dd31b219d4e4698883caa5ff25d43e892fea71f1214131832113e60cb2992cf5726494e364bc8f4313c2473a9c5cd491aa94e269888f42a70f25bc04b91a6a70b1c3c785538391e625c29c0c07d26ff07648b9537da62a46da9bdcba90d722eaa9bcc48708f224929bbcbcd17a94dd64b986230d4e3b4483e537392f232f479d82a9217a47429b8c9730c46483476886a6a6df117c22c536d8fa24c229b5c38326d341e486a8fbca6cf08840fd5365a25a4cda913c8bd26a53ade75b87052062489c4c2536397ee1c3c5fc53619e6a09949a6505999fe4164680535f9d5e3aa48f7535d919a248a9adcebb1d6647ba9acd2091d9245529abc8f311b13ad68388eb521054d5612f920ea6a71d9c8ff5351842e0894988534f87d63c829a6c97908ea0f947a1534b85120a0c782534983060614782534782f205ec782534592ea47ac5198fb6a68713e48f5508f91e6423a9a0ccdf19c54cfe5d486b717554cf662d824d18b94cee62d877718b94c461f29310a67308341038982a66f182c8e253218df24c82993d32712f14cd63b787a11dde41c2999cf0b21f21dbc998ca050f3d4cbe4ba907b070647ac996c50512dd384e41f8e12a6571ab448386a0a6534714783532784be40da991d32312dd4c96783860d23894c8e11091a6a6431bfc4c24e9399ee342274ece9d1d261aa298fc07123b14c760ac81f6a3db25d47e68f0b0efe47b298dc8e711e2261298cd12d11b14bfe97f8974a62f44a498aca1d219d4c4e48291aaa6230f8c4c1530f8dfa3c2a986c21b12dd4c2e31d863f1e0d4c165ea8beaa5ff4bfc5199304a61313ac981530791e61e6a982c97509f6241c7db530391e64c063cd8a2f0f394bfe4ba84fb120e47aa97ec8f312e14bee37e9208a5c313a43cd92e11d3628342dd52f98a56468a97bc4eb0f363a7486752f589be3d3a817c9730c461bec9064e978f323a5c3d04fc192ee3f0c7e08535205d4bce7e08f0b0ede47d2978c96f0bbe15248d252ef89da23ec3cc52ed884e1062975c87909da4ba629b872b0b694b9e3208970a5cb1c8496a517992e6121409f9178a5c725bc068821b234d4b8674d8e970b6d4b7e05f80c31e094b7623c848712414b6e90783211e6a424c81e52d9a126024c8cf52d78e3a4b5631e8718a55f117495752d392ee092419891e0a5a3057c0b08f6aa51b3f34384928ca59f151c2ef85dca59b138c7a752b192e6073c09a92b0a597194c3278f06a593424c04b919ea58f0e0c05c835aa58b240c35986a2a587086410150eda3f647ac77490eca58319243228f06a57f13947a752bd873a0e6c782522b85da02fc91552bb8caa241c46b529fa31a4a7a95cc5330bbe16e295bc76923fd4ad638e92b38c961c62958c973237626b487052af88de248a94cc27d01864a628c3c3a3230d4ab611f91f0a557097c8f852a98e7a25ca953c24323e14a961d883af1e094a8e0419200a543034494fc38306b54a7632588f311b140de81b8978a457025403b922aa53724e44598922a53300f40ae91d6a52f0eb4941529586ee21ec4bb5293851a0a3c7825291810625da947c8b911763c1a946d0310e063f32945c78123fd4a266848d0b205233cc66e8ce2a50f25dc4329082a50b078c0d14fcf92f20f9423a91d09e4b21b4792872d1f9d4a0e4bc8485027a483a940c9791e1242f409991cca4ff338467a527d99c233c293dccc119a945768ae8caca4f3325c6565121992e)) (q (ReplayFast.packedGroup 6 0xd6aabec0d523b155ee4b7821b01a20e148c155798192033478252ef8eea4bbaabbc96f2306266483c5575a1a24372aadd41f24d55566aac955b130555ce4348856a0db25bc8c1899b20d938867108e25035155c668294851a2642328b0c86522c155be4b7805320ed55b67168e33035155ae7148e2f035155a66fb8def12e6086c7bc55678b7228042dd53a78d624e9aab2c73d0e31558e36586c91e0d55865968b2b023251044b7555f91222142aaec9412361556e65e9551197d556665f8cbd059a555e8ac8974aaab32f44f58cbeaaa70b341688982aaa31f4c1688974aa9f1fbc16c8976aa9b25d444891eb8a0a47aa8cfc96f1122467aaa5c8912a9321a442e5547a8d6034c9e35545a4122884905554392f20fa409c938caa835494428553f92de086c8c155238afa14ac35f9522aa7b3e2446b553b85b225dc3f79192aa7325c427687332365395e72b8f08aa6f069471581aaaa6b25cc5f0916b17d63002a1ec97109da50f2a99d20b14264832a98c89112dd52ee2c294ba9edf3dbc50c900eaa5f216c50c8850a7af24f49eb552d9eae47fa793c7491e4d3b860e78ee0aa57118422c55298d5a188c35355279202241489d55258fea1fe478355238ff215448d1552197ee2fe48b387111309547e172823f04e24eeaa8ec1611bc60a0401e9506aa3711b41249112aa3304440898f411f794ea620e93a8a2b7301c8ad8be117d5545e4ba82751ed13a763cd93bf1d3a3c2aa15c7eb2855545616c847d2139544e3fb888d10a154464ba8f4b13be42a2a87c25b05ae4a9aa86c0cd23ad542e3f5942aaa130eac95555079e0a42ec8eb55058a06540e31f84e11e9d540683d88911eb153fe9cd93631e15460631f9180a9fb21bc27685b6a9f71faca7cc86910a553de31f90f0a9eb25cc24290c0a9e70324a7852919e5e40544329290a9e3024c8ec54ef816602d478254ed86e2260aa75d4831a9553a6131921ca9cf27648f154e58a663c2aa71c979085e483aa70c979085e473aa6fc5950b263c1aa6ec9770492533aa6dc0831e5e4a1aa6cd1a7135e46a2a6bc94d1255535629694d38eda3c1aa68c32713be0c92a67c97723c226848f254cd84923c22a65c87110a550c683d888d286225baa64c097064d531e0248f28a98b012478454c39e2a0cfc78454c18276483a84fc97710ca427aa5fc12d03494ade45c92b6a38725cc8dd89a7238552f62c194bb90de214aa5cc2cf130552de47988e2a96b08440d254afa2561ceca5754b391e61e62a57d4af12e552c64388865240152be04b9116a37b04448de501589da4052828c77d20a13d867b08e23234d52b6a548f5921aa3c22a55c97522b23312777c96f23063ca4045804921793a5e3d08e971dde3c2aa54c96f021a02348c154a78e724e92976c41b25d9529616a80c506fe4fbaa51c3892943025c19050c78bbe431aa4fc86f10a9390e0d28e430351527679a8f42a93714148cc54998222044c4c154978252525609991e8a9270b5c12f92aca923396c78452d78e7e4b5aa47c41f227952367178e290345522e0cd819707854eae22f93aaa91313fc95f548792ee521c8f3544792ee020ca23846d290f27b4900526d88c2480288cc8910b1a2142925c87120f60d1c42d52699e323c2a9ecc977127a4f62922d47d23fd4f564bb93d523e545d68ba9244a83f507c9344f33a2ea3cca846d41f2119446e88d924aa2474cec8914f9ba6763e6a7ccd33b1f31495e99d92569f43446c7d0524da23649327c2d11b26763e1488c515d9f0a446c99d915c9f1f446c7c28f8ea477446c7c2923aa4873e1488d933b24863352798cf8522363cc291fd11b1f0a48fa91ecf85223648f46084f9fa2363e147cf4f93a2363e147c94f95a8363e5293ad17524e9425e8ba90969eff45d47bf511fa2ea447a99ed33d24d949ae99e926a9ea3507c7a84f81a83e34747c05485a67a3502a41d33d1a8552062bd857f1e0d51fe43f91b0a8fb1ddc1268976a8f715ec2bf8f56a8f304f48f4547784363f52a3ac40311ea236aa39c58710022142a38cf051ed6097c190546f8e3e516aa36cf09217a09241e2546b82a6055c782546992ee092c1b182d52401519e4bb8f0728aa1d9c84154658ae6195c966546382be058478254619cca3012a27c97121f6139c358944ea8bf25bc1c491831ec2024c0278f04a8bb50d48ef8982a8b71cfc32a8718a8b309944bc5457a3e628bc8f754558fe21fcc783545392de02e48c1545192e2480ca27ca1f219d41ae4bb82d51fa241aa9ebc86927ad51365fb81e317f1512e19d83411305512613c827f1e09511e4bb808308da479aa22c6cd129a2482a21c209242d510659685e716554e664bb8cdf20524e628dfc973090a04fc8df543f82b208640ff543d8e5646caa1dc21b016e07f27cbcf8522363e5c8c490a6a87321a42c08852a86f22cc4945435857a0afc4c1543391122172a18c97503a2073c86b942f9f62095c8d7542d8eee0bfc7979082a8572194429542989e613747a7542784320802a12d16f1962508e6498c9aa8433314663916f192649e2a0ed01f248e4214a0e5207a40e28a48aa531991e64c62893d07b112246b2a0dd11b170e506c893533d9a7a230469f511b969e04c45a85175a2ea25d44838d829f0b3e14277911aa6774cec99e8976a83f34844408d1ea83b) (q (ReplayFast.packedGroup 6 0x3e169268f84a2bb49348ae5243a49a490ab63c96f07060b5404b921f1eb23f42b62c94d0d822482b61c977127a420ab60ca2b12514f7649693dcaa9715dcaa556bf8aee21bc42e56bda9ea060c4b95269a4d23c22b5dc2d72d7309448f856b7920e3e2447156b5843207dab59c0cf009a475a720c97904c648c4720920ead6325d444890ecac9b21bc7fe964d10a55abe0be82092be15ab64b796ab812e54faa9ec9072a795aa616e87ef12ed5a9e83d93f71c4e395aa6bc7f729ad5a9609f83e09c4f0cac7138320ad4711e42438926a5573dac782929325555a861b182d506b55a7e7fd8f112a1d5a7643c84ed0b695a6e16a82dd10a53f6e3f58fdaad3325bc0299322ad2f39fc73d85052c3d564e45b9592ad2b0604179809324655a4e09783e907915a468b48ceea6ef30148ad916b26ed5a3e4b780531e555a369c990591e2a42f2b45cfcd21f213ac980568988be11e4175817d08b15a1e23681a4ad0b23d446188c107855a0e27e9642ab2313ecac85681a87e26c498e567f8b3e1674a28567d997a32fc79d93aca29f1aa43539033229e46b2b3dc92f126a3f1a8dad203140a46d2b3cd12b0d514bce7428e8925e559de27d86b10d455396a728976aceb1abc3598fc6ace7138478352d78d864b5ab38c07d01c559be4b9821b238238fc88b566d92f2502c216966b9c8247427e1ce4507955396a728fc2ac0f25dc4189606acd3086c88b540ba81625e2994ce771cf618ec30886252651599e71791c0aad3022cab454e392f204fca71566583a607344c15663811641b2b30c8652431597e79a8fd6acbb19044b851c392e6073c09c91c2acb710b446c565992ea46bc4cd8f4aacaf239448088e2acab1b143638f06aca732f485b8cbeaca3185437d86ad23b5593e4ba843900a646b2b26c5811ead53b61bc94ecac9718948e255fb8b1657ea95cd5e107f2237ab00d60114024ae2b24c09707060c82affc8b32bfd493661195dd18414cf699e924d2c8e2e82926d24d176d591e5d48bab13922e62b22ccd319a20b743f78976ac8715fc9665329a51e4ca2b20d2e912e158fe74c8f0aac7b1f4c1648974ac7711c42228926ac731e7450187a0a9970d9ca6552a9a256080c8448173255158de1ad836d06c2260ab1ac25323e158ce4ba8053070a46b2b18c52d234555aeab5956d1c424842b17c8e1144a235ab16c4a302b2080ab15c96f07063d62b14c97921a610e4131962793ee474a803d00703f553e67c594f8aa9f0b64aa794f912ed58969a381f8ac471d9c7c591feac43577c7fd8850ac3f3e2434f561da256086490452b38e7a15d4959561b8aea1c62b0ccd051a0e45a4677927cac2f241c7ff5615841242ec0fc5613ac1241ec4f7952eac230144893560f92e21ab430b91b4a067141c819896eac1b25bc39b85e32341582e04181a4ac130b743f58976ac0f1dcc9ea55f99cf257e2b02c50109fe46b2b01c209018a07e2acbd5e92b2d580629985df0b7541164b78899208957fe3f5924eabfb03449e455fb8fee223442855f9a25a43c2afbcbf703be2fe2afac97723ba26948f055f3a0f6545aaf8c1f9136a07fa927c9392905494e929924f17ee2fe45f78be313a62f82af7d4bb03ed57b616e82d510a157ae43287eb10b957a62db8eb10b69579e104817d04053e466f38ded1ed6096c1bf83209f3741ec448832104b625d2a41c923145a24a2a13c159284d489609692249d6f1c3475b516392de3dac1c190d522c550c64449430a83f507ca414f819f02520a935cf8124d53eae7d58f9aa67b49345dc5483a9064cf299dd4831a9942368468d031a293e667cc933b1f223292af2cf99194152167cc8c9ea11b4234a424f519a323d42accc0d52b315786af08978abc7034c2bc896eabc310ec4868974abbf034c2c8896eabbb1ccc4b855db81a6163c4b755a59bd65692922c8bd24895766104934703f9543e8c88f05230e543aa37c57528dd4b0e2518209018a056496155d786fe41ec1c495cb12dd4f0e14182df278556263f39588aa770baca9d52a392ee11b49514f27920a3c9aa09c63f282557564bc890712ea098c21d920e9c9b393472482f506554a9e1cd825f254d56ce14295b2aa3f0ebca8f549384f60eaca4954f789fa53da95bc7ff256d46062729180aba70e8c16b824321f9515ea2b8976a45b061406a82ed245943d61cd82e904be43d2ae8c433044646127bbcf2f1eed3df6a3e8f7c9f47446c7d155cd8a5a5732ae7c2d506fe098c19455cd8aa2404aae5c8690aee215aae4cdf51bde3f42ac7d58f12e5481e9038972a35325bc83c89b52351571e47993beab8b3ff47ab55c3927a2492ae0c94d124956fe1d583ad1e0956f63618922ab7701448d655b98b0656de39d86cd25c956d61d48978ab670eac9dd55b19a2e3d427eec8bf1fb956be282869eab5b055cad5c05123ad56a610582051305569e7ab8920ab4b4a949dd55a391e613b43cc55a1916624e4494559f8fce24f4acec6c127c5562e3f3958aab374af49e18f04ab33035c7825597a77e3c2aacac0c501c5564e30991c4a8cb13f4a3253d392ea4f043c093d2ab231ac4352558f84363ee2ac6c94323614e468fc9390ab173d5cac453378c3e4cdaac4c93d2b09561e10481a8ab0b1b04a6b5583894254ba74fce9f12dd560626d8f4e9d3f013474f557f870a) (ReplayFast.packedGroup 6 0x214a8cac0b70412465297ac4f525e95916432885ca2bb45747c296452f2b45bc6494f2186da47e2775d2792c8943a606280b72bbe557c4b75791841a0de48fc57718d7a1afc7835223906a515a955d4d912dd56f649e95bcaf174cd47855749a0ca480ab34ca210d454f4e7ab90e2af075e0c4bc89710c8210b44ba95e12e0215f47ab94b6af0f25d44b78505142e2264bc3857127a55e1e2a4919aaf0721a4bc1578f81163c2298dc97120ca4c6abc1d7830fd65e3c4b897870e421cc439495dd080a0fe4205840d080e5784b3497491166234446a89792e2a10b41f583cf079a0f444ba95051eae3c3c29690ef21265e2c0b9817912e64aac91197710a86035c4b79089070644acb6783232a525e447da883f125e43a4bb58eeb1e415e2e0fc97932f1559a64b886412cd15d769a89714af2344ac9d38f0b09f61a8abc7c9712f0e1c840bf8407081a5ba4aee81ff03f225bcbc7912b080a5784bc889750a0a40d479a89792f265d72bc8c407081a101420583f9282a25e2bc9c12d23d15e3e20283f90816103420393cf12f15e3610d80d103ed5e1e4b88641080a0fe420684072f0e5e34bc183832f1e05fc0b980d112e61facadb95fd211244ac9d895052f2622cc4688f5712f25c54bbb852d21de5dc42a183cf079a424c78596cf1f6a13b4bc88f3caf2725c43209668af2304c48d95669abc252da75ec08d2dc7045c19d9210af1f5e34bc1978712e2190420684072f1e0344a8296e31eae3af429682092d395b8e4b886412bc252dabc7d78d2f0e25c420283f92a0a1facbc788b3117a24544bc971520025b8c1e89668af1f25c432095e1296d59a6b348972af1b10141fc840b081a101c4ba941512f15e1e3f59786af17035c9555789925e2492bc3d7872a9625babc3c975081a101c202840b07f250544bc578589ce178490d57838fd6214a959c6cd25655e0636791c58c4a4712bbfc97109da23cc765577d92e21904476960eaef71cec38c554f85d6553abbcd4991e555dde4b886b109ce433abbac89110b13a5674a85b8ab2719443129592aee721a42da57718aa258c2945c76d251550767bf941caedf04c48f4543f82e650fabb6d3931e12432667f833f1a0150866548975193a32c4a1051a5a34a4322bb5cee710b9530e67f8d012726530c82c57698a5a488abb3d60729c95d96244847b12515d8e5fb971d17f15d86446885cab033cdcac08f069d9340cc3514ed19da23b22bafc87928cd5d7606b80d5080a4aaaba5d06f2e955d6e32b96e0aeb3160427185b4a03f08540fd527ba0523372923d24721093e5e2bb888d10b1572e3f1888d2b953cf6238893907855c66b8c8f3d1f2d5916b22927aa4bf591492f5091ac8a42428aecf3d2e3245727c7cf3d2e323e3a91dcf3d2e3248ea798cf3d1e6148fe79e9719247d48f679e971924793e4e79e8f92a14f5c648534f95ae323e52a0dd71928362f2c5ef5723ae46407a842d72321095d5eb228cd6aeab5c645e45753ae322f1aba8d64519b155f604480732af95d3e238845f12453c863598f20ae9b195447588b31d455d2e02091d6ac3f13f4b0f530f8df64c3a921c5830e313e16b8c96451e7a3e1493d972524855076b91909728395d2646093cf12f15d1e7328be0ae8b3c5c85b57439fa225daba0c7eb2535538e24294e2ae7f141485990ecae7b224442a573b83b6260ab9cc505120e1a8ab9bc4f325e948e691c924cae6b23d446c5733a0f622341915731825a5a1a8eed6a90fd64772b97c8eb11662362a4dc96f1122526ab96ce5b1c8e3c2272bce311c2e395a8cbc387232d5cae2758f0aae5342ccb5857278fd6570ab92cca72aaa32a2b91c9791b4e121c6d4515b97e2456ab90cfcd216e25d4216828704c60dfc8d7571f9e6a121c9c6571d83c6077c784571b92ee1f8c43491eeae332ef40bf8bbea8c325cc5f18bef28c15c5e65e87d7197d5c561e589bf078d5c4e08d85faae233b848b9570f80fa45cab86d4eb1aad5c2e7e891e4ae13086cabc81fcae070dccb815707a24a448a924c09505b64922b82c275286a260c21391aeae0700fc15357018b0254128ffc329135a0caab72c3732dc95a062519680a627225498955259e0e54948ff56ffa8aa25da870cee121c13e7e7cf8f3d95d62bb479e80d312dd59a604b9668adfb521465a56fba1ee1e82b7ccef513095bde79781a4adeb3c14b79c09506415bc67d881d928695bbe09781a69f3f3e7c7c99441162d5bb64bb886520e15baeacc837f2d4147ce797808323e553564bb93d529aa42d2b74d5dd0e2657c2b5ad00120965ad44b956e7a8fa092c9eb56e592ee092ca235139848e44e44df83caab8b50e4ae25269867e20fc93456e3890a4de48008972a027424c04b901312e55b8628192ccad8f25bc10d96c6adbb3c241248fe2a9431214a5052cd8b024b32a66d4cd1fa25b7478454a384c61214a5156df866a023490f56dda17a4752b6dc0972d9d54c6aef886f297621740689530adb349346008c14adaf115c22781f8adab241cb178970ada70b5c78256d1a7d2557ab67c32113da0c8ab66ce2f1e115b06b608920ad9714dc8f75137873244dab64cfd127e60c9c0468f089f57385c8d453d7a7ae25da8f0d2011c5a4782b61c9770a6e5b0a926d24d1f55448e92691229f5b49347d65255a49a49527afd24d1ebd))))) (q (q (q (ReplayFast.packedGroup 6 0xae29cfc9791aa6418c9cf586f82ba61bac42d1ad05721f4c998588383c207747844e4192f211e472058818226477ac3fc7df130961f609b94e0aad701f4ab5587b92f211e4a065879946a44bc7c5587788ee465ac3ac4ed2015579e24f80b72bcd598e4b7810d2cc561ce4bc813707d24e32c36c1cf30d961c602582c12a2161be0aa8f04b0db04bc76f529980a24a62c35c37f06b5579e0ac82212bcd52b61c194acb0d330047d658678dfa43ca965d2cb308d60cea429832b0cb3324ba85863ae0e45acba34f8fae8e3e3c8b59706af8b5f1446b58618eea1e62c2fc2832f4561764ba8ca722b23baac2dd67d1e2e594ac2cc3612621615ea328b16a7cf4f9c7825559acfa4e04aac585592ea32a48b79806b0a71cec32a9850a357222c4a7874323555ebebd78f049f5f238446d86571ead58569a39614a65b4cb48cf528fa51e520ab61c8792d853c862348f20ae475c8c7d752878ece4a1ac28c71f2485613e0469078b09b11f47dd8458aeeb21a4bba584b86c25002a64c2eb2991612628290b2b08f140cb2154c987065322911c5352445611687593a128ad610e75a8e9720e13b46768920cb0830a34a789292a14b1634852583f9a0a3d4293dd27b1ea14e6e9cd910aae5325d44b7873f11225ca2c1ec0b92afd60eeaf28cb4b073341c7a85809b012594a9a2c9751f9a47b427d93449f3b285483e4dfd965a37f45954e61a16e1e5a92fcca912ea327492f8cb1192645bcbed54c988fa5322bbac5772ee9397672e8e60b05b25bc059982c9e7f3cfc7ce56f388fa5bcac1bc52d210554d6a9a924ca51722d494558359f263ea2c19ccb530633324baa582fab962c5a898c213226141164b785050e824112c16c09320f160ae67c8d08b053011c85e525fa2425f6cbab9159195249e2ba3cbcd24765c1cba3923cade35bc40eb94349ef337dc0458f78a9cb3a1c74094e4ae772fdc5fc91112e753e66027952d9f623fd2b11ce7f2c454ace39092b29cfb39e473e952ca9f339d4a7c53299cfe1b3c9945225873a05e4912551d9bce3794a8e5255a4aa3e627afcf5f1f31495e92a92569f4b3d7c92b5723ae463e9279fd7231e7d5d46ba8925eb04f5d446745755aea2339a99ed33d2ea93eb660d8facaea72ed4ba95825890e25e2b82d70512e94286850896eaf735ee44bc56eb84e65baa8a7cf6d229d5a9e44696a6ad6b05fcb5a5325acaa4c92c05d80b12ed5bb6b768976a2471facaa5579baf3625c2bced79d12ed4a2e3f2928aa9c7538c4bc52f39d164bcab44c3992d115a0e3299682a5af163496b55f99cea57e2af9c8912be54e6619a848505aa0dfc0478263065956966f395a49f3722347cd551b9bee37cca8d52c382e64b0abe5c7ed2f95564e35e9592a6271d2498956e982fe5ba2b4ac0b32d295aee11d96baa66f18ec99b52b991ea4ae29e1c39b278540468088978a44f1fc491352a785ae4a9a7bdc1311ef549ee93d9398ae5b38ccb96558190ca50caa63c96f021e531a748c24f23e15206a408e912b0142fe03d90beaf5f021cbd7555d90fa557291ed23d224546ee39d86bb0e31445e88b8e25237548e66009238b047231c46293d4b043223442b581f8afa1604783581d911254ba7d3c88d2c89429e8538fa6b037219442d58198672477a708c88d1c21605e43485772ec144368868f50aeaf331cbab577b8caa5dea730ce6113055fdebfb9482a8ff23bc397947eaf43098cbd0581592ea22449e058139f9a5532b4bc7412d2d60467198322b01f2cb408d8b2ab01b5714b6a57e387125f8ab76c76f107e5bb2a7cce7b29f1602e29a884528ad602678c967cafab5f544b75125a24a448aa55d10b22b95366a6c896e9e033bd478085c124ed449684291249d2b3a542da5555aeae5554a5557b9890a25d4aa18f9192de025c1c1848512ea098c7c896f5231a013c14497b91e515a262509688b00f32c4bed5805842e4d1c1015803809a3daabbcd77912dd60064328852ad2f1894b4b57c987065f22bffc89127d257aabfeccff1a025fee19e834313055fe6a3297f7917a4004bb48f56afeb3d5cbf9cf8911ad5fc61f49490afdf30647d657eda8960c8a934c34524d142868d290c721415fae45996d4afd32eccba957e791b628f446b537ba6f653fab7acf6b2de95f961e983cd2e29493e459924eafc70bccbe457e1811a0d1419157df889e0c82b79c2f32de55f7604781caaf9714bcbe557db998a5d5abecc93d0d8e248abebc07d03455f561148f72afa7577ca8552378a8648dabe8cfa9214d5f3e7128e3329a15f364329218a9f315f4a7c57cb8d7e5062a3bc0b728ed475615d91d4af93024c19054f1a31a53c2be3d0a717ad5f16b4288daaf87435477057c18e7e56ba842d0a7248145f667f8d01272649a2799cf3322fa4212bdfcc9d196149a64229268af7b3314bab8ce2af7732f41648cbea8435084bab57b99fe6395c19157b792ea095415d8ff2af6b5d8c78d94feaf6733ccab8524d982a4932bd8d0a717ae2faabd7c07323b152461958e2729215eb604b966eaf5759547ed57a9812e462abd3c07301124762bd2c46913055e8e12d91f0af43389c7d8523fa47e448a9e3c0d1278d5e7e274879aaf3b1dd449c8eb4af371ab430b91b6a4f73394679961924f63412abbc08d2aed5e6632594b6a9b3025ca6c5797a9be) (ReplayFast.packedGroup 6 0x64fabfac2591e85656e12c81391f79427e84f995b12e225e4460908f32b225d4af0826325064d2a84fd0dd11e625c29c7cffb2d7d6566479864111b565764599918a5934b244148320b2b702541a6835132b66574cac89751fee25c2caec979090a0c84cae938f1c2225bc02492e2a71f48b479780951e1e0d341a8995912f212149c798ed064238b43fb9543217a62bc7e8922f055625dc84f92e31f4e162cbfa595d92ea3fdc4b8595b918243744798970b2b3098c4bc5957a35e383c8d6595592de025cb1558d18a4a634290ac20b2429654e47c8933328d65462ef95669ea304bc0d55619ac323d42ca7d94f12e94f7649993dcb29f5e8413191aeb29b578446f594b9f6265264ba8ff3133a46baca3c731236165164bb824b20a946764b785df1d524672ca1d5dd0e4207f2ca0c907296d566e7ab89791e1a566ac74c38531d150766b18d95283964fe4bc91d113864732840c97111e613b4840593dabba50faa1ec971225a23cca1e593b86ca0d7498850d992de13f42c490d8b27325c439084ed236564de4bb824b254564d61438974a87b183ca1e53658c424d92b1ac23b2c6964ce501879cac873cdcb215931843664be9a481f6b25b090c1e2592b9e1642dcbcf4f4991223d22c94c081066a478ac93c07929e548a612f9228b24b25d421c805331fe593ac91d07b06fe2142c90c9710e4218f4a2750e1a1c225caa22d5c1147e5112c8fc25d245164764ba837f1ed14d5e3259356b23737b46f38fbb08fa0c82b37ce811d0642da72ac97520f642e44ce8ff2a99341ec1c18854ac9325bc068838305d625cc10d96492992025c7ac8e552cde3c22c8cc8eb21b9604ec098974afa32e644b88b8723125f42b35d66b241d645e212842b2931582e104846102fa582a767c17d08c2390a769ced31d9e3d4ac8ac839107626129cdcf8f27365c1ac89c6d1283164464ba842d04ba46b2c57c979315e3c22c87c97904c659b27f1cf09048e3f8ac86cf5711e6585ac85d07b11120c9ac84cf2f01064052c3ec9791e1242f4c3e51d787fa475ac83d1c321ad64163f5897704926302c81c96f29de3c140268f2aa6ef3c247d882572cb159961629664a3271fac8c94e2b9c564dda9ebc9770fd64f5a9b4d36912dd613e4b7810d309d640604991d8b1ff27948dc58fd91d61e6287ec3b321f9388e7188e23064d63eea3595aaa9cf25dca7391e4a6ef25dc71994e731f151865ea946117e24ddac7cce331c564792c10c577304163de78393e9257d63d619a808d021a4842c79d0330a0a3da2c78c96f0e8215dcc77c505233d63b6242832cb1d73daca5058e992de3c148c6804f1ec1639e4798970b1cb25d4131837f2c9e024c9a558e386fe63861318e26b1bf25e412f83ab29c563763f58922b1b70d9cc1e58d991da2362b4cc96f070a0344b4c50dba126025c86d557792de0434abb523d97c648f2c6bcf0525265aca805c87920156356382928cb0bb324cc2e58d38a6662b2c68c5452345633e4ba91b913d23fcac66cffb1245632e8c48970b1931b3449058c7ad520b5490c58c5a82e3c2ac61c1311fd94a7e16a929e9c2321bc3fb8e10b183582419894ceb17f3f44a6758bd82f6510ac5dc25512e962e624a849b130562de0cf81932be150ee1048173287562d66f78df11be6450ac59cf3528b2483aa28c4eb28a14bb697682870b06542ac30c8fb30c162c69d68257237162be85e825723a162b643c84ed0b6550461bf804b00a23daca4852eda5da1fac8c9502d825e0fa41e2569d87123da2c4bcf572f314bb632592ed312e5a74976896f04420e1479080b9295240b4b47569d8e425a7427685332822486a816c10f00a610d44bc839704c642f49ce8fcf23a20ae47de847f058e5262a08c87909da1c844b7838500a610d44bc8397311e23d420f8ecb219e504474c902ca26b25cc09f9134b15714b4b4e587f8fb661faab5d86d2ad54bb64bc8397231e4bb2c54c73f25c93c8620e8491041e3c82976d2b312e5625ec4b95db0b1a25bc02997d525d9629e27690cea5db1634976563fac7e5cea976c97925da25cc366896f070a014caed843528f64c8cab790e31c46121cc39905d04c63c2470b82b8ac7f0b1488853ad85a64eb2bb0c7e32ec14bb697687210b0605643258869074210d424f841911ea107cb1f55e787ea0fdca4c4fc39f860f0a976d2ed2bce25ba9dbc12f03be068a976d2ed0fd65982976c2eb02fa127410483a102b20314b1692ed042a088c1bf93b72c6d629682e8fbcb14702d48eb528580fa4a12c50c0511e0948562359214b0bf0ba4c2f4f3ba1224982aaec8f92ab95bc62969566b1070aec1609882a9733b841659664a2232fdc5fc91112ec6076c16594b8b1131c8cc445883b1065bc2c3cd87930855eee2729300a4bf5f6c92f97bb1e765d8cb83589fa9ca5ddcb078f0ab13b1ac48db4ec59d8a46dac4dc93d1f8158feb4e84ed29fa14cc76590cf277e58fa977c87925dd626612b8f08b12f0e5c4bc58958906465aab5cee12ad63c22b52c4852d4939867658e60ad4b098cb52587590f261d2c49c87909da1e62947c939251d586e390961ab12308a44b955c18d9a5702a70c979027e5382c47c15909461062c46c04b2151622643b9888b117047408f8f08ab871b0cae15889926a46c2722ce450345621e7848fb10096)) (q (ReplayFast.packedGroup 6 0x1dc4c994e1b8c96490aaedc04923715cd646083fb2e6962364ba8fb108726234a174e5388e254da8d8c8e90e4a21cc49991b0a07f215451c8852a1b721bc42a5541911a5502c8ad9151a0162a6c5490db0e2e25e41cb839b073a55e4acc86d312de40fcaf08e5321b662a44bc86c307360e74aed959929f625dc0f881e71c36630a729d2bd1ca63c347018ffb2c42449c88c900caa633feca98594b92ea09ccca5563bb04a58ea86dd8a921b625bc06680c9257a25e2b0dc64b2c35436eaed90db28b5394e7298e091e09669e498894512495ca64ba85052e51393e43c8feaaedf4bdc78556a99ff652f2c54d8a903e2576c0f383592d5262a41ac81f12bb6079ca85897731aa630cc848970ad5325bc05b96a90e2621bca5d86c32a161b4c4bb8ffb2ede630ab54d8a906b2576c0f881e729f625dcb5498c3321225c2bb7cf2f2eb13cde22e8fc8ad5325e4c5483592976576ca4f8a392d5241ec43790951ffa3cdc0648e0903ea07c4c28976f1e0a393ca50985312e55dbe8a4976f1fd9668e20f9414a92b04aca4a58a9b15225dccd1896f01a225c4cd380b70e42665c4ba81f103da576c0f3949f10de52ec27694fd202a4254af48ffd1472582477a8f2f2f46630cabc86c3256a3c4476a8f012902228c7c385fb01ca5deca7a8978b34f0344a3e824b048655e443794bb11e63c448978ffab34b107c9e75997b34625bcc5489772a621ffc4008979254e55e47889996b3476354c54897703e2079c4b89909318711b4c6181a4b3431fdcc10599f883e5e0c20c4e91847a3a42b5cc23d2d7162a6c548970a8f311c49bc58a9b15225bc06897d2b15307d40f895db29f6035c06a98a929ee56dc82589731e263c14a3c8978b33b020cb98950ea8f304b4a3c599b92ea3c249d6825721715466a8c83ef07e65262cccd093012e25bc39f858d2659665ec238f06b32b4eb4c674e9b84c625e28ccd0b323323a6c7855355a6aa25e2cc9d30b238966464bb84710496521acc7c979084a0f8cc9f598da7d22152b72d6e512ed662e4bc842d075248c2cc4c2412f453f2623c8fc8b30f37dc6fc897504ea3ec412b842d2cb13ab69068ead22a943ae4b7850521d566160989020a26b086489a5983a68e580ac56d2eb0e5614dc50b98acb3031394c30572b92e25cac9be58778a9620d441658fb818200f4c7d56ff9e5e020cb7f91a2aacb1b34ab24e6b8ffe200489688d89cdb39b4735917130ed47e610691f8aa4b3c1c3c09524b2ff241cb3b537d92e219049d3937cad7f2244b5f597d92ee0d9c83554d984365362cbdd12b0e7607eacbcd3291e0d5c2e721970ab2ef0b644915975851e5d2acb9d093240d58ae4b780932c5565c603a808723b161f64bc8397085e4e744b7905d30fa3ef4cb7c0471e55623e13e988eb2db0e348c2596b8d6a3db2cb4c9750712098cb27534392ea1f449a15017a8b2405a9dcc979072e4ee2cb3c97908f60e64aa1542fa85e3c22c94c97705aa64a2cb0c17f32c1659610493470401658e4968926b2bf0b549f74e8d8aa63a32cb0c455124163be32492bea3fb50ec4e39476a1ff22cc87f5069a0d247f2964c76f0f4559e67ab9356adeb1214b7a5567912257aac99d9330f414b2e9e88f04b263149c2a091a2b08325e41319282b23b098c4bc5935b26a647298ec9731bee37bc0b98dfeafa33e7cbe85719ae3225c2b84c2632e115d0e6fa8def2c121facba194d0a2db5a4c4ed902caef71b34bbd5683abc210b4b1753639cca4d8c4b9530da066141498691a6a13b127c84e58d7a67a2e1c7d05879b0f225dac0bc7e3302d60161029804a75705dc9d558e9b1d225ba9b2ce7b26c963ee6f398fab0df61bcc6b58c18fd6630297bd2f712e1497e92f89749f4f1f8c7d358d58d8651bac9ec721327950f673f943cac8739d4b215929b25225da781cf0331a9436e3908970ad4b10e4b52569dad3a25d2ac0c7e32b01611e3299846b0e361c44ba5223a44625dab61d6c312ed614e35d9852a9cb3a24a7252e3924e28ec4915545aa8a25cac8fc271323d63d603f98f4b2272004c894f9d92e63e7490650fd85e243f2c44c8fd31115576398955ca8ff24dca3f56239cf2588a73ec7ff1cf947ae8f58974a9cf0204a735709890a0c8aafac977048a0cc4afa52f990024be2bd4d7a912dd5f0ebe181caa13f0d6484f8287051a0a3c4ba93492e124b8c28288910b1a436caf589772d063c448b69292ad075a0c9c751ff9fa247fa971d709213e0a1c4ba834d06a20d644b7809725c640cc98e9841202e64c4437858310ba57ac400897725963fec78890bf252564c6a2c8781294225e2c20d09f12de5c24147828d109a610410d8097269225c4adb94f512f1610684f896f051e0a349a4835125266104797970912e248ac80a531da13e0a1c4838974ae13427c147828d26920a1c4ba834d06ae0d441ac89792e12427c14398150aee427c14389750a0a25e4242835906ae0a3c1469349263a0d341a8945932621024208815f02c6518c90796f512e248b479a877f1e5e48ac43784ed2ace409c2ef9943274e59e2c98d459112214149a4993103ee44ac96498eeae1325bc861809704366104c9897092a7e65547978409082225c4aee80d91c5221bc27685b30b6a17cc426996112f23f3478c8f0904b2657acb0d04928b242f4c9f595fa17a) (ReplayFast.packedGroup 6 0x39945f59868b46f68dc4bc5a5d8fd6606abafd75f12ed5ca64b7858d2e513e4e7c997e92ea6591cc1a59dbb47a2e84ba999dd171260d27cacf9533b5690e9209a2f24a668d4d21575599965d52c13cccb304d5d466659750a4b33324c1355e5abca4962d2dd5e5196d5216a429258b4b3521465b4fad98063eb2926cc032499635ec6b8bd8b4af635c5ed541bb1ae506a99ed33d17b168be99e8bdaa4834cf4a0d5719ae3249027d1d71917ad3e7e7cf8fa2a2373e7c88d4f939f263e8ab85d70b12ed69367439a4cacab5954d1757afa31a5eba77cc5771df139b625192d130d5539ea738976adff39d4b7f542fa85e25d2d07c9c112ea3d9c09d934aaee35dc4d0759c9917e6722cd2c3973349399e7338e6c9fbf18ec7ef52cf8aee4b3acffc28733fd3ca60be8f28b4ab25cc04b958eb07b09ccc1e514982764522a4ac3a502be5252c98c587326166ee16a99bab32324f4cc8598984e2662279bc2d91e6d414e4599052b2db0894cb654d9a9b225bac7dc27731f54d9673f9364b24f0b6cc9353ab87324eaaba1c7f72e8542fe06590beb4a7033414081612e9553c617694f0aed31fccbb45a51a256424c07b91a0a3ab09548ea5975819e65d2cb0c8c132c1590e73c9642b49f39eca1e5729ae5225ba943c97728263e2c9438f06b49b4e9c30a867ab497218442a5a499ff65afad23c86f1ff64862cedd25333b5691636d9020b4875fbc7af59dbb3b63d7ad20c641347f23cc46c59ab8caa66aab59c03d02ae09fcb595a3d9f26446ad1dc2e9258d68e627f95f8b46f04fcb145a3592e62f848b599a8a5ab1c7435d858325a968ce7888fe4ac430b5cb105a319f7a038ad17cf57341d68b64bc8397251968aead99462b453383c7845863b3aa404291dd23b30c53aceaf0840b11b548f64378583207d42fe17190bea36b46d44b85863b0c648f28afd561301e457c8855a25b44a25da754cea91d664822d13cfcd2661689619894dcb4474cc44b85a218f3a1e6ca3e94b0b3770d9ccdd57d592de014cbea4ed59daa3c22afac97705aa57d2d0fc727240968766fb8def04123b8403e817322e5598e4b780b70436598ad0dc96f016e531ad0cd0cf026223d41e158bf92ee0b64c5f5a1785d63f22d0ac8f5083e1e82d09c0b7279168467ab8fdaaaab13b4af45855b0aa5554bed5515893e5452794c17f02e64f8c4b9568781065a1abd7cf6b2f5d383e7078e171e51683e783860f332568362309279893e0ea422c5757afb65d5cb929278b07b0dacc1e593792ee0dccc9b5a0b92de161c2a6932cb41325bc4468f46aed31b44bb4505592ee01ec82a5a07b15261aac3dc3a9093e54aaa78cdeb1bd253c2adacf352b6a61ead02c28d254d3d0e4bc813907d23d0aa95c17d2a55580e2519602b40725e4adf940cb40325348008920b3ff128ca5253dfa7be16eab3bd67714425642cfed5e120661efc7b35797917e22f4bcb4fdf8c4a3f7acfdc70b03aa25caa95c2d92a5567e610d842d072212048c255c38fce570acfbc97111da3d4acfac8792b8d67ce654897524b24974bca9484b3e34e4c86490d6b3df4d2ccab59ed848e3c22cf5d459302943064b9847b218167a616396649ecf25d41bf8f66b3cf51f43cc5233a68e48caa59d937288e51f4a5959e59eae4372bc4c9472f1157f625195fcb3c725d41c2964eace30434b3853f58cae4fd2967c741259d677e4ba825b33bd6786849982522a9677e14291aca59f141444892ceb3bb2e648c499beb3b75184bf751f78bd647dacecc8eb0ed21e62cebcfb526b64e9ac14c96f07ce0fa47de83831e5652a4c1459d5884a10ac4c15473912251cace9c86f1ff9674683d8891255564c64009930a9cf3f44a738f08afa35f449204ed592e6023c76a91c0b39f09d4c384fab9f560ae28a4cf3522921a7ace6d9571e11672ea4891d0b39319444715915b22a33fa725ce511c9652c2946c97904ae0f9cc9f525b8fee5824a515259a4b2496cb928cb4b2370e2404b825b32353ea67cf8fa89df325d4282874111224b3c8764f038f9e1f347818ef92519671e7de951904b240da9d7c10d011a042abcfcfcd2f3e4eba74bcebb1d2d67166fc8df3317e25dace1c975302a241c774954cb3831f8caa459bf97425fa2b78c8690afa5bc2bd6d7ad12e566f6849854d0aa225bc1c496cea3e309ec8f8586d88da61b2cddd09f258d4b5639d92d4b37301e48ec51d59bf237cc8ea507fa18e41facdbc213043a260acd9d03b162d61661b69858a9c353844bc993f1e863cd4cd959b59e4a40c2b55c96f07065aaacd9d5e1085a56bc4ba59b18d461b9435259afa2723b82ae3c4ed2b8d66b648388daa5ef25c447992f6b34709d4cd14e8d9cf225bc3a093f9111a3a32903c625240d66ae48397e6b3532fbc6024f87b2ae5242c53c8f3314d3c06c0797b4a1a34344c6c5597abc652ec51c949eaca3188cb2858f1a12663c2c03c975194e4564c034f4792de1d047a352f790de13b4bbf92f72b2d3b567128e33064d40364ba8ff3237257848065997920e56ba8ffc2d523fd48fe5e68e65247d55ce3f59572a0a723b482951d59fa209148ea545b8fd6516a704c8eb11c5516e4348856a01b09d4bf35119a9ea51c2a95c4792a55396e72d9886ac43096c9564e038fda5da2ab4d56912e5593e4ba825d2c9d386e3908e1ab187))) (q (q (ReplayFast.packedGroup 6 0x55ce4b7947b117e25e43618977127a14dc8c995733152590cbaf94551e1e43bc9bc9093264601349129470b5c75a244bc5ae185d60bbca415855993a32c4c2a5a4b910e692ace2c69930a1490e36186990e3e1954921547992ee09249f9947933896b7e5fc99fb17ed6b766fc8df72cf96b6e7408e832ca56b667448e8b2ca56b5e6f78df12cf96b568ac9830b5a75584c0458ff92ea41ecc7f9126b5a31be49025acf9ff6214ad66c93d0fce205a96fc36725be0a1cc355acb9d5a3c2ad64d0a735416b1ebab8ce2b5472f8cd518972a1e74c3c8795ac5a8fa092cc9950f3a1e63c2ad61d7db304d6b062c18e28b13725dc3f3989ab56f192c47988daae2f5f6ca109717356d6afec3998aea55b09e4956520192ee0dcc03c9200b57b60ecbaa5abb993664babe3d8cb2f8d6a8ebe39aa2b5735f1c8535a3792f21214d1b5ab7a2163e3ac97da5b325d6ad62519a06b56741ec1c1952eb56323d4d325aaf84fa0d8c9505aadb216527ad55c97504c60e24c92520192ee092c22e9200a647424c9915aa9b1523032d53c87106ce216a7bcc9731bde3de2ab9d07b070655ca852c86f1ff64292714c7f71c516a9685e97529f472e64ced8f311f4568a67b09a28a24b25cc5f18e6522495d56c1894252ea96a8e5f59aa19cca5b6298bc4eb262d51463f18fc0accf25bc4b9808b2ccd583e4b888fb2c1e4e9ca288f0aa4cf327465494211962338cc138cf924ce49ac6848d0b22d345a46778cf2b53f5a4cb6e526d810649b2c4dd89b12ed6a764bc842f27716a6e492982530f969ae4ba842d34d56a66438834910a56a5ed1a8bcd28c15dbe4b899f52edd696664d9a58b52b25c44799776b4db40ccd3651a7837206f48d35a93864627c41945667acce41b2d48c96f04425a3aa89c5772a256a3e16c909cb38f671c4bc50a1a1264282755c5b31d565512d46c5f30a6216cad3dda7b12ed5d0e3568970ab1f0634a3153cf82b24f3aa9fd555215538a64379432a243327489055579f763f22722c37333215b4e16d96d29c8f391c7225367816e4d9a870c201138e07f2bc7c9732f1e4382c70c47931c159f6b3e9556adc76194abd9750a87b25e41f4943cb45b3e7ccee8b88a87b04e48e956db84c612141c496daa5d73c1495e812d227966de8c4983521095bbe0e796eeb3b72e64ced50dfb1964212c97d8312eaa55eeb928cb0af833d2c4f391b8ab8b25bc1c294c69c6363ec7824f5992de025c7ac4f7392de013c7b9583792ee1fccc1b4fab89da504cd395733a2561cfc0fb5a739c9e3c1ac74c97904c610b4c74839734e65ccc85e8fab1c620dfccab84a3090a503479a9a373082571448399972f8244acabd8403076e617cacc8f97325d55eeabd897904c610b41cb9a732e6642f4c748fab1c62128c20c816106fe6104ae98e112de955ee4bb897904c610b41cb9a732e6642f4c748fab1c620dfc89199569f5725bc1c48049012e3eaa718d8e912f20e5c1319733085a69cc85e8577207621bccab907b10a93e5e0b09408b1d325e41cb82632e6610b4d3990bd30820a148c88287012a63a47cb907b35153e5e4bc848504c610b41cb984134e65ccc85e8285050e464404a98e9012a15dc4378f972a1625dad45c57710de21527cbd6cf0fee3e5ac74c96f0712086cabc8f58b1db012415c522d830e5452ae2c64112e15cceb99837f011e25e413195c5245a0bb471698ecab8b5ccc4bc842d072e61041319a730946427cae28419076e617c1bf808f1e0a3c34c74973312f210b41cb984104c669cc251909f2b8a10641db985f2b326a2ccd183b9076a23d44b8808f1c620cecabd90df12f212142168263072e3f3ccc79a1d336e4b5c80350dfa1be25c427692eb1c9e15f4a1e8f06a1bf05cc86f58e9ae1238444b7821b31d15716b998979090a0dfc047826325a20c84c768e311c2255eab99da8b2e661f8c43495c52b9625bc1c4808f12f210b413183971f9e68b4cc7848532da05ccb718def1dc15b8eb718e292a7e577c81f56e3adc6563cac49742ae676a2c04789792e6625bc1c497091c6254fcaef94faae8756a48b94fa3af8e503c7d15733b5161facb3059b7841a4ce4cdb838723096a2e0478def12f210b41cb9841090a098c7a189772ba63f449cc9a8b12f225dc9cc8397090a098c7a18def1fa2023cb9997432a5d6a2e4b7838935163dbcb6751c1b36e4702d45c32d05b6432ad44d07b06fe216ad43c49f07421062d42c975057a0df48d75a8390d60dac90c52bb9eae4aeacf1c9751bda37ac9a599e2b35f074485e99aeac8f25dc23682d70486533c8168fd0af4b1194bd2596f92de043ccb75753872e5c52bf4d483124605fc8bc51bf92e6025c8bc89cb237d3e7e7cf97e92ea6591c7d45a81ae0e632c8425a7fa14e5b649269a7d9cca699ad3dc367254569e64b78b1528823cc2d3bcb871f2547fe1bf8df304aa47fad3ac88710c22172d39c979085a64fad38d68b2666233cb3b5a6f92ea4644cb45a6d80a61a7abf1c47904c65f8ad06c2d9341943060c490c0b4d7098c1c490caaccb59941678ee0a9735fbccf95665acca52e28bfd17f274d432e4ba919121963c12d06c47b02ee6832d34cfa921093dc60298f70a68b25d44449344ac6315f4b185a6797c24212d32c4ed10de1e6ad31d07b07062142d30c3c913b60f12d2fc97317c6) (ReplayFast.packedGroup 6 0x6a6c84756b392e21cacc535887b5f6621c4b8575f844265bac43c97706ce23cca23947d220563ee4a69b14b5f7510c4bc96e5127a6bec1bf98fb04e6463c131843912e64e74360959f310e510c8c789730d824174c129726b10f621cbaf98e30fd64de2bafc97905de3dac9bc975eb5f76bec45e88bf2dca6c5cb5957bb92de0e0cabb554bb06a552c58b56b392f225d487a9243018a5ffc4b782212d666592d7dd44335f65eecd8c918f12e56bee9218971288625d4b72893d0fd63f6ca41817f12e65a04d7d5b198d823f6abddc27306fe0dac4bb97bb12f2098c21c939d310e0f9c8ea57bb92ee0b549ca58298b026702793c9491e4d5a3ec2a91bea06f23cc86e5afb920e58ba80fc207203d6c563fb96c09c8b492403c8e4512e56c5e0ab89c502a6056c0ac8971288623ccd1f88db208622fcaf08979273a6c5c8c7826312e61b04d8a893d0fd62194acf937927da6a2482e9afb206e5a3c3dd97ff30526972b47d1ad23722794b4796612f963dacc718f57275a5eead8ac97102b60564d1f88bf11e6236caf0939d362e6c544bc9b192c9a3fec4e2815702a625dcb6987f728264ebab47c96f1f7a5a3aa14d4290b9217349ac53af92ee25e41318fcf273a25bc05b8389275e014ccb7968f23725ea47849aef29330b1c23f846729316afe8c789730d8225e44b780b7275e65bcc629abf28f16c660ab815312ee5b4c13193c306fe0d9ca35939500f2652ccbe804b23720b4cd325b1792e205648478974b62b23cc0ad8159120e236ad89d82525b551e64b7996f28f23c22d88d3e91f4d49c69309270b61f3c3cc7b5b0db07e49acd785b0ba48e5c8a996c7412659510ea218970b61322442bb91a4b51f1cdc9025197887e465ace2c221275d510ea2199c5351e1fac25088692431510ed47817d28860314be95443a486510a8cbc223232d6a3e4bb817d12f23cdc2509a8f123e5932d47c97712f211e40be9a8f34813fbe05b8feeb17f0edcc5f5b07abc240427b1cf631e156c166b5911eb60715dca4f5b019e221a74c7b5affb04a483a993d3e910a152262c594889fa744b427f98f6a8930daca24835aab1b219c396958cb38b490c4b78221016e67141048fd2b38b25bcce2969502ae123c24b897908f24a9499359c5a48625bc11080b71fb14c9e4bc896f044202dca35825f264e6becce25afd91126a9ad7dc16502ce483ad7cd27d21196bde479937ca5ab3374bde5271aab649c2ae2c96f01725712921c97125ae490c96a821912de014c1c4809725554b5696a8972a487490cd608974b073499493e926b30726bc2d6dccf335b65ef2d7acb871f256bbe4bc90bd2372473409b8f091cae5372939d27335dd49c674992709e7f491c79f5aed9a926bb2d79cca712ea456492e57c7af8e5d52c03cc93300d49c693795b124ea5c34b918d6524e16bc6937970d35df49d46b28f3f24e3447c923508d9a0a423299dd33b1ab153aea759270b5db53ac6ac5aeb99f2342a932ccf724c9494667b8d0aa4834904928541ba8364942929d24124a53fc6a0d9252a4eb365493a50979b2a425a923cd95248d3bc64288ef110a5468e79791a29cd339a47f854298c9a50a2bd4d7a912f159961f49a611c764e32d26c2d5355d3a2e7459a4cadff39ecb7f518588564612c7fc89131fd4be62be92f8b2831904ca0526da4da25dacf4d9e92cc947fe6fc91fe9d1b39d473b8e8cb32739ec73f9992b3470e5ccd14e679cd2399aa57c493295d4ab616f92ac9f2f0a2c7cb56318fda58c2860d0c112e564c63639930ac4309c4b1058fb9bc663ea8c5c59531dd6af6d5e9ad4b14f629c4b853e5872e623e217988eb57f0c7cd5f531fa63e3c12a71c6b5219d4c269848f0ab57f25e421c9abea6133f3498451bba122498a8dfcc93237d4d0e9a191ecb00f326cc038ce2af3f21bcbcf59c5aa323caa921d243338a0e5c4bc5aad90de2154d5695011fa165c6cb88f04b38b160cce255ed912257ac4bb9ae32bda4e52ce2d9c5248646ecc74897511221414a719459120e47eaaa5c7eb2a9552be20e846706ea47e2ce2d1bb12de025c92198e912ea1b0cc54897931be538c242813f28b225c432592b5338a52bc9f2918b2691461623f9184b5d351f41e25ae78b06192c97b53af8712014c9d751bb92e6160c38f91ba9ee3024c7b84f8d9f1a3cdac47c41f311d6b964799642b1bb0b5484f93eeb5c721c41b39038a31741ec8c54e459c8a520ac19cc9312ea329c8ac9832aae7020ccbe57a99e120964ce5575f8276434ab21c8652d15614647b8ee6a1bf437cb8357c7af8e54d28dfcc9b300d512ea259880b12362448df58c59ee225baa14c8f328526312d69d4a316294a266779288ad4b42f4b524e8786fe09ccb505289a512496467b557b99de49949308cf720523374d5d5259a4b255ecc134f8f965a17d4595571797c225cca1097db2e2e3e3c7439ad2afab2cb4595980f0bea45f2a2ad16d1e116b56653897530766b52a68c08f066a5342921d24328aa62a4c6a97d4a48763544ba924330a22004b2192bab0a31b0c32a985112f25d7ca2a848512de025cd5996cf04be04fcc5494af2f524d22bafd75f12ea448c4bb575f92ee24f492186c32ebe55ccd7198dca647590cb3c52cba6964b2a8ddc65523755156c298972aebf160c4bb88690fd6214acbbd60932ed)) (q (ReplayFast.packedGroup 6 0x1c544b797ad012e5b1c437969b35593be6c238907312e15ec972596592e265944ba8ef909465c04ce9990c9df3337c5cc8b01170e3ea45e69a2d17aa25c48c490a71ede399460696d932ca446c99e946130d225d48ac8ca71926494c92b925d21224d0e66f91bf19c605cc60683971926329cb7e983312e246244bb8975179a4d0c0b9839712e2190477c912b2112650ca0e4ef99aa6418c4b88c931a8e4ec477c98c11a2223ccca0975b34ca3d5c8129720a6874494c2e927f35d655ec9a1912b2112650c9165343872e4d0c4bb522d89da11b44798403330a0f0ca3e886f0f3155ee66f8ce324fe354c8318d4712ee33bcabd9029245a49ec93e926b362d5e1e814929fa4c64a7a9a1c46d12ea4d0c201888910de25c4479864102e613b4ae3879928fa0f0c09899851ea6650c9d3821b2f0e4bc29a1c9710c8225d448390892006086cbbf896f2f0e14149a1889921653be60b9839712e2411410d908932865076276846d11e6100ccc283c328fa440a7b7cf6f12e656e44b84f7d8aa2551282dd1091ef76814a314ecb979a5c1c780923aa53f49acc1f90e89edf65944ba890712e24f3445f8f6f09464a7cb264f6f99be2f345809a2d17aa3034cb2897123122e645c38fa934fe25d448393cd117e22f45f0908511e619042768c93194e446c99e94612fde4564929925724ba42447b795dd2a723b2c7bd861d20b63df27b7c975120e25c49e68b8712ee3dbc20b941d254e25e2a0ed4631e1e5d6c7ab4f6f99be46fc6718c93193625d44bc90631aa6241c9e688c112e61904b3b9189194e5bf46068be11a8e25dc5cc8b0103f665ec0fc952902fa05ec0bc8f6f19de55ec944902919e649acc1f970d1aca50746aa8d49211a49f44378ef930ba571c8f6529fae023feac60cc9b19de55ec944902930f633ccaad95b131813df6479886f2206571c7be51ed962e4e6a7b7c97912ea241c4b989771ede25348229293044a085c44491ed1d5a152c79a95451d761fdc41692a7253e4d841ae83653276618acb2c975211e25c2921c975211e25c27ebc91f2c996c5e846970d362d68b688d9a2ca4431ffc91056c58fee5b12d80c7f7129a2492b2fc94d2cbd6306b869571362f35946a48d5528394ebe8489270acbf1f9c49253f791e644b446c541da9d65072a67d75b349158ee23298b8a85366ccc1a527199de40a493850d3b36668f27e9c8bd117e3f4c7ab50e99aa625e46a3906335e14d0e4ba88992685621ec438979072e2304d2089709c8b0924a23575fa8fa58e2addc39d08724af49a595baa12f44b4a5b570385825c0ac43d88712f2425c8c7843912e64e74360975f127a1fac9bc905d2cc23912bafd097231e25cc360897908724e74c43897112ee5d7c6fb8f171c8a43a4b0488010ffe4e54896837310e2434c45f89171eae4fa4cc6942931ed434ec4389772ebe43a4b04939506e625c447988710ffe200484b897908724e746fb8e45066a463c4b986c121a658eca67947d225e5952869c97904c6434c9fb965ea1d3425c4bc8439273a5d7c6fb8e45310e21bc90c575faebe425cc43897121d258243fb8801275e6c5ca098f56b62f621c84b90e912ee463c4b986c1362e4174124963b31816c5e4bb9887212e5d7c87487f70ffe25c4400912d2632574c47988e32c124ebcd8b9b0121756c5e4bc909708724e747848977310e463cbaf90e90fee1ffc4b888012632574c4b99609275e1b04d8b8f971fae25cc360897924866094b51922532ca4d1c36b8f052c3a66e27ebd0d31e6a3f5ca098ffaac3b424cb0e53af92f210e44b78221275d43a6b26897908724e748c789730d824b7482e8e4510de4862bafc977212e463c4b986c112f210e49ce988712e25d7c8748df71e2e01fc19a8e4528e657b42c58f57255e1ffc7fd912d0c1e592a957c8f312ee463c4b986c112f210e413193ff25ba4abc8f390d323a251f479a83eb1f963f5cb689051248a3c2c98787b70f5618548ed94b70cc21e72874c971212e25dc4bc8439273a098c7e790e910021ffc89699411eae52244b78e45016e37cc82e824931826a44a4c94cca1d325e484b8439273a621c87498c5117a22fcb68896f357e3912c62d94112e16afe110905d357e0c6cc62575f92ee25e421c939d06e65d7c6fb93951c8a5824aaf94731efe510abafc97908724e741318fb1299a37ccbaf88010ffe44b4722994129123d5a7bfc58b1ead39164b780b71f7a6a42bafd0e9288622f445f96d12ebe25baa21d6212886463c4b986c112f24b7472290d3027638c284bd09724863dfc10c87eb12ea6c5c8748fd4b53714bcd084f7fb10e510c84b87eb127a25ccb269482ac8f11b48b65097b10e25d44bc9b1712e2490c84b88b3117a22fcb2688011ff644b4786948912de02dc110996f2c8e659284bc971328225d2b2fd65f33194e7e6a48d65273e425c7bf92472e45621ea2198873536463c4b9959f0d8225e421c939d04c60dfc49e897135f623ccd8c87eb26f2434c8e8813b2822683c8dc8f0f05da6844a4884e505a64c02d8cda9b231e25cc360897908724e74c43893d018a6c6445e88bf0fd65ffc9bc896f314a6a42d8cd88728866a6c8c789730d823f6ad4dda9b24860314d8b82191fa949ce6b59272b537510c4b986c112ea621c49e8971018a1fac7ed8fdd117a5ffc4b797bb0442) (q (ReplayFast.packedGroup 6 0x43946719421170e4e6a872c4ed1aa6499483182631952351c5808cf335d64a7c9358cff1a024e4c87290c9108a60248a18c930f326bc44028f31328e37f2c3ad3931f625db4aeb8263009246e4a7c94391eae5a0a8a1c273316a450c8d790bd025e0a6c14b83c6b4bf4ecccfe9528b50325e4d40897312e25494b6d896f02e63cdc5cc8b01162a5104798911b179a4cf4d16946124a62f54d2f9255223267cc654983b284633bc81492611cca2f8c8c48d6b1a8e586c606912528423274944926b21d249ec5c3915cb50325c44bb87eb308e25cca92911912e225e44bb87eb2bae12141318641213e690447984ed1182236caa1922f2baa5784cfe813d32ae3d9c9668f9129223d5c2bb8f6b06aa14b470290032ee5611eb269a409c333864190583982fa3cdad78daf1307260fc7758bcd308e6a02a11d8652dc645bca11561b8e7e586c36a94652cf14f4ebb493d2a7372f345808fa9210a4e6a88cd08f12e152864b7838904c625cc0b984852942086c04b82ed1ee64462c23dadf2bee530ad26cbcd160268b45ea8beb22364cf4a3097d11f596b2e9b89aca9f173e2c91b5a7db0d269f47d65a6992e22e1c8c49a68a5cb160c972568fad1e338a898c97302e644c2873c97302e61214caa97ad21cd66be20f8973072e66bc7dc5525aa4a25d4d2689710e42611cc3a990cb1a7241c3209676a477025c98686eb0dce40d2d86ccf33619615610d90d51dc13c061c09184a2c723b4b0b4ee192de03448618e22a1ab128c0b080d7211154964ba9525248625c2711c96f043605cc24283832d5a655404b8f6b1c46435477081cb0272458aa92c97112ea5494847580d90d21facc065525aa4a25e27c7cf8f1e015496d2689752246549294fcd47253d65564b7821b01a26552beacb1712de2c04749925119e6338cbea9854ac5725bc0689753354a4d44b1559ed883e5584c0799ed35495f56bea923aaa4b54944b88ef912e954964ba9a4d2af63b1420f896f072e0344a92896f01a2128c4ba9a4d2af63b141cb90f512e2190448396771d8a107cb8088690fd623cc276990d31a63c3c81295dd28c63b2ccbd93b0aa4b25cc0b9821b34aa6554cd753a38c82241cb3b97010fd622244a695cd1eae438cd0094830d9e1e049d1952530ee201478597e510593b164b88641120e5c0443487eb26da23cc276990d34ca15f429696f110ba4bdc44787af0e521cc48188ec5125e3bb4a2b58d392e221e427688f32efe6a54cc28ecb0a66634c75c945723ea51f479e4ecb9f9a4b24785557baaf625d48478970aaf725e4d2689752af6448c4b7539ba7363a14765557baaf66abc4ba8ef912e155ee4ba957b1df225c2abdc975349a55ec2519a4d12ea034482d90892256086c4b994c912e155ee891896ea9935c0443c936d321a4094a64523f8c7669ca9cfcd4720c64e7ab64cb871f514aee7ab9a00a99319049d89332b27323ccc49504b8b065c0482592e4b55f0b542519aaea427252c909540fa10a503cb8c5505a0ca3db2d60c47129cd6936d268975248625c2d80c7f73402400451f9b00a487241c45988ed1ffd54fe476864111bd5cfe4ba973f12dd65e6b8099789df725c4b8084ed11f621bc81086171df615f4a9f538f9122241cbad9697271d442e8859718a33b25bc28285771122467275dcebb2a8969364ba9a4d24866b044b8950512f225c431e8977072e523c09888f332715aa6c2396a8a14b25dc236990928d1541631e86d50b064504a828f56b58325e4d2692430daa25c443785830d9a25cc7328bcd160268b45ea8be317d62e645c38fa92312421491c91bf12ee11b40bf99092dde337c88d933d28c2697cc198975358233bc8148e93308e1b4cd6782d5214a25bca648b172576324c929925535e6424424296c9301e48fcc2e957aa48725d4921908f12e15f9637193b0a48725c44ba924309463be2921c971248625d4bf2913d1df15f9692197e5242a25e2bf2c971248625d44b989792fca4114c0e5243a486405c25189751df225c280bd0172a6225c2bc3cd472f0e25da80bc971349a25d480b8bcd160268b45ea8b99170e3ea46068971231269fc66f911b267a3e54a3097ef35e642449a18978a02f25cc36892adaeb6643289ec97501a225bc282897701ae035420f9187227a241c0969599255a224480b5a4db49a25c4a98d53112e946764b7919d32a154c6b80890711e66724a984ec58d5a3b143525a4d92e269347fb8974b49b25c4d26897509463be2d26c975349a241c4b8864111e6236acb2c97705c64152d26da4d32ca25e490ac97112ea3be44bb824b083e5d4c1f183e5072e05cc4b8846d04fa0d8c90a914b12ea50cc4b8514ba8d2452c16a96a1090a5004bf2948b062a4702bf2c41f12ee25d41cb9493227a04b4bf282811f7e5b4c9a3807b221263c48ec57e592ea241c32097e512de14143a092cf112243b2bf2c9772926092c20f97532a360e5c236916d2212518c975841934a65f941e7911329ce3f440469613064560763fb981cb49b25c44b9996512ee25d477c886f09da25d4d26890712de224428287410aee42b4c094ef9ae02674cc865813b026188c81a504592ea4114d268976a8671fdcb80886f321a15f4a195965b2ca25e27b7d2cf30256596cb28f6f02e625c44bb89751df26b044ba4ef9890a3be4895873f0e76) (ReplayFast.packedGroup 6 0x5e360b990bf28c65e32801c17308da400cca1946300f645dc0d990e6a1b71c8486d942b202a53f44379555247a3bd47bb96a924ee3e0c29f539192ee25e49c8991b0fd65a24b30591b92ee4e443f5897912e24464a92991b2756555c86084ed129a190447991a320d2606ca1c8e4f2cae4004b3d892aa18325e4b449390aaaf549488c8979272205f422f99a302be0584aab53ab92e605dc9d582f108be0e5c860591b92de1fac22f97e3323656e4b44817d1f920bc4a3199a32be25774c5584ed1df223cca1c9a6b1e2269cac8dc96f08be0e5c4b98177323643029c8c97727223b4c43487eb24314e464b893911da63b144bb952522324cde27688690fd61904834950b303623cca4193cd0b0215f4c748e4f0f36595c4978935120a69cc8008ef3130a189499b87290e6a588e7668e9c9d8b25c49c88ed32b7230344bb87eb2a4a25e488c839720d2520c5c38471125e24d48b68ec533da54bca1c9a011042588acf6ccdd179a2c04d168bd523122e647d49a7f162e25bccf697472842338c654911b267a5184bf78c9d325e3e54af2909112ee1fac68890631a8e549467792652ab661d4bea95b119e653acab88d4926764e7a762c641120e3a8ca9788e7274b3b9c3de873527493b4e9c8897112ee3b4c43c84ed11e63b143a097690aee48fc7d596010c4a422c74e4ec5aa4a3374580911b179a4cf4d16946124a625c48c48b9922324e444bc8b871f522f548539a7d24aa3b4c6499485212223cc276897710f219043f595b91d8a3034727879b195269fcb7e98552b9a4aec9669033326961566548c9b1962354c606896f070a2c5c1439063085a33744bb8d47160233bcc2a826317c25c5c8d799572736338c944966f24ce5584679917d24de49f493d94aa9da7549488c897912ee3b4c891913b883e668c143842d04c60dfc89d92d1235e655c0bd80d530d60a54bd39aa49da725e4a92897722321fac143896f10d2668c0b0815f083e44ec87a92d11da605eca7897af254211c4234835f285a58aa769c39722da0e140b0815f083e0a1c89d90f502f65ebc7d88ed31fc541a63f594f928723d5a769c04921454e464b9911931d25492a55d08d35b35c349cf5561979a2c04775956135b23c64afb94aab3eb69a49264f2399365f4291fc4ed0c7e48fac55c57d31555f466548cb12fa16c366778ce325126c3289dc16125a2518c8c399889f0b0e8c7c25787870a098cc7553a3ac121f9ca514f858482617a873c1a722e65774cc25435841650d288cd11921ce38444b750e7a2321fdc8738f852d1225e2873d64d348225c27c2c979179a2c04d168bd51f0a2f845f590e7223235aca92911b267a51845cc87f712e24624adc8c0d1f2a5fbc9d1897719be11b4a198e1110de23cc2769a41195267cc58b964d118242440688b8734d24e6c9269421357a338cbc38e8712ed5e1e649879928fa40b4bc39561979a3bacd6e9ad72cfa5d8cab053a3a1ce25c4adc864122321fdc4bc8f85129a5494ae693a311e613b4d209959071259344608f571202241406892cd0b024bd4c1490330d261a5c44191a3210e5774398913b1f8e3c8c4978f2903fa085c11299f504e63fd414b82bd05320a6ca1a8469272167d6cfa8ed31e16152c386903c9da73b4c83451a38c821ca435798a6aeab60c4baa9add35ae5d8cb6c5133a25669b27c2d1191f0a446487389790fee05cc4a69525043625c4320886f11e613b4d2099592c9a410caf080d13286661484392cd1eae40042be85512266468c97b885d034e09cca184f859c2225ba92fd95912e161362f89064b4d32e64d3450c192e625bc10d8097218255e47b9984ca1cf25c44b991192a4a1fdcd208e11118225bc4bc99592c9a086caf0928d21cd5e1e93f9aeb2f0d5f465e68b012fa2497aab0d5611f095e3e4b9821b02e637d46fb956913865e3a88cd119179a2c04d168bd5173225e44b89189281e25c48c4897922322f345809a2d17aa2e64d5495b9181a69fc5c38fa8b55354945e68b01345a2f544b98be31cca2facb6c8c0d3552160ca85961b2941503e4bb940f2b723034d3f8b871f51503ea928bcd160268b45ea8b9912e62f8c73296db17d625bc58a9a7924725104a075a79960269e288cd119195233bc6b58d472a4a2c0488d8bcd267a68b4a308971350256e46068f952fde67ccc1d942312f25fe44bb8cdf20526af49308e9324d660e4bfc8977205233bc88c8ca91602446c5e6933d345a51844b89a812b723034bf78cdf357a3a4c23689792a4a3e54cf9983b284646246b58b992d120b54d20886f11e613b446088bd117e4a7c6798ce3284243949fc99131e5e51a46498799193651f4658902d23ca6794bed50e5981a2e1c87258399a2256c4c1c90e8b3cb6b5c7e857f992f26a044b891192a4a1facbfc99e5308d43964b78b172db62f849cd59e588da1facaeb88690c820b54cf29a4111e613b446088bf11b669943cc95e128fa40b4a66896f2ed23eaaa66c2632dbe4eb4aed94ccb3cb4f0c74380d101aa035c4b792eb2ed253dc47a99e4aff31fac4b898470fd66a044b89a412ff225c43208cdd11e6236c48289012bc269044609a8112f25a2488c8ca91602446c5e6933d345a5184adc8c0d2fde6af43f595252bae21a47ca99f33076508c8c48cef1ad62e644b78b1721ca6104bdc50e597c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c62885cbcd162e3e4c5ea8beb12de2c0488596d9249a3c6cbb1980f2e31442e7c98bd516022facb6c924d35be442ab19c25b2c653d464ba82733292652cc418f50a84721bc84a99d326313dc64b7822101923dc28f0cfe523c16b260668f729f53230495e92b9a5724332d2fcf570b0253ea86dd33d24a5496e81986a8a233523c0969176b3eb160cc005399a73225c2b13d5e12c4e57529ccd3991602446c5e6933d345a67d488c897924b6586c6068f951fee5184bf799f31aa632a48c4952521b6697c2508e65288235ac8318d4717aa2e645c38fa9359260eca1194211c22496aa10ccef28421904479904328ca5da47ab9318a8432f8c8928c9d28424964944926524d649bc93a9723248e447c6b2970d24f645741a99ad2a73367d488c897924b63fdc4bb88f30c82549486d9a5f2732384492d539984c612141bf939905aa0d5cd2088db118257847a199572f5164a69d386a2b4bf5bc44b850db92e24464cfa925b2de212844b989792a4a422cb78837f04c623cc7fb86410e8251944bb846d10de0d5c1a59a4111b6436cd2f992911823d5caf099fd27fa655c8d790c7353e0a6cae356f1a8ca691c45f9a40a4b7496c4b8508b8c8223cc821908b06ae690446d87eb12022414cfe92cd1eae40042be98ab2de25e24b2287290e625be292dd525223225e4cfa925b1bf225bc10d817321160e144dc84a10c8223cc8218ff706ae0d4cd2088db29462304af08e0f251a37fc4b793a32b9a4aec9669033234e3fd4aa19a289bf32e1c6fc8cdd17c225cc580911b179a4cf4d16946124a646245ea8b991f52429cd3e9255223267d47fb99f3212254944b7925b21160e1425086411aa623cc8218ca9162e35ac4bc90631a8e0d5cd2088db2b722304af08c0d34fe4e6cc1d8c9d2842499c671926f24ea5c8c923911f1aca5c34b778cef2512098c679927b307e55849c990c92286324ab77c7eb2b9a4aeccfe92cc9bf3549488c897933ea496c84593c312de0e144dc864111e63fdc1ab83533482236c46095e11bf25bbc32095cd1eae67f496656ef92e605cc707928d2dde5e3ebc78f089bf311b4b6f82632212655c8668f05025a4a046fc946ca1176904d34c7eb2c99531623688f30c8213b47fb886f3482236c1c49a650f322304b2695e128fa58243fb902d2999496e88c99f512de25e4a9290db24b547860278ff4a1b70e144bb846d11e619042768ff710de0d5c1a583533482236c46095e121b669943cc947d205a4784a6250db92ee11b48b698b504964784a17525bb3ea19046a98cdf1602446c5e6933d345a5184929918917aa2e645c38fa9214e69f492a8ff733e642444bb8ca911e625bc6b5897920c6351ca928d113482236cce988bf2c9a24147ab87f7123e496c2c0927117c2436cd5e9a69181a4932cfac9712232128ccfa85772a165494c749119094625cccfa904d0e8225dc236941309da54944bc826310de0e5c216841507fe19044799a4720ae655ca8d9a9f2d26631c312908b1e2e539c74e59f592e267d4c749524addf11b481682ff2ddd67d64bc911907fe0e5c24f84a333ea1fac4b99069290611c4b498935125e4f3448286412cae69744798ef92b723034276886f170e468c4c28fc71de64c043d1880933d967d688c84a31df232a44b78b1712e656e460699f517c2693466f9abd12ee5494580911b179a4cf4d16946124a64954af2983b28460ffc20a8d53231234444bc842d20c6351c5cc8b872736508467190a923462e1c88c84a3093e3be465488f30c82354c4b995b9181a2f84276918910de34444bc839720c6351ca928bcd17322c043fb903f2c9a54bc9e696571106222cc5387310b325484c8a8b2d22ba498cc15927f2ab656c4ab8926f35b1629ebbf98a7330a1a04342948f2c4542a6c6082632ba6442464990cd25d5383e4b780491c1e42a2873c58122c94466a92911931d2439c4b987410aee21bca92911912f225c421695ef0c8223cc9c7826327220a1c89d837f34be46bcc7995c727b664aa9c8d5251602446c5e6933d345a518488c939112f225c44b995b9181a5fbc7ca8bd523122e64af79a7934fe5794873938f195260eca118d531c2219045f094130aee0e5c8318d471a22542cd238cdf117e5e04098948f19263c8c67198c0a17f574c7c655ef92e621bc873952522324e444bc8971085a23cc708938f0712574c1319109318e518c86599a302f25254a669a64a1cf549488c939112de25e44b8839709da21bc87381732db6086c92d88f32bde4f0c06890bf20065e34a3199a335cd57be47984ed08da48f4acb95ef3286100ccc2948f33ce0f0a873c97112de4e4488c952521ce057c0b09176a1cf25ccadc896f223225e41cb9525085a4e44873828701a210648448225042e0a1c1cb842d04c60b549508fcf2855439e276911912f25494cd190e71aa621bc47993bf12e625bc5f09a4d1602446c5e6933d345a5184929925517aa46245cc93912d9256e46069a7f2bca324c64d9a5b2dc6418c6a38d111df25f4499b864112e656e4276886f0fee2534acb964d21124f34490912b2dd25dfcd4a98a71d9a3c2a99bd8c1266e4d02a15c35d27513b363408ecca98b4eb4b2c8ff504ae5312873d391223261ec4bc59f5979a2c04d168bd517c22faccfa5177a212543a8dac63d1e5a4222d0cda192369) (ReplayFast.packedGroup 6 0x6b9c86d5939a8fa568a86dcf8f21b6423c4b850db9f1e25bc9cc95fd21b61faca9794f912e241a4c9c93030ece1eb484b50dba1b63e3c8478970a1b7436c4bb846d273225bc1108979244a0e5c217815922124e7420a83ff254e546cabc8f052e9601347848fd101023d84b0991e5270651f48818970a1b7354c66f89771602446c5e690db192630347d28979273248944b790631a8e4cf49e48d6b31be03449e38b8702ae3e7ca3097ef290a42447148cef1c465a24884902917c251ac930910b2786326c8df9a5b361938a69cc896f31be4f244b88f8f278e3cb44bb910928d63c4cd1f8e29117e607ac6fcf8f279235ac6a98cdf12ee30344bc90631a8e3444c0e98df170e2c0488d8bcd21b6324c7d2896f267a3e7ca3097ef290a42449389abb3066442cb6d8be0b1bf05f479b53c99aa6337c4bb8b0122362f3486d8c93181a3e944bc9399244a25bc8318f8f22b2351cafe93c91a22578c4b8957910de527c27688f311121e6c5c387b131be329c5f0986924ba5bf48859091237e338cc6056bf90025afa7b8c973043237fa7c7c9751f1e3dc4139939912f210e4912989904c643d41bf918d1ed661c4d429949268e3c1415f986b09361254c41957d329642f409b812f23963d440b8963ab0d725d491290f5231a098c139837f329256647b5829930d53d464ba837f04c648948c68f6b21ea4d1c782957d329604bc139994931063d44a1a81a708ea3862b4cc97504c6575c8d758999ee24e644bc9899244a605cb4c4f719f1e62649cc89790fd66aacb30896ea86b0814a1a4f8fa73225d47c7804b313225e421c8f7104c65f041698971260713b49814f719ee23eb4c4c4f71a73225e4912969912de4e644ba8f8f009625e4c4c843904c60e248dc8e172fa66a427c7c979273248944ba8f8f1ee2055c4e289712c365a6498e92b3273225e49128f8f2c365a647b8815712ea0dfc131897109da62644798e4f02b2056c43c843926324894add9698a6334c642b9941721e25cdcb0293072c02500c81390331e160a0c9a588c12bba5f0478c93471f9e0b34aa893ad242e62e4039937ea63b0dfc131922512e64c74b7a839b2d49586e70893991f1e25e491296989ee34e644bc8f8f31323dc4c54961aad3325d44b798e52d31586e4ba897125da13b447987211c9e402cb0d897112ea10e44b78053070a0884a7198b126014c66bb48f5726313dc67b8939912ea3e3cc4c897912e25ad47b88fa731315ad6b4495bb2d6a128cd1b908b12e55ad68c6897506fe5a24131897109da23cc7278439211208644b99769225a5ad42b992bf204e5814aee82832c495ad64ba96b51eae438cc12962902d264d49fb55bba44a46347b5897506fe5a2413184ed11e6393c43c84392bc60354acc9601269656ecbd191af28fa44bc3cf90b71e324eb4bee8e2712e6609480093d29ee34e644ba8f8f12f248944b798e52d313e3ec4c87eb273225e4b30964d1f1e48944ba896f00a610e4aeb8f7133be69aac4cc979273225d421c989900966bd41608f4b12ee092cd62836332ca51ac912959925956b164bc9399244a25d4d7a84393132012c160897704966b142bb826330e263fc8dc8fe510aa584c82a5ac592f26bd49cc9aab12dd3d2e4ba825d04e23d2ad7ac971273225e4c4c9af5244a13b4479897712ea4f0c025843904c60b548c697c11e0a0b4c3cd9ac520ab220482a5af5b5ce4e644ba9899009625e421c9af504c6415c8dc82d312e269be4799a64b5eb25bc4ba838931326b5c66f8ca919263034580911b179a4cf49cc8b1735ea5184bf796fd3062436c7d2925d212225e49128d11009625dc21c90631a8e098c7b891b934de385c6b590772b2e593caf194bb123e508c4b8564f9aa649c2c4cc97912ee6264125897527324894b2793c306c665948c68f04ac9f62644bc8975273248944bb824b2c9e11b421c85772efe37d46fb808104c6539ca43886f2c125b4cd4c961110ad5dfe4ba989912f225dcb27824b298a42f44b8846d2efe23048ea9454b13362644b8939912f2463447984ed10de568c9df947d12ee0b544ba89792c9e4f0c9cc922508da3c1403d970b23ca57747e88f1920fd46364ba843900a20a247b357dd890a05cc10c813f03a25f72c4cd64f0aee527c4bb886f273225d4c6399d3212a25e4131922508da10e44b895a3225a51f497b95dd2e16626481980512a1e4632c4cd12723225bc2b85c97702f601ecb85518d90de15dc84a9423225a22fcc7b54c5883e6a92b27d64f12f24e64d55896ea6ef4ddc4ba564fb5ce4e644bc89772c9e25bc912897507125314cf1918d313223047c754c5a73225e44bb964f298a25c27c7da4112e153164b794c512e962664ba896f00a60884236843912e24e0c43795a334ca51f481698b0ac9f25bc110922512ea014c23683970712593c9e48f6107fe6a7ab27c975019255e48c8964ea9c708840298439026e05bc98594e2b16325d47b098b0b24b25d44b78053324a3d84c4c58b1b1623c22d73c9710e426b9a908c115242139ae4798e6a9f5b15dca85577f8aee508a7d3c5771f4d409e43c897109da409c2968533225a5dfabc2d7851e155dbe6799ad72f795dfe4b888f32efe5dba7aecbf717f2459ca7f87111eb961a65e68b171f262f545f08beb12e62c0488d933d28c225bcc348fad1f1e)) (q (ReplayFast.packedGroup 6 0x4104cb18984b2ab25cc1c1821b32aa5eb476a5759aeb23e3c4b8909d27925d647c789712202128ccbc89792eb225c49e4988f12e6527c8ce597992ea549481d99d312de65e48bc8978a93f3e3c47d84a322024ca4c0f949f09da1054b4e90330c823d3cce98f06b11f4674c4797591f1e650c4bc519d92e24f2425197591f1e25bca0998e912e64ca4d2353c9aeb23e3c9e4919d12e25d647c78efb25de25e277dc9752a4a3bec0ac9398a5df5d648ce988f12e23e3cca1897326524bbc8849101303e42bc43784ed31fa4bdc429947d27325824d15549fb4ca1ec4a4f594392e25b6c97750af92f25d647c78971220242bc4b99329303e4674c47828725de0b54950910901a2650cbac919d12e23e3c977910911f6440c77d947d2732583ca315943b26a4bdc9cc994328c603c4a8482f52b9d42be8ce80d1215e623c10d8f731dc225e2857d19d2eb242bc4b894132eb23e3c8da98e912e64ca4d2350af92ea5494afe903aa36b46741c48971282615dcbac8f8f220221bc068828731d225cc994874112f23c1c216826331e61534c8991b50aee22448578efaa36b64d4b2c80fb328646d4aaa519daeb23e3c4b8909d12de5d647c78971220221bc47d84ed233a25c44b794132eb23e3c88098e912e64ca44bc8f0732264ff4d23519d92ea54948ce979f327a5e6c4b9930b0d1e682a9fec96f0e8221bc4b888fb09da0a1c1bf98f327fa169ca8a593d90de5d647c7897111f613b4c9e9515a77e5452c47d7591f1e25c484e8979311e1fdcbac8f8f12e24404d008e6133f225ca730ce612eb225c4c478f8f21f66084d0087f72202086c8739b01012e44244ba8263071210b4b5e90cb23220eacb5d99571bfd67e68739b00b04325bcd0087f710de6082880c8fb0ed24402d00ce6112ea623cbac8f8f12e223ec143837f1ed240ccd0090fb33f267644b95a019c2225bacecc7f710de13b445999d90c824b34d0059f992ea0e140688287094610b44b8821b33f25e3487091b504ba0b7cad9820b2a7246bcabf82fb05f204c4cf481a6a1f74bbc4b84ec1947e2492b07c2df2b653986bac8f8f248625c2aaac97111f613b4aaa8e610ee2583aca9c87f32a540168028f06a44f4adc3da952eb59b098ccab5387aaf24e1a97bd2f712e13bde4b88f2509da1cac4378f57279a468cd379af7362a2404298901b1dee16cabd5db1510de14dcbd59acd244d584e4139544b1f73d5cc7d53f384b24fccb0996ceaeb35d644ba897110de1cac27690092e026432bacceab12e263a4af45627b3a625e4242886f0aee415c90c9465212a58247ab97f3064206ecb1353d790de25c439584ed20121b044bb93d70a6e24f43b787672eb2519c98597711d823d9487d584d88fe4ea2755c9711e4a13b439589730d8221bcd7b86410a623aacb5985b3128e252cc2650fba1f643ca90dd0691fb56a2ece9947f12e61b0443785770e82519482b9a4b3516486484a9a471eae2254b048f8920171894b2b932136264832af4c86f0e5613b432088f32b8e429474585812bd168463209959214a1a7496654cfadaa22fca674e038d82380cd0850a590de1cac2769a4120123d5ad66c767103a6b329cfc9791aa6418c937939ea103241cce494cea53b1b0449d9593319969ce493997727c14b869df95e9abd24b8478558ab92e6152c37e95449ec353dc7835a4f92e21cac276886f201214dcbac9a4ea21b33bc814910cb11f623c43c8f610a6e25c439598ab2eb2693e4b89a4f09da23ccd395af792e213b4ae39af6b11f25e44bb988f093e3cda755c9730a621bf475552f78c824bdac47c971311e25dc2508f3712f1623e7eb9a40a01314ac804597392e621bca32905724321d04d2396cf12361894cb9592b8cba2362c61d0b7318664aac68d02930554e16cfd9384a00b400480298d0aa2b54544b853c9a13a25c2a8ad07f0c2e40827b0cf8f12e24bbc4b88f6112e63e3ca8a909d916669029ccd5dd0e4257c27b0cf611e5a3e3c9cc88b312e213b443792ef31fa6904cec82e1119623249e68979213a44a4b518687259a40029ccc9711f1e4ca4276886f116663f4cec88cb279a674c78391290b021a1ca8152efa5de25da7b0cf610942117cd0b8978a1b70a1ca0a4f6192e23e3c9948f6121b625bca099a469ec3127ccae50db92e256e443788fb09da57c4aee9021119663f2958c973043205cc958501d9f660d8c1ad51e9825a05e48f44f8f9f1e40744b8903b21b6128c7b0548f872e523a86dc9711f1e407486d93991ec240ec13e8159334a25e280ed01d2792436c7c7897109da1c84c47929d210223cc45f88bd28f6429443c900b243657a4a408ecab11f4e6486d901d12f20e5cc47501da7923e3c80e99d312e25a6cd5b87b926455a6e86d841f1f1e4f248c98977049611b4ce9886f0b065a6c84a901d110a25bc9cc897109da1c84c849015258253f4aaa994523ca3ddc14882a30a7e4474a86896f1f8668647e88edb1d325c4aa86d10902b2461c026950ca79325c49cc896f1f1e4f24afe908ea79325c477c8f8ea1b76b9c7c790db2246436c7c793c9209a25dc4bc8f8f21b640ec4b884ed27324894afe815911e66814acc9089225608644b99a3910de22442bb9a492d7e3f4c9df951b23494f267c790db12e23d8643788910aee2174b5f8fd31cd5546e3679364a1b7) (ReplayFast.packedGroup 6 0x45bc606897912ee6ad4b6d8b0122366aacd169a4324ba4244d179a972fde44648318d47350a35ac8c28b171aa61cac3209271350a190439594971daa6ad488c92b9117a22fcc0f84ed11e64294cac90871e9d4ae64bc98b512ee0e2416a96df217a475478482730c82092c131910908da45b409792bd25720f02938cd1124e26af4a9a8fa3347e3a2c4609646a2bf630c7c75647ac8e457aa4bda8512e2190447999aca233630cd42dab5071225e413189771daa524c21682752212518cd4289712232490c7c75a85a19a6a14b2c995734d64d1cadf9497285e3f4404680812d9e11fc23a94352be2124cc4192112e09446676a9ab512ee09d44bc842d0712098c88c8977356a25c476a9aaf1df144668669957223225e44bb9ab52db625cc360893b116625e4b6d89730712098cd3996a31fa25b3cb3680932b7d44661cb9118aeb75d6cce98f56a30b4614abd8f8f11666462abdd1852af625c44bc8977356a5b6c76a918504e625cca6798b507120b54b6f82630c826b3c12590bd23aa3c24884846d025e45b47d483c0aaf75bc44b8518592f225dcd5a8ed5355e40ec13a842d29260e2413190cd2cb25a74d429347057e03ec07780f3230a4384b6784752b516ad6d5a896f2af625e4ccc957b12de15d4adb8970b33325cc4ba9999226a1b0ca37513592e654940b99134b56b6ad4abd896f31aa3e3c2ba972f2af625bcc6a8f8f356a46c445986550aea1b34ab2871b32c55cbe4b998e92e5d6ad64bc897712de55ecd5a837f1daa09cc16a836331aa3e3c1319a07335607cc0f791ff2af625bc2ba95b712e147fe8ff99572bc2414c4b85ab59daa09cc16a8363356955ee4b7957b12ea224448391eb1daa1e44840557b92f255ec8318f8f1a8e2c0488d9871345a68bc58a896f28823e8c8ad9253181a5fbc92a8b9934f2337c4bb8d532bea3444d518d1112f2098c8318d4712de25dc66f8d532d2e32a4cf99091351635ac9389abd2c4e54d2d51c973354663a4af28e031ad64ebad45c97904c60e5c21698e9351557d64b8897712de3b544bc957b1ede3e3ca3290a49edf09cc87a841f072e10b4251841902be5baaabdd8c32af63dbcc748972aaf725bcabd903b12e96a8ec659aa2aaf7630c76a89771ede25cc94b8975248625c294bc4a312f2524c131842d252e5baa7b7d8c312e23b54c3889771ede55ec13a95f512f2098c9ee569792de15dc3a0890711225a5ca4d973d222a16ac9fa53dda65223b4320896f0aee1d0445994f71ffe3fec4808905290654bc77893dd125a24cc83d898520ca63cc394960d229e1b84d4755f592f261c44bb8f6f2af625bcc618ed512ee0d8cafa837f04e60b5413188b3085a524c25198f32dd63c441d6815f02f2525c4b895f924863feccab9ac129053dbe4b788b328ca4a72701ce03357961c64b898711f1e3dbcd085871b1863dbe4b886411ede25e42178ed5248625d41318275350a61c48c7896f32564ca48e9896f0e824ca447688b30c8215dc516931311c653dc34e8689120244147fd93dd125a24cc77891a1130a1b7c3949a8ea3a725e48e9840f11da22cc76a8fff29ee3fec96e952f2baa05acaf951d382b225e476a9243334625d28c7c973090a04fc10c918f23a6103cc4a8973027e12140b9943f22623dc41058f409edf3e3c3958ed512ee25e4a4781311fcd6b3e45994f7253964ae4bc93e51da95cbe459972f11d621bcc95865b359d380e81d8ca8aee71cac29b85772ee613847014e8b89da23cc745533fa67e3dbc4ba4ed592e23b5439584ed35ce25d4437900925596b9ed739a4f1da96b26d64896ea5c30234c57507fb2ae3904bd455e989da1cac47986411d1569a6d348fdab5cf6b9c76a95e912e16b9ed73817d20fe25c4276886f1daa1cac80488f32042185497085811ded41fe4bb907f1d560e24ae9886f35ce273c0c18185269255e49de8f729d573aac76a4e1d9c3a5b3a83fd8e912f2098c1cb842d20fe25bcd458ed4a77b15dc9de5a038516680c8c853c399de40a4749507fa0fe25dc9e193de9ee73dcca8753c39daa6b9c0c289cf094621bc708896f12f20e1406893c312e26bdc9a4946309da1cac298804f351a40aa9efceab1da94ef6d7389cf1ee63b5404b804f02164ef42f393dea0ff25dc4bc886f1daa25c427688f30e56408430a93bf20fe25bcb6d8eaab40738e4d014ed59daa25d4bf5974d1f1d5fae7c78ed512ea5fac7c78ed512ea5494ba095fd10de23ac459975b1d463ff43288f891ff64adc3b4952f0f4a64caba0ced512ea3e3c4b788eb21013b567c79ae702fe3b540be97409dab25e476a8f8f31866b9c0bc817b27b625dcae99a6a9dab3b547c7886f11d65d6c48399c91ffa3fec9138f069dab3e3cc619ae702f205ec0b989cd1daa4f6c4bb817f33c225e4c61919105aa128c950838904c610b4d3596df32ae0eaca8496351c9a0be417a82fb1e1260941948e4721265514b8e81a31c764042cf0cf8f248625c2c61c8b332314f6e4bb8ed51f1e6b9c0b9817902f646444b7857710de05fc4758e9b2102631c9ed842d12f14f6e9ed837f20ad4f6e4b789730e8246bccab91ad20664f6cc618f190c463f4419499e106553b567c79ae702fe05f40b98973129a1fdcbac4ec19d822482bacc8b3124147fe4b991ff1bfd6b9ed739758b2c7692c7049657120a))) (q (q (ReplayFast.packedGroup 6 0x56de7b289710b0656da7b2cf6512e6086c4bc80972d7a6a140c3847b2f5a3b544bb956923c23b54d4287eb12f225cc23d81872ad2025c10d91232c9225c4c0694fb2a5e490caef9501335d47864ba94a32fc60e247d891e11f753d964bb88690fc625ccd4281871eca4b5cb2e897908f655a48e18f8f1daa24e4459960729ca25c49d399f70c2e3c2c78a8f09330e636296bcf651f1e490c4b84f6592ee25c43208f64b50b6a1496b923d20354b5ed4292d71f1e6574ae089770fce568480d929b0da61b5449c8977104a207c41593d521b2534aae0d2d71f1e65744bb8939350a406c3f395c112e6581c4bc8ed51166195494d913f2eca05fc8e1897132421c84476977d2c2e3c2c4ba98b51e2e0e14b2d942eb2bb4b5c7c7995d252e4b5ca92944512f2624480d9445252e25e4ccc896ea52f51144b992971da9511696b8f8f20366a143fb9444a0db25bc4b9808b20da38bc7dc52d7a0366a1496b89770fce570cade947b12ee24f429b87e710d25c6c40c885ca5af25c4d42901b247a406cd4292d71daa62a44bc943312ea0e14bb990a4a5af406c4b792d712e13dd636086fb1ee9523ea3199a2a0376a1480d948f303a25d2a47d48f1f1e667cc61548fb50a406ca4787e729f250e4d2f97aab33f6a1480d981d291e572c4b787e712f23b5413a9069330e667c4b9821b02e63de4834999f12e625e42168ed504ea6a14c0e95cb12de1f9c49e976529f60e24af18e0f2cce4ddc1cb95429ef33e3c49c976523863de41c490d6a037406cb61952512ea523c7c79a850fce22cc945897111da654c4bc93e51da9654e46c864732a55b0ea47901b1f1e24e4d4287e7249e22cc4b996c31f82086c1c280d11e523b5413984a32186438486a965d203a21a44b895dd2c0e23b4c4f4fc19f8225c2b61d48f350a605c4b74fc191da190446c4f6592e21cac49e87e710f23d947e096c32eed597e49e86c12cbd406ed42901b12ea50cc4b8501bb50a523c4bc901b12e224f429b87e710f223cc2768f6112e203441c28ed52ee642927b0d2231f6a4df280dd48f350a605c4b7595390d22224c0f885ca91f6a14a4799531f1e25c432087f728fe468cb2696572a5e5b044a28fc6b2a7523cd4289710c8222cc3fb99532346595ca9788831f8e406c4968928a91f523c4b85075917e22f483a8f60a91f3b544bc8977291e0344d578dff12ea0e14bb98f8f214b23cc32090a4aee70e5c13984a3083e50540b09772a14b13b439590a532b2421c9664dff92e250ccd42577384e6128ccd1815f20396abec61948f1daa6abc4bb548fb50a38444b758eb84366b24c755a85b50a523c7c7893d0a6e25e4bb98ed51bfe63b44ba837f1daa09cc4bc8263315a0344b8498ed1daa25e4c5698b512ea0dfc4ba897112f2523c7c786c104c66a1449e87eb29063f749bc88bd1d295c264b998eb090a025c10d804f2e123fd40858e5702e65eb26ffd80d0fd621a44ba95d71bfe641c3f5893d290653e4d2f590792e6025cb6d970923de0cfc1a299069bff6a143f58869243225bac83c973012e086cb5e848512ea05ccc838dff04e2012490c93869d2b1b04395893d0a6e21a4c0f8e9525d21384b2a92f9202666f4191926923dd62b64b8948f1f1e6a14c56896eb1db25c4bb9908eafc3098cbf08fb131da3c22b61ced50f265b0ab34d6690d49523ebb998c2a2ff1abc359917eb1d70e0c4b9809704365af4c755773aee6523cd42897934aa5dcca479a8512f23b541c184a304fa1fac43496412ee66a144bc943712e6528c04b821b05da0ba4b5e9a6b2f0e448cd64564192ea59044b98485012e44d429b893d27b247bcbc19023083e0e5c87a841902c24b449a4912332a9695683487eb10d2667c4b98485012e086c0b99a552f5a63a44ba91352246214c29b893d2a5e6accaf191ef2a025ab481196ccb33f1facaff9483127a3e3ab20c7eb2c8221a43f593d9333d59069278f8eb33f1b0476a827d09463f6c1cb8fdd117a43d4ccf981f28c659044b88f0f2ce550ded429773291e25e4a1b82631daa09f425188690fd624f49ec86c126f20e5c87a999f25a25f24a315437abfe3e3abb9da852ee63e3c4b795ff224625ccc748974aee725bcd429773224625d2bb9da8531d225ccbb98970a91f523c76a8979350a6abca1b8f8f0fd6486c83494fb356605fc36096c12bc669544b998252db6025c10d97ad27e64c32a1bc979350a523ca1b89390fd622ccaff97e912e65b6ca9254379daa523cd579a8512721fac45995ff1fba50dc4b997d9356650e47839825012e5b3c3b694591cf9523e4bc948f1f1e25bcd428f6f356a25ca7b7c6c11daa448c90d8f6f12e9523e4b79a85224657fc4ba98e912e56ad6d428ed5224615dc4ba929729f56a16d429ab51f1e25d49218970b56b6ad4d428975211e25c2d5adab512ee25e4a47985322bd523e76a948f292625cc04b821b2d7a12149f997531daa694cbc75753a2123c12a47c973090a05ccbd6515f9daa25dc4bc9ab522be0e5c20f824b29264424a47846d2ea64baca31812f0342067c0cc8193316e694c06696dd1d7a08042499350a2bf457c4b8530d92ea241cb67930d28b247ecc0a95012d9a460ad4ecdf51be225e409b9a9ca2bf6a149218974b50b25e44bb9ab52db625ccd4295b912e16a16d42915f12e2337ca4b8ca91daa) (ReplayFast.packedGroup 6 0x399492052759d2649d2d64c21b35916c2e4ba915930c93cfeaad8f3ea4eb556cad894eaaea34484d635989874e0bc4cc45263a4c65a44ba854ebae1a53ac93a568f994e5a3a93ad275360a6c2a79fce9324de56c493a970d360a3cfad42c979350a63644b98e11341a5b9c4bb956912de1fac4349218adcf3844d428979075225dcb738f8f12e21facab4896f1daa19044769123302e25d4aeb8fe6adcf55a44b789770fd65b9c4349218adcf55a44b796e70aee2234ce056e79c225b9c4bb4e119c2253ec7d69a85089e25e4c6c897308f655a44b784a12abe25d4a6889791c226a14ab4896f0942557c4ba82630aee113422798d912e611ec76a8fd720e6519443799d3212a5bccd239a332fe654f4af0907ea9f76a144bb8fad2ad225bc250857729f565ce4ba8429057e46baaafc5772abd3eb6d4289792d1225e4ab4896f350a63644b981771e6e3eb44bb59c1b38225da708d5691c2225baa95d1592f79533e8149262b1b36a144bc98d930f66a14c6c94cf12f205f479b54cfa99e55a4708896ea99f6a1422594cf2ad225bcc6c952b1f1e589e4bc85772abe25d4131962732e5557eaaf891f2da954ae459897111da4372a67da85299e127c4bc83a92a566362a67da8531b23b544bc84a1299e547cbc183b12dd55e0ed4284a131b254ac4bc54cfaad225d4a67896eb1b325dc3f598d92ad259844b756e7b50a0bac4bc84791daa09f41cc87eb2ad225bcb7391232f065a644ba8e4131c63ec2c6cd56912ee25bcbb498d91f1e5d84746ce8d2b155d86bb09a8512f211e41758e6927d625dcc6c8f8f0a6e24f43f5956912de21a48f78fb5108a3dd44b85761aad225bc4bb912312e96366ab4896f12ee63642bb94fab1b325dcab498d92ec225bac6cced531b209f4d428979075225dc49c87eb2ad225bc23c82eb24621d04bc2842d27d6098cada8e6906fe25c472d832131e6653c99590a0af0b25dc4ba9569224625ba918da8512f23b541d4956912de48c48918974b1b325c432098d89cb7396c4bb4f758e563dd4bc257618aee21a4bb05a7db57269f2c6cc8b331b139a6ab4857712dd48c617592309cb71dcc41f93d4a46325e421c837f04c611e49188e41087209cc9f598e31cb548a617892289ce739cc7378e68b60b3594d825a5b993a696a799cd6b1e6549d66b59274a2eb35ac8ba5751aea24992848d09124c96196c329260b04f5d449305263aea2498ababd757304d6ba623888c935d1496e895816d24b54e963dd93a4a99b53344ba5b09b61225ba733c4971ccd4cb6996896ea347468c4b84f2791363c9aac6c8f12b19540e4b886412a06138434b8683240604c4be2508792e216048435569b50a55a44bc953f02fa3cdaa74cfd73481399e1128e66aa7f55a4d4289791daa111c227844b08a254fc4ba951f094253a44b996db2af225cc10d96db1daa445c04580cd1f7241b4ae58e2aaaf355e445f88bd303e21bc81f5579aa7e25d476a9a85088e112c22689792af259947d8897107125a0cc57804904c646e2a74da85094253a47b288bd117e607c437903e9ecb25c4d42849f0c8212847b294e90fee1b04abc872b2ad23b544bc94d7126e24c4a9790dd2cea23d489b81311ea953a64bc95791daa6a14223953f12ea112c226966512e2127c227956929d20e241318fd12f4201248dc95e132b155e64b89a85093e22cc47690dca22f25cc10d9117027a55e4cb84f65b50a127c7c788b312e21904c6c51ab920a46aaa9fda85093e1284b6a88bd117e247cc0f886f10a55d263079748a10f13848439502acb721bc81f5569b50a55a422f89791f1e596ca9f8f6512ee05f43f3893d342e5734d2f9584aad3596cab489791daa25d41c48977127221a43f594e52c0e25c432088ed2aba4e9ccfb86170c225d9ca278729116623647ff95172a4e40cc85a94d52cfe540ab2dcf652cb64f5c7c7565b92f26a14ab489752fc63b54131965b11820ea4952565b9daa6a14ab48975071225dc49c87eb12e219044768fe72cb63c444bb88692ad225d44bc826307126a1423c8ed521a250e4cc3842d04ea59b4bf094d4acb73b54d42956912ea0e244bc89710c8223b4bf18fe52cb6379cd3588b311b1596e4ba897904c611e47dd88b32cb53f9e4ba897904c611e417582731166596eb2d994eaa7f6a144bb88692a7e1f8c7f389772a7e1f8c4bb9a85093e1284a7c94392b0655d440d98229fcf3e3c4b8864112e21cac4bb85372b06206c8f786db1fcd54fe4bb8ed5350a1284ab4897908f225d4bf1953f0732117c8b689711c5a27947f2812d34c2113ca7c897504c60e24a489a5f2fcd38b6a9f8f8f350a55a44bc8ed502fa25c439586410732117c24b84791c5a04c47f357e7809256a6b4191b89c5b45b44ba8263071269841f383e507c6435c0468323067638b471995a9035d54fe4bc9a852ad225d4bf1849f1daa098ca9f88c1254954fed42849f094243444b852a587624a947f290cd12e25784a9f50d1aad225e476a8641350a11e44bb94f921a25f9c2c0954f12f225d413183892bc248bcca7966b13ca5244024900cb29f25e4b35994eaad355a44b896bd1f1e1cac4bb8537350a117c4bc95b702fa3d9476a96891f9224f43f5886929f61b047ba96e705e20bcc7da954731a6603487981311e8955a6d42849f1fee25c2b5ed24312e1)) (q (ReplayFast.packedGroup 6 0x3f864138fe0b4ef52747b6536d9e6a4ee2777c96f04360e247de8eeea67f38244bb87eb267e4db470489770fd64cfc432921923fa25ba9b6d81b2fa6598483d896f2d5a043c0868979090a42f44b89a69b4826564460922ea67f38244bb8973267e1b04d345133a26625ba99fc97322d62f8499f8cef181a38244bb88651a22621c9b687eb31865f4cd2e966112f241ec58b839908f2418cced9a77352e5fbccc5826312e25ec47fb9a4132b25b646548919245e40bcb46845f12e6354c6a38c9322d62f84a0d8fa5290a337479d955b24de25e49cb9adb2b625c34d8291752e463ccc6b1938b2ae233ccbde985b27b240b2817c9730d82188c37d902f241644ac84997df1fb1662ec068974b5b73374d5d939719ba25dc749925135b641629b6c973267e38244bb8865093e24f43f5966112f225bc9b6998b2fc60fac4b8965111e6610ca3e90fd35d54db670489772a1625cc36087eb127a21944ba890712e223cc9e6936d266a2464987954526be3a949be84e532194cfe70489770fc64cfcd2e88252c9a6c5299fc9791c1225dc99f89750fc651fc9118e0912ee4cfcc748974a8ff6974b30907b073251fc23d966332ce686cc5795e132b225c2911ce0912ee25cc9119588a62b25c427586b1262a6272911c97112e6253436089770fc624f49118865117a234499a931726fa5cac98784e51efa4c9291ed83535413826704923d2a2646caa3fc9732356253436087f728fe3f5cb2d85a52a5e166c86e892b110623948a393210e6a48147ce86810cfa235a8d9ce090fee25c4b269a40ab3b550cc5755139c12544cace91fd12dd567670487f712e625c4360894d11e61904ace987b12f15676ace86d70db21b6caa291b30aa21394c7d5593aba669aac4ed89d12e14c9e4469326a67f222443287e310b56736c0f965a9cb33964ce64e099c124cfcac98e0912f25b6cb78896ea67f25d4bad96d4ade35bc44b84e099c1225d448389712eb64f32704d8e92b2725cc360959312ea621c4b98be1120e38247fb8b891f424cfcd2b9a973366614c60659b392f2630c8318d471aa625d48ac8ca7192645aca0d925724ba40a46778d112fde5bf4c32955b336625d47eb96d4b36753acad893c3306669a466f4e0992e6614c4b998872b2625d46538be11926303470499b3346a5fbcb7e929d209e2c5c6a38d11205233bc4ba9159194e324c8b5941b1f4a4974c32955b0d82354cbd896d9272e6b0c9e195b12e1a4e7cab88cf32f7a486c66f504fab26413c4ba529db0f625e2704d59312ea25cc4bc89071166382432b987b2539564e4b9985312f2564c831826312e61b046a396270712324cc43916b17c230346a998e1240e2c5cced9a77352e5fbca74941b1f4a52148148cef1a2225c4bd88ff72db232a4d2c9397304e556ca7595b127866aecd348cdea9d36384a748970a40f481cc1289730e821b04b67909310de51fc2bb946536063ff4d259095348e22547ab8f89238a595c9908ebeb1c3589c1c480b731c25a8cb138e39304a481a71cc39704c610b47e794af071202dc90796cf25c24534cb6809301ee3e5c1f1950f1c724384103940526715a8e72089730d8260944b8864111e66914b518925117e3fecd7b84ed0e564b34b5986fd20be19fc9064e41872e098c2168fcf295e0e2405b92e1229a65b4087804907c63cac10b940526a1481e4b9874128ca6c0cd2385cb240d6836679970d2ae24e7aa02cf39280a6832c70c42d2ba60e5c16c847931c2127c72098af1f2e3e32ac9d627071225cc475959331861b04459893b1d3665dc4bc842d2d4665b4b67832b01260ccc19790bf24426334c6c8f0d2d6e56fc8a6966d29223e1c0248415082e680cc6795f1059e4ce285fc979085a0e2405b849f33160ea472094911f2e42fab13cc0d12e625bc4bc96272b26630c36088b32f9a24ec93c94653199589e649988712e645ac5f0941b1f4a2c54d3b99db352e5fbca42896f205233bc6888d4720c65f3466f8f3b2ab6589c6a9958f12de25cc36082630e8210b41cb886f28fe15dca329b0320ae3ff4d2398c7349622547ab86512015563ea7595b127866aecbd896d8ab4721bcad15473a82651ccc86562792e625bcbe684792c4e49e622e839908f20b64131849f331610b4ae992792cda3e340c6958f34060304d439409317d66cecd99a76ab7f2304adf96a31c3a649a970c979072e0e24131842d2cda4b84b67556986de4d42943d46303f161264b78891309145364bc842d22996276275989ca8a32194a2858678e56619ad13c42d04c659627a6c9730e823d32bb8c74127613f7ea0997cb10ca3f7cbb899310ece689ac98c93d0a6a64c494356e7a3fa25bac17d82f306944cec279133295168361659880a62f4c5c4b850678e6a419a99fcb9933b666fc99f8b16ad1b0facb28968cb5d7518cb5757b399de40a4bd95af790de6bda8b4cb9912e22e1c8c4942921095ec6ced8b9912e22e1c8c498352f6169164b884ed0e566912d48c96f016e6a427a4c0b72bbe3d244b7582bb05645a4d7551dda6224742be6c7eb2f994596c0f9164b3230dcc03f8335332247744924e11a8c6401ac6cce750d8e633286fdad721bd3e2ec659aa0aac7558c7c58f069fe3635c7f85a67b4ae3fc2d3bda7734ad6a86d5c9aa134ce4932d6bdadd35ae5d8a732cbe312e6) (q (ReplayFast.packedGroup 6 0x1d04a0993e91ff65954d3a854d26426c4c9044f7bb29a25e497d897130f63deca28993112ee25bca5198e90fd624f4a4188bd11821b04492897926f2567cc3d837f310e190437386eb2a863e449fc935d12de69b4a6c4f9192f2098cc3d837f0c8266b47c897cb2b4a3ebc78695e125063daa7c8c96f1f225364c2095e134d965364bc92fb12e261ec4b9848511e665347bd8977127a63ac3f582eb301563ae97d897912e661ec7bd994d326263aac05d3eb30165bb4b95593192ee24f44b888f30fd6504c4328fdd32625cacc748fb5348214bc7ab4f7ba13e5292ca6c97328a34becc3d909f294a5142c75c97304c663ac4b7543daa8650f4460994ca8a325c44bb893d28a14bee97d89792d1261ea97dc97512e2423c4b8897525f63decc3d90b3051a0a3c47986c1120e1904c3d99c91d4622f495a9982a1674becc3d80c5216625bc1c1995f12ee24f436087eb124a252c4bc897112ea490c1cb98870c82241cb3b8f7b2f123f6cac68fdd117a234495a88651d963a2437e85351d6a515c10498b72c0651f441e8eb922fe65ec0ca9a1f078a4104cda934e9d9725dc432893d12e25cac7658fb509ca6a6a859d2fb0d8225c4c438741216625dc49e87eb124a5e244a5897712ea190428292c52e72241ca5399c32d6256347e285352d2942cec4389750c8214143a092c5120e61ec1b382d511224a8487690b321d6212c396893711e248d297dc97125f661ec4b9909f2329656e086995aa32b3dec4b9919512e23dec4b999bb12de25dc8918974b37725e4242988712ea241c320987b018a0d9c16a99bb31ba50044b78381302a5ca4a2c9007072e52bc103998f27124c444c18f3929c239cc0d89732a4e7354c4bc8d4720c649ca7bdc97112ea3dec84752b58e76537c95a5273ae1a49ca97dd08f12e93dee4bc988712ea241c4b886411ef625ccb3b86c125f623cc4b9987b25a2621c4ba89070c824d149e699c9117a3f7c0628975082e19041b3995f340a4cfc83d932f28c625bc9e087a9361d3f7e4bb8fdf127a69c443287eb070647dcc05825f243e024ca3152fb92e61034209897530f6621c9d0896f338660543a08f0b28b2665c97d8f3535fd3dee479897902be05844ba890730f603149e699c9117a3dec4bb92ff2ffe388a9a2c6c126894bfe97f897710ca626a98ad3152f1547de4bb893d0d821bf4c05935f27c255129b5d0330a0a4dac4b75345929a62ac9a253a186d609f499f50eb92de14143a086c10dfa61242a390eb2742213c8cd91f7242617a48a25a7190ca69c27efc97710ca1fac49e897512de1d0428297cb2ee22244a448fdf308a4cccb9086b120923db47718fe8ae5318f4b9458db9f66636a736c2871cd93dee9248f7aa67f128c96892a0b0f761ec99f91932dc961ee4b888f330f6603494389791cce11e44b8933f24da0dcc4bb86410fd6547c1cc9989071225e4131837312ee0dc41bc80b73506236caf0922f1f9e0f9c1f1951926a25de4a2f94a900924a02936d26d11e625c29fcc8cd117e22f432087412f9656949fc84fd0cda1a8a936d26d2a3e3ff486e526da67e4a1c4bb82d9049649b29dad3b51ec561eec3d87eb2cc225baad2d7cb2ca961eeb72933eb01b25d4a8f980d2dca4cfaa8fd51f0fd625e4c3d933f04ea4a1c24f95a5291e5f8cc3d8979250e4cfc13a95a52d5e3a32bf1d7e32cc225ba746d33f12f24a1cc3d951f093e09d4ad2948f1e1e3a34c748972ab4b0bc412095a4aa3f4cfc4bc928730f625dca8f849f291e0b9c900587b92f24a1c99f987b24525abac3dc96f30f61facbba8974b0f725e44bb987b250f4cfcb7287eb2c9a4cfc94390ef12de4944b8196e50fd624f44bc8389016e520c49196c112e605fc86e9825012e5ab4b6d97ad1f7a408c3c993d4ae074cfc92890ef250e25bcc74970312e625dc360921aa8b73cecd5d955b1d26516aa05c2750c8225bc1c4897931d20e5c13189730d824de48a9940b229a59b479a83e722663c248e390d6ae0709d420f824b2e0625e4c7492e1072e10b44b998250d8243fccc890bd277240648ea8e3b1e1149464ba933f24a25b1487790690fd624f44b7948323fa25ca928d80d2dc96b6ed6d8e8324a15b16b72933ea1df43bc3f59660aa5f556ca2dd5b1362943beb72933eb62b25e46a9906329d54a1e3fb928712ee3f74d8a88bd34be607c36390ef28b6208cb934ffdb4be21a47fe5b158fee6c54412952ea50f4a1c4b996c5117a22fcce65287a67e092c3fb89710c824a1ccd3933f303a25e4943932702fe1b04363917d11823d5c78694f4a2fb1fdcd8a88252a5d669ecd3917d12e241d479395fb0fee669c4b8864125c624dccd0872b0aee16c443197492a8145f68be88c1117a22fcb1091ab27c611c449b872b2a46607cc7d903f10a23bc4a8184e10b5a59d4d68931aac434cfcc0e932712f25884d64934929eb086c9249621012e53d478253278fee25bc8be88bd117e4c9a8beda4112e14a1ec74981db03a25d2810c5a32041649ec939286ad2b45fc8f756af893e5abcb4a9462aedf013ca8e59b792e22e1ccdb545191e64c5ca288976b2d71414c7b51c7807e0b04024810f238e426ccb5525199de33744bb8e9324a25dbc8be522984f648a2cc3d98721ad4cfe99f8e0912ee1faccfa593f890a5672cadc979217a0e5c9dc995b327d) (ReplayFast.packedGroup 6 0x22f4c3c935b26be51f4a849900a39f25c4d4296d5094625bc4a697932bd223cc087982535aa671c1c180b7120e48ec3208a2d12f24b1c4bb82091296251ccbd9975239e25bc1c184a3350a02dc4bc83e507c63c7c79a935523d2601497296369e3f0f8c1f284a312de0e0c05b903520663cac10b93512c6e3c7c14695053305473e8e791d11e6a097c83386a7206a660c359850326d65e6487b98972126245c488968b0a52675a8a4d1491e2e52a4c27912b042e40cc9d899b1206a3edc78586b51e6a1f54808906130b2512c9a85149b04a25e4784825907ce4742ab1c2251e015c364b888f31a8e329c320890719ba25dcab6894d19de354c64993972f7a33ccc1f970d273e423493e99c91d46617445e97072ac63032bc9c96f350a043c4b89825129a5b54d6a99c70c82241c5168979258e25dc1c184a3016e08244a5894725a20ba4cbd99751ed6660c9a398052f263cd48a4903320f20c648e893111e3e5412ce3c96f07066a1405b820912f210bc11097bb338e58b4cb78f2b02f2600cbd45ad5b53a25c4921894d19de3c64c128a2d350a25bcb6a92c712ee25c4c69905919ba643cc3d8b1734fa57dc5e68b871f26632c5cc983535720e0c05b890724762f84cdb923935aa3a4c7d0933d28c2494c92a9af31e76351c9358ca72ada354cd7c9a85025e25e41f48a2d12de5b5496389770fd625c4d3093a12e9e22f4d1d97011ead6be6649915911e66504ce49397117a5ef4ab18cf3181a60fcb83970d30ba6be49cf56d592e223ccbad9616af2f5e5c0fc5563b5ca537c8c09562a63f4d1c98f53e187f60fe48084e1f929a25e4c1296cf1c3e4f82cb5c11306de038ace3d9c7350953064bc842f075a5302a13c173284d5cc60bc9730a6676b7c9b19332aa130a34a845901a5a205847969a85018a08245169463268e3c3c03b922b3166640483e896f0c4a65aad1dda8512de128c13e890706d668ec10480c532f628b4b6a9035206654748259982adab1ba4b1852e5851e0a349a392931ed601dca795505b11218f4a8253d1a7a23c22d3ecbcd347a4cf4ced9461173225c45c39189306a69f2963c2d506ce128c062820922124b1c949828f051a057c0bc9983040644ac9728970a7a30a3c0ae93d0a2d70e5c4bc5241a482494c8b58bcd26794dbe05c9670a9b751f4a6d5a7792f2096482e83e734ed3ede34f8f35281a3edacebd9d7207962ce895873b21c155b6ab689790752127cc59982502fa4dbaab6d56d12ea2464b6a58b3b166113c179845705e26a14ab68975123254ec10481f928c65b52c59d56d12ea0b644bb8f4935093ede7db98b30d3d3d260628f48aadb25c4ab682d912ee114c22482f305e20bacd42987b041205f4be7897904c6244c48d982528ce10b4a31966d315e2194be998012dae3e5c2ca85931f763c4409696f6a8cf190448c9a3eadef5bdca33556db04a25e40be956d093e0ea49b7556d8c822464d1f57cfaf9e0824d4257cfb50a61ec03e8979129a098c48d98252f9e115cab657cfaf9e05f422f9586aadb0b6422489772ada3884aeb9a92ae4b6af4b929830a84b6194a129826b36f2e64cdb594d8b06542ad6dd3c335b549d679d9274a95b25bc05c94acb5b74e5c6779adab0f761ec4b851bd842e46f2b0fce752c3d672e3a0869e9e8725e42428f43339561eec3d994d09461904479959f2bc2236aacfd94d30f61284251959f287a25cc81b89791ef6098c460837f0c82423c479893d0d82597c1a983570fd6236ccab93792fe248babf6c96f2952023410b97eca87b567cc3d994d094619044798f7b12f2098c242943d206e22fc24284a30c8223cc821908f06fe098c062835306ae236cd3495e107ce3e1cd888eeeab3f61ec4bb836705aa13b443794b2b4cf5efcbcad7512f2a5ef2d1ac37f12f2098c2429249308267bcace4f7bb0f665342518975211e25c2d2bd4652fed4bee9f4932ca62f23cc4b84e139c2625da74ec69f119a3a7279fdabd1e7d621e9a6898326d325e421483e320214dd6a328f569d8f3c6476393752066424c9b455e986d609f49504f3f9e763cfaca6d94d2bd225c2ca6d87b12f25a24ca686c1310e25c4479931722d625e4c3d92fb06fe2e645c38fa133ba695c7bd8be1346a699cacf95ff127a4164b938fdb0fd621947ee8cef1a8e60944a588c1117a4ad46069a432fde529466e95a512de2c5cc1a97b12bca621c4b8994d34ce1b047ed88bd2b4a4bec7bd959f0fd63f74b93982512962304a5292b510ca24f4479897904c661ec1bf8641018a454ca06914d1e6a502c8999879262a42f4a3e91f71f2e617c9689982abcb5b64847995934d2579465495e107d20f9c79d983b2f8e616c749926b24e660fc67997bd272e324c13997e12d955696a0995a4a94b23cc4bc826330f60dfc32080c533fe529474382d5211e6564d348eb312020fa4792896f299a4c0ad33d88712e22e1c7d099dd34ae3decd1a8be1329a1b04479916b25f625e4131987b06fe699c32080c512ee337c1b399ff294a3a1c16a9029211e6904c61904332b23acc6498ca9118222fc6a392b51202241492b9395181a5fbca42965325f661ec4bb80c51d0e3decca686c1129a62acd7b565399de3cec7928b172f625b64d5d9397278649ac939910d2f7a594c9b99a4530ce4de43959087204a3b92792cf250d82))))) (q (q (q (ReplayFast.packedGroup 6 0x5bfac39d47312ea25e4a7b88c1304a22cc1f4938d02666a1483880772696020c797837f04c638fc71e966b086e10a41048911122e61cc8de94db08d23974bfd8ff523de47cc819804f108e51f47b593e6b0e751cc4bc897504c62304c1294f730e63cbcb3595e107d25c7c45e8917145a25bc3a0961f28323d5aa6dc97907d204bcd4294db078941c6d42897928e625d413188c1304a53dcc3d83e9271a04cc71f8e3d2cd610dc214812f0412244448b956d22e6068c0bd9071350a61eca7b947312ea2304c12897907d24e3471f812f0412068c2368977129a0dfc1318133145a4fac1918f6b21263c34b188f56a0e311b44bb8975269611a41bf820904c641c410489751e1a5fdc4b791bd009e39747f950719e0a617ca3e9a5710f241c44b791bd2ff560467129810a9ef53dc4bb95af1222245cab69a56a9ef56bca7b8917350a61ec04182092e6251cc4ba886f24324d2c7879374a9ef6a14c3d820901065cc4ad78979254e53dcd4295af1e1a3d5cc89891727fe16bcbb499d310de0b54a598970a9ef3c14787897129ee3d5aad7da8530f60824cef95af122e25e44a6947312ea098cc12896f0712397cb67808322125cc404696ad26965932b56cf0912ea0e2413192749cbf51cc4ba89771cbe3ff41448283268e6a14c3d947312ea2534ad7896f1f7a0e24c12897904c6397c7138f09009260b405b96ad12ee3ff49a5812d1ca23cac10b822520f2424c84d8f151222245c460921d1e5e515c41f833d068621147858623207a4e1476f846922e2477290ec94d12de51cc4ba982512f2098c72f921d12de2534d4295af1f7a02dca398975304a25e41318e5f1c4e3c24024838920f25ab418799df350a61ec104917321363c544bb8911122e23044bc894d28e625d4131982510f2384c9c292db2bc2497a90ed21d06a23ff44bb4e5192de25e44a6947312ea098cc12921d06a23ff2713c96f016e0e24c3d820900fa389cc27808d1ca265b272fda85129a51cc4bc95af19ba677c4598d472ada354cc12897512de0e24c3d820904c6397c4ba826312de02dc7ad8b171f7a6a44ced987b179a0e24b568be1260a68f45cc96d5267a418c654817902f607ac6068f952fde67cca3899572bc265644b84e5fa4ea3c2403e808d302245cacb6c04f06464d1c7199172a4eb655caf0995912e151c64b7838919de3c24bb69763309e0234b6c804f28e26af468892749eb725d44b783891eb652a478459dfab5e23044bc894d28e625d41319a85304a10b4c87914d30f60824cef896f071202dccb68e5f350a677c4b780b7304a2534a39820912ea245c143828b050a4d1c720897710ca105420b97969cbf46bccab8e5f1e1201f4a54808d2fda085c1918e6f1ce2124cb9693a922e607a420c4e41b50a25bc7208978b3bf51cc4ba891733be648c2c585871ead677ec129473350a61ec1048975118245344bc842d122e22fc45e93e933be2354469894d28e625d44609825281a3cd4ad789172066524402599caa9236a14c3d820912ea23048a6990f12f2098c784949100fa504406280bd01825f4c4bb97312a1d504646a88d312ea2304a068f35229a643ca08964cb3bf64d47b499df2a160a2cd4c934712ee511c1dd9686a8236a14104897912ea098c25192d125521a7ca609410a58f38dc7028f6aace302dcb3855af92f251cc4ba82632b5e2304c12914d23a25784cac8970ab5f0f9c4bc541192ea098ca089934a8e725c4a39908eadab4cf4a3098cb337d4f464bb824334f541764bc8397353a41749e8547392f20e5cd429473018a128cb6a897104126094ad792a9258e19044b852c7a58e0a1ccff99a3281a63a4a0a89771e6a23d43f5956710ca39eca44858727d23d5c9a952c7b50a0824a3980c509465b54c128979072e56bc95492c72daa25c4a4493e4a58f5b5444892c712e2252c4a397392ee2665c28299c30d66189437492fb233622f49da88f11d454d4e47193531dba1e9c3d04e7b92e239ec45f8e7f212e23fc516936511e65b54448956d12961fac432968b2906151c49a8eb720f94f96b6a8971145a69249f288bf26c94f964bc9a8528e60e5cc1293e50412031425196d52b5e4aa4963897110de571cd845473adaa51cc4b855af82b23cb420689070e8256bc79a940d33d6483a963d6d512e251ccd4289712daa28b496389772ace504c2c3990cadab25e44b796d52ac60e5c4bc5563aac66a1479096d4aac7558cc128a2d129a25e4d42896f2daa4b1c66e8977016e128c1c1987b179a2e1c7d0933d162e3e4ca30925312e208246779ad5338e2e64d3e98d3120e4624320983524aa48ecd5c8be1336e4524216842507f2102c2069af30fd665ec9d894c324863cec6a39a7712de0e0c05b8f17309e5fb4819945927f569deb3e9a772e964ccc2519a8512f243d4adc9982a66760cc4328e93266649ac91c970cb4ef6a144b8896f2daa60945168979258e25dc92186411296251c78490bd354a69dc89c947d0d5e1acc47990f70f42610c49a9098a29325c4c12894d2daa6b54ce38641120e634c4bc9a8512de02dc1c1914912de60944a696d535aa671c4b88383350a02dc483923b0c8228b408797932bd2609476386ad213640cccd855e992e26a14b6a84a312de5e4caf488f30c82241c5168979258e25dc8e787eb10ca6b94ce48ea31222) (ReplayFast.packedGroup 6 0x47ee8b591fa9c23128c1048e10adcf160c2bb96e6a4ff49fcb0c52a3a8fa2024951519992e22e1c91e8577162d5ddeb8397b50b4a5ddaa60d39729813ba61c1995ea3f75a244278921117e22f4c0f554d92de25d428288912a9a47ec7749198b59b25d42169acca563179c07156b792de02dccb7560bac16385c47588b30ffe2004b5b560b8fd625dc04182091c2e51ccb0497312c16385c3f59609326e0824a398977010611b40d1968702f66414b9888010ffe4ac470b87eb2c1264dc4bb947304125a1c04188010ffe51f412193472a1e25c447998e7225a52dc3d99638aa1f3c3498b8f572c721ecc47052b1a96263e495889712a1e20047868f971eae39aaa87d50f1cd623cc89688c11eae236c1e184e50f664f12b05c0b72bbe42ec4b7824335c64a8a958cf09353a4ac270bce17353a582c4b859cf92ea10d4ce7560ba8e625d4d4282090fd625dc04188011c2e639c21a87ff2c165824ae99687326e11b4b989905217605fc0b9817b268e25cc8c88f0d1f2e0144ad6931722d6443c784951122f64d9478b90b73441639e3f589771eae11b478681a52ba64d1a70bce1710021ffc3f58977350a020c104897528e6582495898e71eae22fc2368f0d12f206940d199372e62641421c826302f64d1cacd82431c9663e4b4289711e1213940259a2105a646e483d8389331a25bac73d8e721b94ac6d428ecf2561385ea3987eb350a58244bc918d33bd385670a8e1701c5677e104897727a2677ac20c97912ea098c1bf984133de3d0a729c07729e13aeebc48972afeb23044bc90bd2fe93abe7578ebaa29b45347298928aec745cc0d1847102fe2492970d4ed054d3e1e0be8f86aadb46244b84f8782fe05cc7c38ec0b52325bc0869a90a29b05fc0b990e31f0f45ac4b95573aae625da722ce4512ed61be06e986eb023219442d569da2d65a72a12c6cd22d624927f7c2091fdd5a768008924a90f42ecb69931ea997532ca435ae19e5a18f40fc54c1979a5302c12c88d09ee154c2ee59939bc637acb0a573fa7d25cfaa60d7bd21be699ab9fc975120e5cfa9c2c1d5270a25ca8fcc36d23f167ee4b9862333f64832b44d68912f14ace5e68b99170e3e844b89189337e635ca3097ef34fa30349598b16aa5b25d4074810d2a59576e4ba93ad2bb63c22b30c7eb2cc13b3ec3d820901063b3c8b5812f08da5a1c7238e3b02fe530446090112bc265644b854c1924239ac4b84f3f995268f499e99db28c23e54bf799f3247a3cfa71dce3f1c76068aa39d87b350945ae8b595b912e1677e9a39686a2d745accef9a4112e152fe9a394bf1e0945aed42987b22d6020c104947312ea5cc4ae990bb29823e5ca879347332553064a68cef28e632a44ba916b20523034d42987b179a5304c6b982512f26b84b4e99db28c25fbc4b88b87247a60ec7ca99f3284a604466f9abd27863e1c68895b11f020e5c8a683e731d22f84cdb990f2ada4b84bb1896f077a4ca4a098ffb252960467c39ae112f22534a39897504c660943f5981112ea10b4cab907b34b96046970966112dd45aed42987b179a53045cc98d712f251cc4ba842d1f0e3034d708d11129a098c654956d19de60944bb8cdd2bfe45ac6a3990f229a63a41f38be112e22e1c8c48fa12daa66fcbf78f95260a67ccc089abd2122556cd06947312ea3e1cc748be10fd666dc58b886924316836bb1995720f66972bb1cd471aa65db4bb18e932e0e56c4d339a0ca9836094a39897912ea098c7c39ae1085a5304cb4896f1cc6103cc87919712ee3954d815197a8e625e4d70996912de3e1c3f596609cc725e4a399ae132d225bc7c38e63304a51cc4ba919712f2098ca608159085a6b84d4283971f9e574c9e790bb1c3e407c9d44e6392ee1facb305197a32e398cae84e1fb04a25e4a39897504c65304d70837d065e3da470f98a0ac7f58fc16391109cab41ec72a912727e2655cb6996a6ad3b25d41318b17162a0e24b4e80f32d9d60465e68975247a5b6458a97630712655ac93c0b7324d48f67c98b99231248f2d70d9df35c26a14c3d820930223e1ccef8979129a51cc4ba8263145a6094216827505160a14c748397321e50348a68f3507ce664c7828e352d0e25dc3f591612f9a2194ba795df12de389cd448edf31663ef4c578f15009225c4c6791a9275a424c998903d0ede4e12cc9c97928e625d4c12894d072e45341f3990f350a61ec1048f8733be098c516807733265d3c0d283bb252a25bc1c48fbd30594a5690c97cd252a511acc9da8530f601dc10496090fd653cc4bb896f12e25a1c09899df145a504ccc98ffab05b25bc03b8093305a45cc19180492e596046cef947312ea05ec0bc919135c369044b84f879f0e677c86e88f312e13e1e251894d304a51cc4ba837f12f210b41cb990f050e098c8e88f8705aa25dccef9ae1127a11c4c9a940d258e655cc579a8508320ee410498112fad677ecef94f728e625d4460982512f20fa49c68e3f350a61ec0978209117a22fcc0f9071117e22f4cef981f350a020ca858976a0e3068c236950b12ed677e4bc94f728e625d4460982533be22cc1f482632cd65784d42812f1222245c8388f2f010661cc841947d12e20f1c32088f511b561ced42897928e625d4c12894d04c62304a7b83e9271a04cc838987327d60dfc1918f6b212628b47868f571096)) (q (ReplayFast.packedGroup 6 0x8248949a8512e223cc86e8209117e190482193d111b6462434a869b0d3a1a244608979318625dcd18846d010605fc0b9897322d63b3c8aa920d1ea63c34ce98f569ea74d1c1218f532c16068cc9681e307ce51b40258f4f12ee11b4d4280831d4a532a7a7cf5731ee13947a7896f2bbe08847de8f2aa2535a1c7a9c9710c8223cc0988f52a7a325c4479864111b6462434489791fee25dcd18846d350a020c9e884ed2252433c09894b5231a4d1a8c4d689170e3e844b89a31179a4cf4cee9461173223cc32088db2bc225e47fb8ca921ba462466f89772086537c45f8c0d1f2a5fbc91e9a8512e223cc86e88bf0c82410c46d8901120a57844608ff712ee13b4946941327d24dd47fd9a7524126874d1a520992e645ac3a0969d200215347a692090d023bf48678eff1dae2612946c97111e643744bb9a8534624f440418e0d0c82236caf088c112f23fdc236896f070a4a344b98ecf20d605ec9a3934b009e3d9a835c97312e223cc86e8977350a13b40628367041222fc320904311b657844bc8ff73462020cb43813122521ab434286810d0e41acc5a8e1534ca21bcc0f92cd06a253348028e9ca0d725dcd42808306ce41aa91ecd11247a25c447990dd117e504cd23523d92de2c5cc1a923d357a60ecbdf91251d9e4594276886f339a0e24b0494bd299a4c1abdfd8c32f7e5e52946c20902e64a34ae2956a9c1b0824b9853d1b50a25dc16f93d09c2b082470a8ff51c1a382caca50218b4a4082a63d07b111a531a7cacf952972456492e57959a8e337c4bb9795299d537e45e88bf29bd63e6c7c81a2a9bf537cadc5239a47255b4842581986e26062adcda85041225c4adc817331de6adcaf09357118261ec97695b9350a25e4b3c99c912ea64fccab89772d0e04c47f6595792ea57ac83d8263213e655ac9fda8512f25c4403e993ea5db56e4c77897912e212141f39a68ab7325c4adc8972b1df59e44b888f30c9667244ba8287350a25e4c74837f326a25ccd66903322d61b34c7792ed2ef61ceccff93b312ee1fac43290e32b4e234c91b86a32e4219a496493a6a5db6a149769a9d2ae5673e4ba804b086a673ca8882d334dd59e6b3c8971339225d4adc98e912e552f6b049937350959e6b3c94bca99f533cc68952eacf325c43258801347e6adcb3c891d23161a5c70d59c992e223cc8c0890733926924c54975b2d5e39947fb9a8512de5d6c79098a923026434400968f12f211c4232892522d625ccb57991732b5399673293cd2b223fdcd42896f2eb6490c4bc839711e6043c088810d02263ef485e997d04b22194c269aa51fc651f427687989ccb25bcbad91811cca64344009a633152241cd42968f0c964a4404196ff10ba25dc8498885111e622406d9452b09b25e41cb83f91f9e61348e855919cca192c4838f352b224604c868801248661ecd428ff72d1e08244bc839711e604bc09c8e3f12e645acbbd873b284a5d8c7b69acb08e24a44334916d277d4f367fb9a8512de5d6c79098a92302643448393cd24865fd44bc83971be237d409783e927c26a9480c83c910de51f42389836afeb5fd4b575453b50a514c83c912b20661a8cb558ebb20c95fd64bc9a85021e04447de810d02264ee4bfa847533a95abeadc96ab12e55d6e483975b27993996d428ff72f76674c8c0990cad1f1b54c8659278412649a8a6c7eb30f64532cadc10f32b55fd66fb8df32fe952b6a569a84a46702f46f59232b32737a4cc9552d81d654b296fc2d525bd60963a09824a97f61eca5f531fa1764c7a86bcdf121ad59c61049670ab2b0824aca4ecf9d9e6a128fcc49523f146f610491bcae6361ecb98549582f25252c64d16b319153ce0bd94f2af2b5e54b475a67b4ce5a3ad0ed87b343949069208e64aed361ec5e698d6a97351847ca94b8ab0347ecac05465a8ca5da47835911a066140cc8852c3970e48f27ebd4632c0561eec3d9a84b46361ecd4254efa9de68c2b44d6891fae4b0cd208970a6ef4ddc86bcdef1be6435aca6c96f016e3ef41c4956e9e6f19044b85a9f88366a7a961c97902fa127c9618f3712ed3f26479912e9da325cc3118ed0a5875a240be849f258625bcd42845f1f920bc4ca696aea55361ecd0e90bca5875a24b3057bbaf764b0c4b957bba3f65eec44892a905aa57ac4bb57bba2d625bc05c838304425eeccb78209094658b40bc817b25ca657c4bb87eb32c24a844b791fb2bd602e4bdd82211ed64fc4ce8831b30f94a86950986f2d726a7478452a9912205648fd8209018a128c954961928e6378c919850525b151cea3991fb23c60a3c949812d2bd6677a8f1d61909460314a39820923f657ac4bb8367010611b4caf939523c652fc189905cac3347ecaf593d0b0df25bcc379902a3f747ecb0c89730d9a53c42bb896ea9e358644b991fb02fe580ca7891fb02fe580c4bc93a123f605fcb018403082e0e5caef820921c2089410b8ea7109625c4479912f28fa5c54c2c933ea9e34004789946300ee53c2753d61912e65a248fd817f2c063a9c427884b12e24a3cb0c89732d1247ec0bf960302be0584104987b1f665a1c1df95ff34f54a3e4bb928f0b1666049d0896eac335864aef96e70b1a47ec0bf820921c244acb40897109466b84753858b245638447898f071d86665ab0cd8e912e95b9e4b7858323f947ee8fd96e712e5) (q (ReplayFast.packedGroup 6 0x5eccd76939eb06361ec5e6933d19262e649bd97ef170e60c2ba8d59312f15b66d428be130f62f344b88b871f42677498296d919265d44c03970733fe45a2ac9da8512ea25dc884808323120824b989592b06361ec5e6956d1f4266fcadc8c0d30626aecb7e8f8b285232a29f6d72512e645ac7c399612e295b96b729a84ad3f6a146f48ded02f23f5aa30da852e4a08247c38200a5a76a1405b8499044a4222c12d5b9181a61ec5e6897325865b648cc8b17304a5ed2b92d87b179a635cadc8c0d2e4a5fbc9699460ae4b25c4d429725018202f405b896f0fd646244bb880128265a7c9f65725ae4a6a143f589770fee49349e195b9181a61ec5e68ff11ebe020c814918919be33bc104897334f61faca5e5a7b9926521479d9a7b26523fec786917722c625d2d3dda8534f61fac4bb987b1a2256c47c087f70ffe6a74400930b0106462466f95b9181a2f341049ad72f66574cd3d8d112b623e04afb88011cee4714d4289730c4a1b3c3f5897708da5824d128fbd01064624104916b071245dc0278f9721363c2490681e331e94716c868974aba73fec7868e7522ee2c5c9619806ae4b25cc4b787410ffe2004985972528264fb4d4287eb12ee4624ae9897322d620043ff900130f611b404182091ff6189490693b712f23d5c1cb91c502625a1c942946d1f2e4d1a9f6c96f282664344ba55f7b50a69ec3f5897730f611b43ff9a9d10024c2c041918919be1fdcadc8c0d1a222f34104897322d62f84afb93b71c8605fc9f695451ff6424c9948625241a44ac5098b1733b64c14b6c9ad72f66601c1c48f9322ed6b5e6a39aed273d49363f594bd24995c96a099724a49b69ec3f58cdf19266aecd4e987b2b7230345e68be125a64c14b6c924d35ae60c4b7e916919514b4ed4e8b992ada66fc5c38fa0b53b1fac8c49a9d12e24b4c43789711c2e69ec4b790390b164e52969c7eb2c126a148c495b912ee0824041973102b225d4ae990bb25a63e5cb0a8415339e4622969da8512ee4624ae9820901065cc42369a2502b23c24969948701c2378c14580512a0d385ed428e172c1269ec3f5918912ee11b4d1281590ffe56e44b9916b1fde063cc7a8f092d6e224481c998d0b8a171c3128ff69c2f6a14d3d96090fd6385c4bb846d344a64dc784903b2d6d4e56400990cb26f6a14c3d87eb12ee0824b43817f2c1264dc70b808308da068cb98897322d63c5c9ca98f9291a4a14712887128fa090cd1190bb268e3f347868e9f1ff61884a995a7b8fd658244248971350a69ecc9b9938a253601cbd951639166458a9f6da8527da25cc8b5912923be11c4786820931ee6a149f6897322d644a48ef84711e1a39e473b987b04122194b359afd12e645ac8948e773542230473c91652dc225d4c2f947d2706441ad7ed34735fa394ca5f8f051e5e04b49798edf303e4fb4894897322d64bd4b2293852c256bf673b8e7922c963de4bb9189010663dc8bb944735fa25d2c88da851bda37ac8fd929312e2644495f53ed92e645ac89493ed2cd63372983da8523f6617c8c08974b1ef6a1410480832212090ca5f4e759cf239d473b84fd31ee25c27e4d07b0706216a9f6da8512e645ac89491df08e26a844608ec112f259ac4bb892f126a21949f68971282613944798fc9260e4efca3e8805205a3404cd688d3275a140c8c087cf0f9a47ec42d907b111e3b9c78190650e6a48343518f352d6e10bcabb93b8a75b6a144b793ed12ea4eb4d448f17352252a4c2793a722563b229d6c975351210b413193ad2bb6689c6f98401222566b664995b9181a2f8458b9a3d24823e94c3d8bcd267a25e4816896f1cea351c7868973335a3ebc4ba8ca9120a3d74cd497ef290a6b6cb6c9305170e615ad6dda8519de3cec4bc90631aa60824d5d939735b6516c9358d1129d6617cc1f934719e6394cbde94bf00fa59f2b35daa123be3b04b359a851e1a56e40418e0d2da625e423888c112e22344a57941312de02dca798f0504864a9ca5884150802105c8979089079655a4951566ba312201cb448fc912e144a6894941312e144a6d4287eb23125b844ba897701063c34104917712dd4db64b9916b1e2e4db475655b98b0656e28bbd73122ed5c969948ffaad6f5adcd425a5b9bee37cc12394c4aa5754acd2d972530555a26b449128ab735a24adc514dad124532a12d68928495a76b44969cab4f5a24ad35763ad125d8a79fd6891e7d516eb44945ab4af5a24d2b5b15ad126c52a75d68929d53b06b448ec0a73f5a249cf5759ad125d62bc4d6892f116326b4498c8ab435a24ad0524fad12493aaffd6892bfd520eb449482a7975a249e55757ad122492871d68921c56a86b448920a3bf5a244924ff782fe05cc8aa5263a4c63fdac12c5e13049622e1be988b23bd632e5e698cb35416346c249642b5735bf45e69ab935425d54d6d5a27b44e25d2c15d82b31a225daa60cbcd1f16530286fcbcd3586437cbab51d1a3a259ac72c91aea5874b0c4b8537b97c225cc5cc9a9733524deccdf569186d600f49584f9392de013c955570f979a6a84a6059c5816e6712c41cfb131065c3ac2bd8571f254246848969123753d2e21c8f4b244a38c2894c80310122492d18c33b1e113fde66f8977205246ea8c4d18912ea3fdc4b856b792de0884b5b518992e223cc32088db23121a244bb9a31350a) (ReplayFast.packedGroup 6 0x3f5c8c38f131e0e4c1ca0992bf230251f4724903312ea4cc4c279994a5276a14ce98fa52e4a47ec94996449eb76a144b9912b0e825764748825b1eb54a4ed428fa51fd6674c4b884a32526411c143815f12e645acb9291df125e24d487188c1016e426c76492571f8e3c74d4282871e42128c7b5984b1fc225e479a8263281a11fcc435257b50a3b247f599d309463e944b8897322d65c948ef892f126a438c46092931e5a411c143909b30f62f345cc8ff11926635c5c38fa133ba6a5c92b95b9181a5fbca42815f31b633745f0930523f657ac65496fd2eaa42444328d47016e55b46778f6b30965c3cd42828723f63c84b929a75112a173c4c290650d461aa44bc8f1d2bc23cd47b38263310e03ec780570f962e66dcc1a970f357233cc9358f690d621ab482c985b307e6bb4846927d1dd65c1cae394fe9ed36a144b98fa533a625c48b5972523be24bc49a92931e5a47ec82395eb050e0e147b48fa512e645ac46990e29ed31a8c8198f6912f13b267f599d309463e944b8897322d6438c46092931e5a411c143909b350a1acc4b9916b2e4a477c497893523f657ac14390e312f210b47b388d31d91426ed4283852b7202dc4b9912b0e8257641748e911f7a426c8c18049011a3c22af5d5eb274a1eec3de86b32cd1411ed4291fb10ca25cc8b5972523be24d4497897509da411c8d1976aa5276a144b9916b1f4a438c4608feb33a625c425180b72e4a0824cbd95b923f65a7ccc19993252654a4d428fa533a62e647f58971170e2f84c3d8bcd1f42677498295b925a6635cd4b8c0d2fde128ccc9969f252602dc84482171fe2324c92b94852b0225cccc1897522d6438c460985f28fa568aa94c64111a659144bc952920f66444a0a95a712ea48dcd725581b50a106c47a95b9181a47ecc3d8f211a8e128c64980b7179a55b45f0958122b257acaa58cef20f66b7c842923932be5ff4b839a5919ba4484d63952b30ca33ccc1f926b35da423493e985d0f6269928ccd5b9181a61ec5e691992a156b7e4b98bf717f26b7c9b191670e22590c47e9850b3a73e94d42950b0b46674cb92943912e25c944b9916b2b4e23cc72790009fd73facd359a8502c256e405b822121121054d428161009a037cc515a6b9bce37946f19a6b1fd63e94adc951d01d243546fd551d9f4a54742518dfaaa3b6a147f58fbd2a3a3c6c086810f1f4a618481a9a851f4a3fac7de810d30c25474087886512e24ea4998947d0eea25e4d589aa4a06b40d4d4295b902c2082405b81f902fe25cccbd88652bce25cc8b587d127da5c944b9916b1da21eb4c0853ed9e163ab479a840b2771579e4b8933128fa1dd44bc8401354969aed358978a7535c943d7981aa06b6a147f5816101be628ac30da852a3a56e40b080b7041225cccbd92d310ca0444087810d02260a3c8fd98a312e245ecc3090350f5e57aa81ac8f30f356186432986112f223cc1cb8799120e51f481a9aa51e6a4ea412c934caa3b6a140b0951d01d256e4d4280b704124b4c84490e10926579c20f824727d93fae7f58fa51bf725c46f38de51e1a378ca85897934d615f4c864feb92e23e944b98de31bce3f5cb92916b1fd624e4bab4febb50a3fac6fd897902c265d4bb7836b34b659c4784576fb50a3fac0268973094602dc0b0820932f640cc7d2976f12ea241c81a8f351bc6379c7eb916b1da223ccc49816112ea65d4a3e876f217a3c5c98450bd92f242f49f09aa49fd76a142518161016e08244b9997b350a54747d2976f12ea0e0c147886502c2628c8bd88f30f321dd46f1897322d63fac3b7947d32ea379c7eb890732524d644bc897526123c5c9b683f9354964a6d4280b712e6424c83c810b0a9a151c2828221261664a2bb7da8507060a3c0b0976f009e628c4b8917b12f2428e14788f3326a428c3e99300a73f6a14104817902be07e2d76cd4735da4e7a7ebda8502fe1b347eb4fa5b50a08244bb8fa52312128cc3d886f2e4a518c4298e4502fe3ba4b4385a533093ba647989709c8b168cd425463ae4a3e944b9916b23126a84251964c9f4b6a148c48977016e56e47d282d7324e05fc4b982092212518ccbd90891c8a5b4c7748df71f7a21bcb72972522d665844b8974b350a52bcb698083016e5c94104897322d6381c7008fc9243241e4cb5909306320c6c4bc915526a25272ba5d74b1e123c5cc7a84ed33f625e4d3588f321553e96d4280b712ee44247228ee91a224624adc8c0d2dca324cc3d8bcd34262e647f88fa510de40a466f972512e645acb0a919112ea329c8ac90d324ba5b54bf798332376214c80793c32b623e04ac98ec135ae4664894561590de5c947e4961512ee4a9c4bc5615b50a25dc05b91091c8a3ba48c495b91bee21bca3196152e963c244bc9a6b201e5b7aac9da852b7202dc104817f082e07e2774da85231225dc9498ee89c8b6a148c489772b7237b40bc99269bef6a148c489772b723034198910920526b7478d8df71be65b94649987b0106337cb928bcd04122f84722959322c625c2ac9d59312f139166a3846d2e6252bc722997d04925374438836f1a220b5cb69946325a65d44869900f24824cf49ff8cef1f4a4decd42946325a602dcb92897322d60884d098fef009a640ccb080dd2bce475cb8a537ba6f660c4bf793c3290a56c479d941f12f20e5cd4f973b2db2)))) (q (q (ReplayFast.packedGroup 6 0x126c24a89712e4a3e94c0d936712e6493c9bb9a8530f6082403e810d2ce200f415282a1268e5c549c0917307c60f94719945ca6ef4ddcaf09958b47f4cfc4b886411f4a3ff4d1f55a3ab4625c46f484ed350a324c1b598bd093612544b888f32e4a3e94a5f897530364d9c320897912e6493cc3d820922d601f40869671007a0a7415282a1268e45cc9c081e11c666204a2e931122e24724b8a86b5118246dc098914c9bd352fc4ba8c9304e64cfc4bc89712e4a3e94c0d93772bc265629b3c979297e25d49b3991f05d2568e99f89710c823e947fe9a3ea6cf4cfc4b886411f4a4d9ca5f8979073625c44ba82e905064eeca3e95a2a6cf3ff4d1f58bdb17a23cc4b8581ba0f60e14c0d58bdb50a62f410495b926ce4cfcb9298bd02b637a4a358f13297e236445f897933c64592c5ed5b9267e3e94c5e92e7350a4cfc6f588c111b65784a5f8975070a56a44bc80b712e625c413195d91bce0a0c174985f33fa49d48d78f5b1d2251f49d98f092e8a58e2aecda85118237a4ad494bf1f4a02dcaec94bf12ea25e4144804f1ecd576678293472bb2660c0968e37042e0894d428975070a25e4c3d820904c63f3c9b4901107ce616498195db1bde01f4a9b81ad08d25e94b969553311562f67fe90dc9bd74cfc46c4de99bc637a46f59ae1350a61ec6f58de32b52324ca5f8ca912ea4cfc7d280b72e4a2f344b98d112cc2606cadc95ff162e41ec60698bd33265764bb48d4733b61964d4b94b92fde5bf48cc939735866b74b3e985b1f7a021c31190792e86496ad61dac324c6556cd8a95b13056442496a55a9ab52378c6f49449267e3e944b88f37347e3c3cd2f55a992f225ccb92916b2b5205fc0bc975708e24dbcbb68970ab536a14a5f8975016e25e41c495b9041207f40fc8217044a56a486b952d267a60f48fc988332e64af47fa5973b50a0dac4bc897504c665ccc418ff5258e4d34c43945d303268c299ecd11297e25d499f8979267a0e24ad499f12b7261ec5e69aab1f4a25ccaff94ef19ba33bc8318d531a8e30344b88b8733ba3cfa95ec04f257947e68fc9a84aedb4cfcb92964d348156a6a5f89752b7261ec5e6933f12f24cf4d558fa512e657fca778cdd19de418c6a98d47181a09cc4f28d1112e22e1cad4976d1e7e6776b308b16ab5325d413183892b514cf6d4294bf12ea0e245f08b871f4249044b8933f1f4a56e46068ca9016e61ec1049aab267a098c5cc99dd1ebe67cc79b94ef19ba5edc6f28ded02f20e74aec81f91c6e4da49a694ed04e62794c1798cb357a4244ad49a66a9db6a14112821729da2f84c3d8bcd12e22e1c7d094bf35566774982933f1f4a25d479b95b9181a49047af99f3071232a486b952d304a6af48489a67307a0c448fc945cab5301247fe95a8a3f311a421191f8b4cf6a145cc8be130f62f344b88b871f426774982982512e657fc6a395b9181a32a4ab69a66af6f6a14a5f933f1f4a25ccaff94ef19ba2f84c3d8bcd12e22e1c7d09aab33ba4c1479b95b9181a490499e8f5f33e62e644ba83891a8e32a4ab68fe521ae6094d5e90912f6e43d4d33cd11305e556c8429b152b6260acd33950b11e65ddabdbda8512ea0e2405b803d009e5edc7849671309e0dacae554efb50a25d41c4820901060dccb988fe5254e3c1401e804f2f6e53ba99eda8530f62f345c38fa1267a52fc4ba8be112e65fbc95999a900a651347d88f4aa6df6a14a5f89751fca0e14c1e82e91e0a4dbc7cc54bfa67e423c4b8536fb50a0dac104807d26de00f4a5f5835b06a519458b5449b50a02dc1c18f6b35c237aca2450f5a1ea6b82c41da8530f60824c41533f92f26a14b92933f33a65f343c78fbf10b641ec7d2950b0f2208244b9916b082a661c99f8fa512e241a4ca05987b30e51848a6813120413efe4b88641350a25e44b897cd1f4a02dc10489731f7e47c4ad098b30e6a1d0c0bf9788ab435f34ce9897912e23efc8f8878d0f1e56847f5972512e645ac9d88f171f9a05fc9a38ea929263abc8fa4f17b50a56e405b820921c2089410b99d312e225e47df8397083e5f343c795a12e4a25cc3e887d30f964ec47858f17273e0904a49979d2e2a53141f283e3007e4b829cfda851e2e56e405b820921c225e41cb939f33a6107cbe6878d0f1e3facb928f05324e01dcbce8eb534b611c4862979106e20a7cbae51f1af9a674c4ba82c3344d3efed4280b72b724e7cce997cd0f1e56847f59725041225cc13d827505220a4c7df934712ea01dcc5987d10f9653bc9d88f0b34b6649cbce533f87066a14adc969f1fd6674c13e836b094602dc7b5835aaf9b25e4adc9a852f9a5a7c1cb84a333a63fac05b933f02f64d1c1748241307a51248f8907b28b2412299fda8533a609f41b5933f2c055f36d4289732f9a1b3c7d288652a16607c2d1876725fa1e8abe6d72512e645acb269aa0af235e44d425461ae4a5932ad0da85044202dc10499d32b4256e4870817f02b2518420f8fa52e4a5f34c0896b720f652a4b92897322d665848ef84711fc625e2ad0d5b92bf9674ed4299d309465684adc9a12af135c944b9916b2eae5e2449a9030a5276a144b986cd2d3e6b848fd8f1323024002ad0cfa52e4a25cc8b595a125256b86d4293471ca63c12949da851f4a3facce98971094602dc1048973252605fc36786d135c20e0c729886523f6) (ReplayFast.packedGroup 6 0x5cc8fe90e112de577c06080bd2176461c121915112ea6b8c7a494469f2f6a140608f96ac07580c7d2896f2e4a21bc90c5603ac0625cc8b59725206e6a8445f8fa512de462445e9464a06f25ccb0191891f4a25bcb929037122a695a81bd603206e25c2b01da8512e63e944b7960319de154c8fd9a09265a40ccc9a8978ac076a14b0189751d063e944b789730e8256e48fd97bb2d3e25c47b59a0b265a612484992331e0a3c4c98589071f4a25bc4ba8505112243b2b01d603085a25e2b01da851f4a25bcb018971018a0a1c741815f02b239b41b5941323f656e444092d11e5a67fc4bb837f12e608243a0972531e605fc80090e11e2664743b38f05310a4cc4919903321264b64d2893b3233e42e485b8eb11d7247d2c79c979350a3a0c143837f018a580c0af91fb02b225c4736836b1f4a25bc4b9874133fe25dc1cb88f31e5a63cc9d998d1359a2204968936d2e424c7cbd1947d0f414c7ed42897322d64c7c78293b924663cd48ab5603ab726a1425182871f4a25bc06289732c0637941bf8e832e4a45acb4f99831ed63e141d1835b2f461064440947d076e25c4d5088f3225e40447ab8f351e99580ed42897302fe1b34b014de5885a25e2741ce831bca46346f28ed1350a03147cb89731bc6379c7eb81611f4a25bc251874110ca668cd4280c5051e0dfc0b0929900a256ac8bd8971214625e2cd1c979085a25c4cd188f32e4a25cc8b5936d2796241c9b8968a9da325cc6f18de71fae3b428c6c975231a10b44bc518db50a25d40628f9712e6378c6f38fd702c23e944b784a30e825c948b58971279621944bc918d326a0e5c81990db27664db4b908f0b0ede6852768da851f4a25bc4b9874122d647ecbdd8505120e3b44aa64de5b50a3a0c4b98de31bce3f5c6f28fa512de031410484a30e822f8458a9a3d24825c94c3d8bcd22d625dc66f808306ce4b7c8148975194e56e48fd88912f763034d3e99b725863d7cd79983b357a6c2c282949b1e8e3a4cb4892b11926601c8379159221a33ccbda8f812e0e3bac93e908d2eb26bb2741da851bce37947d2896f12e6128c3a08e831d0a3a044bb92df361225d2740cde31bce25cc7eb81611f4a25bc25187412e4a45ac9e5897112f20a3c74099a3334a65fc4ba4e819d023a0c27588f32e424c027d2da851f4a5c94c3d820912e645acbab89772312020c4bc846d1c86391c71d8f8732c24f84b49575792e65d5c368924f2e4a3e94aff897902fe1b3ca85916d08e23ff4a41516db50a61ec097820907d2390c8b6807711820e741cd83971e0a25c479b8f0d2c5e5cd478395e1078251f473e9459228225d47f290ccaa1725e4a8588c1072e4c5c86e550baa1611c492789732e4a3ff4a41550bb50a493c7d288652a1625ccaff8979205a4e0ca3e85a30f315d5e7d28973249e57fc4bc83e9025e5c948b59757354211c446088bd117e6984b499ae911ea542c43287991d1e3a84ad38ea52a8a6a1478c972530f608249db80831d2e47d2927da8512f2493c4ba987b1f4a57f44b886411e4225cc767826311e6236c48295e107d2610c09783851e325c94104916b10ca236446090b12ec601dc9a590cd235e43d4c8f892f126a2454d7491ad0f421cd4c3f4f219f4a493c4b8984311e66a144bc839712ea10b479082871bea37c4c9a8263321e3f3c9dc9a27009e42c423f8e3d35c23dac87a91bd2776554cbaf584391e61904b928973308663244bc88c1292a0fa40999b0711b5610eb4f88db12f257841f48133073a4042c8fd7251e0a4d2c17493bb323e51f44329842a35b25cc8b588db2bc2240448291ad239a46bc8198f35241a3ab435490b71db25bea927c971350a3e944b99725249e04bcca0908f118222f44bc83e91ff2698423891fb23025a727fcc979328222f4460908f12e65c949278fa522d63fe4b49847123be5a7478692929ff36a14afe8ff9211e23cc4b998d32b7219044838fa51be23c6405b820928ea0fe4b01997b10ca05fc9b690f8abfb3e94b928973249e04bcafe98c9284a25e4460847107d219541e488f5280e4e72afed5fd1ca6423c4b84e5392ea3e94b92897322d6394ca5f9961273952fea5f89751fde394e21c89789fdf6a144ba8fef1ca6054c9a5963328d552fe7d289732e4a25d4c648979118210e49ce4fa5b50a02dcb928fa5297e25d499f822100a66534c0d8979237248947de956f02166394b3051b992ea25e44b8843904ae46e4b1e9302b29b3e94b92994d338a21a490c59c5b38a4cfca5f8975070a09ccc468978b29b6a14a5f8975267e65341c49a851be652fc99f8221016e64944bc59c5b50a4cfca5f99c512e94cfed428be1267e61ec4b992b3297e32a4ad196fd26ce56e46068bcd17323fc4c6b956d170e3e84cdf9a9724aa67cc4b886411f4a5c94c5e924f12f2418c6a98d4712ea08244799043347e125424d90dd118222fcc1a908531964e5c86f926332b25784a609a85297e25d4d1f93670412020cb98937705126b829bbda851f4a4cfcc5e897111e619048219a3f21ba23049bb80b7297e25d44b9972512f2606c276930106ce020c23699592bc245ac70a835310ca53343cc947d2d120c3480095c9333660a2a60ccdd2982098c7e7982b24d653ac93f83572cb24334b1f93472e0e55647755377b50a52fc4ba9a3f04e60dac99f8979317a)) (q (ReplayFast.packedGroup 4 0xd4c4ba91d9343a6104a6384852b3965668fe897111826902af0d5e132b14766d42960302e601dc04a91d8a13f6a14b0198e920f647f410d896f112225d484f897112f2098c2429a1d3482656446095e123a163a6c7491fd0afa16047ab8970b1d347ec4bb87eb10d221728fec97111e66a14b0195b923fa25bc8fd897702e6082432098e912ea60547a488912c2e3b8c8709427117e44acb9f4f579eae69028fdd603350a47ec78695b90fd646248fe896f10021ffc924987b02e608247c48971333a39d4c8689749e1b47ecd4296030fd64624786987b1002020c0b9820908da25c4c8297111f2e64344ba51fbb50a580cadc91fb231225e4242943b2c066a148fd8979090a4624104808312e25cc49ff92a72c06462484f9660a54f4a9c85d9219211e2194d34897535123854954521990d24862a1dc96f287602dc04b821b28ee577c70292aaa3f7580cd4295b923fa25bc8fd886f243147eeb019a85018a0b5484f84a323f64fbc83d886f10b94aaed4287eb255621a483d834f10b5577ed42960330f6577c8c487eb0412020cb98817324925b4c782824330da1fac7cd9548b0db61b4d53924b05ee3d64c85832d31765c42c36da852c0625bcc3d817330da11b4041830d1fa26acc7ac55498aee5522aefd603350a56e410480832e62) (q (ReplayFast.packedGroup 1 0x3140b9820912f2427c0fe83532bc22244444896f090a3d6404b94ad02725f0aaf0d1fd12e25784d42960332b263a44bc95b902e60314104909f03fa) (ReplayFast.packedGroup 0 0x11fd350a47ec4bb87eb2c9a69044b85a85b50a580cc74907b2b72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408084008002400000080002000000000000020008000000820100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408084008002400000080002000000000000020008000000820100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408084008002400000080002000000000000020008000000820100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 59, 87, 101, 157, 175, 202, 205, 219, 230, 235, 243, 250] 0x408084008002400000080002000000000000020008000000820100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)

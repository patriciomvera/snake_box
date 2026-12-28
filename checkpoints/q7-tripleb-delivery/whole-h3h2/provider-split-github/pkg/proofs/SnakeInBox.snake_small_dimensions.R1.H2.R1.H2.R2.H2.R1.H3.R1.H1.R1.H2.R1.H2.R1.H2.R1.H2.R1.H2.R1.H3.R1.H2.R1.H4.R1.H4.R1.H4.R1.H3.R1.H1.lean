import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc7d8830e)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xba1540e815)) (.fork (leaf 0x1be2844f81f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfbdf03de)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xe25bd24e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11161b268)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d239454869)) (.fork (leaf 0x19a2744688b) (leaf 0x140850))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd5da4346)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x20238440861)) (.fork (leaf 0x16a2b4528a3) (leaf 0x153876))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x106e0640a)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023fc60881)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xeddd4254)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb7d68236)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x11de34270)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 24 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x14622c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x122814)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844f899) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x101dfc260)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422644b889) (leaf 0x14685c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe75c7250)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc728e3)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1368bc)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdcdb224a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15787e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10c611266)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x640a813024043084)) (.fork (leaf 0x1ba2744d895) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf4de2258)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc0d7a2f2)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x125643484)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d239c638a7)) (.fork (leaf 0x10617b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcbd9031e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfedf63ea)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe45c1380)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1a233c668cb)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x113e2043e)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15e2444788b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd9dac248)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3345688d)) (.fork (leaf 0x1ca2d452825) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x109e0c264)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x5b036)) (.fork (leaf 0x17627c4d81b) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xf0dda256)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbcd722e2)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x121e3c272)) (leaf 0x1be36c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [109, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e23a473869)) (.fork (leaf 0x15226444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x123816)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x20230440841)) (.fork (leaf 0x14227448821) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x103e003fe)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xea5cd252)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x11a804)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1378be)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13625449883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722c454889) (leaf 0x2b9))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x10e615428)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1322240c809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf8dea25a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xc4581300)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x128649276)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 16 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(inc h 34 3 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc9d8c240)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xfcdf23e2)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2644b893) (leaf 0x148689288))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe35bf37c)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba354668c5)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x13583a)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd7da8248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x154878))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1328b4)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x87)) (.fork (leaf 0x1b627c4d893) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xeedd63aa)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb9d6c236)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11fe38270)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d239c728c9)) (.fork (leaf 0x18628c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd1d9c244)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1622bc1882f)) (.fork (leaf 0x1c22844e899) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x102dfe3fa)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b22644a889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x129822)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x117e2826c)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x16228448889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12681c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622a453889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10d613424)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x12620c09803)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12d8aa)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc2d7e23c)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x126e46274)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2022043f879) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xcdd94242)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844f89d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xffdf83ee)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe65c5250)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c6b8d3)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x114e22442)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15e27c4788b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdbdb024a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15687c))) (.fork (.fork (leaf 0xde19c23827) (leaf 0x10ae0e264)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x73066)) (.fork (leaf 0x1422744d895) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12c828)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x11d88a)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13a844)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 8 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239c54869)) (.fork (leaf 0x13623445883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd4da2342)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c62ac51883) (leaf 0x152874))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x105e04262)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1762744d893) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12a8a4)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xb5d64234)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x11be3026e)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2744a893) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xe0dba24c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762bc568ab) (leaf 0x63e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x110619268)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xfadee25c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc658523e)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12a64d276)) (leaf 0x1d239462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 10 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 21 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc3583b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x120810)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xfc5f13e0)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2744a815) (leaf 0x144858))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xe2dbe37a)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x111e1c268)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15a2744888d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x124818)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10760740c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x85)) (.fork (leaf 0x1b62744d81b) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xee5d5254)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb8d6a236)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x11ee36270)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 24 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14624c41803) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd0d9a244)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1c22844f891) (leaf 0x150870))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1025fd3f8)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1181f7)) (.fork (leaf 0x1422644a889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe7dc8250)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb0d5a2b2)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11762726c)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f63dc798b3)) (.fork (leaf 0x14224446889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdd5b324a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x10ce12422)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2744d81d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf5de4258)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x11e80c)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x126645274)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 29 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021fc3785f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x121892)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xf616c1d81b)) (.fork (leaf 0x14227c4e899) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xff5f73ec)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16e27c4b817) (leaf 0x14585a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1288a0)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c678cb)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x114621440)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x141852))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12589a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xce18c23827) (leaf 0x10a60d264)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf1ddc256)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xbdd742e6)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x122e3e272)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f23a473869)) (.fork (leaf 0x1922a444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd45a1246)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xbe15c27847)) (.fork (leaf 0x1c22844e821) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1318b2)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xeb5cf252)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xb4d62234)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13a2644a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xe05b924c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de39c578a7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2bd))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1348b8)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19222424809)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12e82c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x11f80e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x12964b276)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 16 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xcad8e240)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xfe5f525e)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe3dc037e)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be35c678c7)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11361f26a)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2744680d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd8daa248)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x10960b264)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x5602c)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x12b8a6)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x1398c2)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d239c72869)) (.fork (leaf 0x15224444809) (leaf 0x13f84e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd259d338)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822844e891) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1035ff3fc)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1b22844c889) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe95cb252)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb2d5e2ba)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x118e2a26c)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a22c448889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722a452889) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x10de14426)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf7de825a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xc357f2fc)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x13b846)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043c841) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xced96242)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4e821) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x130830)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x117197) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe6dc6250)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63cc6d8d3)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x115623444)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de39c6786f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdc5b124a)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1722dc4c897)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x133836)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x610a212422843084)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf3de0258)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xbfd782ee)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x124e42274)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f23a472869)) (.fork (leaf 0x19a2444688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd55a3344)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1a233c2884f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x106605262)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762744d88b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xed5d3254)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb6d66234)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x138840)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x12781e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1722dc5a8b3)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c4d897) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfb5ef3dc)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xc758723e)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13c848)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 10 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf61cc3585b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc8589310)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x13a2540e815)) (.fork (leaf 0x13e26c4b88f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xfc5f125c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xe2dbe24e)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x17e2ec5b8b3)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11161b434)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd65a5348)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xda1ac32863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x107607262)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x5)) (.fork (leaf 0x1762744d81b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeddd43a6)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xb8569236)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x11e635270)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 21 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 17 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x18622c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x122894)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xee19c1b827)) (.fork (leaf 0x1822844f891) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1722644b889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe75c738c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3cc738e3)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x116e2626c)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x14224447889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdcdb2362)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x16e2bc53827) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10ce12266)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13a26c4681d) (leaf 0x14b866))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf55e3258)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xc157b2f4)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x125e44274)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x121812)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xff5f725e)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x128820)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba36c668cb)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11462126a)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da3345686d)) (.fork (leaf 0x15e27c4888f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12581a)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x109e0c416)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x5d03a)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf15db256)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x12263d272)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19226444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x123896)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xea1942a845)) (.fork (leaf 0x1822844e821) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x131832)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17627c4e89b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xeadce252)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xb4561234)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x11a62d26e)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdfdb836e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d22e454889) (leaf 0x2bb))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x134838)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf95eb25a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xc4d82302)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x128e4a276)) (leaf 0x1ca38c628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1f61ec3585b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xca58d240)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xee15c1b817)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x168eca592))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12f82e)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe3dc024e)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da394668c5)) (leaf 0x17a2c4568ab)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1358ba)) (leaf 0x1be35c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd85a9248)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x108e0a264)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x4f01e)) (.fork (leaf 0x17627c4d88b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12b826)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xba56d236)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x139842)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d239c728a9)) (.fork (leaf 0x13224444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd1d9c336)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1422744c821) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xea19431825) (leaf 0x1035ff260)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1722844c889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1298a2)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11862926c)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e638c698b3)) (.fork (leaf 0x1a228448889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xdedb624c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1622a452889) (leaf 0x2b3))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10de14266)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x14620c11803)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xf75e725a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xc357f23c)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x126e4648a)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(prev h 33 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2022043e841) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xce595242)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f89d) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1005f93f0)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x10d197) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe65c5388)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x11562326a)) (leaf 0x1f23644c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de39c678af)) (.fork (leaf 0x19e27c4788b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdbdb035e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3545a895)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x10ae0e41a)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2844e89b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12c8a8)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbf57723a)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13a8c4)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 19 1 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e23a472869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x105e04406)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x10ea1b)) (.fork (leaf 0x1b62744d893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xecdd2254)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xb6565234)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11c63126e)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x145683286))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe0dba372)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17e2ec578ab)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x110619430)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xda1341680d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfb5ef25c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc6d8623e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x12a64d498)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(prev h 34 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c718c7)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x120890)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xbe15c0f817)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xfcdf225c)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13e2644b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xe35bf24e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f63cc5d8b3)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x111e1c436)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2744888d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x124898)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023e440879)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x132834)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x7)) (.fork (leaf 0x17627c4d893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee5d53a8)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb956b236)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11f637270)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x18624c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd159b244)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844e899) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x102dfe260)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1722644a889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe7dc838e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x11762744c)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1a224446889) (leaf 0x142854))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdd5b3364)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x15229c52889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10d613266)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x11620c05803)) (.fork (leaf 0x1ba2844e895) (leaf 0x160eba296))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12d82a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x11e88c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x126645488)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 29 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(prev h 33 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021fc3783f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcd593242)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4e891) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xffdf825e)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe5dc4250)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x114e2226a)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdb5af24a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x10a60d418)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x72064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf25dd256)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x11d80a)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x12363f272)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1d239c64869)) (.fork (leaf 0x11e23445883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd4da2246)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xee19c2b847)) (.fork (leaf 0x1c629451883) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x105603262)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x13e2744d81b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xea15429815) (leaf 0x12a824)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0xb5563234)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x11b62f26e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2644a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe05b9370)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2bf))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x10fe18268)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12e8ac)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x11f88e)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x129e4c276)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee3a473867)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xcb58f240)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xfedf625e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea3545a875)) (.fork (leaf 0x16e27c4b893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe45c124e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de39c678c7)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x113e2026a)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3946686d)) (.fork (leaf 0x19a2b44680d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd95ab248)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16a2b452825) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x10960b414)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x5a034)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xf05d9256)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x12163b272)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19224444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd2d9e33a)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c22844e891) (leaf 0x151872))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x103e00260)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x1478de))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe9dcc252)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13783e)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1da394568a5)) (.fork (leaf 0x1d22a452889) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x10e615266)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x12222408809)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf85e925a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc3d802fe)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13b8c6)) (leaf 0x1da394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x12622c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa611421803) (leaf 0xcf597242)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f899) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1308b0)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13225c4a889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239c728e3)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x13683c)) (leaf 0x1ba36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdc5b1360)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1338b6)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2744d895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf45e1258)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc05792f0)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x125643274)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239464869)) (.fork (leaf 0x15a2744688b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb215c2a853)) (.fork (leaf 0x16a2a4528a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62744d88b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xed5d33a4)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x11b806)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1388c0)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2744c895) (leaf 0x145e84506))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x12789e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x17a2ec5a8b3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x110e1a432)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be2844f897) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfbdf025c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc758730c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x13c8c8)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 17 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x129e0fd88d2894b1eec26084f084b70c4c1d0425784b6095c13744a391ae0cf41a2809b06e209d2235c26108d5128646684490bba16c224fc2870c06150429d449d910621ba24dc55d0b95126617382e304e9125e455887d10a222f224ac009115a216444a88be892721ec448848a89231964242448f8d021a24472448d8e7e263c3a1448b90ea267443844898fd21fac13844858e9e1d2413b447588921d3c394446d8f1e11b2238c2530efa11b63c8827688d7097413744698aba1fac29d42b581d603b413a42b3856a0acc137446791a2073c49181ca84a723543bc82530ef91196148829704e9118e6b48d7887970f2c5eb445387962f52222c3cb17a510e61e58bd086530ca4572443786522b8a21ac32915c110ce1948ade88630ca456e433386662b5a217c33315a910b61998ad288570ccc568442986662b3a1a6c34d1569109e1a68ab2884b0d345584423869a2aba210c34d1559107e0058aa4883b0e5c527441b872e293220cc3971495105e1cb8a48882b05f4514435b86b62862209c35b142d0dee1bd8a0a873b0dec504433793f60e7419b89ec880f0e744f444038f4e26543d543f791b22264373881887eb232c04783f3861603721f8c7710f921e921ecc4cf116619d2158c2b104dd0f5e2ec85470b5d0f56291852511c90f3e07088ca879b2fb43748bee87972f2c0008bcc87372adc2a78ab8805b232c06e802d01c50e0615382e3046a0b6a1abca2114460d4e24288ce8127024c468434d95520a1c555433395962b3409cc56511a204e446c432d956e247455c415f95ce2ba40af857d11990ca656c82b715b502ee26180bb11a5035654a8a93122e29a2067ca7d019e29fa005c00b151e29f453f832700160d3c1cb8a8f01aa28fc5278a6100160e5c0be8a8f01aa2a4453a8a7714d2297452683cb14750c9e529891314a9035653f8a7d14622424519400b879a03541cb8a51069e290c1c08a2f06b6287c196832906660d341a98327001635dc6ba89ae8017002c4de4327864e272a1a9c35313a90d361a689e286670ccc4f943298652280a196c357142103561cb834f02fa0d6c1bd8a6514ce294c52a8a4f147e29045188a331456286450580d5066e0cb44f589ed13ce276c0bf89d881ab27ec4fa89f701aa0e6a1e6c397069e05f453c8a7b14d20f245308a4f14820f2e5148a211206288a1e4ca6914a6243c52a439d873a275c13c89d8873b0cb44ed439b8a06232a1cbca450542291a1a7c17d070228b20bec39707360d3c19b832d13fa27fc4fb89eb13da279c4ed817d13b10e6e1bd8a0c872f0d6c50d438187020dec1ab8a0e87030d6c50e437b940a000c503435b94260a0450a435786520d3c500432986660ca44f84333869a0ccc4f0434d86a60d344e9435386a60d5c6ba8d7313590d5e00589ba86a70c9c4e4434f86520cdc4f7432986660ca44ef4333869a0ccc4e8434d869a0d3c6b98d7113550d3e00589b8869b0c9c4e3433786520cb44ee432986660ca44e7433386660cdc6b88d6f13510cde00589b686670c9c4e2432d8652273419683331ada35ac4d24333801626ca196c32713810ca6194832d1ade35b44d3432d801626d2194c9c3064f231c4df400b918626c2004c0091296002a178c0091292002a168c009128e002a167c009128a002a15ec0091282002a003c0091262002a002c00511ea001a15bc00511e6001a150c00511e2001a001c00511de001a000c00111da000a143c00111d6000a140c00111d2000a13cc00111ce000a13bc8c9118a238213ac8c71186237a138c8c511922372137c8c3118e236a136c7d9001509ae37a800684a71bcc00342518de2001a127c6ed000d0936360800284971af400142498d76000a123c6b9000508e635b8002844715cc00342218ae2001a10fc56f000d08762b68006842b15ac00342138ad2001a0f1c4af000d070e2558006838312a400341bf894e001a0dec4a5000d06ee2508006837311c400141af88da001a0d6c46b000d068e2348006833b119c003418388ca001a0bfc439000505f621b800282cb001c21a8004829b001c21980048297001c21880048293001c2178004828f001c2168004828b001c21580048287000c21480008283000c2138000827f000c2128000827b000c21180008277000c21080008267000c20f80008253002420d800a824b0fd4004411b87e6002208bc3cf001104561e6800882270f2c004411184a60012087c24f0009043612680048217092c002410984920012083c24700090416111800081fb088400040fb843e000206bc14d000903460a58004813b0524002409b828e001204cc1450009025e0a18004812b05040024091827e0012040c13d000901d609d800480e7045c0004071822a0002037c111000101b6086800080d70274002406981360012033c0990009019604b800480c701cc000406180e2000202fc06d00010176034800480b7019c002405980ca001202bc061000900de02f8004806b0174002403180b60012016c059000900ae02b8004805300b40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x5c446646598f6e1304201465784ca09a413740b3816e02cc13746558cfa120c27a46538f4a264c3d546519196085c02880dc8c9f2c742f08b1e895f12bc46b464d8f9e1bf43a1464b863609ba071c0e3119510ee13c86ff08ba10ea31cc63913f1106620c8a86883b107469f4649883a34f2323c41915110d5e1ab8a248c5b18b451a464591a2023c10b81c48c871b4c3c0429998820a6462146418f7603643d3870304e118fe38482670f4d18f62f381a104ee18ee00282748c432ec41078bae89fb2e0c5b38b5e883f31043a88c42882b1a8433443c590ba0f1446c43cf84860da21e4c23111a90e5e46883e9010e07121b1c03308050d3e242862104ed0d3646b8883110e2354118833c86670fa40e2420f8d4a234c10788d0865b0d8c46c432984f210ea0bec8cf1102151430d41638ed21d9413840cf91960f3c48380e6819b0b9417088e280170cb431d832906660d6c564834d082a058c005817d069e0e5c5528a93154e294c1e480cd14aa2a5426c8a22819b28a452080cf14aa294c54a8a93146228cc06684fd1195033e5278a3b149a298c53a80cf1515058e0b18a5d083e03545384415883e035420a8a75151a002c553463b82be2bca196cb09160e18ec57a832d15ed18ee1ad8ac5085e10dc213c15f15e10d6e213863b08322a341ad841514ed18ee5518419150e29f453f8aa1152a2464549441986b629cc53883c906f70cdc52c435b866e058c52f4337883218ec31e835b06f618e419b463d86ae289a31dc62d146d18e64fa846113ed18de5de8007177d18d65fe800517fd18ce60587091819160e2c188cb195e0c3c6564583995a1f5c65745618ac2235c689884f1a21158668883ad1a25107620e8d3b0c1a34e220ec56111ad106e6ac82f11ab500266b080091ac510560b18a63083a18b41a78a3e82c7106c0b183570829058e3168a3a82bf2b9c0b18ae702be234c2c18ae882c723340b18ae8879b2fbc1e688d9048a2fb20e2c1c511a118c601982710e0a1e92317c8cf1102153430d462d9462024c519462b95262a54298852b04ed18a615082748c4f1eec22587010e49188e11e826504491886367872c8c3b188446746198a9a18821c5ccf5071633da2e7c13901260712109c8cf110618720d7c5cf042606bc13b45cb8546196c27342138b96084c2e742a38cba1984242429f85460a7c13a4617810e09d230acc85190e0ba43cb88d485630abc15841cf839e2342084c2d302120b62309c8cd02ba0ec40b945ab8b562332306c88d119d182e28b82768c1321fc3ee88768c0f0ad413a8041019517e609a81c48bef235c1d58319067917d61b8837304e90ebe05480ab04dd0e96466849905c20b9404e8177074a0ebc47145f391aa1b4c3da876710fe14ba0ddc8cb0a1a06ec284452f8ef22352296c7fd11ad14a6296852f11c9149e4158827104a20a413b85270a5223922f8ccf5105a33da2f6c121068517ae46b837302420d022f2c8d904760dc41b4892106c5175e468812f03b6071a2eac7c50f9a23922e9c23b05de0b5226ac8b30eee13543d241e196e607845ba44a98a6614d447242498bda17ac47240338eee12a2013c70104e1009601988cd004a14e401340d98eea036210dcd4107da350a070c24901b31c043d3402791a619fc10d402581b200dc013802511960384072890511a1172625d87770f4d158669c8d3b0ac2221446a453791b20f041d040d9806603642e488cd0fae19fc29b88d28b9303643eb8033119a086c29bc4090a05086e469857909661a8429b40d991a200cc4668027004a00dc06c88cb01ce167c10d88d30cfe15e426085368b7f2c8c59c45b98a32146c2b740e581ca232a2dac78111a90936373885b09710926124824d0e49148e3dd852287230e4447145a7903a263c41045a58a8614ea2d0cd25059e349a281c7bb0a05167e465820d01cd167637e87ac85d332141748c868b3733d467b8837107209da2ccc8cb042e039a2cbc0e71195165613b86cf0f01164e465890501c116466318c728b1f32e415e8cba8afb35142be458d8da6235a2c5c8d90dca092c2b54503896a1bf43d6899d0a05159e24488d88a47130445986fd0f5103662b3809301b21f5c29142d185a2353a2bec2d11a990b1e16388d48ae7209c41288e48ae315dc2ae849e8adf225444888e48ad7207c46c450f8a1e254c2884233846615aa2b6c8d90ad22064419889511c915ae36b88d6842b23342d582150b5115a646c881b1346207a291c5390a46234a2b3c907119515962fd853a858f0b1c49982c88ac7176c2ef88e486eb33d41ba8cf68ac334e41ef8d3a8abf1d144ab87428ab71c944c8872285a335241688d4a8ab31c043ba86c50d8515563dd85028a73102420687bb0dfa140a291c8cb08be148a29bc66d130e19ca292c74d108e1c9a291c8cb0d4212cc2844513897613c2285c4050962234a282c6fd0955140e25a84ed8f9e1ea20e1c1c3043a09da275c5cb12f21732273c74b0e9a2392270c6e911b1137e34388ce89b7233426185410a8e09c413b87010d8a1c92261c8cd0b5225e42d34343868224cc1a141d796e6075c5ba44b98e7a264439d44b18cfe1292110c8cd0b4e1c9c1108484895f1b4c43f87fc88e311c446a44ad86ca24dc1b344ab8ee21f243d744a98eea09c21fcc2d107f107ee469821103f5)) (q (ReplayFast.packedGroup 6 0x6ba3cdc5810afe09c23cbc44306511e3e18b831504dd1cc646a847d1116235436987308f1b09dc24286e10e891e0646b86470cc21b442a582768eff1f7c3f082708efb1b2434f477b91aa120430f81e30ce11de61f383ed10d91d96414882b04ed0c7e18e8313063e235c3afc88110dd073646881cd1216073a3aec3df10dd192e18c864a8eb708a41124759824205da3abc22b04491d560c5818f093104c609883108ea7062c0c782748c1b1c7438f852c87bf18341ef88d682d300ec0b4866c8e93131c22747438fca1f9c13847398fca1b8c34f4733991a323c1748c7b18ce31b2398c8d50f6a14ba24bc8d30af219ec28643e191b20dbc1f0836885e31ee41788689092d1cbe1d4825907411c8e46c83e9026a0d7a386ccd519cd10d66648ca508691be66448c968def31ac63c463d988a316231acc1d186110ae60e8c368827104c215463396f22e3a316cb79172918865a68b628b432d345b4442988522ce20afc15f1629159657d8b148ac3057c587446395f62c3a218c4310c6a2dea218c4310c662d92218c4310c5a2d3a218c4290c422cea214c25708622c9212bc15f08522c420afc42102be2bf2017c00f001a09e40298257005d01de14080a900f6069c03b442f8bc6066431e43ef8b0a1f84143855d0a8a15920d9c3ef03650cde19b842e873b0cdc541839d0b422a6a210c3370842118c542441d8ac21072324c5610c91163e2c786488deb33cc68146f399e2340a378ccf31a011bbe6788d008ddb333c67046eb999e337a374cc9d08891b7e6418c928db7320464946d99906324236bcc8119211b2e6318c748d8730f462846c1987e314235fcc3f18a51af61e68c2887972e6c1e546bb973a0f2a35ccb71170d1ade5a18b588017002c598443780162cba217ca8308410cde217833714b510be52b8a6e8013354400444279aa23552053c0a71631101e0538b168017029c0058b1a86b7101c57f40a78d6e109c21b842f014e0d6c56346b7880e2c1235ac407160100266a9800885a3351c168441d9a6e1072324cd35083918e669986488c6f34c432445619a1e15822c7cd0d0ac11546684855088a7341c22944459956111221ccca90871160e653858f0b0632ca2c7c58f197d0f365f483cc88672f94219442d97c610b2215cbdf08550f2e5d683ca88472eac21144179752105a209cba5082518d65b08633969618b659b8621964210c6586842982be2be2210ca990739057e2d0815f086210a455d8a970841057e0af8aea8b432a04231ca5714d50d5e4f38356883727941ab400988c6002420d8d5e801300246b3446388c6168420d8d5c8b4300246b245618b42348c2b08d188b43168469645518aa234842b08d168aa31684695445388a6347c2b08d1488a716846944445888a160c65b44458b1e330a21cc4390b0632d221cc58f198110d621a8583196110d62c78cbc879b10d421c83cd17f110e631a8c08886b18cc60b4433886610d41e68bf6886b18d460344338c663052216c42d08660f345fa44338c6a3012216c633182510ae215842d079a2fca216c635180510ae3198c1087970f2c2158621177510ae31b8bc88847114c21186211771108e31b8bc6882f111420b8621176d105e31b8bc4882710e420986211769104e31b8bc2880f101c21a80a7158210b2203c15f15dd0e761ce84330856108c55e439d82be2bb21abc4170c5a0d5c209839d080e18e2192c551119d0c7619288d9063a1f8c46b46b39a360f1468e46b18fce1514301853a861f1f5c18788ca8793000438286e50d850d1644088d7110e220c1e483448c4700043114119850e0c5c08f8118869b22041a645a5850e16922f6c281011a01da294c8d706e617b2293c825104e14a429346ad850201ec15580768ab300042ac43d787ae2332355c8810fca21ba234c28708d11aa616c893705b5039e46580590062039a353c2dd120e0b5a352c7a712d21eba2c9c59301c90d0e1a188d68ae31fac2b8409f8542027a1afc35f11b1187e30f88ce800f001c35a45b18b622332161c2c311a91a7e00086c28d3b0b3c430469b8ffe235a34cc82311b11a4e40e88d88d23206446c468b90422362335c66b11a519fe3bf88d48ce71dec46a44958f9a1252112c001044919c63be88d488df000c237433d867a235a188c28702310b0616088d4858b0b1446a42cb8596235215ec2bd06210b2616488d48aeb0adc2ba466f850201da336c279005d095600282548cd30d1446b433b8676235a1a0c34111ad0cfe19f88d686c30d8446c436986d223621b3c36711b10d961b288d887a30b3c1e8417982f223320b9c173119905d60ba88cc82ef05dc466453b850e14ea0e4c1c911a1072e0e588d0838f071c46841cd839a2342330c80111ad16b62d688cc8b5f16bc46645a98b522332323c80311ad144617888bc8a1b19c446945098c36233a239c7fb11ad037e06f88ca81bb0374465444f850211ca212c5091195106628888ca86fb1434465437b8cda234a1bbc37706fa238a023c047089e2332053c425014e2a7406a8a93152a2a7c28e88cb14fe2a0c536837b14a602ec52a432794a6134c52a40a78c8e106453f8a7d064e106453e8647014e0dec5378a57082e18b41ab8413073a18e420389e511f2279a193ca6914da0c9c1bd40a794a6029c52a465b91a619ac4bd866e82e3) (q (ReplayFast.packedGroup 6 0x33d467b838b0721153e5b9865f16e9067e466820102e5066e0cd819f11c5048e091854f119924c6045866e81430284051826e8d33220c34c492f8daa336a490c8d907860d7a416c8d907860d9a1c1c383105a2362486c0dd121a037a480c2d9126a0b5a42fc7050dd10b2e11b8274858b2354165890105891a6646a86990462217c46b469991aa0bfc16546478c8e235a349c8d90d3225d4349491f811e232a48ec8cd07622472180c301000609d2323c69b12de191a48ec04502e1246604788d0849b1f2412649178fca2412489c80b1009243e26089098f761e9a482c7010ef900ae01580ce87ef216c1fb41b991ae09c43a181b8864b0c9446744b1889612c243cc7dd113221e2192c5ff0c5d048e091832511ad135e26b80328e5b240c016810904e909ae20f8c48833b1cb40ce826b04ed137e26f862e835706ac4684903919603ac04280e2834310244694199963a2c7c0cc81a104e923e618588f5811e0b4a305c5150c1523ce0b8809702e523c637e87bb0f5123be07780f111c51d6e15382410eb5224635087d28d5b023435647c3881a1014437403d807a116e0ad81708587132c2c0845b0f2d0b0646a82c1127e0b0a374c7cf099e1e9235ac2b704ed1ace46a88831121160e46984c11166196a21ac7c30dd1106e20d87c30869114e359845288631f0c2c1439b87361ad2209c827082510b6413842c86af0e6c1ab8431172910ce41384328d7b209c35e44078736101a1adc39b06b5057e1ab839b02bd029e1cd80a68ac30d5c1cd856091db0d5c1cd8431171d10a61cd83570851095e1cd835704ad10861cd8357084103561cd835701a91ade00586b68b1f1acc2c7441d8d661072324c6b30c91154635985508ddb106c37646eb88361baa21cc7c3087111163e18c9f088923ae20d8cca8dab106c66642338daa08cc46a48e9826a0c42473c4c90eee1e9202bc17100ae05da20ac41511a51dbe46a82710ede1b1c297416b82d605b413748e1924a0e8246fc4fd168e2d4232fc6630cbe09da46ec8d904ee1d94370856a91b70a4c15e88e289c32334100815d02e1091612284e090931b9442446738ce62624338476f8eda1dbc138484f8f6e213a464c45f10b61cea463ca950a3a2a4a19bc8d518d20ba419b48c591a20fa409b81c69187102420687aa918333f467f85f119ca33a245fccf5060233da45ec3570736095c32785be852b234c100815d094d0a4e149829511c522ee3e487b0916f1c0c457c7b50f4d22ae1d88155074122a62ff88d10356082c25348a7853230d4452cc191841228e3598cef10ce1bd4324855111430b4431b857d113d227637d86ff04e10e16416838511b110de33d88ce80170e6c21b88a1161620a444e800a9143101c005482983262bd220dccc5063a331a1cdcab708362adc55c88290736233a414c1231199106e46b832515710d5e1ab844d0835209e413882911a91f0e65187c31941227e6ab8008913b0d6c05347fd8ffa2352266c4cd08b21e5a420c64f15ed20fe1e0835e8097012c012866c8603210441f827685fb0bf418088e28eb3062c3ac47bf858e1efc13a46dd84760b8c35346c58d8a1b7434f41b98d9214b20bfc1b902fe09c2057c0af015a1e9a44dc4c9099a09c244bc0530fff00e433645178a2e111c3ff889392b213ca28cc5190a362392448c8d50daa213e241852e875b213c1d6488f919a21342a684c2875b0eb446b42518e4e0944392488d889a112c336815b11990876284821d0c3d20064678687100108fe11f8224911300f4336446f8bb2155c2e64249849211ba290c5f50959147e290851f11c91ca6242872904ed0d3e242834e8da3121413b86d10e59221e1e2873e87af23342ec854707ae25442d8488590360d9a1d1c3a311c521c62ec827690cf33f467f837519c633a21fcc8d9025a0dcc256439d87ba0fe219bcc6d18f6322a06ac33701aa0e72430c33906cd217e44088ce9043080441088ce90bb308461a45e9963a17a458f42c791aa01f417382c683272c740c98b1e90b3321417a8c86807f233413a8753007e1f42429ccd719d12146465808f01b9179e58e85e7163d078e0728109056906fe0f181bf0ce107062da81c10a5d2126363869e908706940d3826e906b020c04f48318e7e26343a0482b963a178c58f482997b208cc5ed482797b21b545ed481b86de206a412cb730cbe2dd229ec53d0a750d3e13b834f0d9e2544395482388be232a410c54d1199207e29d8270843f087c30e481d98fa3232089c11311c51ca6368872890370db447143bd877a236240cc20d1195204e2bb857b04e1201e5a88b669007117c12648018a8e14221dec36d077a0d9a3f1c4470e4e1f8c0d6895909ed165623c844e887b10f4194419d8e4a0674396447191aa11c423684810b291ffe223851709ed1ff623682770d9e19fa3fdc8d50da6222c29747f38896213439247ef8f82112c241868709e1191646883e9026e19121efc88f07be23523f6c7130e32191a3f1c1ad033a13ca3f0c509037e18723c0c8d70eca1e023edc67b0fb31e6c33a41c98392247c0e547d784e21e8c19447d38cf615e433a475d87b61d723e8c8cd02e6246c0bc47bf91aa08bc17182ca8f730f141e0873a8f67110419447a38b0e1614138415982b209ba2d3c093011e1092127c5a711b106be39d873f049e) (ReplayFast.packedGroup 6 0xb6c48582dc940710244694a0196e6076c5ba49ff840222a24b2c1df168e2dd45a8896493fb08340528294884304840ba4327884202ee5298a55064e02ec465460196a62d9c4df41ab8356180446949fb8f9e1d1a4dec08f1379231e44b8c388843108406a88c714fd27e6091891c8b6b110438187bb0e55133646a87b50b69116e38184cc81cb232c1f4808f05aa232c122823b04860ad407287408073233401c845a8d6b0bbc3ca86b481cb118407249f788ba27d247ac3e911e927d625f87b293e7090c1f488f893e3234c33e865a93df234c2ff865a93db023c49f47b189a61eec26287b1017224224f5c41716fa2e4a018c8cd008605cc02c803101bd27a6153826e80e301c40e2493f927e0b4a4f3c52913c124f60478c2d127a23e449fc93f05a92796033827493b7276c43649e3866e10c24f0c4990dba0b64042827493bf016c488484f909e2352376c11f0679178e23080530e8117362f185cc8a5f2354241852e823304d408c44178dda105a209c6ed0825108e37684228d771bb435d43cb8dda0f2a4eec08f0d5200b424c452f91aa220c29749db930221da116c8d504ea126411682c893b312d43dd87b093af06ac3e149d58bf20694468478f91ae09bc08f878e8d6b1ad413a478f91ae1e3c2fa8342910f0f0444349d39196029407980e2846b0a9c11a822493a30b6416b830f048a1d1203ac08100ea05da4c4c8cf090626220d7c7cf035d1dae465808f12d10ab6156876b11a9273e18983eb87560e821b5c13706d50f961f283eb10e927361d683ab04a2112c46649cb80660a1c42449c9933a1eb2281c7cf0a05271e3e0844b09e1271615282ad080512763b3849c9387233402284e0870b12cc33e867487070e0c1c282749383116425e465f8cbe233a2f7cb1d0bde2c7a412c825119d26fe5bf8b470c410c061c2830092a31c1c22e873a8b6333e467d85f119a61c322d7c5b112a216ba091c123119d1ff60a4814d0ff920fe234883f0a7511f6467847d0c0a1422448c8b30bfe2242180c38306010246468820d039602440e2409b813619a24dec20d038920fe46c8139107d26ee03381ca9243236409b892093731f242ce49b7810623fa4dac6030c0a09c2376cba10d1e2e7a053c6ed014e24a458940a7814e2caa494cb1d163e24a458549b398ae3154156876b11a926c646788810a1112f625e87b2933f1d0c40f447391ae15343698473133e14b20d1c1a304ed0f4e1ef83d310e910f6381843c9043058441049af91ae1a6c4c586608c03180446744cb898e132c138418d8322063447149ad88f6113a4d5c8cb061200b24c4c8cf11061a1c301898883272bdc2b288cd164e2ca40c98b0b08c5058e36381630d3d26a6000884311a12616156876711a91fce36487f2904f1dc43e587a48d731ae45b58b5e8dd7235c440852c8dab0ab4152865289e7233c44087e0837b13cc0de84f0802f004400b82b1047a0c1c1694445888a1b52216c4450dd5105e20b842c880f101c59546ed814e2cb236ac6d50dd910ce36a8cdc879b10cc41383cd185525662198c26912f10cc61244b7817612dc46544d38176134c465468f8d1e233a268c0bb09a2232a1b3c1471309008601083669093195c137864b12b11dee3bd88ce8f071f043c1469987be1a62266c57b09991d663ac88cc9043028c44b47738df62122102c201040a20842d447398ee61ce24d3c87f0fba21ba0b4c26102d10c5618a82410ead054e02881528eb70974190875a922f1dd448b443b888610ea311c319054e08ac31146738ce623524d2c5fb0a8215fc29d4565873615924d0c40d10e51a0e465808301c5119e23388d08ae715cc293868309e9073e09c81cf041a23424cbc89910ed244646580e51222037a4b6c8cb042225b24c9c88310e50c8e190832304dd26462ff886e931f1e8c33a478389061e0a4c6c4470e551e0e369888b0f0526262a08508930f233c24186870c5d10e664d8438930b235c3b2854b0d35260e2a2853a88cf0834233497d80a6039247ec0b1016a09ba3ffc8cb01c623f40724435886a1baa0a9c0a302a61ffa4bdc5f111b125e612b84290b7e064c58549778f6e1eaa47fc8cb01c623fc2cb48eb991610c64758c99086120ee41d8cf692eb1ed431f40f981f2147446541c983922342438c5dd10e1230654a8a9301f2231c465489f91ae334466b8cef0dea163c168889f0afa18dc4608550927b0a2461646f9988224f4621441b8df2106a4b7c3b112dd25ce1bd820f039525c648780278e06009a4b7c589074125b602a80de91f71f3c22f873e884b232c3e7842482f323340bc88fb02ed0f7e1ef88ce92d3232c10680e282b7055c0ad826e821f043c13a496596ce2df249bc8d907860d9449b882c92131f3c46544c5898a2422255c3f112ca12aa4b1c7af12ca1e92427c883109d20d60f081d711c50d9e15a883486bf0d7c085836692c3235c2a4852c874f05b40068261007625221bbc0ef01e20ddc15a43a3874e0e8a4afc0d904e125763b887cb0ca5143e28788ca92b308f4153875692af1a1c49d4953913218224a6c0b50cd922be3b388ae929708a4139494984de0ebc336494788ba25162bd843f887e0ca24a0c30f0f9e00b221dc57b087524ee3dd844b09e524e63b387b70f4d17e646883e90bf124d6058893092672e2c0fc8b888723)))) (q (q (ReplayFast.packedGroup 6 0x227a131c26312fd18d6616841f0c69109641184248f5b02943d64a1981161aa2168c7c10a5d0026168800892131edc4844905890a2412401ca5715291f563ea88028ce72d7c1ab44bd88ba12f22e5c4850b9512062408672835f232c35087cf035d28262428a0904ed26fe4ac8c38920b115c3a0481f8f46207a3bfc77f120a09c24b2ca9509522a4a3d6c4d30f59242625a8a388f5b24243d6495b986a283c611458391a617fc33e8582874f0e9c50c495581aa118a3cccc390e1b31344fb4089811219ba229ccd919d233fc2a8841d05a200243cc845319f233ec1ba8cd10e190446088823705a9228604787fe885710ac20f8a588d770adc15a44cd8f6a133433fc95b0cfd0e9e5af88d1114225944df430194b62c720b1ccf5060233da008c7010286058a007c011001e0e9a1e6c6bb07990f2e1e583cc8d7b1aec35e442787961af2168c2d1084d1b2e4aa86ca9463255463849f792aa31ba203c4071465029e0538a3288472e6421149f5965228c21f6c3ed11a101a63e7806892f326044bc47b18dfa1ec24e8c90113a11e563ca88d486f70dec4694491892223320e0c1c111a9248649088d893831c0c4fb47fd82ca1ff22c6c5871381156e1d883ad075616342ad49cd87522732448c4cf11210d9e0a5836691ef0b9c1f482a5060e021c12182de8043007c01041b1835606c2017c0a3005d1fee3fd88d4846b1c0c4fa4227844e08d2256c4ad11b10b0e37f82c2862b0a9c18a441391ee104a476c8ed08250e361c7838d04e9293e5278cf49457232c07c8a2a94532df431646019452232a20bcb5f0c010d5e1ab841694df12ec25f8270943f157435845bf8b7e168247bcb4711d915f62a8857c8ef707bc0fa81c48093012413a417582ee23dc0ba4193832628c20abc8cd0402055c50f421d919e094c4bc821d0ef5299e0d5864492cb16fc00289650331246e12b8639952a03fc549457d883a114c1688639084e15f400447958d9e1e54266414f91ae19a448d833e8263053c0984a57952628f60808a3c8c53295c465459b80f624c21caccf519ee166c1ca83930c51041e08388ca946f2dcc5ba81db83b628da451c1650292053446e48a196be2df44df8a670a9d18ce209863303bf2dcc5ba854f03be076c31d46f599da228c37a8cd719a617c44504a6d886633b2535c6e51191299e2f385be8a3320bc28c4183830613c251ac245127d09ae1358a34947730d452c42f39476232a176cc85190e0bb417988e294cb0adc13a4207840e129a531cb970845043e02e810e94c32c9c5184a5f82ae046252ec20d094d296e2178b1e94b3312451a419f808a067a52bc21707e91146465803f056a1142528cb7d14a1295623185be94a71ed43524a2f98da31ea148cc85190e28bc17982ed03350956148825494a330d45c984171841293e3c88cf6949b16fc5a948598b7e188216ec49905b91ad66428c8710b21ad23ccc6390af91ad63cc86b4949731ec524cc49146a31b2523c67d13dd185e002862a807b00f446642dd85ba0b6411b8616948b2e4c20b4a438b7e2d4c5b34a41811e0242450ccfd0aa2228251fc9b5093928f608188e28ca3023c328497f847a0892486c0930a1d1e461c9839504e918f6223872683831b4c43f81c0892317642a485ac88a302143ff416980a2028c0b442a385461242017c03b005d041e047890c80d3232c18787c901c60ad4034810705a910f615a88fe882b114421e437b8d4210544bf837a8bab17543d746358c6a18f2339c7910ce5187e5b9861f16e91dee3bd827689d704e427549bd937a2342284c66906820f7c2844a3b91de033a51cc7cf0f59060e0c184f48ff7120c3fd4a378c3e09d2517c85904ea32141778c868c130fb41f3860894332dcc5be49b39106233a0dfc253037e09da2e5c5cb04ed25e630186050edd00960128a2e913f12fc22084f08f6711743d945b191b2338c67485b08c6f18dc2be40bb943202ec4bc421b8436227a451c21b114522f650c80bb117918f64d9863c86af02ec50c83568d9726cc3654591936616420afc0bb02bd158605d856091db02ec50c88ec885302ec50c842884af02ec12b40d5817603522dfca190b7d1ade50c86b6801728640058b4316b50b4610d82d08afb086c2be4a359366316a519ca19167d28c650c8b3c92ab26cc62f47fb8f821fea2e5c6e10f1a25543a044918b9612442734a2f809219b2516c4b30c1613ea0e1c253038528ae04180de8623047c188450982461422514c20901ea1a0a08dc1270621044e1a08113067a046c1a048a1843619244504a2789322352512c881119d24861f4892094471514375462d8c5a105a50fc8cd008a287a4c8c8811321288618787cb05a9287e466811f076a05c250ec2ad0ece0b2250dc24105ad01a6034805b021d06be0dd81ae93271b4c266475d8ece264a37cc6f91859086e10d88d089fb2db427e44f98f461a8433a43db87b60f7c3ae89a310e5088e27a894f09f1087e111821e8c3f077c46841c38a12070c30f4131823e04c250ccb3303562cd250bcb5f16d6237a50ac0ff01bd016602c8274942724bc6764a118e0a1c1c13846858a321a1449d404185fe01020acc16102b1283e319841280ef02341558076808301041394a0d897e1c1c4a34a0b8dee106a504c85b0dc21c1c503c45d0e81281637087409217) (q (ReplayFast.packedGroup 6 0x235c3b287dd0d3516c62d888d88007187c001425f8e12097c374425b8752096a29bc31d0fba14da565c8d9076e0db41b248899136009c3d4416182c209844444ac988861c92563c7dd13212b06466844b111d000e2a788d10006280413a47978266009c3cb4abd818602f41604aa780ce071a1a0c77113010c5e46b811f062e0d024ecc7cf0dfa2762083c20d020d2a3e46b822f06e21422154c2a910dd1db63b68a808cdf1d0c440899a80ff01e403f866e829f14a40a74a8991b20c4c1e183f91196179409682b5019f013406746eb909a1baa395c98b0e55279e3a7848c8f5b0fb43d68a8f154d17de1f4831313cd0c46137864b0621062e0c5812102f508ae46b822b0bed28b63b38a8091db2a544768a928a4323641898520887b232c106843c8dd71bac46b499781ba1cba4c0c899132e260443640dd851a0372145c6ad1091037614580dc8f2f16043cb466589a61994253414f91ae09d42fa814e9163130445887cd11e11956466879b0b51060e46a84c10f6e19f424181830ca9126e22f885b0935289e46b83ab0a51254e23c8270917b0914373890a890f00cc3bc4477919a04840c58174889f11dc243844e8e4723641218722802309141218abd002102ee45e80bb1199249e1218ac0920b007c00c89850ece289c480480b877e206a404c80b101212e222cc27108b21f5a40cc46108be206406e4407880e2c74053835b15ee2bd44938b1e881f234c459840e8093012446548ed8a3a254a236c46d11a90d5e1ab8429885228b2411c14711d91f7e3da8822886f051c4824325886e0c923d6c899151115f633e88ce83331f7c0cc44bd8b0e12f2240c48111a90b4616888d4815b02b43d6445388a615f24c9c99311a9266e43a899b10dd11a62c2846882ab055446647738eda1dca410c2691041004609e8010936f26dc0c94ac5803a006406b4ac38046007c06b4ac187d20b52286c8d30bfe19f428645958eee1652328c6511195228645088ca957f23641f485e4957b1fa446c492391661634491454b919e235c2a589b50e86087c4d744cd899a235255dc23b025e0ad24d5c4ff0445248e01989d88387232c04789aa8307060c0e1478191ae1f74440878080e70ea4470407180e601c21b4c8cf0a9a26d434389b086cb23641b4892306c9053e117814e957317fc4408874956f235c189881b06852ad603d8934833f23341d8819e95670c3c1838652956315bc32288d88cb322cc32c432586a60c92557c8cb0616037a556c8e1155722e446946df98fe1b7c21a86ef0b1e002431b855119fa33b4497843905930ba4646422991aa0a9c11482c895530c3c18487a88edf233c46a88830fde120c4c484bf09761dba553c09104e9295658588cd15ea193c52a4aa588b615c413845178f76145a551c1ab0352122a307c2450dce0b5a24bc8cb01e20c1407144698c1e11a20f1c8d30bfe125a024c1090092078a0cec8d50f6a235c43f884d132607040ce4aa1861e1f2416c4a9f8e86235a096c8d904ea17d40964a9d8f6a100a0e4c8d1011e0722543c76711aa08bc54340a1919602841378051019d22ae45588ce842f13043dd840283a304dc10b81d09537118439d46eb8a9a1baa546c48904e200cc1e446598ece19621e8c65707a104ae095896082ab0554546484f91aa1d9c4274a9991ae0eac376c6ed11ad22ae202858283c7078c46546e3848a1b8c49f459b8142054c2cd826e90f3220443c4021804207540ee88e2903f17fc13887430a8a207a43cc77110f116c61e188aa8afb338c66c8ce90b6233fc2be488b919e222c23e8742952f1a3c10084f0952304e40e24a8f803e0064042849905b12a361d58758951710144d04a2d864e0e6c5898a61082d090646c82410642248247ac24111e916ce225884d0b6517f62fe844e901f338c4078ce4931b1d3c4c648ed8292111c516477d96be23b20bac175119918d660c86348e6323543b4873083331b943be40d78332193c466409581ae02540e34a8987da2344047810880b31f444798058950f261417182c4950b09e4325485785b20c3c39d4081810202740e34421919a12643aa84208e9b1d3442b874093932724478447388e6235a392c84d0e492a0e3e0844b09dd2a0643f8a80938f009c4ec433391a204dc199447b88f6271a540c74310dd085610a827694f71ed401386a48137026c19e466d81a202540c440a3814619b2157c7dd11b1098e157826294f3164436b496182aa1d4c0c443d1904209ba14dc29b07a117762ee85ac833b1b4c43f8725033a110c3a18960834709440d14473911611ca257c84d0a9a12ba53bc5ff11661272239c8d7109a11ca52bc5ff1457220c4394953919628ac52b482d91ae21342a187e7095d19fe46c8137105911c63b1895287d705541f5446d88e211b433f438987120f424b3c8cb00aa085c4b34a7581e20af2539cd050aa104b6096882c94e304b40c4483b907633d24dbc5650c9e29822a9c8cb01d626da29ec5530a79259e465830b020d1dce3f4877290e721cc4d1886e8cd7232c07586828a1b19ac4b3850c94b72df4211438d952a2a4c07f88c1071a200a3ccc8970f31295e07f8274913f0c9c44f4a3991661d7201fc01b0032007401f4a33989a1b2a4bfca7f04ad227e2b28a60833f067c46647258da61c923f8c7f10e49208e34782010906) (ReplayFast.packedGroup 6 0x198c39682d503ed00de46c875b006e09ba0fbc30f0f19068642680a5035617fc4da88d10886083410284a683271014492840d014a1f0c4c881ab11a2083414a84a70d1e2b020c5ca63079500be5a380bf014a00bc5c588b50812062c0d586050c0623445af820d052a2bd41ad80a705da2d541e58b6b14c6237c4db80d5093e29fc22d81a0831722d405f8405093a235417f8b47005e2494204809b11ae0ea45c580a5104e1bf41cd80a705da2d541e58a6311a2285c10689b70f8e2bd4022820102a2062c0d281a7108611ac325894b0ea2212446a808f054e089c12082c70eae09d442d8192834300cc3204193848a25043a2409b971605a45858827080e0e6c1768b550f8e012620c83ca805f02fc46b8193005e101453b88d504620bfc20483a9112222e40f781f503ee17fc55a82c70092235c0c9802f080a29dc46a8231075222e40fa85ff0342026c1e986b0834324642028a7711aa08c417f8891117207bc2ff80a503420f4c16287bf059a00b20d0c8b9080a0d04204889103ea02943c0830f0a45012646c875b0dfa012404d83d30d61012602483e911a1012646c8b470d6e29fc06a839b014e2d5435c80a515121f1c50b83cd0846234420b808f14aa130408c863b0f762aa4024402f880a29dc46a823105fe0ea445c81ef03ea07dc2ff80a506260e7c46c857112322ad4468864b04f200ec017894d090e09cc23086b10ea201a437e848c8327102445c89850dfa243a05fc3d9017e064c0d0882687b302fc5c58af706b6029c3958b570796298c50b40bf95ee0d6c05388d1017e141c06a83d914fd141e0c9872b16ae0f2c5318a16817f0f6440680be81cf0c2c3c040bf8dfa130405f8409115d02fe4668201076201140ae88f30c260834052808f01ce023c46a82ff041a02943dd89c5155219ac4b480bf04590f6635085ff0cfa12cc204898f11660f643dd87010f4611e4283480d91662e2a30fc0d5073517be075807d0195153e30f8ac50bde153a395c00b16ae1ae2176c00b0d722d1c5aa4291852206540cb82ec855f0f9c1f482ae895b0edc256449b8b0a1a8424d463b8f76130431645af8b5e23321fbc55d07ed120646a888309021282218c8c10c7218ec3154337866e10c2314c47705690d3e242872b0c790c46298852b069d05660ac831085ab232c02a862880cb019413a410d846e043416a478191a2232c047820d0d621cb2330c8d71306151440686608d0322ac45c8a56800f1a0400345ab9196029410685528943233443885790cf60f5c13b8449094216ac09183ad06790cde63b83368b27011c02285a886cf235c44087dd0f0209dc4c58366837b112c0de41998dfa1dd40cc4035806a016c2c94037834a17e2015c0370055167e46580a5056a167a40ac58507091ace46a87630d651ca642687288c8f205440b87448a87235c2a186470d9209c23c6c485091a216c22b878c8b3b1f3c2ce470b8e161c5c39f49a388fe12c2449ca77134628e23d5c8d9025e0dcc19641199086046413747938ae210ec13844f7912613da3a4c40d0011197e0b2865e8e0732143c98c868c33233c34386188d07232c3418083154d022642180888c2303b402780e88b1b102446941fb91aa26cc338415182a207ea171c7030b190ab6156876705c6242a16dc2ad0ece0b6c17388d48a0f1ddc30887490a0e1eaa3e3cb0b0c9e25da20cca1714c50efe28d87c708310ede1db83bf11c517ae46b83130bd529963e788e694831eec2e4444f8eee113a171c2e311a90196468808700ca072a0bbc177119928ee087817294470fb44de49df93be0a3a50aca2311ad2546373885b12a1279e3b8898513e51b0618789628d7f1afc36086f91871263e3dd84c1116603642e4898e9373172440f473b8f9e1b94508873a88c70c9c2314191832220d24d5c4c113e126661d883a0931b03ac04280e88c7b121431e86d0874f0e9c522437d931a1d3c223837c9303230431c8a650c5525de5898a608d632904468449f81aa12d453f422584ba0892115c287093e1ac429d826f119a048c115489d91020fa446c87dd07cd209e06a87e38a0629fa2c4c5790b12273c466476585e2139a3aacb6b17010b66616841f14750196032806b05b11ba649f88d486070c0c170890a813b1c2412c88c880eb027403a81cc8d2f182c2f44677810e2412333c76712ed047633b811c87cf0fb41f3887488ab11544f3418f9166209a0bbc043031e05ca04ec099013a05da2f4c67d0bd119763dd89b88cab1f2429145498a9216ca2bac65d0ae918b63d489990f4d0f4e1f683d28307233c46a87671106060a30bc8cd076a185a2a7ca010c76153a30bc617119917f633e88b30eee11e42fe89ab0ca5185e3ac87550932010c3e841af88be06ba2f4c47f04451506465804d142913b633d88ce842b23042f4861701ad068e244898081c31eec466844b0cf624ec25881bd08f2068c38080e104a21f8c333821483471eec466844b0cf619543cd85470a8216ac01381a286ff1bf4276435781762d1c3108327136e105c467862d06ae187c2a7800501ad047634b83d88237047408d4379919a19ec447437786ee0de41bf88ee884b024c04788cb0d42133c212451184e2227425e442f963e2c745b98b750c3e198c217437d93161c9a0ddc68d0a2106b60dd837d035a09da34dc2330462))) (q (ReplayFast.packedGroup 6 0x2ce1d1833c80c308d4030409f8bfe233a046c4ff09f501ce325813080d7233c206806b0812133c3e7865280d717fc267840d0eee1dd433e84f880c7232c02983f480c3130445984b10f7611e44af405b919e23542418883088e110410e4035810e0f8c0ee81ca805307641c7839c802f236412183c1062619e400b85f5005200d402d84090a05016e465830b009e023c4ef404b82da012a01ac8d904860f0418987230cf2005c2fa802904ca195c046803504ce140a01ac8cb0616083447e802c8053234c46c8243062619e400b85f507d20f041f08acb0052232c185804f011e00d4465870904ce22cc4f3890e806b0a3c02d829d006a037c268820904320fec45986fd115e0fc4374402991b20fa446983c106261c8c12188b3099e00a4384865705f2063c140808d0ce61dd43d1837b119d00a646984cf116623641e0858906f6233a00bc8d907d20f041218087002e00a403088d3099e072445980630b120dec46740639166133c384818f0ce5018646c8029002e021c00c83e904860c4c3d581c900c21264510840d096a194a030c8d907d201841d583ad0052021c0e488cf11aa1ed446684b508960b44343848309861b3c27d85470c15018646c83e90052021c18983c111c2072425a87bb116a18fa02fc31307820964039402991b20f041898723119600a4132805f041a23f414183f480bf234c26088d9002e00a4459870911961eec3164029805210042c188ce805323641f480870782090c18983e10052017c175806b07462ab447088d30b12234c260806080bf23641e0831300c6005c04388cb0616236412183e905be2614493802907820c4c1f0872307560e8c46680f7013e16ac46988cf0cf6017c46988cb061625ac26980e3041e078a02fc05f11a5027e466809f0f76232c46c896911fa0c543b7409f91a6130432e406391c2160c46740618afa196c0d5897280bf22cc4f7402991960c2c00b808711b20fa412183130cf20f04391860101ea075410480df0052017c465830b0c0203d4043820901be00a400b84d3025223641f48243062619e41e0872305ce01844c282b300c609bc07d809f11aa0a8418983ab06620cd446688cf11061fbc3ca85ab0942234a04fc8e1081e104432f81b30361018646c831307820b9c46a808711b2090c18583e905a61d8417a872300c2236411f8233099a233a030c26f00c2197a02fc92705be027c4c282b300be0d4c424826f11aa03ec05983ab06620cd446687b50ffa1dbc2d588d30902233a059c12911c2103c208865f036606c200bc08711b20fa41e0824306260f843918acb060e23dc46a80170816236413383c10812234c2c4850d119d005e46583ff002e232c18382eb01ee0b7c05b82b0802f0fec30080b3002e098c3e086b3119d0fee1fd88e2816f232c05b897c8dff2934420839a8deb0c3c18387ae819f232c07680ce8dd721bc0d586448d97293c07b8390864f0c9c53089f51252118a35bcb470d6d1afe2df86b7893e2d7c42c469594c220a406a421b88661bd410d467991b20f041b24097833e025c48e467786a62a5a339c97515661ba2316c7a70c5a26144f9466588b2285a32fc20903aa020c0e5463b8d0e2b021f9c05507e5188625d89ac8bfb0c3c18486528bf70f0c4b041519196133c0a840d581aa29844fa892912a916c630f8b1313ea1f1c2d4caf712a916864668af50c9e227a01bc6b7006d062e22784590d72285c0c5422b8c0608aa2c9c8990f59057e30f815e8acf313c4fb4565989e28c22a1cc4f0d95141e6268a308997256435f44c992b230ea263c8970d7d12f644b8c3a88472dfc211449f96fe2912203c40716a9119e2038b568017101c00540a7814e2d5222cc0a716ad113e053800a817702ec2d04437817618821cdc0bb16a50c9e193856482b70c9c1cd40d581aa159208cc5fb102902260ad8118801b003404444298a8626ba0a1c1430e75106626385fc882f132c22c43f7885219ca1ecc5790d2a19e433a43cb8fd60fda1dfc3bf11950b6e3b882da85db23440478466855b1dc415642d78992113a166c7710ced0b1e37588d6858b05043b642a7835619920fbc13b0f2d07263b88904835f0fb40e44145828a10da012c0b504c205b401241a18dfe12f20c9c1470cbd05460d788ca820f1c8438f85a8817f23c418788a081371bf445d40498daa0b5a017c02f0b0500de35c8048805f00bc29c88ca805f02fc0178409081a026c0fa80368137026c05f802f08121034413839b014e2e2c17683cb14c623441cd80a7014a2d1c5aa8a17136e2bd41008151034a069c23587bb141a041c3bb84bb0805041e18e84890b61026e05f8409104e0e6c585840701361024206802f017e07d401b409b97160bb41e58a630f8e2d5c50b4037912215e404d8771006d026e2608037130a1ddc04d830f11e1026e46880a5020e1e0423083e9046a159a01bc7bb0982100a017c0bf005e2134440854d014a10344928405032626143b387750eee235440982ff034221d41f680370cf607a40fa83250b26032c07580ed0d6208b201bc8d1017e10244928b47013600bc44081930ee2023c3b388d500ee083420684050eea1ddc40981a110ea0fb44c28b5f006e2d1c047820d171602942b88aa5004e29fc06a839b014e0bb45aa83cb16d6298c5c08a1716e62dd44128a010f8e) (q (ReplayFast.packedGroup 6 0xbec19586d50f7d028646c88b30b0600ac260810111a201dc05080e111ad028646580a504162334100816712860c6418d864b0142054c32880390c5207741958a8682030404260867d116617fc4ec87770eea13e20c0c3ff04c904063dd88d11196023c2c1840104160cd433e85ff00560c7446c88ab092622cc2608167081207a40fa83fd03f20e6403a82d5138a22c437e8523080602fc0b28aa9113a0f9c32888d710fa192c2f6835309ea0404465830f132a1e744a087ff09e213d4254844d02060b3c42a842111c60f8c1c741658dfa1eec3d48165128212620aac73d132a1d02085c8d50ece1fea07ec05102c100ae2c1802b11a223640fa81ef084a0cca070c58303f210142068ac7130a102446881ef0bfe224c46a81f501c2099a015c58308121014015840d158e261413385ff1126235446881f903ea07bc070c5230a060c3c465802d05d500ae26085830a7222cc01588d50ece160c2048a9c8057038446b88d11196160c10581f9019e023c24b840107fa00ac46c8abf07d204dc09683bd004301f417380208057160c20488b3005603f42b8822e8057160c46b88d10cfa07d40f4840901c2232c45985ff03f2059c4668209075604c410b8985017e00ac31482270b3503f63dd840281c317fc0c188d10b06038446c88cb026e0fa4047877a809b01342fd40e18b061024085858311ae10241fe840103d22344459820b03f2059c0aa80e1077603f44c288cb011e02fc3dd88f105be25040c084990fa2059422683e3147a13da070c58303ea235c46881e902aa102407085ff0cfa22cc0fc816711c20f544c2802a845f1ddc4598a110661042e459810b0eee1dd43c9410b8f76100a07ec8b3042d00ae38488d7119a04c4465808f04161eec4788aa91282194424c890b01fa09bc006807f06a600ac117810b0a110f564598216866313042ff87770eea00cc3ed85c70b0210fa0fbc4c10dfa19ec2ff87bb06620cdc2e381f6875b0c2c02a898c86e32844147408b81160fca070c3a9075a0eac070402b919a09d43a9802a824b0c4c1f4823b06e2049219ec00b0d722d1c20342fb8f7a0bec1bf42498c2a1c0c35a84490e9e092207ac83b01ea0f5419e4411983230b420f879885b3308416c440f87de1442205c8d7075617da17cc63907fe077a0a5c4b302960be2035cc770e6631f4283806b0ac900ae01587d087ff2a542988a92820b041413743fb96e62dd41b386630b95000e001806087b712145028276874730b44df8356810f021c1738900871f183c42b4389891a1d041878a34865f0cbc4304387908619121bdc53109ed0aa64c282a886d7308c61a826a823b17fc08e436796ea064c5b94357883e1c3219fc8d518d20ba4505433d99ea33dc41d88bf107a147a07cc0f909dd0cde45980330f4d0cd62ff85c70cfa130445985c10ce90cc63dd88b3148203643ec43158b7e1ada183cb130d290be60a6869685ef0f7419d42f59236077a175c08f0b250b7e18787cf10a10b4e44e82cc85a317fc4598878825704ac13a429d949a0a72164ca590ac908fe26088b3047d0ace1ee8668853b2d7c5b3829d084508764df821c856327ac2a786b685372d7c14d88d0813f308404f4215949a08541cd40df949a16fa042c8cb010a03e406f409f8992027a14dcb47100e0a6a10dcd2f18d223546368c7f05921b7c21c8cd3088a086c337833685432d7c5b388d114b6108c2a7829d968e216214dc6b70a9e27aa147c30f0612258a145c52b0bd10a0e2a685b284cf1f7455c4165954223c20a3c147029605941b3426594fe03545a38b5116ce233c46583571452098e31c81de8107232c04180eb0b2d03ee37d80fa847f1dc404d4235961602cc2b086fe843b1c3445385668393232c4688083039108661188272841323341d5847683c70c3c3e787c9123e04220eec709061e0bdc3d241d9984212f20e4c9bb11fd06ce4688465006a0a4a0d8c52b08fe13ba04dc7bb0135065e42681b8831f0aac4f44171886e2164460830082db065c1c440c591a6249425340c1818a0304139412990b6281a092c3c306d503ee364873880af23341d5805681eb33d441e8cf6818728cc0358542817b0c9c3e38af6816f090c1f4830b13d902ce58585b0813f1c342b3806b8df230d2030c437141d016600b840d080a016446a876714ae233a016c8cb011e00b202cc40503ea07bc0f48925081a07e4204801700d6232c1fa80630616023c02788ff013e0184424828b05020aac2f6807f0b26233c1a9867d0166008c25284b1089a23341d580588167005c13a8237055a21b43f5897080530f8c0144061802e102404f8405124a07a40fa806b1196023c0f781f907ea013c46788930636046c24c828711fe118420680bd081224940fa806b11960c2c04781ef03f20fd404f88cf0636046c1438461081a005c2bc8061087a08dc05982ad07b502ce49281f50636046c0fc806b1196023c204840503de0fd42308287013e233c2bc8061087a08bc47f80ef092e005c27683fd080210345438ac7153202cc091806d0b5e26f42f083e311de0e8c1dc8387053502ce05b83e3113a02ca05bc0b7039502f646683ab0982047c0b880f51196023c21e80fb018602f41178a1d07b503ee465808f087a08bc55e40f58cfa1eec22680d909e211e401387d6816f0cf419f81250745) (ReplayFast.packedGroup 6 0x1e1c4b140c391ae042c469848111a2030c3ee88d908121bf429c8a4111961d0c25f842e81872344455848111ae141c08587bb19a22e2c4698a6902b6102464a8513119629fc106808f0dfa0df40618b5f023a234c20484810dfa2904047820d02ba235c08584b7097e129c34782dd0c0626d4019891713b60a3c1f686e2823b272420180d9115e1f343e2842f11b2338c0a385f11a0a072c4a38a0915ee0534193862b0cca062c08e825714c6142421041cb91b2216c0a387bb11ae220401989b50a8a157444e89af11ba072c23f86630c4a1a342b9442f8dfa1eec55489c5011e08341f489d511ea1ac422942dd897e1bf43dd88d7110210fc138854b0a8a05f43f084dd069d030e46988ab0902235c20486fd1482234428988cb192a042c3dd80b711b2066416e88cb0616234c10688d7021612dc25f80c310a226d444e893c85bb27244e2873504d610bc2da429986161ac416e426b919602dc46c830b011e083444089b504e22274245828711f2164c11e82988187235c08588cb016e23646828b5f19c60c2c469820d14fe141c5c58c1914d2056c25b850d005a2c2c05e8b47087a062c5a88a6316ce131c46380c313d60e9c27681de8187235c2f88cd1183230840618c3506f609ac2b245138a72234a07dc4791361026e07d8771013612fc25d89b50cdd14461558a18885f262c2208726844711fc1114413941e10bc209421790e2085a05dc3150c9e10bc57b80ba8a1b12dc25a82d486032a5454988c10a560c0220cc5ff0cfa1eec06c841909f114265b383a68a0f18ec46644ff88f2144a20ec44f19a10e662ec8548809b182c41985190c15006600c804c82bf27ac20e4023803e008c1cc413b82be04ea24fc4b50d0a2392240c40d1555035606a8b5114d22d9c4f5849f06ce1202156c2370559022e46582110162022a277c0b500c513b61ff856085c7029c14d429792e20b8c0194043852e010a0e1cb1d08720a4440e413b9842207461a843914b228bc0e14133827604cc25f864089ab12fc26a40ff9196013c07f8aae89ab12ec244447b897611ea0b8cb0b14d2233457b846302e10a6647e802c8087010c07041c38db223ac21a81c2818728cc0618299114905c642c884102e113461b58c6c89430094137446f90b611ba127c8d90a4e093a0e1ccd7094102e6465820d0172070a266c5570b99130e25b89150cce265449c44bd8c721df20b8ca6902e22162258c7cf0dfa248a254c9c515521aa2229c8fd02c9106e40e8439088a1bdc20d8c7b11d6336416c832b06ea17c46688ce5090a114a0b8c82b086e05c40a6862a894b336416c44a185b20cae175832a890b0b5c37985f119c91206315843688ef1fd43f842238a2a088a227c37512f50cd666988d719ae0b64433855104d20cd43a4444d811e0e441828969005a03dc52744478f7627140b240bd82b602f217dc439088a0bac536828319fa0bec3a4442198d223541998420887f1dd4355443d88ce285a219c30f01c910b6137818f143510861d1859106f5107604f837a880f33a40048cff05f50fce3f180d487ab1f8c4aa437b98ee0ba41bd43cb8fc6187a020c29700810efe1348748873702641a1437b8dae0dea196cc1918ee02fc610839b018601ac162832c87770e2420288d2817702ec4f5404b875e012a1d9c44304090e6e20f850686f710d41bd43998ea629c413a438f87520d121c4c23f00550cb6216832c86570a0c195410181aa20a4080437b903a0cb219ac41d0de60b5c1ba8ce2859f335c1674333985a107c3614331858a31ec21a82c3065b1bbc21c828314260cae0048cfd05f7154413442eb88661bc216cc43319dd0b5e49786f0859f24bc67742c598fa1b6a161cc7d191d0a6e22786b88017002c35c42839a5e163a136cd2f0c9109a6697863684cf1e9413687a68107154c041422f90620e22113c901071d087634188d080b7253c02d421581aa085210cc29b119d085e3438282828712ec2ca41198d420462006c0b1001905060a08142809709a40254035806a23420fbc7690c4105b61d9816c8177047405d41dd879623620c1c60505ad04f609e82c482bf08741d1411d864e0e6a041c66b01060c3c54d4105848a0cb2080c15f14c103861da8218817f306416c40a18f7618f2038c44706f500ae33e84c1005601c42ff831311ae22cc18f87770eea1e8c0d0881f0b8619d2038c07111aa17fc46c88ab112501c605085ff11b200ac18e8583081a10140f781f503f202fc07088d7110215341928267158e0aa446885ed0eee1dd43cd810107da234446580cf011e288c3588071027212644cf86a704f20412080c7770eea1e6c46b88810bfe0b0c42686610065038605088910b06102405080bf00562364468807703f2192c13c840d0ca20c3c26086fd09aa15c431840bf8b0607d40f78405081a02842ff88d900560c7419a84c111a203842c184090a0602fa070c8d7110222741338ac70eee1dd4117879b134a198409c85cf1096211451183bf0ade047446540bf8b060284468805911a2160c20484c1066a17fc015831d11b2101424981f9081a0bc44ab89a3116207dc37e80bf0a6212a42bf853d10aa0f6a050c583005622cc46c85ff1156224c08088d10142038446b8ac70eea1ddc260867d09f1038603b88cd040213040b38943041200fc32580390f9e))))) (q (q (q (ReplayFast.packedGroup 6 0x298c208881d06f60cd467a838b13c60e3405f825702bd064e1be8687089606f43948813073105f66348c2d083e2e2c60c8a6902b60b8c21386c30b221b5c05388d3064e285c5a88a6316ce104440e82fb13c602fc0af82f513d5049e3dd86fd0f4e27144658aa910b6234c047820d018a20643b5802d0d1e01c4045859307b60adc2ab816509320fa445e86910ad2218c435821e820722ac00888d111a60134465820d00b603e4174841f185a31dc0618b8b183229a40ad84b7097e12ec26a80c508120ff4200807303fa2d1c64a8c69014e0b8c21386c30b221b5c07f8127017a285c531841103922e2c534815b11a6234402688cb041a12dc5a380a7024e02f450b8a6316a22c2c06183fd080203140fe80ff1156004402d84bf09aa01cc6348c2d083e306417184270d8616442048c950d1e03e417483ab14fe31dc08184bb097e1bf43dd888103320bb413889b502fa151423f84dd0c3a064c1a7410399a6341409d815f07aa158457b8a95152605bc0818ab68393338c0e48b0b192a2d1c53f86fd0f7629a40cc837d16be09c44da8d050ae2086c57b817104ca02fa0e4ccd31a0a0dea0d7ca7f11962b1425e415f94d20b72093c8d30186234402684b707fa1004465820d018a07f407f88ab0022016c25f84d500e631a4616841f17163064534815b168e0b8c21386c30b22029c2048c950d1e12ec07c8a7f0dfa1eec09388cb0c89049e671812710b61bf43dd888103320df413889b50aba05f42a28875114611fc30e81af032609da093ccd31a0a0dec2088a63142e0c9c0808af7152a2a4c22582f10ae214cc29a852500662ac44ed40ff9196083422640f98f76234c46a84830ece220c3d88873018a1f7c4bc408b88fe14ac27a40738ee628fa02dc04d119622ac02d8b8b0186004453f8073192a022c58588d90c89022e616841f183229a40ad85a108b20a6c21386c3119a341446c850719a6193c57a837519ca118c10a84fd14c6231c1968b47062901ce20488d280b7234446c83e9009a232c04788d3041a1bf43dd80c314be0c4c1d5805b01f222ac4688011009a236406183ab00b630b420f8b8b183229a40ad8073017a116414d84270d862c2c46988cb041a29fc37e87bb096e12fc25d80c508120ff420081fd168e285c5a88a6301160f542b08af7152a2a4c0b784d902062adc3f9836881170ba463b841f183230b44638a330dae234c2048c95119608345a383ab11b20c4c1ba8ce514fe2e2c5348d0501fe23641f488cb011e29fc37e8a690ece0a3c49f802d048a08ec093808b1459049e46c8cd30a52072c13a88c1017503fe6348411103a0bec4f182dd017d03e655489c5095223d417282e111fa10241fe80c502ca07f409783730959022e48b89b4810b0a3c371405b91a60fa4465808f041a1bf43dd88d5109e042c2418767046607ec14787b10bd6174c3b5802d018a09d4347805b01f101ce46c831307d2232c04788d3041a04dc0e885e5080209041e1867f077a0064045852106de0ff403381d511c60c14450404d8a72234a008c4811156030c4688011119a005c0268073011e0c2c469820d0f761a1c22584ff0ae2009c042808f0616083425b84bf09aa00b4019845313b60fb40e440858fde06f427888d506a6188c07f80d90c82204c138898507ae105413c893504ee2124325816b139a046c04240ff8812234a039c7bb119a1a1c22584ff096a255c2408501119a2a942b88775138d013606188d10022233400b87bb0d0e112c27f82f1119612d428b822312ae146c039899d115a2a9422d87e90e021b1426d860b10e2013442385570a8e15d424f40738022233446584b512ae1a1c11185171156030c46880170f76112c27f82f1154a116c3f4877509b6276c42385b8802323443dd80c311a622ac27685090a2a0834185808f0902147c0ae83ab0022144c3118073016202d447e808b0c96049c04289cb080501ce45584ed0a12030c46885150902004428982e918ee1eec06c851918d22e2c60c8a6902b6234c28f862300e602f422c829b084e199453184c70b221b5c5af8d05016e338c53f808f0616083464a80c510a200b447f83fd080207f423081c900e22d1c36581df16a22d9c4f58c21013e20741bd833519a6278c44e842b0c0618144da8a0f004e25140b840858f76110409984f7055a03fc13a808505b609fc14283a0811702c405a815880e70b5404580b500e623f2008c0c311a622ac46885150902147c047830b041a142464a84ed17163064534815b096e12fc25d850d09aa031401688ff07fa100405e81fd168e1b2c22c8037142e2d4453184c708a602dc671815f0ece28fc00889db07da24fa0afcc690b2234145af81c916ce0fb44ed89850eea0ab41358a3719a6057a0e4c30b0d620724165893e8a3f142428142d391020b4c43945198ece220c45b89b510e51456284850311950cd621c844505f617c419a45138f7623542418767110622dc4bc88728a13102446944ed91a2005c061445391aa213c3638a3e86032d1c5a842dd81760c0418a414791aa31a438681468397236467283750659051e46c8ce506ea0dea061c8d31156235c44087bb01861dc40a387e5090210240998743136a12ec0a189a1029b1e2446141479156030c46b88d3023b1dc4440840909021f0c09989db0c0618144da8027122e) (ReplayFast.packedGroup 6 0x31dc24088cf017e235c6698d0501d2341405f8cd311ae0404031885b18d2107c6168b8b183229a40ad88d3002223445a382e3084e1b0c2c880a70a72232c047848108121bf43dd85c914fe325446a82e918ee07cc0f588cf0356112c50682f10a4a15c424482710066124c37289db0f5e0a3c4d48b5f028a22544a0865103be25941ca8b0b0eaa08d42b08a63017604ea074caf7064e06f450b8b5119c6298c1ba8313144e04ec0af846304ae2c2c460863901d1051e4668af50a0e1684506857111ae334c50b8d05091209c40198a630d8a1b943d78b5f028a250406a8395027503a60928274817f0404031885b11aa0ba463b8c69083e30b45c58c1914d2056c469801111a22d1c17184270d86164436b80a70a72232c04784090dfa1eec53f8c95090207c40f281f303d6233c0d5888103321f742f880e906fa22744398aa30552341457b8b5f02920c9c0be80bf142e338c6368a63102e104409d841b19a218d41d5811d0eb2059453787a1143e170425c410191a6018c29c88cb11a22364634841f185a2e2c60c8a6902b62d1c17184270d8616440538a7f0812325424081b111ae334c6828147118e298c27e8a1700b6040409b83c3118218e429041b199ca23541748c7718d2018c20f8c2d183229a40ad8b4705c6109c36185910dae029c64a88cf01d2341457b8327142e298c208881d00ca278c05f81488353200418840e98f76233c00881ab08961a1c27f80e883272334343844b0dfa1eec440884d0a9a1864279822082e322043a1848a81431bf4050411d94fe05c45858af7119a29a408e83ff0825053624c851081d32204074410394d62a92074c84d08961eec37e810304a2064a031c8cf01d2120c03188cd0896142c008848101d2233c4418063119a1fbc34381ab08f612fc3b38a2d10e6235c00b88d0821324ac0e88843000229ba031c0630b06233a031c06303ea0042031c0e90022234c46881a900c61d8c0d281a70cae233c44181ab021203a400888d311a206a40318763119e220c0d58783036210344d081330cde1e140fb410991ae0eac20687c310e60c74084406391a62344008814d119603a446781a9110606ac3b38217002206a4031821b11ad085e08588d7002e103443941d189de232a0a6c0e90f821d9c25a859d0812234a08ecaf714fe29a45858171035e18ca074c0e90b06233a074c0e9125a0042074c11d11aa233c0a688d10b06018e18586230f76004449581a5034e210c47e865701d2018a0a6c1d10a06232a08ec1d10f76233c00881ab11ae22042c182170ee2120408e89a1087e04cc3f3866f14de05340a14217842e233c46b858311aa234410dc30b119e22043dd8011035624ac0d281a7016e023c32b88d90fba122c1f6893f047a210c47e805310a203a625a80e8842f074428188ca83f731dc174881c80c7018c42441d1919e00440e881f50b05074620488d281d300444958063119e023c02980e9111a147427b41b18812234a0c9c54d0d0e204c3f08216818731dc19f40b993c6019621c80c3088a113c66881928023233c00888b3098202e420c88cb0bfe27c40fc87bb11a2083403286fd047e196429181a1066e235418782df011e10bc3b5846102962364038885b08d214fc1ed406580ca233c00888b3098217fc4f8805911ad042646c83c111c102e600888cf116613042ff840913e1019600880b900ca233c26088b30bfe27c43dd80d911a222744de81390dfa06844dc40658172004446784c1116617fc4f8810b11a2227411f8309054a023c0848065023212c205cc011119622cc4678119096101964688309041a02e435880648297052c14580e28327335c16c832b090a17c41418ce5080d060646883e9011e08344de89d5027209bc140881e82932d7c5348af7064e2d445b388d1119a27ac1d380d504ae0524131413194d20c9c5a88b6714b6108c17c8436824f29fc5af8a6908c62d1c42c88d103020fda008c011119d040e42686c90c4d03e646a887f0c85030e21c844514da120419540118f76004446984090902141202dca69017a0c02026c1330345004624088d1009a232c04780110dfa1eec469805b01862334343844b09fe216c5068571006609c4546828f0f621b9440c876b028a1d040d8871109b5030e02d88d111a60134465820d14fe004437e87bb018622ac53480f902062aa44e28131161602f40e88c95115e049c05880b503f622ac00888d111a60134465820d00b603e41748c770dfa040c0e888af0f7603645208c9514fe030c227837d03262d7c2178d0515ee338c5a3817c83f7334c68281fb19c62d1c1748c77185a107c5c58c1914d2056c22c829b084e1b0c63485910dae234c50b8b5114c6104440e837b066a33d467b89e3107220dc05f862b0ac2057a0fdc8f50111074620488d2826322ac00888d111a60134465820d00b603e43dd8103138a1bf455480c314fe280c2008c95115e1e9c09380b1016a192c09888fd11ea338c0e888ab00222344469804d1196083402d80f90f76040c4e286fd1552280c09380c3016a02c4325813111fa23d467180d9115e290464a82e914fe31dc227837d16be34140c98af7168e05f20e8ccd3168e34141fe81bd15ee07265068571006506f61748c7718d230b420f8b8b183229a40ad82e3084e1b0c2c886d7014e234c1938a1716a2)) (q (ReplayFast.packedGroup 6 0xf741db40658d0e19bc23c862e805710244694005800a160c46740058056319c0028c7719ca23640088a6902b601946828409192a1d9c3db88d116be120403f848100ca2344106808f11b20fa4002802b08121edc3b388cf0906220c29786710986100c25a84bb131229bc508824b12c60a3c43789410ba61dac0d582ed0d62279203fc8cd15ee0c9c332807f11ae334c4678375002e120c4418c2d04a619642018b8b096a062c5318b4714fe0ccc06a859107460cc4636836b023a0064042c241028d01fe3db8767119e100c09e852f0c061b34537406591961024281402b810a00ac00888d90eb6001420487670f6e01fc46b88cf04620ea4189888311a20fa4047820d13aa01ac47e8481124a100c25a84bb01220044015840900fe236400287670f6e120420184b511a2023c10689d500ca1bf41474091919a2624508828f13ba24fc02d82b9035619a41a889bc810b234c45984c1148e233a03fc8cf0056102446c800511a20fa404784810f6e1d9c09e84030c06181425f8a6f14221d0c36680850d3d00f612c83b102ba14dc3e1402b919e160c46580050ece1edc25a87cf1185001624088cf0b0607ac0d488d519ca2364534815b08123254002802b161602f422c829b023210f453f807f00222344047820d13aa0464204809100221d6c468808f07d213042ff80e9007a17fc50681da807b025400883b10cfa17fc13c81e90ef600f409c812301f6207a04ac8430302161c38387b281230194187852280ff233457a864f141a118c10a82a100fe17fc0ed407f91ae334c1ba8d05024e0592035c8d1025e02541cd81c680b7234404783e9127e00b44ee823b03e209d4155831d043a11ac1ac83a0800b06a42048c9503d6339446c8a6902b62e2c00288d719a60dd45a380a705c623445af8d0500fe3414534815b11b206a40028b4705c6029c46b837519a62e2c2048c9503d63394048815d1a0a004446a88d90eb606a4468808f041a275447e800511ae0ea4327805b0812140a02dca7f00ca0c14186805b00d5024657b8327142e298c0b2814902fa29fa03fc8cd15ea168450b8b5114c62d9c0b2821913d60d9c500843102fa25fa032c8d70626289c3ad88fd041a023c1f4893f005a01940c7840a80b729a40ad8011035200145a380a71716102464a81eb016a058407e80d3161602f402d8a930ac2285c01b8a63027501ae42183fd094e07f40b78ab680cb08ec0ae83e9004a098405a849904ea273c3b583fd0c020d1c03380f7073a0eda00cc0b501f900165c581ef168e341446a82e918ee31a4534815b15ee0c9c0c581eb0cca298c19985910dae004446c875b03522344047820d13aa23f41f48b5f119a102467281af00322bdc4668011081232546168c7702c203f403280db000a29fc08e80d518460dac4df806b01710066421826f031e024403f86dd003209d20d7c8d505d231dc6348a6902b60c9c0c581eb0cca298c19985910dae004446c875b03522344047820d13aa23f41f48b5f0812339449f823b00ca210c0c7809100322782032ca69064e2d445b3801111aa102464a8c2d18d231dc01280fd146e2c2c4f58463074607ec03289e306d6283c42c8ac3105607d200cc01d11aa0ba463b8c6914d2056c1938459006e07ac50b8a630666164436b8b51192a30b40d48ce511b22b140d78137003106be5858463062a0e8c0fd806513c60dac28181ae83eb29a421884370a0629fa0f8c3e5055227820f7c1a911aa23642838a0d03de076c301860500660dc20f7c15d00221d6c468808f041a275447e83e9081224fc0f781ab0c0618144de8091006628441ac835512c626644a0826103e1076e468808f041a27541f4854d0d0e2204008875b087e18bc30c835308f21d0c409899f055204e436e800d038e09bc01281da83e3063c4f041ef91a2023c10689d507d21a1c44080110eb618bc30c835308f2175c3a182a913c2003425041eb91b223540d480b711a1072e46b83b50a5106f61918998835306a445988cb035212cc46a88d90232291c467411991a20fa435084b300221d6c3e78425119e17fc33e8119070a22442048587119a18c401983b1050211e412f831f12de07d40f781e90ef617e41a4826f068a00f4091861a83630c7c4cc41a99196140c20488d282fb14e44694165879a108209ec13d093a1d9c3db87e714de100a0afc8d10ca2051e1c388d08277339446c88d719a60dd42108b470d7d04ce343844b0f7613fa080cc690821018e29f84688023233c2c1806303ea0042074c8b3087d018e00888d3125a018a071c98914dd018e469848100c6102405dc7bb0a09018e2408011119e06ac05d888300c61d9c439406380c6107c6168b8b183229a40ad88d3002223445a382e3084e1b0c05388cf0176220c3e0848103e607ac0d584090ece14e464a81330806232c53f86fd1a0a12ec047828f1502038c46b8cd301d22bdc1938a1714c6231c0e5814881d3233c24187c1002206ac34381a9150502fe1f4808f00a210b205dc8d505d231a463b84810022234c0f981eb1716018c20f8c2d119e3064534815b081214e464a88cb14fe1eec37e85c911a2023c5a380a705c6109c36185910202216c0a3810118d2018c20f8c2d17163064534815b11a623445a382e3084e1b0c2c880a70a7229fc4658409192a10041fe88d505d2) (q (ReplayFast.packedGroup 6 0x14202840d0006233c204834109aa1dc402686530f160052038c8d1041a023c0e2406384b20f040de402b94260b5c015406185d231dc16481fb087211145248060805b30b44df8164804718143af40198f6e1d9c201401191662b1a006c43500c5000e467858311a201c400c808b0c46233c0028003119a15c40088a0d00660204465816f011e083404880710032022c3118081119605bc421820d011e004402f82310752000c4668a0d119e00142b8885b06160a0415580b1001a01e42448271005a0fd41a986e50b260a2401186930d22242c3c881cf09320aec04c833a812305ac32584810f62265a045c8cf0006141c46b40818812140a038c003119a23543db876e8033233c2c1801880c71bbc0fd80fb087206bc3a4406198f623ac240807480630bac015c119024e0efa00cc8d10006233446780050022216c2b88a0d006600644658409011e120437e8133098a0a3c1388a8d10321b943898154805302d43284023919e001400188cd0ae228340198687038e01c431786e5079221943fc86928033233c0028003119a15c4506885b08be0504099827080130e8c09e40038316235446780610006188c24088d1000a160c0ae840108120ff402c85390f76232c0b7820d10860024465830b011e22ac00284d309aa03741fa802b005a0a2413e893f07da0f8c4ed8985055a0b6c181827502da238a004c403039212042c188d10c4614e4465816f0616083404780110dfa10243dd85c900b20ff4200815d000a216c1d888f10806271439b8009004600644a0402391a2188c465816f108602dc185820d011e00443dd80050b26008c34883e3063a12243978441051a0ee427b8a3d155d00660f380308013210c10687bb000a04e42ae8159006602c400684410cee0312001c061115612045af88d1031623541748c69002229a40ad8b4705c6029c4678c770b0605742048c950dfa14e452088cb14fe023c106800311a2232c04786fd0f76160c002885b002215c4506808b151a00cc04883e90e260a3c0a3400395ee0c9c50b8131017229e400184810b0614e4465820d011e102437e87bb000a216c5c58933098206845548337103225a40a580628007000c0a48ce3074602441f48375003207ec08e84390286111463d88eb05d60024468820d011e048404086b103ca05e2004c447001212fc67186fd000a00443ee8881033229bc4da85450ebe05c43d0880f025e191a004ccd3059e049c004811904d1000e467818b11aa22ac24085830a7229fc4658409192a0ff4200815d00c22d7c46882e918d229a40ad8b47014e31dc0028af702920c9c50b803714c629e41d181fb0872111403a88eb18f6050c08e80190052233c45584810b0614e45a3811d1196023c20486fd1482001442d80110fba22040cc8003097e29bc4da8a1f0a8a1d7c15781710b821e841178809025d000e46784810b061024002819911021f7429c8b47023a2bdc465820d011e29fc37e8a410f76216c4788403138a2aa43e68003138211042de84f70a8205dc434868b049e1fdc0dd4177800a22ac3ee808f09020044157848b1542164c0f286168007233c44080050fba216c5a38a69136a09c4157855d03c6228c4c080028053334c50986f301f60024134811919ea33dc1c58837072600a40014147903208ba097c7190e262012038c8cf000a22ac2b88a0d0066160c42d87dd038e1c1437283c9087e276c14787f903560fb449f8a2315220d742b540198022006403840fd968e2d7c4038c2d119e0e9c42e81da80eb29b437980fb025e0022038c1e90021018600288d70be23344455848116be23440c588d505d231a400883b114d2056c5a382e3014e233c63b858302ba102464a87bb0dfa14e45208199119629fc0e3808f041a2bdc1938a1702620f34030840f000901865c58149028e132c18580b714f2338c21a86ef01f600241348119142610e440e835701fa047428682d500aa25b420181e703e601c4156817700ea077c4768060828f334463b82e914d2056c5a382e3014e2bdc1938a1711a229fc46788cb16be04c405c8a79086a160c00288d70be222ac0088149074607ec21c82d701f60024134811914260b3c67188eb0eb631ec0a1811d0032051a0f4c75b028d00a64608639100609d4172802880c7018c03883da81171bf4002885b00221a1c2b88a0d05e204cc2448271151a000437285590e2605143a28155061e1f1423088191222134c05a80b1011624ec421815904ee14cc09c856d105e162a0edc41f1491071e46780050ae228344a98368831712040e3412f84d20464097818b10a5071e4678583000a233c45584090f6e1d9c20184bf09aa01ca0d7c269142604620d4ca6509f1062e20e8cd28017119c005413b8276119a06fc0df0d6d060663b82e902c905f63e4895082df08340e84165883e03520b0c23d1085050e61684d0827b07ec21c413b8166187c183412f99fe29ca093ccfd04d9046667e8a7281fb308c26440fb9a0a0a0a07bca330589036e2c882c481ab28cc36b40d3949a13f2011c29911a1006e00d8022805700ac46940bd834a297a00ac6050285003600a800c81730f341994037806e0cca002c8ab000900ae0fe8206800b233c01580050caa10242c1409593aa09ba015c48100550246468820d011e1d6c4ea88fc8057001401580ba80ff) (ReplayFast.packedGroup 6 0x7ec1618c67149500a60598b0b119a2bd432789551485001e204807900520eec00388d50ece059c3da86fd015a103402a88cb02d20214239803f13fe233203cc3bb000e23543b3840d0dfa01e446c803f0ee6180c051402b886a00aa014c02911b2001c46a83bb0ece103401f86030c0a009c3b980a28053001c46a87b507761d9c4688167017e1cc4014840d00f100a605c88cd0402103437e80ad0d4a1ebc45488cb061e269c0148084817f235c2068079800e23543da83bb0ece234410586fd015a1a9446583e900f2299c01f40b991aa1d9c41680270339001e2048006816b239c38b88890eea1a92003c0070a06232a04fc45b0371003663b8a79013e0032053c8d711021c7430682c713f1020637e87cf020501d646b87dd0ae2008a038c50711ad01563b38a5280a300fc3028a7a809b01d41678ce306ea00c201fc7671455006e57a88cd192a0ba463b8a79086a00ac21c81fb07460f541f98218800f0e242c6840d000e1dc43e486fd12c5001e0038af706b60e244688b4705c6029c04780a50422233414a81a7034a006c02a885b05d231dc2c68c9507fa1004206816707760804454804d18d22e2c37e83f3142e298c05c8a7900e231dc0268c6905d2001c57b835b071223445a382e31716029c02a88cd0b1a0eec1f98a1714c602e453c86fd011e02941088295034e0694100801b02ce00fc1048499016a26145af80510776006c0038389119a015446886fd02ce0824100803f093202d45af898518ee013463482e915ee0d6c5a382e31716029c2c683f3142e298c05c8a79011e216c1fe84010f9e117c4648455044e22f41fd83e907c60c14671818d033e0202028c0bf011e049402840bf99c602fc42d8b7303be06dc22b8226817f02040cf816908d6061432583ea80e3235c66885f10fba220444e843516be0aa4245880700e2125c06680cf011e2334671880f0786205c36e88c5135e020c095812304ea02fc0e983a4819b00ac21c81fb08220e8c0cf819113d501c646b8b5f11021f7463b82e906b60b8c05383f3142e298c05c8a790dfa216c3e7845f11f6232422a8809102e0fec3f68070816b059c00388cd040200fc104849918ee013463482e915ee0d6c1c488d1168e0b8c5c580a700aa16341dd83f3142e298c05c8a790dfa023c0528211052a069464a83fd08021034454801b10e622046698435016a1bf43e78962816b125c01080b5082207ec21c828f005611441c0815f19c502d60b4818f0d31028e5378a410c8101c6671808080ab02941c48211000e233414a83c700aa20841d6830b11a2023c4218611070204aa003c01b00e2028c0be88d107761dc4052840d03461814439887b10fa023c37387c9049a1f5437e84610b8e16ec2cc855f092a03cc151800709cd028e4688071003615c41dd87710812259c3e5840d06821fa444d865280e3006c051885b077601c4468808f11021f742a68571014a213437e8199081a033442681670c0a22a405a89b4819b21cc24583e7016200cc22e843b045e1e843898809100902d640983b281631bf4178885b0ae221cc249848b07ce00cc44a845d0876110c117879f0a4a1d2c151848f0c39008e440854d08b6213401980230371028e10880a500aa006c468840912ce15c420680a280e323441088071014a01544b38409003615c420680a388b600cc42d86fd05be117c04586a50fd21b941e4870f0e8d0266542803281231b944fd407187760294468807102d2006c204840d0ae2084437e8a0d0f76290401987af091209c416f89db1352061c511407187120eec0268c69003623442048c95081a2d1c0478401185a235c1fe8cd305d231dc2b880a504222e2c60c841f0dfa0f2c17180a7084e1b0c53c8435008e033c24b8099003615c44688409081a011c37e80a5026e0fa45068a41006609c404880708133338c010802b087207ec2088a63142e0fcc57a8295141a2904019809104e100861c58021149d024614786511351014605f859e808f1bf43e78a6b0115006e00d8409081a02ea00dc01b11b202dc468401b91b20f0c052821102ce0e2402388cd0b1a0a544688241026e0fa4047884300a2054c00d839f06be140c2cf404791a2011c0b48084808f023c46c813704820eec53383c3014a08440b38389008e23645338201012207fc101808f11b20fa409b8401014a084418983bd124224dc066824506de206c17e8305092e29d440c87510c9902460c988d6808f0314204840d108609e402882df0312178402388d907860144047831307f22afc281859e808f235c2a6884d087e02641cf831f0146054c3bb80470121026637e88d907d204dc1e18167124224dc1af82450cda167c22f8a65011612e43a188130b8a1692048c8130b59022e37e8a6508b609c2040cc95185a306420f83f3118e201c5288060809b0eec0408767110610344398605009a23342b88a1111a2023c0b380a5115210240638909051e1ffa040c04d119a236420684090776220c3b380a50422299c3758a8b07da1edc3b38019141a020425d8a9e810b234404288d881031bf403cc6a50f5e2a241878902809b0eec44183890b1a02941088167040222a43b3840d10e623641e18a8b07da1f0c18e84830f6e006425d84b509c6139425f8a2d019e156c46b88e1151e04b438486c1120500163da85048007)))) (q (q (ReplayFast.packedGroup 6 0x120420083fd03560a4409180830f8629e467280c30746207421c804f087e1f9c537801881872d1c46a87671106037c41585e70f6e120c0df8212810b101446588d1041a23543b38481124a213c04280190496091c24e80ad054d02c6672804e815f120446c88cb014a23543b38083119a15c4468820d080a00fc0d58605018a2844056c8cb014a0a3c063876a810b038c00c4083814a2344202820d007e015e0d5829480a7014c007402996be234458588cd15ea00a44aa82b0809b048c4e1402791b217d4189852115760d92005c0270016196446a40278016009c08588d6804f002c46a84050ece23443da8481009a005c01f81ab0c0618140288027119602bc37a820d0ed6031c062404d91a2120400588d50f6a10143b386fd0d4a232c106804d010623642008ce518ce31dc20f8c2d18322e2c1e580071616033414d84270d8629fc0598a1714c6104406d84031106325402b88d1009a0fa400588d5080a1d9c3da84810dfa1ebc18786a51196083404789d3015e20644a0876b0f9a31dc64a82f10492207421c804f0da603e40e0884d08ea174c35d86d080af233457b820102ba0f5415383fd0f86015c669804f03860212041c00b080a120446a87670dfa1dcc01f86030145018646580a501ce232a02bc8d50f6a17cc21f87e702fe11da026c00b11aa1204006403981da03ac0a7400b890202ec0054031815a2332006c7c90dfa1ed43b087ae8017120400388d100ee003401888d7001607e42ff83fd00b21bf442d8425009a232c106806104020eac0ae80b1050e15c43f5855d08d216140918057007205d4325822b031e0d0c1ee83d3022e034424c872d044e0c3404140b1801602c42c389c08163120400586fd0066243a041c46105e501c602688cb084a216c37e85ff0af20bc43e983d908761a8c01988730bfa099c43d88190ac623943b285d1108e1d34408869c80c31bf446685710f7613040d08336809b216c37e84cf08be126c1bf8a6511f6050438a8416801700c466988d7001a23441748c770902306464a800716162e2c03088cb14fe0294106808f016604ec005842700e230b420f86c311562d1c50b8a63118e035421a8083052a06ac01f8c69082207ec21c804d11d631ec524885d011a2bdc4aa80fc811b216c37e8a7f016615c45208a0d16be2a341388033100e08e44b189eb028a25040ef4083992a0ba463b841f1832002c2138c2d0d8604ec50b8a63118e035421a86fd119a2bd4327857112aa037c42e82c903f610e402688eb18f6292463487670ee6028a038c06111a2232c047820d014a00c446b81d111fe188c42180c70189018624086fd0aa9005625a86410ca61eec00a84790d0e112c0464031801a120420287dd00620fbc4c881a1006500c600684050fba220446880770902001c585807101ba232c052820d011e0a540d581a5113a0aa4067803107aa2bdc2a680b080632e2c0068405000e2c2c06e8a7f027602cc50b8a630fba120403888cb014a23441068295035612746348077034a227444082a9019e10440fd82e918ee306419e8427098e29e464a8439088a30b4463885b0dfa107c5518b4716be201c04785f101fa0e9c63d885d11d601840188ce3094a1b7440b80c3010618d406b8859141e2dcc5ba8367146e198c4a0878c81ef232c052830b019e06943c040dd89021bf42aa40cf91f208f41e840b78a9a21342b8845b014101c600684050fba22044688077090223342a6884d0ae2028413c845b0af6110c4658205014a083404780c5035606940388849016102863ee8881006621cc43b8605136a1dfc3648912801b234424088d907d2033c06e88cb014a083404780a111ae0c4c513800d0982111a006c0b7083e30b460c88d111b20f2c0038b0b019a0a6c06e8a7f0166285c35e86c316be028446b831307fa232c04780a5041a125c06788ab07d22e2c14a8a63168e10040d5800d100e27ac5b981e103ae06d41db88848143037446888cb011e029410688d90dfa0fa42408881014213042ff87bb0cfa068422383370bae151430e40f38b6e207a050c00701ba29fc05988d11196083405280cf115602dc1e58b0b019a0a6c37e841f185a33941748c770902306464a8b8b052a109c5a381ab0d86285c21f8a63118e03545af880701ee29fc0598b4716be201c1748c77083e30641e58b0b019a0a6c21386c3142e298c46380d50dfa32542a6884d014221740308c690f6a1c9456480f3093903de57b83d5074e21740308c69115e12743f38a6e814327ac5b98b7506ce198c05040f38b46222a06ec6fd09021552067c8ab11a2236405b83cb000e2c2c066829b083e30b467282e918ee306464a88cd15ea193c3e383d501a61af4361850711ae334c042829d118e0354027843903f6196408040859716298c5a388c701be021205bc8d111b2120405b88cb0dfa1552025c8d70a9a220446c83c1027e0a1c2bb87e70c0614ec214883f10de04e41908323059a0d840258382819b1f8c09d404f91ae334c1ba802a801b30640ec8ce511b2232c1748481192a235c6698375062600340668c6906160f04121875d12060f841f680b906da17d402782f2819b3064616841f10ba01e205fc84d0e86204c2218490817323641e083ce815b11242ee408591b2339400b837500f230b442e407998ee0b2407b802b0872) (q (ReplayFast.packedGroup 6 0x34c53188cb11a20834130825d1086235c1fe8cd30e121ab404780ff08d62754671801b18d21d9c056401590862972006c0b111b10026002800d090222ac20083fd001200640f981ed00160ec402280a909a602ac05288cb002a09640ae853700c6236400e88d102ba002c1d882590a6e029446580a9016e116c46c80170486008a00ec4e111a2080417f801d00fa0b9c01a82d30452180c30283af02ae01b403780a7039a238406c888903aa019c1dc830f11b5007600583b1008a0294100815d012e096429b88cb09a60bfc23280e1014e0dfa00cc50300390056005825902ba0ec4022820105fe235c00c82310086007c03e849910922874143801502ad008e0118603113a012a00ec00b001209641fe8401115612040ae83b1008a080400282ff119617bc00c88810a6e23444fe81ab034e266c3af889d130a03da00cc8d704620384232812102f6065406882f705250026240800b0762002405280a909a602ac0f688cb08be006400588cb0f9e1204384846b0f520074274890d13a9006601b832311c20f1400c4037814a232c22f84d30016236442d80188013140c004401d9196117c46c885b00331f3c385837e802715c401988728013004c00488ab0902057400580450402001417f88cb0bde234401b80090026232c24088ab11a227f40d58019141a019200cc481119627f40d5889d041a002c00282ff040201142f788810eb6023c00e84df0c3211e42eb8018806f025c37e809b13fa06ac4408481000a002c3ad801d1482006613c80250e8609d41f282a90db9004e37e848111b200243ee8005000e002c17f804511a201dc009885b003201a43e788fb016a1c643898a148033001c00588d9001222ac468800509021f741a0807700260ba463b8b5f0be2338c440800d18d22e2c64a8b0b119629fc10689fd011e02cc09d81ab034a2d1c21e889d0552201c01b8a6314f20064668802b087207ec1d1808d0b520e9a00cc08f00160bfc10080450bde01dc42d815d0762038401e86fd0ea215c44e880971475004e42d815d07620114100870904c209742358843050e27f414a88cb041e117c3e7809d11f60504370889b035a00642668172801305740058045000a0bfc46b800900260024003845f11ae002c022800505fe216c034826104ba23444218077052a11ac0ac820f09d6055a009c8d90026002c46b826104ba234403b80888027273c1e280688013002c00288d704620ff42008481001a05741d8804504020bfc46585ef001217ac00989cf01c20f1437e875111a202f410689fd0356069c018875b011100260038b0b14fe04ec059800b000a0bfc1008045119617bc46b8cd3185a22ac240800d18d205741d88b8b005e325446c8ce30012232c005826104ba0074468400981c2107c36188d113fa2d1c0d581a7034a285c5318b5f100e00f42b881dd15ee05cc63b895500ba0ba453c83a7149e0024015403191ae0c4c4658231001e009423084a310621cfc1ef803080270ec446b82310bd60c4c17f8201008a17bc0ae870904c2097402b828700262a6418b8157023e1e3c1ee837702f601740cd80cb141a0aec019828f0579015e13082ff0bde11ac03d80cb01da063c116403d8ea21bf442d800b046200e418e83190c96252413c8461011e121c11740398ea21bf442d800b00721bf400080a3130a00cc1128245025100e6137894904f2178c01986e50145007642189fc801b00342408084801b00743b3888302ba002c1d88201000a232c052848101062364468820d052a06ac0d28987012e1ed437e800d0f5e00c6187805a803b00742408084803b002c00288d70ece05741d8804504020bfc46580a50bde120404188d90626072c02b800b11ae0c4c0e5848105fe011410080a50ece00f446b831303960bfc02285ef09060ec4130825d0062181c0658687003a00e4547878f057206ac498403d81c21ed437e87af11a2083401e405782e6055c02b89cf01c21ed437e800d078a23443a8810f08661eba042c6fd00a901a607086fd0ea223ea02bc8d70626072c17f80450bde1d9c384803108d6181c2558963003a0c3c0a6403d811e0fa4034403191ae08c41d8807b057e1bb42354019891a11bc0d640058dfa001446a87671211001646a87671106002c46580a5000a096405788d5010a002c00288cb014a1d9c441801911a2083405c803d006215ec2bb8056815f23341d8815d015d015e2a688d511061cc40cb403d80ae00f2018c8d50ece1cc401884af0fca02fa05cc40500322354042800b000a017c46c848108e10066005800511ae234402f88d90ae20062042c00b000a096446580a511aa1d9c44180c3080a0014465830b014a235404288d10ed6120420083fd0172023c185800b11aa1d9c4418609007e06ac35882b50222043411b825505de264a05cc8d9002e0fa41bb80b9063a12ba061c8cd07620574057c0af11ae14dc468820d13ae0a52057c00b00be23642408082810b234446b80050016017c46c85710033232c185820d011e274c052876b11aa1a1c3db8483018e112c062810909f5001646a801909020012018c54d11aa21343da86d3006211b200cc0af000e2c2c53f813b0166232c05288d50ece220c6338b8b0016325463b88d1041a2d1c50b803714c602144668af7040201141d8815d080a0a544aa817309c2) (ReplayFast.packedGroup 6 0x1c24034400d8002002400388d1115607e400288b3119a15c426b80708013234446a80771156002c11882ff07520004212800510b617fc4598873001201dc11882ff07520c7418d864b0ef211ac01d800f04e6118437e8751045d00261a680090246047c022815d08d211ac03480e10072232a004c00b119a000433d85791166001445585ff10e621ec43e83a9069a048c46686fd0b5e041c2ef85db0ba90016000865911aa0014100800b008a05741d8800911e6184c46888d9000217fc459800d11ae227400a88cb00261dd442f40158982234445980a5041a023c22340138002130446586fd0bfe22cc33e81a8801b235426082ff02ba011410088b303f202f400680bd02ba117c3e780770eb611ac044804f04b5003646580570bde096c07086fd078a1d4402e810f07e209d4072823b061e241c1f480488013002c00088d9000a224446588b30bfe0574468800d0cb20022006c9e7078209640d84009800217fc45984c10fa6101433d8579001a000444888cb014a002c002804511aa080417f85ef11a208340ae83b111b217fc4598313017a08c4004800b11aa08c41fe80011122232c0528005008a080417f85ef11b20c9406580ed01de03c4160807f004d0026513805711c209cc37e83c50ea200c4004400d91ae03a42a68a0d0dfa16cc52080f28013234421280770eb60252002c0010cb20004466800511ae112c1bc400591a2235400588cd0002224446c83130752232c05288b3041a10941f48005098201ac22340058002233422583788003101400488cd001a15c4005800104b2001417f88d1002e235c11883fd0752010403b8623090205ac00c80a500a608341858013002a2124325884308b610040ff811b11c200cc0d984990772014413980c10192236c1ee82c08033002c24088cd0ae2232c22f87cf0dfa216c04580b50121004e10680a507520c2c1fa80130ed5005e0048506802701dc02980a504b208c4311864b02d6238400a827b01810036005800111b2017c46b80090a0d00062028b8b000a0024466800716162bd41ad864f12ee00040528a7d12aa00a4009800d014a232c240807503da07cc24088d70a9a3344005802f000e193c585846701a6298c1998c2d137e060446880a511961f3c22f84d3192a2364672875b075e04d44ea83970126169c28786af00aa10e401580f502c61a24425804309e500360098001014a232c00488cd000a2e2c240801903e62494240800b005e001c466864f16162bd41ad897708ce029453e895501a6298c1998029185a26fc0c088d1119602a464a88d900aa10e4006801f0095004e00080a51196134c240895c80031014004803709022e2c00488cd000a00d4468801311b215c4671801911960834016801d0002334c005802f000e2c2c57a835b119a193c4bb843d14c60ccc46880770902006446583fd08020c743258279004a01cc0108c690035000600b8001141a29bc3dd8362802f00746698c2d1716001c585800915ea0d6c466864f12ee10f4531800b000a005c01a801311b22344240801914fe00a44df88cb168e2d7c4aa8859041a00b41d4823107fa1004017833319c60bfc64a88e1004600ec0128273083e008408a8079106a256a011c00b0752005c470801d19a62e2c0038b0b00122bd41ad88cd0c9e25dc21e8a63000a00d400988d911a2120400c88cb041a00b411883fd0802249401783330ae2338c00a868f03fe044c1c8801b024631a4441876708fa2844056401d8012141a00cc571008d004e2028013001200da009c03d000a00d4468807707d2002c011875b002e002417f8b8b04620ff41d4831304b61204283801d00162344011848104b60c4c017800716162bd41ad88cd0c9e25dc21e8a63066601dc1f4875b05d231dc6168c9508be1f3c027884304de04d44de8a7d005226fc0b28055087200341a5814100320e3c009401d91960834047802d00d6275400e826f03fe00ec06285ef04e61bf40d5829f0061004e38389b5002501560fd83a3010a31a2025c00b11a2008c240825b00ee1d6c466845f0f9e012c21f804f04de0a1c045404f875208c417f803b04e61bf43a8888680971f3c22f86030c0a284405a88868087235c2a688810c06181404f403d802e002c00288d100460f1412d8009006f141c46b4035890202ea016c08f092d008e03b875b02d5005e2408016803b235c40582b3076d005e005825d000a234400b807702d5005e0058009119a098412e88d1108600742a68709002e2994002807708d60a1c00f884d08b6022c36488d70e862894296401f88d61f3c22f82610e12192c00c88d907d204d4474832f067204143dc401d802e101400e870909550076005802f1716001c585800915ea0d6c466864f12ee10f4531833311a200143848c9518ee0ba403b846b003a002446688d114ca083404789d50102236200eca7d005200b400e801919ca013c21c81fb07460154634401d94ca233404088d880332994040401780160974002801702d601dc46840178012005c00588cb04ba0984002840511a2005434788cd11a20834005854d00ee023c235828713aa2364426888f0886028200bc00b04ba001400b816b00ee234200bc00b005e2e2c0038009119a193c5858333119609741308709000a101420088d1002a12ac0ff8af506b625dc2338a7f12aa))) (q (ReplayFast.packedGroup 3 0xaa404380091122233410080450762057404b84e108ca19f43dd8297024609cc0c1847910461a6a004c8d1119601840b7816111f1001e00280010bfe22cc004800711ae220400085ff11a222cc157800507de109442d800b0982101400880e90eee00cc3d18a1108ba0ca438d822e80132354202803e800f001400080070ece1a02003c00b0752004c46888d50012001c03b8098800f00040048775000e1ddc3d188d111aa01dc005823105fe0ea4002885b11660034022815d001e005400084c1115607e400288b3000e15c403840159386055c091846b08d200e40704013800a00040058571009a11a2007c8cb02a2) (q (ReplayFast.packedGroup 1 0x22cc4d588d2800310240038767000a1a04000400791a2002c0038259000200142ff88b311aa0bfc004800700b20002004c8d705a222043ee83ef113a) (ReplayFast.packedGroup 0 0x8cf0002000c2c140018002234c2ff800111a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000800a000004080002000000008000800008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000800a000004080002000000008000800008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a000004080002000000008000800008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 107, 123, 157, 175, 182, 205, 207, 219, 234, 243] 0x804000800a000004080002000000008000800008000000010000000000000 hsat ?_ (by rfl)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

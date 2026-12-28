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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcb204ec8d7067a0d1404e83710691144613085108adf233422485dd0b6115b61c486030a8214ea2b5c88310dd15a62ae85ca8acf0b9c17183488acb22ac43e88511179154e00488ad10b2225445f454990f6224429b45398e7e263c3a1453790ea267443845258fd21fac19745238e9e1d241aa452188921d3c394451f8f1e1e441aa451184ba0cb2286c55d0fd614ea281c0eb01da0d22274c8d50ef20ad43be44dd85220a5c1a444d79ad235e2211c42317ad13562118bd48987108c5e944af88462f42256c423179d0f561ea8ae489570f5457144a987aa2b82253c3d515bd12961ea8adc87e70fcc56b44a387e62b52250c3f315a5127e1f98ad0893b0fcc56743f787ee2ad224bc3f71565124e1fb8ab0890f0fdc557448587ee2ab223bc00b154911c620b8a4e88db105c526446b882e292a234c4171491119e1fa8a4088cb07145154463838a28a2208c4111431116e2088a168827104c505441b882628221f8c9fb08360fc44f64455883627a221cc8c50db110de3d389950f5510d644184830c4910ce465808f08630c2c06e442f8ee21f243d2442d8baa255c2e9442b899e22cc33a42b185620cb2214c5d90a8e16ba213c0e1119510965f686e917dd108e5e580011799108655b854f1571107e32386490c9619341aa875b0eba2392016c8cb01ba00b40714419854e0b8c11a82da882b2884511840f890a233a1fbcaa907122aaa1f9cacb159a158a1f7cab7123a2ae21f6cae715d2057e0af857d11990f5656c83a515b502ee26180bb11a5035654a8a93122e29a2067ca7d019e29fa005c00b151e29f453f83d100160fd420b8a8f01aa28fc5278a610016105c0e28a8f01aa2a4453a8a7714d22974526841f14750f46529891314a9035653f8a7d14622424519400b8842035420b8a5107ea290c20a8a2f0822287c1f683d507de0fcc1fb83d1001635dc6ba89ae8017002c4de43d187a2272a1fbc3f713a90fce1f989e287df0fbc4f943d587aa280a1f6c40f1421035620b83f5038a10442098a6514ce294c52a8a4f147e29045188a331456286450580d507e20fb44f589ed13ce276c0e389d881ab27ec4fa89f701aa1062210c41707ea071453c8a7b14d210745308a4f1482107e5148a211206288a20eca6914a6243c52a441b8836275c1ac89d888370fb44ed44198a06232a20bca450732291a1fac1c5082a28b20e2c41708320fd41f883ed13fa27fc4fb89eb13da279c4ed81c513b110662098a0c882f104450d4415882a104c2078a0e882b104450e4413940a000c503441194260d7450a440f87aa0fd450043d587de0f544f843ef87e60fbc4f043f387ee0fcc4e943f787ee103c6ba8d731359103e00589ba87ef0f444e443f587aa0fc44f743d587de0f544ef43ef87e60fbc4e843f387e60fd46b98d7113550fd600589b887e70f444e343f187aa0fb44ee43d587de0f544e743ef87de0fc46b88d6f13510fc600589b687df0f444e243ed87aa27341f683ef1ada35ac4d243ef801626ca1f6c3d113810f561ea83ed1ade35b44d343ed801626d21eac9c307a3231c4df400b918626c2004c0091296002a1e7c0091292002a1e6c009128e002a1e5c009128a002a1d7c0091282002a003c0091262002a002c00511ea001a1d2c00511e6001a1ccc00511e2001a001c00511de001a000c00111da000a1c4c00111d6000a1aec00111d2000a1acc00111ce000a1aac8c9118a23821a4c8c71186237a197c8c511922372196c8c3118e236a195c8a900150c0e453800a85f71f6c00542d18dee001a166c6f5000d0ad6379800685671bc400342a38dde001a14fc6ed000d0a6e375800685131b04001427d8d7e000a13dc6bd0005097e35d800284a71ae400142518d6e000a127c6b3001509362b98006849715c400342498ade001a123c56d000d088e2b480068443159c003421f8a72000a107c5370005082e257800683ef12b400341f18956001a0f6c4a9000d0786253800683bf129400341db8946001a0ebc4a1000d074e24f8006839f11c400141cd88d6001a0e5c469000d07262318006838f10e400141c5886e000a0dbc007086a00120dac007086600120d9c007085e00120d8c007085a00120d5c007085600120d4c003085200020c3c003084e00020c2c003084a00020c0c003084600020a6c003084200020a5c003083e00020a4c009083a002a0a3c0090832002a0a2c4170011050e20a80088283104c004413f87ee002209ec3f3001104ee1f8800882730f3c004411784a6001208ac2510009044e12780048223092c002410f84920012086c2470009032610f8000818b052c00240c18292001204ec1470009026e0a18004813305040024097827a001204ac13b0009024e08980008103043c0004075821a0002039c09b000901c604c800480df0254002406d80ea0002034c0730001019e037800080cb01b4000406380d20012030c0670009017e032800480bb018c002405b80c2001202cc05f0009015e02e80048097016c002402d80b20012015c02d000100a60158000804f00a40004025804e0002011c025000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2fbc68e85af0ac2088467282b5190e17042ad852308ea07c4309832f16ea235c669857d0d9609ec5be86cd11aa31a45ec8cc70d822d1c5a68d050dc50a260188033119a0094011805901b2039446580e1120a1bdc048803500ba00dc001802906b2170c10e87bb0dfa1ebc35886ab051117066a083eb1a85087624a83c10eb5086e469867f116e170206cc0d90d7a036401988cd11a619fc29e40d98066233401a821b01b200c402c80370006008c01283591196039c10e86b70e320854204840d061e1eec466830b0dfa1ebc3588775065e156c2e886aa8d6f009401180590066233406c88cb01ce234c33f85790d4a130435b46ab8ab623342bb86d903a6148c1aa872b05361ad2348c8d907820e8210dc03304361aac46687d70cfe1a4446946ab84361f5c01988cd0a7a1a4620486ea8a7b234c2bc84b30d421ada10dc359006e00d401988cd0436176429e8691081210343dd87d10dfa1ebc35882888d23234c33f8782843700d401988cd06b20094011803700b200c406c87731196039c3488033119a0094011805901b2232c07387190436234c33f857909821ada348c6ab0b861eec3e888b50dfa1acc39387af0d621d2c291825f065e194c2bb855b085a176c0e9869106061abc4ae86408f0715e42d541d383e21a8c0e981d709dd1dce466821c8ebb2c8c59c450f8a32146c287475b84860a3a072c0e511950b363c088d485130cbc12fc25f05121c9215ac2cd056a13ba3a3c6a7091e183435c46b189761ddc3d6453d919a17642bb853d0b591abe44986ae88eb11d430341f183e2078427746618f7619821c8c39111c50876465872301ce0874469867f0c121ac239ec81d131e2082391c8cb0422039a38ec5430a751c6e69283cb1a4d1bae3dd86ea8e33232c10680e68e271bf43d642e9990a0ba4643470f99ea33dc41b883906a91be607388ca8def1a9c35584268d03232c48280e0892b23642b086808123024424a88ca8deb318c63946f399720ebc65d46f19a8a1ba2377c6d311ad1bb6465821101c11bae25a86fd0f5a1a7e4ce869e8d63234c26088b30cdd198626088b30dfa1ea206cc661092a03643eb86b0879b0f346a746e9879a3532163c2c711a91b5e2bb855d0ad9143e44a889111c908ce11986d711ad139e46c881b1346207a166c1ed0599138627084e70a1d0b3616683548443088446646b18d7a1ac446942238fae117c11146e396c62de42da4661920e232a166c661059a1c8a163c2c712660b222dac3cd17362e5c5d68bab17762ee45e48bc7084613545f48be517f22fdc6048c07182e2e4c60a8c29175230945c78c3d176e30e45d28c51178a31345da84c318ca2f0c5f18c73095e2fd46408bdf180a32445f98c13193a300c6108cab182230d465b8c1d1892330c6188c61199e31146378cdf18ba31f46788c6d191a340463d8c9b1a1a322c6548d19193232d46918ca7198234b46598ccd197e336c6658ced19ae33f46748d0919f2345c6838d211a2a34ac68f8d371a5234fc69985b48cc307b433046d9919a176429e85b08d9b33d41ba8cf68d8334e41ef8d3a8d6b1d144ab874283ef148c349820b03ee001c2ed86b48b971c944c88722879b35241e68d4a8b1717342c585ca8b4f158440c450b8d4e1ae2111c50b1195088611082230b4d1afe3dd869e8d7b102420687bb0dfa1a7a358c8cb08be1ac235dc52510d91ae644d85610c711ade33689870ce51ace3a688470e4d142e28489610a151ac646586a109661422181c6a30c720c0c357c89711c9194e306860b065d16d66a38d3d0b69165e68888531a25163625d84f08963233439384b10e621ccc2c685970b9d170e204840b11a619fc2e0c5790b8116ee202865911a516e6204840d0b6f1bf42f745998ab60cba2c7c0350f7600cc4668059006e008c01286fd0d3e038435582110b1e174439385bb0b1a165c216458f8d460d6434080350dfa00c43dd8033119a00dc0018027005213bc0f88653108e214412d83c50b6e163c2cc45b78f7613bc351824f03e21bf41ac85b90b6e1cac3e287cd0b862394362865506a9194e39386530ccd1a8e32189850c751a7e25a86978f9e1ea234ac5cb12f217322d7c5af0b951a4e3a5874d11c91a0646c889b10b618e4306860b0a4a0cbc37288188cf31ba446c4677919a199c2a08547065e0d5438086c50e49199e46685a912f2169a2ccc59908590ad60fb852306aa0ad43914343868224cc1a14661856a0d5232dc73d13221cea32cc67f0ae1194e123852284b72134429825b11ad092e46685a70e4e092c29146138a860cbc37d86c90e4916d66a78d451aaa35346af8d531ace35746b284d68963155446687250e4e1d2c3a685230b6a1a14348827b09b623944498657065721dc19584b08c0f1ddc30684bb08e518061b2893706cd17be3b887c90f5d16d646685a90b6a169a2e8c5930b3a10b22e1c4f109de12ec197860b0c8618e4127830311c916ee2dd85b68b83182433845bd8c12226c31c45bb8e6216e22dbc359001e1ea43d784bb0eea0cbc30585770b6d16e61ac800f0b5e172c39987a90f5e12ec3ba832f0c1616de31c88670a7516be2bb89790b9a1ccc3d487af097616063ba832e87f30f341fc41fb91a608440fd457f83f6234a2bec6fb0ae71b1c39245718f761304278425b86260e8212bc25b04ae)) (q (ReplayFast.packedGroup 6 0x29345318a75019e2a2a1f6c3ed14ba11dc06a8a7088c711dc06a846314ea2a340058aa68ba3058c57943ef96122c1c2e88af507de2bda2e8c411158a128c255849782c62bc2208c4970ba211ac546841108c629da2e8caa308d62a1c53e8a7f15422a5448c8a9288d710445398a71083a104e1f88a5888230fc41f68a5e87e311ac2e885db0822104c2e783f08bb7105451345d18b5628da2e7c9f508c227da003cbbd000e2efa2e1cbfd000a2ffa2e0cc0b0e1230322c1c583119632bc1878cac8b0732b43eb8cae8afb15f446b8d13109e34422becd11075a344a238c4711a76097c69c44718afa235a236cd59079e356a004cd610012358a231c3ed14c611c42d583f5147d0fb623683ed082a118a1f6c5ab1475058e573816315ce0fb4469858315d1058e466816315d110965f7842511b209145f645bd80520cbc38287a48b6b158434d86408b5f194c014886c8b5728c40488a328b3b2a4c54a85310a560d522ccc5610d3616f22cbc7bb10da1e9c38186528b270e641a4458f8f76112c38087248b1722042fb88748b0308f41328224888b11142d8453d8d9e1cb226fc64b0c92148a258c8cf0a9a233c440868b0c41125623f862488cf188446744658a9a18821c5ccf5071633da1bdc8cf11061872195ccf506f633da194c619119d0c9e0d188e28607021c1a442b5990a321c174879711a90ac615782b0821f0b4c08782d8851323340ae83b102e509ae2d588cc82bf057c2c188d284bf2234467425b8a2e0d52020c50306920104065425191ae0eac18c833c849f0dc41b98348844302a4055832c843b0ca4193832c84371d643af835483ef235436987b50ece21fc0f8c77911a9078e67a882d19ed074e3ca879906a90506090834281c309ac1d040d991ae0dcc090834080bb236411d837106d224841b140598f8a1f34472403784760bbc16a40358a6614d447240338bda17ac4724031812e0d22014c7770b010096380832e804700cc46680230d7a0092013c7750e021e9a012c8d30cfe14f2011c0d9195a016c58e803315ea009c5738059152611dc1fb802514a6008c4fa83f108261044232846708e229840188a6914ea10545138a3d08da29745388a8d1542125c56483f307aa2bcc583803713ce11544fc841b08b6289451c846b14b229b45448a9d09262b1c25184ab15e22c0c58d8b2f119a00d402e8c41003a2ff400180190052302c1ac88cb14fe03840728a83028224140488a991ac22d7451984870dee28d456184690942295c2548a6b15de2a0457f8a97163212145958abf168a127c2538aed15f62c545938b4116b62dbc10d86ed040e07bc0f181eb16162ef45c58b9f16662c3c59e8b2316ae2ce45b58b53170e2d9c5c18221108e21442e18405081a1bf424a87bb04b6087442f85b903a61a142e885930b3a15542ad85cf065e1dd414484370f5e137c26d87c50f9a1ccc35788e50e56195c13d832a83a71bf43dd85b906b212542f785c1119a213446b8313198a31dc3668c9510a2211c008825f0f8a093c3e687c5119a213446b857d1a3a30b43dd8ca30dfa35446978cd31a0a21444238bb117362eb45dd8bc908462e5c5d58bb9178e13545f58b5d18321dd40e98c570ac21554672828903e22dd45be8b9317522edc5e284c317ce2fec6048c17185230f46288c6304a21c6c3798ca31ab6165c60c827b04fa2f6c3958bef17c62fdc5fa8c07180a30546098c25184230e461a8c4d1892317c62d8c7518e2320463e8c93193a32ac65b8cc3199e337c6788d011a1a34646918d2d1a6a34fc6a383cd1aaa357c6b384d71aca35746a986e91a8a34f46988d2b1a42345c6848cfd19da336c6668cc1196a32a464d8c8d190a321c3cd81f684a30ad4128872f0e550ad638d86f3119a213446b857d1a3a30b46a88cd31a0a21446ad859717de1b0c36586c717b223546348b47169a2d8c5bc82e90b69074e0e986a3056a0a22127c5990ca61a8c18185db049e10b427985770b5d097e3dd87af0d621aac2c04221804a008c02c80d90066233407286f704361bb40488035006e00641ac800d0b86101420687bb0dfa1c9c110825f0f9a1cc4399858b0aaa156c2918475065e1dd421b84df0961097e1108033119a232c012802300b2036407280e1120a1bdc2e180350dfa1eec10d840d012200dc1ac87af0d621ea412f84df065e156c2c745b989761ddc3d345af89760cba2becd391a761b0444288d4856b195432888e48513148c1aa86c50e5508861ac80230052017401a80d91196009402c80e501c2241404886f7006200cc466821b043a10345ae805b163a2bd40138ae71526294c4fa83f108261044232846708e229845348a75082a289c51e846d14ba29c45468aa1092e00dc4f3845513f2106c22d8a25147211ac52c8a6d15122a742498ac7094612ac5788b0314fe2a0c54c8487158612842548aef15fe2c645958a33146a11a452b8a6b15022a5c2428abf093e129c5768afb162a2c9c5a081eb16662cf45ab8b6b0dda2c2c5878b2316722d4c5b38b8308ee0fdc56483f307aa2bcc5838b1b165e2d145ad8b6f170e078c5cf81ef1716081c5de81411ac232b4620801d17fa000c60582890e361bcc33388cd0b861eec651821b07fa35642068d51192a2ec45ae859718320d640068c2d0b721bf424a85cb18ee1c9c39787310e66) (q (ReplayFast.packedGroup 6 0x12262f181990ba111d61ae848908e9135e34483cf0f7e214444488bc894722ec36d43f187e2128a20dc3f11506106c2d58a9a890b0fc424284d7150911c62be84708f0b15f43c247838f061e123feccf11a051fee6798d008ff333c468047f7999e33823f9cccf19bd1fb664e84d48fc7320c64947e19902324a3efcc8319211f6e6408c908fb3318c63a47d7987a31423eacc3f18a11f4661f8c528f8f12a461444239736108a3d1cb9d08451e7e5b88b848f3b2dbc5c2479b96e22e1a3cbcb4316b1002e0058b308957002c59744a3950612121f8c4a307e2296a251ca5714dd00266a88008892f35446aa40a7814e2c6222ac0a7162d002e053800b1635104622a8afe814f1e5c24b84ab0946029c2088ac68f2f1154582478f88aa2c02004cd5300110f366a383cc88e334dc23847859a6a11c232acd310ca915f6687857c8f0734342be45519a161542379cd090aa1135665584d4898732a42614583994e1bcc2c18cb28de71bcc65f45c3985e17062128c1a89532fa425444a797ca129a250cbe3094113f65ef849e884b001c27e85c117ba10945f845c18b86300227ec5c1181d108e5d68422890f2eac2434469975211a2256cba508b5001e3c084ad000e2e8c27e8bb2800f001c5e04781971a1dfe5bb877d96c21dee5a5871b966e173e59084a5961a12760b18af8890b2a6420d41638b56058c252849d15762a5c242416382c62baa2d5ca8109af295c535441593ce1052236c9e50829002626b800908da357a004c0091acd135e26b85ab08da35722d5c0091ac915f62d58d230afa34622d5c71b1a5915462a88d210afa345a2a8c71b1a55135626a8583196d13563798cc28987130c2c18cb489871bcc66044af895e160c65844af8de632f2254c4a9095e10945fc44af8b863022254c5c1182d129e25384a9084a2fda254c5c3180d129e2e08c1489431284253842517e9129e2e18c0489431704609449f893e12842128bf28943170c601449f8b823042211c423093e13f45dd449f800e2f22243c4d5090e13f45dc4487800e2f1a234c4c308d213f45db4469800e2f1222dc4af08b613f45da445b800e2f0a22ac4550952029c56084a088ab058c577441b8836129c24f84871579106e0b18aec882b11a42d5841508b6106c22a85ce864b1544467431d864a236418e87e311ad1b0e68d83c51a390fde3f385450c0614ea187c7d7061e232a08cc38902ca04c408c400180021c1437286c2868b220446b888711060fdc1a24581800216023bcc389062e047c08c4445919a177422242159102085238ec3890e391dce1ae808d00ed050646b837302811d961ae807b055601da270c4e11195088e11188ca8c0f0d743034429885223323afc8810fca21ba286c3890a191d6e16c893705b5039e465805f0096039a3acc2dd120e0b5a3a5c7a712d21eba340c68101c90d0e1a188d68daf1fac36b409f8732027a1afc35f11b1187e30f88ce8c3b187446746238c46233a2d8c5b111990b0e16188d48e87000436143cb87962182399c81b11b11cc641188d88e5f207446c46e990322362371c82111b119be33788d28cd719ac46946738efe2352338c77b11a9154e3e68552844b000411244998122232424c466d8efa2352237c00308dd0cf619e88d6875f0e2408c42c185822352162c2c511a90b2e16588d486230ebc18842c9859223522bac3a50ae919a61ae80768ca30d640174255800a095230dc34511ad0cee19d88d686830d0446b433f867e235a1b0c36111b10da61b488d886cf0d9c46c436586ca23620bcc179119905ce0b988cc80d7000c035417582ea23320bbc177119914ee1c4853a8b5b16b446645a98b522332284c67111a5124e30d88ce81bf037c46540dd81ba232a239c35d08e511ae28488ca889f19cc46944138cda234a1bec66911a50dde1bb837d11c5011e023844f1199029e24980a7153a03545498a95153e14744658a7f150629b42098a53017629521e8ca5309a62952053c65108d629fc53e83d108d629f432880a7082629bc52b84690b56105422d841b0b9e11544f288f913cd0f465348a6d07a2104a053ca53014e2952365c8d30cd625ec33746c1919e120c441854f0c3505c60b888cc8d6f1edc26084368d630994134832c816702dc059832c8d5b1e944c987aa8d572c742f08b1e8d4b1f3c37e87428d170c6c19640e381c6232a21dc3590dfe117421d465792760e822e7c5cf13f111ae2358a8688e311c469f465588e234f2328c46b1511105620a8a248b5716ac51a4621919e192c30f46198da61e0214ccc410532310a309cb730c9e2dd22f6c7bb004e1e9c381832e8bd7113439545db8e12099c3d345d18bce06841aa853d800a0d2227ecbb1035e2eba23bcb8116e62dd4497446398821d44621441d8d4219a21e2c85d078a236220bc24306d10fde11888d487eb148c29e8354842b235c441888711aa08c419e41af8d4a234c10a86ad119506b60d781ad06590d8e1b188d887e70d6421d43ef919e188c4b8861e87db1564324863c87ab1da43b2832e838b232c213890701cd033e17282e111c503363d489970f49002e1f785d107aa0fcc2088ac907ee118c1f6800b038a0fd420b8aa515262a9c529841d019a295454a84d9144503365148a41019e29545298a95152628c451980cd09fa232a067ca4f1476) (ReplayFast.packedGroup 6 0x1e3e46984c111661b2a257c9030fd911b62368903095d160e4818582884310843c744ad90f212b2250c8790941129e43c84a688ab21e43e3441588421152208c4210821058e20a842102c5029e21080a6800f108443c8415000d12962108415094915f621084150af9109620a842110f2109462c449f882a108424f449d8842105424e42578842105412b44858842105424240d58842105406a478380161e5a361c6c30f0511c636184708f0b1b0c3c245518d861542379c6c30de51fde23687f68fe711b43f944c39206130a26ac903193e13524a0c46d199524ee2368ccc8dab12e425e832e84671b5411988d4926704d41d744c989921ddc3d2405b82e2016c0bb441d883a234a3b7c8d5065e1dbc36381f0926305ac0b6832c8cc724941d0465f8cc6197c1aa43ef8c960fba33cc8cd040205740b84245848a19e2453c6e5114d19c633889890cd91dbe3b6876f065d205e3db88169243117c42d873a85e30bac17888e2923f226c2b08640923b2a5428e8a928837235463482e908352466204840d0f5516a634385a8922f33d41808cf69227105421082570d561d72487c7b7097e1e9a14ac8d3040205742bf429385260a5447149098e06241e3da87a6920b0ec40aa83a091f70a6461a88f99832308231dc3cd0caa1bc447d45f98c7625f431c44ab8bf2233a1c2c82d070a2362005c42109562414585889111f2002a482c455001522460c98af488db331418e8cc688432adc2368ab71572224421088ce9123048c466446d91ae0c9455c4415882a1134236487990f2224446a490399461f0c65048fb9aae002247cc411014d147e28f88d4899b132424784728887133422c844291eb1aac57b484191b2090c371c3c106bd0c06420883f06a90bf617e830111c51b76266845907e51b1611d82e30eb10a8e36286dd0e85073e15186e2838f073c0e3832e815f02bc05687a691e71324266832e91e3014c477c0390ca123b62078483059119ce44e83eb05b9145e28b84470ce623ae4ac84f290b3122c42c45198a32146c472484f91aa1b5440bc48303e1152e2a58959119e192440b454b919e19242a58466875b213c1d648e9919a21342a68666875b0eb446b42b38e4e0acc39248e7889a112c328815b1199091e24982470c3d2156467868710a908fe11f822488df00f43284033806611ba470c24f0c010a8e15186e891bf0844465488f8a46223a46ec52306aa1b4439648db913620a2438c3c50e7d16c62928870885323342ec8547085225442d843a38746238a468c5d906a9232667e8cff0d9a338c67448c791b204b41b98600918b1934461c3dd07f1106e6368c7b19150fc6467861d12da187a06ac3f101aa106a460cc21186917a658e85e9163d22fe4668151117510d63438434917b33d44208cf6858f235403e82e7058d064e58e8193163d0bd664282f5190d22ee466834907be22de01f81789163335c67448af9196023c06e48ab919e23540f0848106f522a658e85e7163d082e5a48b5083a732140e98c8683c3082c0f0866c83db0b340f681f0914f1b1c3a14213840e084c32648a591b20f841b78362914706940d3832c913f1cfc4c68740912b2c742f18b1e91232f641198bda90f32f6436a8bda8c9b0dbc43c46478c8e1932447c35507ea1b3c4a8872a911b117c46548298c9220a2102c201119a081423288ce911314ec19742498492119a443c8cb04220372326c64d11c9221663e8c8c8dbf148c1aa86df0e8921ee325861c90f30db447148698c960d521dec3bd11b1219610688ca90c315dc2bd832e90bf2d445b3485d8e4e262439448598c9618fa42ac54709250ef61b683bd06cd214e23c8472887b10f41f948518aaa19243204673888e145c27b451f8a3e0d54367867290972354369888b03e12116225884d0e4920f63e0844b09061a1c278467f8cfe209a12fc88f04be235241dc49303c2119a415c32f10420fca414c5590c811e36122878d05a5209e2bc867490170f6c4054179919a05cc48d8178904b0f141e0873a8a27122c28a8512904711041f948218b0e1614197481f82b20cb239ec73d11b1110e22183f2903b0c5c18a832c903704cc1d7481986aa148c3708744902f152c30e48158d921d0a408c8d50902187c105866c901f097c1ed88728233069408c431f863a0c4c18f88d7101b2204437480b84be21ba345c3190d1520261148224900b0904112480384560892098c131075d0f7e0c5818f0691097e12f83df11ad05a601d81690ca1200626384728fff1f943f3832e8f73323464782e918f6319c636468991a615e433d85088acb23641b783e106d10f3e3dc83cf0d1215923dfc3a904b20e823c0c8d907d204d41af477f99aa33aa257ccc9194a12ba3becc89192d1dee6358c788e37311462c46db983a30c227ecc1d186d12b625684fc8ba32de45c745cf96f22e52252c4a516c5170e5a68b628b832d345b4449d893a2ce20b1c163162916ae57d8b14893f058c587445b95f62c3a212c0070b86311a003c0070b8230ca003c42508b6127c0038be0884b109460f445b8b56116c3c08ba68b5716ac3bf8b908b5715f43be8b7a8afb12943bd8b64894b129438d8b4e894b12742e78b3a893b095c2528b2484af058c24e8b1082c712140b18afc805f003c006835900a6095c017407786ba02a403d81a700ed)))) (q (q (ReplayFast.packedGroup 6 0xf0443840f39196029407980e2812f0a9c11a8224812b025c04a8176930f233c24189868bf31a9c2b0848b0bf11dae465808f12f90ab6156876b11a9281e1898a0587560e821b5c13706d50f961f283eb10e9280e1d683ab0566112c4664a0180520e2445349ff8f5227f64ce87ac8dd71f3c37549fb8f82112c27849f9854a0ab421b456b8ece15aa443c8cb00aa221a4fbc8cd008a19e24fac4b30cfa19d2105cb8108ee184c10549f3919601540e2438585ea074c001824e87070e0c1c2834893e311644ed475398821d4c62149ef96fe2d1c2e1496f870a25ba4f6c70708ba1cea4f5c6a70ac219124f4ccf519ee20e42c041238246233a28fc1b3036a147a4b7c38312dd1b8e46c86e30782222604c836886fb234c304837c8dc71b8c46c4543829a06142bb85430ab62222486c8d9026e2432389c7c90e25020e04188fe93cf180c302832e8437310410d8c428bb3151c32485d90ae927964c2886c93c7097c1ed887493c3149c296870e90f32e843478b9e814f21e405389291625029e0538b2a92532c7458f89291615277e62b8c55055a1dac46a458199ea160467b49dd919e220424949db897a208a444c7ff1111276646785ff1106120c091867d09250f4e12f83d310e90df6469869b0b120df24ebc703087920560b088148997131c265832e9383233c44185f707e1261e46788830d0e180c4e045a58b421694249419395ee16ac4668b271652064c585845a87ab0f544c347438d8e0f543a149d5913617dc41488690c81267e26980290f492616156876711a9211636488448f3f1d9c3cf493b8ee21f2c3d2492f861e1f2c2b3875a8f3f21fc3f9479b8f3e1e6c5b98b7516d624bc5ae47f7855a0a9435644f3919e220441d41df89e6077c27840178022005c158823d060e0b4a3f9c86f130a21da26ac4d50fed128626a87f288d311a42504415882a2caa43cc0a716591fde49d87f6895324ec66e44a7894e21e42548c2a92bb129c61348f1894e309225bc0bb096e232a269c0bb09a6232a347c68f119d134605d84d11195229e358832d0d16267a408c811119d04a6183830f06162754465411b823604a2221c57b0885205605188f08df71bec453454b8a96233a3c6c3eb0f1905a61308168862b0c541208802847f099411f415380a2054a404c25d064220221c0c77510290cae67a8cf706560e022c0c39512b90c6618c82a7045616020b2c32302c919c633888d4887308cc21c45ab884216aa4eac7b7096a1eaa4e9c40d10e52746465808301c5273e0d7820d0bf1273644c88769223232c072891101bd272e441887293930c84191832c938f1a6c4e2c8210ce9270e223872a93831504249467f89821a6c304867e847f0c8411f44c39936130a1d9c8d707660db430d49bf80a60392085c8cf0216124a391c8cb00a21c8a47ec0b1016a0cb2477c8cb01c623f407244af895e1fca0a9c0a302a623ba4dec1e311b1127612b849d0eba064c58549bb8f6e1eaa47fc8cb01c623fc37c49419916160e4a08c990b0526e63da85da929b03e428e88ca8ddb232c02a86ec91a313d44a684f68bbb177446849b7952a2a4c07c891d119524f6366870f11b11df6620893d188511b63be846c9307234c209866b130526d64ad80258e0600924d9c7cf08be1cfa203c4071172234a235c8cb0f9e11aa4b1c8d306fa258c28449738c7e25cc31e425f84be233a4bec8cb041a038a194c15702b60cb2085c97d0651041e32681070216093a089c113069126c65ae8613135f2d9c5be45a9919a112c2d4493791b20f0c1b28937105926b6358827500ce1d6a4d5c06f07bd25663e788ca898b13144ac4965885e25942f748178f5e25943d243679106205a088c35f02220d9a4d4c8cf0c920fc24d3c16d001a098401d8990874f03bc07883770a050e8e1d383a288ef2e0c23b8b5d16cd26963b887cb0d59267e11e82a71005265e343898c932702d432849078ece241a402c321100908a6114827293230cb41108650887f11741f9c57b087e0fca4c7c30f0f9e00b21c0c38111c526363dd844b09e526263b389878f6e1e9a32fc0b112f50e4667a8cf707160e422a7cb730cbe2dd20cfc8cd040205ca0cdc19b033e238a091c1230a9e23324bdc08b0cd125e605080a3065925761ba839311b20d2441b895c92ef24ec66d497584861d624b8c3c70f7d243646c83c306bd20b646c83c306cd0e0e1c1882d11b1206e06e890d01bd05960b2881a926b09143ac490185b224d416b403182ee016c01842c591aa0b2c48082c48e6308bc1a4472f91b21cc44ba872e92d323341d8896892df0c04001834892db000c177834892d301140b849619106124a2ccc091011e16624aec00306a920563f28814884f013c213495b898225663dd87a6902b1c0440a49578336067c0674659835e1902192c44b0cb10566466812302e904a60948159075d01be213806f01b9048e091832511ad043e4a9802d021e0d224aac4631891254e46580eb010a038a0d0c40911a5066658e8b1f033206841a449518616252e04782d284b7145412d49498462235a4a3c171013605ca4a2c6fd0f761ea24a1c0ef01e2238a404c2a7048220223b2c08d0ec9240e206840510dd213e01e86bb82b605c2161c89b0d750b0646a82c1127e0b0a3f6c7cf099e1e923e3c3a506a91e5e46a8883109d) (q (ReplayFast.packedGroup 6 0xa9c18a402f82b600ba01fc03f01da063c026806a887b114421e49df93be33da1c7c38f071a0d22418ca6d19e91c6e4188cf68ceb1a6c2f886748b9f2df42e7463d8e36232a2afc55f0be618f247bc4bb097e0cba3aec75d0b8105d60bb88f702e928de34781788327064c521495f9896291a337c4b30d3a19ba0abc8cd0402055c51b4811919e13a402482471021246e11d83488447024411147958a4626ca1eaca9501fe2a4a166c6cf0f2a0b3219fc33f11ad06160c283d48f6705cc0ac8a788e1f233c24187b7021613943d3433f8c36246c19f402f816a00ba2e6c7b30f8a1eba098c14f02610fb6549810114a9072e4af83ec8393072c0e485cc8b2729cc465439599ea33dc38783950726164a417c82f0b392a1e2548cec94f31a3c085449d94d22bdc53c875d000a127228cc82f0a312a16122893e92ab25545234a4d986a29d2179ca4d11950bb66428c8705da0bcc47141098212041a541c2070afd2a065cb8486870733d41c18cf68cdf17c433e866e8227018c0894a7b964e290a53cca6915ee23343ae80bb112a167253bc15710f117d6106857e8913122458f447d88fa17d253acc49148d067e022819e94e7085c219481b919622ec281881a88d32df42344a718f6a1d2a1eac4bb07a929be6368c7a8beb17d42664291990a321c17782f305da066a12ac29104a90fd63e083f488d330d45c98469184129b64eb8cf694d71d745a947998eba170a181c56706050bd66428c8705ea1e622acc55910721cf23e3cc2318691e663cc87c694cf170c2564a6598f6298e6248a4718d9114e22985cc94c319f450d407380e60b6a52fcb1d163e06641cc85e294bb00142ce484f909e233252dcc7b12810c0e16e82d9046e0c0a52ccb9308d11f8e3ae8b5316cd18ee63e87e30f7212bc26187f912ee33b467e86f30c75295e4f3856a94ab040c4714a31847a08924ebc393072a0d221fac52307e9264e223872683db1b4c43f81ec860333d41808cf690370214477416980a2028c0b441458c3e187434789928287232c0478145038a050c4a1414591961a0440d814512850436465830f0f92038c2818a31021a0b524bfc50311fd107622889d688271a8420e897f08251e462f985f5065d19c63c8867094a72dcc3278b74902320441aa4a518ac61a52527c55b0a75124e30d834104be124a526c9430389292e2a6810a94931f3c3d6496d8f6e13c22a8c5510c75212e241884a85df0bd41a48c8505de321a42ecc85190e0bd44b681d28bc7178c2f3835487eb217422383f4944f220c46746838d1a1a0c47241e189d207841aa48d191a213dc22681708093180c302876e8047008c02449df906220d44724993824605da4c6c4bf088213c2489c05313251bc641b83548cab1954378449d931a289a05dc98d01761272405c98d0176244a3ecc9df0fb11bd64ef86f482c702ec0b144a581762634252457d817626342be449f8176127a12bc0bb04ad035605d80d48ebb26343ae4783931a1e0a005c98d00162d0c5ad43cd90160f32378c80b0de1291e4ef8c5a948b263459f4a43931a2cf2520c9df18bd212e3e0884a947f157c374404980921942434c64910d100be01e802e875f047c1d744938246124a38dc20901ea2742212c127075d001e4c689df0176001c38d877d084918ee40587850c750c061c18399060128f62b188409477159c46a490d87d224322e7c5cf08d128de4668045146d28e618787cb05a928de466811f076a05c2164c2ad0ece0b2251ac87313422792519c24105ad28c60398061022528be247870493971d9c4e5477d8efa30b2405c80b11b235044508d42901735041f58d4288ef2db423b44f990421a8433a43db87b6097c40589a310e5093627a894f09f1092612682488263047c098498d966612ac59a481f81fe037a02fc05f06911c1e4bb8cec8e0b1c14383832e8d0b1464342898c8ba3058440f44ad8ba212b203bc08d055601da516c4bf0f761c0c3d4443f897e1c1c21f4a2b90b61b843838a2988ba1d02485c6e10e811cbe16d890b05b90b4614f82d10e5d289e05d86ab119a06644db849c944b10244694485841a029414a43d1890a02ee5298a5507a202ec46549ef96a62d9c4f7491d91e230e2242c48501aa247453f4a2388821c0c3dd872a859b23543da82cc88871c0c22142a1846608c41b340fd81fa0a8418846bb91960fa404782d51196091411d82430a06288c3a04039919a00e435d47c785de1e543e34a2388c20392303c0910c0d288622e8822943b235c1a4822f0139252e1f4894a904712fc41147318e62159c50e834892a3090c1f48950943f0b9c042875a8d97234c33e86ca943b093c12a4a1b91a617fc36547b18246188a262c08f127d02e626987bb098a1ec405c8958943311a45be8b9280972334021817300be012c06f4a17854e0cb22c1c58319ad24fe49f82d2942b0504508493f927e0b5243bc87710d9284e20d85829423159c36282d9010a0d22507c06112210d9e1b388d4941b047c19e41f191aa120c0f84879826a1de2234c87908d112b643c84ac890f21e424347a390f21e8a211c8790845001e43c8006884b21e42124a0b805a159a0f8c8d5110607c243bc98110ed282646a83490ace08b41644871896a1eec3d8481d91ae0cb408f881c8f8f1f1c1a4481d91ae20741278342846b) (ReplayFast.packedGroup 6 0x23341d8819e95630c3c18386ac8d6f22cc35b4aaf91960c2c06f4aad8cc622e645c88d295570c3c18487a89553233c46a8883107a120c4c384bf09761dba444c15d0b12234a3cac6fd0f290d7e444835e8c1b0edc1df8942899b18342664aa788861b5c19745178f76145a16bc2450dce0b5a552c5f7113614da078c8cb01e20c14071423991b208e41a4460f8c1e1432344c8d30bfe1a22551c30f0f920b62550c7ff11ad26c646c8349049e26c23f6c7050fd925864b088ce951f1d9c46a822f151d2a7654e88ce842f04dc10b81d080031494197802900011ade3b386b694db1ac4536412b825629ca1b3c8d50ece0d9a54fc8d70756283650688d6953b10145214a9b878e27c23abc3ad07411d561e18904883f1d5c3aa841e95332d445b6820a952f007c00c80850ace0b62039c8cb010a01cc4884a4b919e1a1c5254a9185ce0214075809e88d7232c35384b508be11aa4a5c40513a50c8618e83e48483236412083210ddd17f6120894a8b67112c42685b288e717f423949c38e9e270a4efc9df19e905d60ba88cc8a0b08bc1ef419983321aac46642a58122141406e4179855a0a943a5405f82f2251c02f4a8f930a0b8c1624a8d8ace0b12322c2d9061e1cea245c89b09161912545c8cf110218723a6c74d10ae1d024fec9fd12891d5e3238757083d08e6127823906d12a263e0844b09dd194643f865093f70094438447b88f627ea328c7ff10dd0abe3da80250e95026606280990311028e051865084c70abc1314a798dea1f6a539c15507be0622536c8150659299e4098ce294b317fc459856a946317fc502c883117527de43f8a66905b236409b882c819b1f3c38280cc93e3055450249ef89060c924edc0f10621276668286f2936304b441649af825a06224b3cb51135e296248dc5ab0d5629ea041c8cb01d6020a38dc71b19e91bee3f486fa917721cc4d1886e8cd7232c07589d08a1319ac4b385088dab2df4243438f952a2a4c07f89b7071e0fb225ec8f113e1100e1e884bc8447088c3b384028447233c36a860904460f0c46c889b111b22cc4e546d584460f0c36a47f1824619e2392c01b0032007445d46d58daa1d9c201470f989a1f6236ac76711b2226c46988cf0bee220c4e9463b895a184c46744bd8b5629ea0cfc19f119912e63f88724893b1a3c10084831319098e1318a3084471d9c11142d380ce0b4a1f5cb511361088e24e822308060fac20488d2893b088c3db88b50dfa17ba1f5c8b30c1222745138872872f12fc3ff422388060e6c1cb849d0c12088c201849d0c121a6c43f84b90812102c4b187f30b0a1f9431d88ce8447289c25c84090816246c43988d907d612f434d86090446233a25ec6cb119d12e645a86b68447289c4b187c10cfa120c4ec84b9097a1614249833d0ede0d1c111463b8daa1b2a24ec40311a627dc46984090e1e0f0420687b7086e12fc25d840313b6235c51387f30a4a33943668cd315ee10445858b1314d20f4422d876916ba029c5ab8b6b041612d453f849d13de121c5c58a5912ba002c3cd84a7185a30e43e88c951a0a34bc63b8463189a1f6431d8a75186a223461149f791b2226c51389d30bee233a4edc7ff0f3d1c3e38785f7119d1c3e469840d08120f0437e8af708222c2c58989db08b61da42318c2d171634141cb84031a5e31dc38788d3081210343da84030f3e1bf453684368e1f235c66986cd144e240c4e989a319ca2d7457b8411014e2d5c5b5820b00161e6c54084a70fae32544678b4716a226c452c895d187231343ec863b14ea30d46108c1913ee048c3874a6d921e12ec3ff491b8c12226c5138872911b2d7448d42dd911a11aa072c0a501c9088e15282bd05ba1d6411182d694cf1ffc3f94a4981161d6a321c7c103e10f36245864280130f34004444f91a619f4260844e93b7035453f85f38f6e256229fc8cf0c9217cc29f861c916f148c52442ef919a0bbc14888b687db0fb454a467188ba276a240c4810ce128ae2918a2b06a929564ae8c389493115c3a046df8a461b7c22b889e948f2a5401a8a9281cb134c0724959896a29223d6c0910d7103964ac87ac8143232c05080e4948b251c1a441cf8ac2073a521c8d30bfe19f43c74a418aae1cca227c8d30be21a6c2274a2f919628bc2354a2193622962501c0d508b527c661c89a7989a208a4b7c0890cd11d4e2f889f48a9f29d44af87530db6153c256491b919e2d1c3098a66880f30643d14403880a234c20184070d6d243648d875881cb022c072463b909618ea477cc7f1919228604788ee833b2c740ce8b1e8f4713f42318a748e870e94281448989122c72305ccf512de33da2f1cb1d0bc62c7a2a1c70103521d0a0c2c14b030900460d4860b0a85003e008800f134d129e3d184a68847108c25344558f46115224bc42308a90f361e684968fb329043ec484b948231c2411ca4118dd105620a8a44814f029c52244879732121a3b4cb2914850fc61f588d9114104363e7810c80932604024414587e2051205cc6fd01710b3616688d48827104c46941ed83da2352377c90d11b1147e3818a20836f06dc28f466f8b0e27c22e5c3b1075a0eac37785ca8c030ea4501447d85ce0fa41528307010e090c16f44518cde234a191c76908f90c5642588d4844f1c0c4114097844e025a0adc60111b1046e191811a80d7))) (q (ReplayFast.packedGroup 6 0x1bf426080bf0812241a05fc8cd04020ec4022815d128e0a2410680a5011e039c04788d505fe083405287bb13f22aac335897d017e2822215c6a10bfe19f42598409138a22cc21587bb0e02208423c8610949f22cc5c54a4581aa108251ac0d50ea629fa2eccb5d0c2617624fac0eb00fa032a2f8c8b307ef19ec2f884c107ed268e0058b570f35082e5ab8b6b0415250e18e89c90d1623644a188d685db002c3cd8b4716a90a465ae800b0f3a1e6c3098b4916a9065e1488195032e0bb23d8c09112e51de61df815a8ad3161435085688c771a3447245d182661de22bec57d0c75120646a8883090209aa2c9c40f0f61141646688d7023e053c506850502e914f64db83d50a7a1672281c80b0a050ebe29183af146915e6298852b111d09462e882508adf232c02a85928107232c052820d010509ae46685dd0af219ec2148355089215bc1358123075a0cf2116c8cd045a0ec452246df8dfa1b7a340c44b03bd0c0658e8b1f1592179c180405780ae0184340495f9196029428187188a830cbc2a08a4e8db729d44af877d0db520662c289f48f2f23543b187968e2f148c29c885b08ae2062385c70b0e2e1cfa446ca5913462232513c8d9025e0dcc1b14879914621e419648eb91b2272442044f791d613da4b7c40d001115b62ad856c8f2732143c98c86872f12ec1cb4465919e1a1c23242f1914625ba0d1c1a305e12566076804f01d1200654d88d68f5700a4161466d8812234a289c8d5144e19b20a8c15103f50b8e3538512855b0ab43b382e30e5d0b6e156876705b60b9c46a46118eee184440085070f551a7e34f89588c730b6c3ac809107e218e2289c45f0f9e144a578cb0b0d5614ea577ca9915010efe1db83bf11c5036646b831301b113263e784c895db1eec2dc42e385c62352575c3d7127d1c4e38988cc95d3159c11b82da941f283c14747d58ee226144a842a9861e205a0d6c2a9065a06b455947d18fa21f543be8c38938b1eec26088b3004e16e44e2473b8f9e1b94382873a88b70f4422d49938c92137c4c94145881e0512573c4c10d952b961d883a0951b03ac04280e8946b148c4c9c99311b926ae010801d151a2352413c9c30e9e111c56d417f82fe26aa29dcb1314f50b1646a80cf05891246048848f0922232c185893e844b097411243f78d36209a115c3890ada0fdc29d832d119a048c11543e791020fa446c87dd07cd0f5e1f8898507ae28d212ac021003a0952571c0d515c31bac53f45898af2162450388cc95b3068c2f088cc8a9f13f42a745d996d62e022aac5550bb1293661684631499153e56c854e958324fc46a4a5d930a0aa451a44e1891e13824ddc8cd031e010c144499988f21332490c70904b224824a1c89b0b1524ee26e828e91331d9c4dd42558ace08b412a43e787e20f9c43a481f916624ea389c043031e05ca330c7bb0e2519763e486608aeb19742ba46978f5226643d3446f8f7611ba1e9c3f107a511ce33e88b30eee11e42398ac10d5915ce3e085728bd3232c026881e884b26dc2f48a5d03310e9e292889886ff1bf434b411d823a10921bcc3a706f20dfc4a14adf8122023c46586a1099e0b7256ec12106912b6e4c58726839f073c46c4a4f90c2293a4a4c8d504be22044a482c095b31df453a47558eaa2362348c31d0fba1a42320c8d9076e0db41b2446f804a1ea20b0c16104c211ba0edc64103b618e256bc13302b523a6466844b11d1290641c8a4095ab030c05e82c095a71dc444c43eb919e2d1c1f5434191ae047c18b834095a3233c44184830c3d266e46b822f06e2124a437c011065d1db6154886e8cd31db4328407f8ffe22044cd407980f201fc3344acf82822aea566c8d906260f0c46388cb00ba26c428189cd809a07121d7c98b0e550946196868b075d062e0c5812102f508ae46b822b04a126063b3865091c3236418988e092ff232c106897e87b312ac1ec40dd81ba1efa44cc899139a260443640dd851a0372145c765114d037614580dc87b30f64436466589a619942bf4abb91ae0d241278aba90e327844ef456988be216c2b4472d91ae0eac0a047298e521cb2373c2450dce1cba405c8cd0242062c0ba478191b2090c3c04543848a090c43885428177202c05d88cc85ab090c16a4a3b803e00644c2876714762402565c3bf0c99249e466803d128d1166197845910552196230845f10ca037220ac415163a029c2088af715ea249c58f449d8f6a127245bc1b1116d2a5e3b889850ece2a5c46a46718cfa233a321c5870ce1120624088d481cb190c46a40ad815a03923a9c69d0ea5266e43a899b10dd183e2c2860e952301f454844cd8eee1332152c1af05491bee3b686fa902b09a440a45438302150a48dc91b03252b2600e801903312b1e010801f03310b561f482d48a13234c2ff867d0a110b6604682d90cd12b163bb885291a313d434788d0914322844654ac391b20fa402e48718fd22362337c8b30cde21c216cc2bb05b12b0627f824c90e300a44384abf8752198a329c65305852af6467854d13ce1a1c4ee4923934221b22a8ccf91a5e15421b2c8d906d2248c1b24abb845e0cfa55bc24f0925042646788810a95041e55b88ce820b041c0848105049d16a646685410b512ae646b83130c9a0d0a394c94f0e512ade23f8620956b21d42c5825f14392ace03d865e833f) (q (ReplayFast.packedGroup 6 0x10ca030c3c50cc5015e46788d50906220c2238441102100ae0128573065d005e46c824307820c4c0cf8017049e00ac02b806108121baa030c8cb0616013c0478a0e80af236412183c106261e040cf8017049e00ac13286b1011a018402b406b896a1eec4ff406184ce1baa02bc8cb0616083447e802c8057234c46c82430626067c00b824f07d20f042b286410056232c185804f011e015c465870904ce22cc3ea895a80af0a3c030829d00ae037c268820904320fec45986fd120e10bc560402b91b20fa446983c106261e0412188b3099e00ac38486b105f2207c1ae808d0e761dd44108413119d00ae46984cf116623641e085890826233a00bc8d907d20f041218087002e00ac03588d3099e0a4445980830b12104c46740839166133c384881f0e7501ae46c802b002e021c00c83e904860c4c513829100d6159c51c840d096a1ab2035c8d907d201ac1d583ad0056021c14888cf11aa1ed446684b50896039434384830cce1b3c27d854704b501ae46c83e90056021c18983c10cc60a4425a87bb116a176a032c3130782096455f402b91b20f041898781119600ac1328065041a23f4141843280cb234c26088d9002e00ac459870911961eec34b402b8056100452188ce805723641e0824306261594015806505d60e8c556866311a6162446984c1013d019646c83c1062602cc00b808711960c2c46c824307d20b7c4c282d500560f0418985650f020eac1d188cd01ee01ac04188d3119e19ec03288d311960c2c4b584d301c606bc344406580ca234a035c8cd016e1eec46588d912fa23f40358aa8816f234c26086608167198c52188ce813f19c44c1406980fa0b02032c8b3143500ae465830b010e23641f482430626067c1e087810c7a03d40ea820901be00ac03288cb061618f407a80870412037c01584d311b2090c189819f07821e04173809f130a01a419680c9016623541cc831307560cc419a88cd119e220c41e82cd010609ac46940b3955a198c1d0837c813f0b9c46a84d311b2090c189819f07821e0404f83ab066623344028979107a233a04fc8d90cc6234c2c4844f119d019616a82df013e2614032840f114e0cb446a80c901660eac1988335119a1ed40db8aa90106234c24088ce8167134c556866307420df200bc08711b20fa41e08243062615943c08641060e11f446a80170816236413383c10812234c2c48509119d005e46583ff002e232c18382eb01ee0b7c05b82b0802f0fec31e80b3002e098c3e08797119d0fee1fd88e2816f232c05b89be8fa329ac47a84ca8ed30c3c18387ae8e67232c07689cc8de30c743ee880087b320c407b839086ef236439983d90de1045e08b837687a30f4453d87691252116a3aac755119d1e463ae87559432184a1b2ca7b112203520cfc8d907820d9204dc19f013625a23a2c30b048624fa39dc9b915622b0234bc7a70d2e26144a8437786ee04544ed472f8d0e23a237fc45b0f3110c602a84308dbf1f2436f467f919e120c4458a4a8cdf0f0c53940d581aa29ec3b48929140519ae5228b130ed22bc457b8a028807233457a86ab080519a62ec8a8083171e0c0c5422b8c0608aa332c64b1325058e52281628c87313c4114639989e212a308cc4f0fb117ee626884a8ba325743e845c392ba30ea2e0c8f10fa116ae4788c3a882b10545ab400b882a002a053c0a716a915b60538b568ab3029c00540bb817617022a0c0bb0b85132e05d8b5287a30f442d5442187a2108206ac0d50b55131e3978638865317ec40c42f1865221e2006c00d05e106a63c88540830706a439d417f830605fa239c4c708e511662658458890f22cc33f421d843a250a215c5770ad90b8e25a82e285b71dc416d42ad8ee20ab20a8c15111a5108e2ac88d887d7220c4a443d994822362176c1870cd10b1e2558664854f0aac55942918ee228ea12ac1ab116d053e0a785d0804702d4130816d004508a611b825484170c741ec41a18dfe190a0c9c7dd1549025e04b8a4283171e6c0d04097812e1af446540bf968e2bba04bc0bf081a19fc0c580bf012e10242068ae30842029c5c582ed08462a041058421014e02945a38b551532246c57a820102a206940d385110f7610fc0c98777097610da105c5d9168e2d520c9c31d0a4a1d520c5c0bf08122b8c2108b0b082a062c20680bf0cfd062e5c582ed08462a045788b57168e2a6204bc0bf081a19fc05f80971102062c3ba87770bee2e2c0c980bf081a025c4408405124a062c2fb88750ece235420480a5041a2d1c1058aa50c6223642588809114615fa0c9c541088629fc06a8421014e0bb42118a810bb22d1c5aa418b880a10343f940978bee22d405f84050ad6235417f8b4703262494204820b11ae0ea45c580a515c61bf421080a705da2d542118a810bb22a64106891b15e22bd4022820102a2062c0d281a71146144434582290ea2229c46a808f054e025c12082c710060d2442d8245131e1d12105cb8b02d22c2c571841508420bb45aa8af103432bbc21141938be202fe10580bf03260684571420b817e2e2c57b8411014e268c5ab842315022d1c54c40bf95ee1044053820b017e0a4406a842b14fd0a460c989a316ae108c5408b471531082e57b8411014e2d7414886110326082c25383eb090d184637e88b301aa28d453f85850f9e19ba05fc42b149e) (ReplayFast.packedGroup 6 0x5366108885186a130c53a8a6f0fa9052e0a6814b097e17b22f3c4bf0bcd1dfe465804f01fe2aba2a8ccd70efe19842a840f9919603e44e845e7897614922bbc44b0af615da23dc4bb08f5114e2f384528dff2c2c37f4811961629a44668af708b606da405c04305811f563ef8941095e1f52072c70f01ca0a6447c41b78f3223d40db480599a219d237fc8cd15ea1aac37f4803890231b2400c7670e0a243a3eaccd70fa91fee2618cd30fbe250425084708feb12dc48a8899132a26223f0c3d50af9194e37d87c1081a102454e8767086e12ec25f8652872f10dc1cb879e8fb30d3c1a9893e8aef15dc01541b794d206dc3cc455199fa15423adc9f915561d6a0dbc8950a8206dc0da859c8fab1984338c4a90ce11f4632a87fd03c6339228ac43f10dd12e63fa84b8849b145412647bd8d9a26f2349c6990d251ee646c86e50f711ea663687a88f732364292820991b2216c10447a99842334c63b84fb01660ba463d84af09862504238ccd311ae335c33088c90de61344238896e8f4b158442d845f0d4e1a521c8c08f07220c144be808701ee20c2171c2e30f291e763dd89f905cd1e6e21f802881931084064466b898613542548a870b6633f4335896e8f0331a446a86890f011e5e21f81a88f271bf4576843f0ffd1cc639883488ebf1dd43af47858ee222744e94763913a1d8a33ac8d919ca0cac33a46bb861e1aea3c1c32d03d228ca3c0c47d0dea18fa3b1c76310e5196632786588efb33a40048cff0cd519a6334891c8aa319542a840d595c203523b9cae1140518fe63b82e90c7d1db65708a448ebb1bac53f469794aa1a5a3a7c4d112dd1cee34784668e6308ec398463f8fb618fa33dcc1918ee142461085fb01ca02cc321867a8db70bd420288d285bb1a9c16e46c3817628622fdc4630bf51a5e231870e8c5f18bc30f463f895e1a5a1efc3df135e0d2220fc41f0c7d19ee250867a8ceb1fe433a46718b6619c2140c28104f2276a350c0d51122058a34bc8850cf511c623887fd0caa1b34671464599ae1912344cc2d08c61f5a33dc7f9098619d62d987070ce3002467e866b8de61342254c4a90ff519862548cee8cab25dc3fd464592ee33ba321cc7d0fc1190663e8c8e8ab315643ce400b80161e7231cc7830f39188e2ac879a8be3002c3cd45b39a5e1b0a2d5cd2f0f0913466978654828f051c46242d7913e134209fc90105ad04ee09d813e80af253c02b432581aa0c9217cc68705f1169e25d8ac48413082446c43298d420ca2006c0b10019060e0c381828177132c05d42ed83020bb2166c2cd08f9132e1e884ca82c7058c53d45298dea1f7a160c3b50581142660c850885ab21c429482d4898b111c2624589904219d2173c6fd0f761ea41738583931e159a2b9c5ff0cfa0dc22b8c8d50ece0c522a7c07b141114c602881608917013433744498616015454642f58cfa0bd42ff86fd06e110c6045843086e31a6c4e242f58812290a0afc31307d208ec1b8815e856b21a42454033856a1e4c17a84490e9e00ca25ecc19185a118c25e452f87ca148e045893e8a13308452644fd968e259a059cc770f7202cc63e44fb98ee1f843ed8c7d05d2319c05b40b38bf602cc31c41dd952a14c454941d9849e338a09fc13f03b2077448644ef8a46242c1aa447d985a295423e42d785ae1912268c5390e820c3c542431791b20c5c56b44c58a6213da24ac9850ed912066118c3512a9106e20d858288fb118c4d3444f8f7a1ea21e6c64b079905561e18155031110ce4a684ee885f12b42a74425916600a43d344138eba1d52205c6db18d90d96589836487ff0f7419d436b90d20daa1fdc30f0f9e22ba1d1c6130da904ae095834886fb192c447436b892a0d5219aca750c710cce56d8a2286630f7430d42cd94aa0b3205bcc21016d0c96535842509950c26535875c81bf232c042894d01bd02de2e180b6860f0c3c184881685f315342d942f78eee236444d80290a4a28fa175c1590c450b9e551894485bf2c2c05e849f0fa10b564f0893d0a5e277a166c9a711f6190a160c23104e50ac646683ab10150a7646c83c311c1068e58e8b1f033a068c0cc42918e120c3c17b87a4851717645a48a9884d730842d54267919608444f94265896a26920ebc4ef03ae25ca131c52b08fe13ba10ccc2309f9082644d85a683d30aac50b41b78a821e644db8488833f234c492857e82e3216c514415f87860daa07ac15f1112233202dc8cd0756016a072c70f01661842064c3d115e22bda061c24307d20c2c26240bd961619aa05bc9a70c8602ce3be8c3480bf005c206840500be23543b38a31119d021e465808f0059017e20281f503de07a4492840d03f2102400b8087119610cc041830b011e013c47f80b3016e229c145835d05561dcc03c889b119e103c33e80bd004215c4192844d119a0eac02f40bd802e0d2411b82ad10da1fac4da40b7802e10240598405124a07a40fa80871196023c0f781f90866013c467888d063604742b3838911fe118420680b7119e17c205bc8cd0756130408f8171016e232c047897f0192030c05e822f05920f6a064c8cb011e25fc1178ad4816f19f43dd844d004e13c423c8025105502ce2ff88ce813f13fc27d408d8d1604c2043c8cf081a021c20484cf0f9e1ab2043c5ff099e10343bb87750cfa13e2041c8cb00a6))))) (q (q (q (ReplayFast.packedGroup 6 0x23541748c7718d22e2c60c8b5d14d210843098559092e03242b685d91502170437a87db095e2c2c469845b0f5a288461080b7110a18fc2618cf519ee11c441b88390726284c52f859d094a10ba113c427110e089c04885c70d710c6e44d88770eea2a9446585f706361a2c47e8359084e221c2d780910a1a18542af44078812234a1afcb8b18322d7453484210c26156424b80c90ada176454085c10dea2c2c4698af708b62d1c3d68811144212b461084070b861ea2072c8d308121baa059cd0511a605745c58c1916ba29a421086130ab2125c02c8a9d11b20f042048a07192a09a4410846d1196053c064856d0bb22a042e0835f171630645ae8a690842184c2ac849711a6016446c83c102ba281c236814f019215b42ec8a810b822c2c4658a7f08120eac18980e1153a2084576840107fa325412186cd19ca34142fb87671396243c4fb83f119a60da41b6838f05be127c5108c210b86039427d84af0ff216cc4b784d10de633f438384c301661e8c2568b47036d0d7e46a8c690dea1b4446c840902ba0f041d5831301c2208457687bb09422204185840107fa208446c824306260f042b283ab02ba17dc40683e507920da41af893f05c2159c19c808b0c9a066c50081fd087e05da368ccd3021202dc34cca210aa32d1c5a844a1897211043ff414f8862053c358446d91a61024375400791aa0ba463b8c69171630645ae84210c26156424b8af707a215b42ec8a810b821bd43ed8cd309420c2c2fb89e50756234c366831308121cb450f8ab5192a2d1c56483d50986001c2be877b080e11b450985508ceb1af4469463b8ece220c4e945898d861624209441f91aa31a44d38108875f236467286cd0cf5042646c8ce50d9a18fa02cc8d3153a235c44087bb00b21dc408487e5104210240a587ff13ce12ec2d389d303bf1e2448c4109953a016446b88d3017f1dc444084091042240c0a588770c0618144f3802507021e1c40b405991ae1cbc2b887bb1102234c4108059017e0c743ee88d902ba102437e86bd15da232c3ff820d088212fc0a589f9155621ac2fe8109033e152c47e83af126611fc3258123151502fe34c8c2d11a62a7441088d708121bf4576846300b2107c465808f041a325420083fd0e5e05742b882e918ee1eec4408cd11716306453484210bee064c2c5879f0ebe125446c8893112e31a428a8af707a215b431184970fae1bd43ed84af03be208446b879f18d222043f986fd0f76209c4698409192a2e2c31d80bf097918ee46b819319ca17dc2b88cd1097e00a468285450c7e245c23f864b1515077e4fe8aab0eb61f142fe878d05c22d1c2a58a99150212f444284c30cea110422e84f7075e1d340ef85270c7519d62fb875f0326234c1978d05071219d447e81fd0afd1a6654e88d700b2107c46585711102030c46c8aa4883f1af44694059953a208446b857119a2234c0c98ce500b21f9c6828409192a107c53f83330dfa1e4c5768af70ffe200420d4059953a235c0c98ce5104217dc3af85711102334446989030f3e1ddc2048c950d7a29fc3688a9d11a6235c0c988d90bee220448188210b16224c44b86bd11961e7c634840107fa1024397815d0eee0f942b88495171630643098a6908422d742ac84970ebe1eec6688243061624fc54b809101161bf428a8af707a215b42ec8a810b821bd402c88810ae217dc24a819311b20f94465897505c20c2c64a879f18d233945c588d3183212dc07d8d050c7e02dc5108b4716a101664fe87c50e6a08fc4248843131601643238a230d321c9c01446d18a2a2bdc682841a86671f9c0c988d90ae21eec44082430da22bb43ff8441145a1cd419946d18bee1c0c01280290b4e21cc1f8849089ff132c510441f8fce107c4cc8024883f1a9c25a85170fce17dc3dd87a700d6219c01487d310a22164220835509ee1b4415984ff1446212420f441b98ee0ba46348463171630643098a6908422d742ac8497185a1f5c37a87db095e0f442b685d9150212f444284c30e0e1f44469863f0b6633d467b88bd12de20fc2ce84d109961bcc510841b19fd1c9e2ad86a2847f1eec3938729089a11041198029047e0e2419686b1122504262fb882711021a3c0838109075e237422087ef0ffe11e44ee43c98a6e12543394361855629220c9c88103250ad646c824307920d820dac1b50bee0ad2126c47f04990be62ee82f88d87104c3558a5315ee1b0a444c43f065d12c625888d6900f17fc34d88da8b53216c67b893d100e0952246c48d0c9625ca0e5c5f71136072c46d40f582ba03d22bbc4b7096a15ba07ac0f512c500ae466844b005615dc2d447ad94d2032416f8a6b0b132a5454989b70a56122227cc67d0b110ad62b086a7056911ce2ff867d0f76009c23984f88a17141c28541d788fe192c0eb472f8e5e23322c6c4790b19109e2df87ad110d0cae1e88b4716a103ee465832b0706081c07d842690f3112c343868104c612dc13340899196022403c802d143921c63de8cd090df0ba447748339616116a28cc25b1066146412d484b870e0e34471448b8032122a415cac9158e1cc220dc509083633a2010c01f00420f7a411c31312e10536166814c8d0b12d434288e49043103445c42ad846e0ab2218c8cb042202c4218481f816a020a40cc0a70c45202e14b880a8fab2c7426181971109) (q (ReplayFast.packedGroup 6 0x28043d585db08f2169c23a806111a218cc0e4837681f3021c47f80f9098a0e5207cca9d0166064c6698059000e053c0eb8821053e00d46828b8b183229a421088d302fa0c6404680c90ada188c24b8b0b0186338c3dd8027053631a4185820d192a22bc0418461168e2a645a88a810b821bd431f80b705be1104381814b07e613dc1568af701f2066216fc7bb05be1fac014843685bf2a7444d87bb004e0a6c634817d192a306453485970eee0b7a17dc0b1016a0942046c56f086202d404688fc806b01644698a9d000e075c410829f011e0c2c106814f192a02cc5c58c1914d2108425b84bf097615dc2f3819f010e020c47f83fd08022c2c06481fd168e0f642b6818b15322d4454085c1006a0bec3b38a570a8621dc1f8893e85f731a437a8d0505bf030c671830b0bee064c44d82c30f56279466982ad14021b5c31f807915ee02dc0ccc19908b6104a168c4f7089a24f41ca847f031e28dc27a429f829e1baa14dc767110624244f388ba83af053c37588ca839b130c26a866b03c611c20bec7bb11aa120c3b388831212012445d414f8812234a059c007002e016201ac8d506ce1b1c52b400790421eec00388cd0d0e112c2c68a9d0bee10fc01a86d70f5500d601a8463171630645ae8a690842184c2ac8497000e100c2b685d915021704616891d0e1e233422586fd0f761acc54e8d050e5e334c1e78af50bee0164059840911a502ce64a86eb075e107c53f8a211396132c4498897148d00d654e80070f762334343844b0b1a17dc02c802b0dae10fc3d5402b816634145c58c1916ba29a421086130ab2125c201856d0bb22a042e0872f19a6234c2048c95029e05f418585f7119a02cc46c840907820c4c12187bb0d0e112c2c683cf09061d9c4e5883d151226341f88893112e12dc0158841127e0da41d688470ac60244042824f0cc600d402787090dee205c35182fb0c8d05f663486f5021202dc5108b4716a1053e37588ca81671eec4668687089616342fb88d506ce120c441856b0d9e1b1c4c6876f10c21b64107844506d5001e4108a9d00b2001c05986750326334c44d8b8b18322d7453484210c26156424b8463185a1f5c37e85f70f76272c46a8c690dea34140be8a9d000e02cc6828b8b18322d7453484210c26156424b8463185a1f5c44d85f7139631a437a88d505d201640c98cd318ee1b340a78c95039a1bf457686cd1a0a118c61685f71716049440985e70a4a11040b8843b09be16fc48f41cd819215b42ec8a810d3205320becce302fa1024469417d992a2bb40bb87eb0bce14942378441087e1f3427b8af707a215b42ec8a81097a18fc2d482d50d1a075a0bbcc9519c634145c58c1916ba29a421086130ab2125c2318c2d0fae226c2fb89cb18d21bd446a82e914fe064c669885b0ac231dc46984270e7a073c57b83d10ada176454084bd110a18fc3fd8cf518f620e4636859d09fe1422092cc9518322d7453484210c26156424b87d7113617dc4e58c690dea2354174819319a631dc2138af707a215b42ec8a81029a0cac51040b39042001c37e8a9d00b2053c5768c95171630645ae8a690842184c2ac849708c630b43eb812518d21bd468287bb01661284669841f123a2a042ec8b47014d02ce00386fd153a01642fb80b3029e2bb464a8b8b18322d7453484210c26156424b8463185a1f5c0928c690dea34140a8880d19a62d1c20f80a70cd1054646c82e918ee2e2c60c8b5d14d210843098559092e118c61687d718d21bd43ed86cd19ca234c3ba879715ee0f442b685d9150212f4442866b142614245108b4716a1053e20488d2824b341454e88d300b2001c46c86bd11960c4c5c58c1916ba29a421086130ab2125c2318c2d0fae1bf41d5815d0bee1d9c4e5856b060e02e41f881250812234a092cc9515da243c4c08cd302ee220c24188cb0dfa17dc3dd815100ba0494347817f041e18845688247065e137c1fa86c70b42053c3954177819215b42ec8a81123a1a641d7414f889a1eca059cd05153a234c02c800711b21af44658313171630645ae8a690842184c2ac849708c630b43eb86fd075617dc3dd88d506ce15c42418767110615ac1198cd30172053c46a88d302ba1eec0598656829f3254576890f0ede083c09280c90ada1764540891d075e28845a38b50824b0544347896081672aa4111400790422a7402c80b301ca29fc46985f7113618ec0c98d050f76049454e8059016603944658a7f11a617dc44d863b11aa31a40c98d050756057418983c10812281c0708c9515da053c0038525087e0d7a003cc69171630645348421019215b42ec8a811616234c0ae83c107560c4c070840915da235418582e90bee31dc4f2887713c6287c3ba8acf07aa0b7c5108c21016e22143cb8006824b338c2038c95085e232c1858a9d0bee226c31d88d5063215840c983ab02ba1eec21883c7024a0c7437887e90bce038413486b10bb62bb41288a01023e05f41a1822703ce05dc43c886107e610f42e485c706ee275414f829b14450496465805504220f1c218830b153a17dc44d863b11aa0c640c983ab02ba1eec43b89e3063603844f882690d6209445008a9f024a110425f8233045e13dc39580df05a207341a488690f6217a2217c39315ee1a1c22584270dae16343f4843f065d109e44d88770eea1ddc3cb439399a6) (ReplayFast.packedGroup 6 0x61620488d28127024c475417d8a9a1a1c430883b05f1049e03c851480af061402b406180c221b205cc771113a208449187848093130c02484d50f7a334405c40018002233c33e85ff024e1bf41b8414f91b20f0433141278002233c45984c10bfe102436540b999ae198433887d103c616cc672877c8167023c1f48216800300044674079909a1b242c74061934221ca02cc8d510fe186202bc767029627da024c4c309aa2a1c410867080031eec00088d3081220842db403594d203242a8402782960e9a003c48312d900064108007006a232c04780270dfa1eec469805700922334343844b0b1a216c21f86d700520cbc000830701721b94432876b04aa1d0413187110ced012602b800711a600d4465820d14fe009c37e87bb00b22a74534804900f22aac4fc80b3161603240938c95120e018405880b5029e2a7402b8192829f334c682814f19c62d1c1748c77185a118c5c58c1914d210842b68623092e1f5c63486f50fb6234c54c8b51150212f4442863f039a33d467b8a13107220dc284859d093e037a0a7c5fd05e1049e20488d281672a74013800711a600d4465820d00ae01243dd807913f21bf4555805914fe28942008c95120e1e9c03080b1016a1a2c09888fd0bfa338c0598a9d00ae064a059ccd3168e34141fe808715ee10fc36b8028810f0ba463b8c69185a118c5c58c1914d2108440c84970fae1bd43ed80a711a60f4454c8b51150212f4442863f039a33d41c58a13071e142412b80de80c31eec37e87a713f2232c555885b11a6023c106819f10ca1dac043868f098a018444d84ef074a155c173856707d21b9c37484e710c621ac1244079953a009c00388d3006a232c10680570092118c6168059171630645348421096e12fc2f3819f08120ff4200805d03fa2d1c64a8c69014e206424b87d70dea02cc03c80c915322a0425e8127171629a421088d3000e00d4465820d096e2d1c053807901922a645408b51161601641fe8401033e07f40598a9d004e015c25f85e700ba31a461684631832206424b87d70dea102464a804905d20eac53f8c770326334c682814d01be1dcc24f8af7152a2a4c0b781031571049e671819319a6341431f40f994fe232c56487e081bf29a42c4407991a601640038035096e0ff420088cb041a067c0fe80b3153a009c02b84bf0bce01746348c2d08c62e2c60c8a6908422d1c40c84970fae1bd40538409192a01241d58a7f0dfa1eec06f88cb011e08341f48a77026e17dc10b831302be226c245819313c605044f28abb0ace01c403c87230f05037e671819319a6341431f84bd15022a641e886a115ee2a54549844b079e1b5c29985350d6600a435788768167232c106839080931eec46988d509061d9c44180b91176067c24e8048811b0b5427b844705a1018623f852b09e9017637d8a5680af00d446588d3000e2a7402b88cd171601640138a7f00ba32540308b0b080230645348421080615b431184970d0e34143978cd30d562bd41fe88d9062629a4210856d07d21b34672808f026e17dc10b882d077a193c1c78ad1168e02ec26582571532104c1d1878080c330b42318c1914d21084201856d0c46125c3eb88cd1a0a23643978cd30d562bd43668ce508b60c9423b8a81123a19ec5a3841280bb10244694057800e23641f480351196023c469820d0dfa1eec02c8a7706260eac02b808d153a001c013803511b201641d58057185a118c5c58c1914d2108402e80c90ada188c24b87d71616234c465820d14fe1bf43dd84b7097e12ec0cf840907fa10040fe8b4715322d4454080610ee6127c57b8a95152605bc26c81031572211455e406185d231dc2318c19185a247438787db11a6102464a88cb041a2d1c1d588d906261b346728a7f171629a468280b311b20fa4465808f14fe1bf45348767060e24fc04382450476037c030898081bf23646698141075e0d244db86c2816731a425e88850cd6284c2c48508811b2aac4fc875b0bfa0b9417088fd08120ff40cf82e703fa04bc1b9877880c30e044f3405791a60fa4465808f041a1bf43dd88d506ce15c424187670466144c18380b901b200dc3b58087033e0d2434780570865017646c831307d2232c04788d3041a04dc10b805d080209041e1882d077a122c17d88e106de0ff403881d511c60c1445040358d7a234a013c821153a01640038035119a005c04680b3011e0c2c469820d0f761a1c225858d0dae009401384bf0bce00a443b889a804f20f434084f111aa103c18c80df004e17b4430832f130a10a420e83590cbe0d54453868b1262180408e806081bf102446940b38f762334343844b0b1a12d44cb88210a02233455386d70eea27ea046c059000e00d446680170f761a1c225858d079e232c25a8517049a265c28d808d133a22b455384430fd21c04151867704b6177428c88470aae151c2ba8684811b00d446688cb096a265c343824d0a2e2a7402c8007002e1eec225858d079e2a9c22187e90eea19dc43b88470a1d01863dd8441029613dc156877f0692037c16d827f050a0e8201ac035153a016400381d710420a7c047830b11a608340a780b30f7603e40be8319011a030c1d5815d011e0c2c10687bb016202d447e82fb0712047c09381c3127e09140308441029613dc4c2877f0605018634581930686158444d85f70f76))) (q (ReplayFast.packedGroup 6 0x12ac21f86d70f55021e57b83d1010e2a645a88ce315021b34189872d029a037c22d8257161626dc1ea80fa81ff233421f86d70f5503ee0af834881d301bc467819280df31a40158463185a2e2c60c8a690842234c5a38819092e1f5c37a80a70812325441088cf01d2234c01586bd119601b446c8c6908c630b45c58c1914d210845a38819092e1f5c37a80a714fe102464a840107fa208403788d719a6341420f891d150211dc54c80350d4204dc1e189b707aa2382074c72f0806235c6698a9901d101be67288d505d231dc634802b08c630b460c8a6908422d1c40c84970fae1bd43ed80a7192a233c000806f1a0a2bdc1e88a9916a22a0425e88850986012426a8a130a12037c0de845b04ae2c2c54a8a93136e0f540818101053a2012036c82111a6102437e87bb0b72233c03680fb119e234c204806d032620840158d0511aa31a437e87bb0b721af453f8c9501fe1fa4292843f0a3e04242df835e8213158444d86fd0bee1eec41486b903b628ac24c81b31386126c251843881ff233c46984090326235c410802b1a0a1af45c58463185a05dc366812481f7233421f8525084d01b6634802b08c630b45c58c19119e184c534842116ba156424b87d70dea234c2048c9511aa208403688d719a6341408484bd150217645a380a681d33414540891d083d01b667288d50056233c41088d308121bf43dd85b90d7a29fc64a8001095622040368d0515ee106c66884a102a2240a072c8550af101be3dd88cf000212ac22586870b1a01ba070c8cd0d0e112c37e87bb110221342a6846509e6092a068c8810ffe14da03cc56706c101be440884d08961eec37e8079056605f2036c8cf0d0e112c3dd858d024d00ae467806f090601b4466844b0b7601bc467806d119a27bc410806f119e220c00084ab0ec60004410806f119e220c03688cd107a1a1c255847b097e1d9c4c088bb11ae005c01540bf8bce2a92036c06d1486233a036c06d03ea0002049c81f119501b64698001125a01b203fc085047101b603688d300de233c00084ab11061e12036c8d300fe01b446c88d300de233c00084ab113618ea036c8d3000224b4469806f119e0004255806d113618ea036c0010956233c03781850782234c0ae87671106090c20689d3120604a41f880bf140e01b404940bf919e0ccc46b406d80da0b4a037c06f1486233a037c06f125a0002041c091139d01fe496800080df072403787bb104216da037c07f11aa233c068806f0106290a037c7bb119e0004255806f017e233422586870dae1634410843f0f55020e18583190f76000449581a5034e228c47e86b101d2020a05fc82101ca0f1c0e4807f00de038453f8d05017e338c467819314861eec64a800101f607d41c98af708961a1c2c6843f0a4903ee07283c7039201fc03780e114fe341405f8ce31136233c0c98c95084e21dc57b87750eee0e4c26084f881cb208446781c914860004072807f00de0384218835d14fe341405f8ce30326325425581f507262bdc36b843f0f55039641081c900fe01bc0708a7f1a0a02fc67188cf0326290c068830b0f76325400084ab01ca1c2435885b9071207cc0fa87ab044e0e4c21f8af681cb072403f806f01c229fc68280bf19c6233c52183ab0326034418588d506323254000866303ea0c7418d842715ee0e4a070c1d501c902fe46781c91486057403f83ab00de064c068830b0f76235400083c106261cb40708a07104207ac0f981f504d216e407280fb119e064c18587bb000212ac1c480810f560d0c22084bf02960d3c27b8985142a03fc05f40fb8346229a05fc04f038901be467807f03ae01fc46c83130d9a0f0467288cf0392290c5ae8a690842184c2ac80d10616235418c87bb192a31a40008c190756057407080fb14fe20840f581f303ea16e45c584971a0a281c1348b47014e176454085c10dea06a41f880bf19a618fc05b8a2116a200d402a86a1086201bc1ea881c83af23342438821005506a646c82430126019c49f41a380ce282c1b0417984be2aea07dc8cf1486057446c83c106260eac070830b0f76000425a806b140e140441083fd0802079413481e3132e13dc0bc874b0e5a113422081731402019c1b08957125d03460e486eb119502fe250858a80ff07243dd88cf000212ac46b8881148603443b88821017e274c3af814b0fce01fc47b81df0b4d03460eb88cf11ae1cbc0e48a4302ba22046688c9518d2235400084ab183229a4210830b042e2d7430981931a0a20840fa81eb03e60ff4200855911b233943af8b8b0782090c24b833312060f9424a83c90eee2a5c49f86c505c2068c35e806701f629fc0498233097e06a457b83d10ada0a2c54085c10dea18fc05b8a2114d6132c3b98a9307aa2c2c06883de846723641e087bb0dfa27f439a823f13161d5c2f589131391085e18588cf11021eec00084ab125606940d380c3011e1ac446c87dd0a6e0fc449f823d114623f402988af01d312d4074409384d2024a0f1c4b511b2090c18588cf11021eec00084ab0e1209a403585010a0e13dc2d384410ffe14dc1f8893f00ce024e04986b083af072437588ca83ab12d446788b308e5073663b82e91109020e04188a68393233c00081c903ea290a0e4c40911a503a6000892b0106233c047805301d2239c28e84f6833306bc10380cf098d) (q (ReplayFast.packedGroup 6 0x3d46728613009200d44668af707a22a645a88a811a0a042450c86eb14fe037c05d845b136e0f545858137053900d646c804907d229a42108101007a2d1c40c80a711ae0c4c3668cd31716102464a80f519ca1aac01a8af508062a645a88a811a0a0424209845b161604dc200882d077a0ff41c7875d04ad00d6355810100920834000803d11ae0ea446a88d9101205746828071060a0c340688a7f006a228c17880b1018101c646b83130e5a083404783e900020ea42048809127e1bac0388088806b29a42108001020200f45a380a71716102464a80f5016a058429880d31616032401a8a93093e2a640c58a8101c903460ae820d11ae0ea406d80d702c2228c060c3fd0afe07f40b78ab88113228c17880b105560b640444071847605741f4802304c202d42b38349140e1dac1fe863d068e01c407b88c3077d0126534842111b200f45a38819014e235c3668cd31716102464a80f519ca1764540804919ca236401e88d70d9a334c2048c9514d210845a380a70bb220645c58a8101ea030434380010202235420480f5087e1aac534842111b200f45a380a70bb220645c58a810bee235c18983a904621b346698c95101233943968d05021228845a880c907862414384826101a229a41ea875d02c503462b380d106ba0aac1b083070eea00a43cb820f10c6119c085864911da14f43e181630d3e29fa068ca69065a20741c489b70052058c40b87cf14fd03062018b5114423414084404995ee0f445a88a211a0a042201ec12515ee233400083b111022e2c08088d50812236440485f70c2634145a3854b007a04ec0608049061e28b45c58125119a2bdc6828b47110217dc2a5803d11b22354080800110120ec4204861302760304024830f114608340ae85f70ebe220437e894515da12dc47b80d10afe1514318873a8183228c106808f07d20574097811b03a20cb40f4864f01820514006404991b2235408084090c2604ec1f4808f127e08ec106804902a228444c2814a809323541748c7718d229a421083d10ada062c07a8a9915021a2437a87db16a23254616810119ca23645648049026e122a024cb0b08b6104c23e81cd0092284c24086eb01f104ee46a82e918ee31a4534842107a215b40c580f515322a0434486f50fb62d443118c95185a04046728b5d144211f40e680491426120425681290036007c56383830212334409d88330f3104ee00f801b11b204b414e412994d214f42a086eb14fd00f646a82e918ee31a4534842115ee0f442b68b47031603d454c8a810d121bd43ed8d050c26188c466815d00020ec40808409192a30b467288d9004602d40b0853116160ff4200845b007a0c1406d80d314fe2a4c05d8a1908fa07340248a13090212b42be81b7163a2c7c5638301033a2d7456c856702120fa44718cd10626051c0dd813b059e229201ec001119a00f41ac88d505d231dc6348a6908422bdc1e8856d168e062c07a8a9915021a2437a87db16a217dc440810111b204a41f4808f041a054409789270d1e07940e8864f0182056423341298c2617dc4408c9501ea30b40808c6911aa31dc67288d916ba288423e81cd0092284c24084ad0f3206dc5638a7f025226643ff415187d217dc440812914221ffc52e86370b4d04a61f28495142103d641088d911aa040409488cf0d3618240008151090e233403288d7110203d20a8c67d0f1d053646b83b5028104a646788d90002234c09488d911aa04042fb800104b20f0418582431102049446683b1005e057457286910a5e2722094c06511ad049644085f70d0e04942a684790b4e1ddc312862d00c103d6000806511ae09641e0830b04860ec407a802f0cc61a44093c9c907ca148a080c1271166049c46788cb0966182419487530d96161c20480290201049e46586eb0812234a092c5f70ebe1452084c4a70f01040e185805504b224ea080c8cb0d3a12cc3f687cf086e138426640ff8f6e1d9c1cb40fb985a1a5a074c2ed0ad61d9c3db87e711ee10da072cce511b2235c66986cd0f022d1c3c8402b8d0e112c3dd858c8003233c521802b03ea0002071c46107f500ae00088d3125a00aa043c47f07dd01be44a82e280db261c47b402b91a62084015840900af1eec2db402b9042000446784ab00da220c0158767117500ae0158463185a2e2c60c8a690842234c0008057168e206424b87d7014e233c03688830f8220840f981eb095610243b386bd192a052c21b894b119629fc37e8d050976023c183865101c6235c669806f15ee0f4454c8a81123a0ebc309863114322b4426d8a95017501be46784830f820004255868701ca2a2202bc8cf11a601b4329888309061f044108b8b000212ac2048767192a252c37e8d05112e015c2e6806f19a6235c0158463185a3064467861314d210845ae8559092e1f5c0438897119e120c3e080010956112c3438a8909ae1acc32386af086a149c2a385a107e9021e57b83d10ada0a2c540891d075e28845a38b5080df233422586871512135c35986470d5e10d4293852d0a8e223a036c8210002234c46784ab08121eec37e85b900de03fc0378c690056118c6168b8b183229a421088d300da2d1c40c84970fae1bd405386bd14fe232c2048c9508020ff446a82e918ee208446780e911ae334c682808700de234c000882108121bf43dd85b9119e) (ReplayFast.packedGroup 6 0x208408d4043895200be08081090e9d003600488d5119a1edc5544009919e290c4678035153a003402e88d50002064c66988d702ba096414c85f70c260ba46348a6908422d1c0538c7710b615840b780bb0616102464a8043063a1bc43f487eb0bce1efc032882108020ff458580c9051a0a1c1dc8ce315321eec37e86eb128a2bb42f689f914fe01cc3e287370a4a05fc431819909ce10fc2208b8b15ee13dc0c58a8108b602242e88a79095e002439c8001005e0c6404788a307f61dfc058400996ba204425680fb134e073426187070ffa03dc00484d1020233d438d89e9106a1a0c083404380021024185802f006a158454e819311ae057412c85f711360ec4552825f104210041fe887713ca1ddc3ba87970086082439e82450e6e012c0468297009e1bac4a28a2d051e134c500839b0772022c0cc80dc81771af4465408d91ae08c44eb822915ba0cea025c08505b50036410800c805b00ac3cb400d919e290c0be88cb00ba235420486fd153a1eec2dc88cf006a064c66988d7192a057453f85f70c260ba46348a6908422d1c0538c7710b6023418e87e90fd6179c292817f0bda27e45558359087e11742208b8b10c62bdc27b83d1153203045408a79095e10041fe800d0002232c21f80350ac2216c54e819311ae08c437e815d0bee226c1d880d91026034c50f825502e21d2426f875113aa25cc39881af0122012c016400d99c60604585800d006a16a41cc8158801b1fe407b800909a2040438384c3110a11f450c885f01762a4c0ee852b09de19245ae88cb0422017446a8001119e00d454e84090326235c11883b1011e05042f483ed0776198c12e800c811b00d454e817d1196017446a840902de158442d86fd0f7616e4467819319a6235c64a815d14fe17dc309889b05d231a45348421168e029c63b887713ca21d42a489e30eea21f43cb8af707a22a640bf8b8b03161a245408a79095e10041fe804319c6073c39e81811616061437e803519ea0564046842307321e8438b41858ff203dc00484d102021c1c261888508fa286405d882f148d06066348c7711aa0ba45348af707a210845a380a7031629fc3448a79095e2a645408a9d006a116c044847d039a130c383811b0ffa250407b8c7b0012051c26880f9020220c41ca89b7115215f20bfc67d0982271a0bec8cf0dd61024228414191aa0b941ee83e305962a8c227413188fa050208ec8cf10a611e4317400d841a233c2fb88a30162067c34781310c3e0cb4207800c816302c4047815d006a23f4128811d0386159c09f40d3806a1fac014845d0eee1c144c2820d011e000446b823110b60ec440483e901a60364409813f11fa160c4f6416f8d52154a021c00111ae08c41d88035062603641d98345069e0d4c1b7875905c2159c0678043033607f4144404b83ce012a046c7bb006a25143e6808c82372a1c3fe80f70236002202ec82100b9046e2688101023605bc458405d919e290c01a88cf153a10243db8767086e12fc2f3805c82ef13443838100800f1a1c225800682df21c46694163882a17c2094c12908290586184875482bf31dc174815482b3233400083b5006a27a4418847f0c96010c0c787130d1e0baa0aac46301c9051661687c70289054610c840a828f30b4401414588c60cd206dc2e901b505060e684c2827706ac0da412f8302061c3dc4129817a29141b2411b99fe2762084ccfd0b55040667e89d881f7308c2e140f79a0a16ca07ac70f0c8503a637a864281cb1c3c3ed40df8e1e1f7a06dc6110fbd008653584768037006c01040b5816a234a043c087119d035e16e88ca81a7069453b40158c0a169a006c0150019034625386888183062c3444035953a00d205ac1fd150502265a38a6915ee0f445a888cd01be233a01ac035119d012658e8b1f033a0c9a01ac049006a19742048a4280c3235c54a89b707aa136455b4049904200d40248056809b22742fb806080931024469403d879a114c1aa4035806a290c4674035806a236401e84090f6e1d9c000804911ae233c1d483130542120c44181f10bee13a44108903129610dc13d889711ee087c107855b130e0134318837a809b088c33187090b9a14fc085861d11560d5434686270c8e115c2f288570bad012601a803d0ece0c54467403d807a234c45984c114c2233a01ec00111b2012404488cf081200d446b80650d6e2e2c682888309060c4c1d482310d9a334c3db876719ca17dc309803d14fe20844a5843701a2000402484090112235c46c8035119e01943b387b7104210dc25d88830bee252c3fa803d14fe184c35b8b8b1a0a120c18983a904621b34669880919ca050405a88d7062605041f885f71106120c3b3868713821b044c3899b0926042c313862b067a1c142c8859b05720af4183842d0ce605fc508821106a201340aa40b595ee02d4106863115a20dec3478123109e0302068c8cd15ea1a1c4e084930c620dcc05a40c19146067a05acb4714d20f445a884211032029c6168c9516ba176454084a70d12288452a80fb0c7e17ec24084ad0a8204a454a84db048d02264678409006a17dc41080e880e309641d8815d0d22240a024c8cf1486232c01a87670f6e12d43e78918807b1d9c3db84b50f9e246201ac821119e290c17a8a6908422364080803d168e206405388d70d9a334c5c58409192a)))) (q (q (ReplayFast.packedGroup 6 0x1b6c20685f700361b5c37e8aed087e1eaa01ac83113d204ec399401b8db623640238099119a17dc206801b0ee20c7c01f88d70171006e17a8099119a103405285f711b208440238815052a19b4672805d18d2030c18582430096029c440801b063a049a00dc167119a080405282f504220a5446c83c300aa006c2fb840d089231a4672866d0186012c0538035119a23641e18725062627c411c80a311c2159c1eb8133135900d6668830b07fa100401a83e101622bdc63482f517161b6c1a68cf5168e0272058c189126e19bc0c6819105fa045a053caf705ea2e2c36d88d719a61b345a3809c80d31c8438687ae807f10342048771078602944f88709007e01a4075881705521f2c376403f814a03b401f827504ca1bb204cc0990812103402b4099808e015446c83c3014a08440b385f70892090c20680b11046040c46b812d0132029c4408321056902c6206804711b210242fb80b1063a0c7c2158775005202ec1ac8431139102c605880a50422011c46c84490786231c059872f13e209e405140b3808e0294108844911b20f0c46386cd0db60bd4061840919ca01746348b8b19a62d1c04e8af513e209e405140b191ae1b6c20685f70ebe0332053c8d9078604b404c8936814700fc398409d9832184c64a8b5d05d231dc2088559092e029c2ec8a810b82027453c8008813b02dc04e8a18808f011c17a840d0cda015a034c0b90f0a1cb40bc404791b20f0c02e80a50422059c17a8047119a19b414a804b00d2090409b83e9011e228c028815300360e7c08886eb12bd01a60238af708222d74309855905ea19b41748c77185a339402e8c690db62e2c60c846301aa125c3eb856d051629e45408b470119012e4668201014a059c04d82ff02d225a440489bb008a02044fa832d03d2153a023c8d90bee0174052816705ea012c120840100ee011c0b488a313920cb41fe81fb016604640ff864f00d212c2025c8d90bee10340258313063e235c3bb87750a29011e04788d9026e090436d85f707860294108816705ea011c2fb8201014607fc101808f11b20fa409b8401014a084418983bd0dde24dc067824506de193417e830501e2276c43287510d49028e07088d6808f067c204840d11460d6402883fb0312178402388d9078601440478313118e2b0c375895e808f235c2a6884d0ebe03241cf831f0146054c3bb80470161032637e88d907d204dc1e181670dde24dc08882450132257c22f84c90176196c3ff88610b8a1c72058c8610b59012e204840d0db617dc06d8167014a012c10888d900ba02c4204840d0786231c1d480c90741036e46b875f0dfa02fa066c8810199034e50c8130819b292c23c851481931c2417f827104da27d439886bf0e65012e204840d0db617dc37e80c905ea017420486db11b233946348b8b0d9a012a064c8d70ebe02fe5768514809731dc1748463185a30643098b5d0eda156424b87d714f21bf464a8b47014e176454084bd039a130c26a802f19a621343dd8665009502ee37e84c908860cba058c409192a0ff4200861316ba1b6c46c85f705d231dc6168ce518d20bd45c5868f040207940ff8af5054e2d1c2088639014e176454080d114f202340b48809065a0594091806911ae3344440820509e612bc3278a910c1600bc26181cd059a286404ec0d510bd01a617f88d90786231c1d48231062e193419b8339060a0b8407e80691439023664a8c2d1832118c06a891d10be11a4016405d8db601743b38883081a22ec2fb408991e60332039c85b06b211740f4813e80bb0174466840d08121b6c4418767014a08442fb87f312960fc43db8767001a10fc03084bb1541018637e874b0f5e2b34187895280bb1b6c44182f50cda029410885f70ece103445d88d90786252c1f88903063a120c3db800d097612d427184e5097e260439985cb11ae198c4cd89b10e120aa44a9403591b20f0c1fe8401014a090c1b483790d7a099a013c7b50b6d000601a8405081a0004467840915a6179c3b880270d5a1e2c00a4007985a051c3e3886f01b6001a025c8cf110217dc2324007895e001a017c7070caa00ba016c2e918ee0cd40e684c309aa298c025402b985a29540aa400d8f6e1d9c21b4009895e01ca003c7f900b900064678a43000e00044678009119a00d436b843f001a0194097802b065d003646780090e5e235a003c8cf148600d40038009119a0034467800900562332006c43f0a49001e00388cf00122334097802c800f000400688cf006a2a740c98009000e059c46b83a9119a0f0c18983a1104201843f585e7087e2a7441080350002064c46b8313075217dc44d80290f56252c14884790c0e1f641a24061919e00d454e889b0012233443b87770eea1e5a003c00d0002233c01a8a9d011210240c988d7046232540038c6905d229a42108b47014e002457a83d11532233458586ab0dae10fc243845b00522e2c540816108fa0734261808d19a631dc5348421168e029c57a83d1018229e42578b0b08b6233435581610002235c1d48a7f11962a7446785f70c2600d444d86870d9a0c4c32a80f712de13440808645128231ec0a380f90afa12b44db80610dfe02745ae825f023a16c2046c12f00560cba044c4090dd501ce3fc81cd00bb03dc261817712dd001e54e88cf006a00244668883017e001a025cc7b1282) (q (ReplayFast.packedGroup 6 0x5442568b4711b22d7400d8b0b04f2033457b8a03007d006618588d90032287c1eb88d906260c2c12183c10dc601fc49f406f80362e2c0358a7f017a184c5ae806f14322d1c42f406f800600c446c88d708020c4c0ae83c1140e090c2b286cd07fa334c60c801b1616184c5ae800b092e01ac53f8129017a0a2c54085c1008e02942028ce50bee0ba44108c95001203e4634820713960fc406e836d01ee084a035c6fd10421afa023c6eb119500c62fb800300362c2c3098b5d00160ba463b8821183232542b0889b080a064c02e88d719a631a4023806b0d36201c1fb85b503b6086c57b864f08222a44244853b082a0a2c22a806f104201ac1fb8003113617dc02385b50c9e2a44202819311ae166405283ab07fa05741008319102a020c18588150326235c18c85f7113616d43278a910b320fdc26080a507560574100850b0fee07d40f782a704a22564536809500ea2ba40184083880207d40f782a704a223fc0788a6d0d1601d401880ef10960d0a037cc2d0ee61f5c3f18a790daa12bc25e81cd0986010c4a08c7b14c623042e78b470f3101ae202819311ae17dc410805d18d2334c00d8b0b0c262d7400582e918ee306464a8b8b092e01bc60c801b1616184c5ae800b1716125c02380a50bee2084202805d18d2064c66988d711361584001815d05d232541858083008e17dc28586fd00d5020e53f80bd02520a2c54085c101ea020c0ed864b035e25cc04882a5168e256442f88311432002467183c1140e0c4c13b872d0e61020e2fb801b0ac2226c02380a5061603d41748821080a01746348c191616184c5ae800b092e29fc09480bd05162a042e080030326334c46b815d192a27a40418b5d168e217a041ca190012338c1e08a0706260a0c13c872d0e6203b4041406f985a0264231876d10b61f5c53f806f14f204a414584af150212f40e684c30086250463d8a63118228645a3885e8107244404181c481eb2a4432c8952808f208446586fd0d7d000e46684870e5e306400d8b0b0c262d740058af508222334355853b082a0a2c22a8b8b150217041fe8401153a17dc1748821192a235c669800319a6235c60c801b1616184c5ae800b15ea104446686ab0a761054145845517162a042e08a9d0bee0ba463b8821192a011c02e8a7f18d2280c0568a79143212bc05b81cd0986010c4a08c7b02a212b45a387988007236467286cd0626000c585861316ba002c57a8411119a1aac29d84150516115454085c101ea28645a3885e8007232c53f80a5015a2864135800901c231a418582430f6a272c1f880dd108224fc1ba81050ac602440428555049e000c02786f70dfa0df435140f9983209ac67288d911960ba44108c9511ae334c366831300120384634830b0782090c4e589530aca0fc406e836d049e013c17940f7819e0bf414040e1983230b423180e081eb23643668ce505d232540048c690dfa0272070c8c101a1037646c83c1082d036e23180d081ab236467280170d9a034461688c081a331dc19a80f500c2130c0e6864118ce2992037cb0b017a14ec0378a7e81930dd42aa8384817331dc1748a5a81672c2c4668af50d561dcc3cc40b182da05ac0d640ad817a2c2c4668af50d56280c3f140a7910a130c030c4af005d006e030801b0ae1018620488d70db617dc00d88d511061d9c206894b00ba0fc43da87670dfa02b4030809d11bd006e204801b0dd6232a008c011017501363b8804c801331dc53c80b70011028e35183f1147902763b38a7080e7017430282ae808f17dc36b80468087046c3228ce30d9a010a02ec767140901561f58593042900d60c98395006900fe4158798806b334c017401b85ea19b4206801b0ee21f2437e88168037006c36d8073007e0bd401a88cd0dfa029410882950402006c0b387250562159c02a805c80e7235c0c9405d930a023c0d2885b119a08040dc81c1152201cc3ac8935117e08ec17b40558db6006c17a803f119a10340b380a5040217dc39282b10ace1bf401a808f04220a540d2866d038201cc57682c280a323dc57685ec806b006c36d819319a62d7401f8af70822184c2ac805505d231dc17a866d192a01746348b8b0dfa03542b6828b1502034453c84af00a21ddc04c809d0a4a00d426181cd09fa11f201ac0550dfa006c36d819319a6235c42d80a5042200d41cc89530b520c3c0178a6713d900d602a86fd02ce00fc00d86db0326235c1588cd3119a02941088035005e338c05188130ea205c204ec6db0036015404c86fd00a200fc466819311ae0eac0b382b102de226c20680a5040217dc1088aa50a92278c43e8a8f117e140c40d8399010a1be4187871708c2236c34985388133226c42d81cb0bf21e52028c03f119a006c36d819311ae0eac0b382b10402226c17a83fd0802103405285f704220a54336805d04160f6c02888170552142c4a94051917e141411789ab0c3607a41c6838706b2014404c82f280ab029417a8211007e233414a83c700aa2054224830b013a023c4518959083204aa04ec30b014a0844224803f119a20541e382f50cda080457b801b00ba31a40b38b8b0db6064c46b8cd30e4a0ac418c83ab006a159c1a48237168e040c04e8ce306c2207204cc40d113617dc161894b099a123c30b89ea808f110c023404b8dfa10fc57687aa808f1d1c3d5403f8812) (ReplayFast.packedGroup 6 0x235c1d486cd19a6025c00d8b0b14fe04a42ec8a810d1217dc3098b5d18ee30b405e88d50ece220c6338c95168e217c50c847d14aa03a4257800b0bee235444187671136252a005cce501b600bc3e384c3095a221400580b30362217415080d88073208446c88d5004900de46580a5060e031c3b5403380da0032012c5f7080a017200cc053001d005e35a80e30e81002e0e984831351000e00580030d6e2352005c003001615c446b400b80062354202876700161ed44108019002e017425586030c0a01cc01288cb015e1da4106876b018e067a00cc00b1042000c46a87b5080a1d9c37e874b1196083401c804f11b210046728c6718ee118c6168c1917161db400d8b0b0032188c24b87d714fe02f45a38a99150212f4074843711063254023800b00720fa400188d5080a1d9c3da88210dfa1ebc187874b1196083404780f3015e21944c7876b0f9a31dc64a83cf0066221426180090da601640f6884d0a4200dc3a188dc808f233457b820102ba1dcc16383fd1206012466980090faa011a027c003080a208446a87670dfa1bec02e860300a1002e00580030ae2235a005c821000610142fb88d50ece220c3f986fd0f6a10dc0248cd318322e2c00d8b0b0c262d7400584970032176454085c1013a29fc02e88d90d9a33944e583f1063a00e463b8c67192a016c4108003080a17dc46a876711061fcc37e87b5086e012460c8b8b00362c2c3098b5d0016125c00c85d91502170404e8a7f017a01744e583f1063a00e46338c95009e28645a3885e80b723340568a19016e09ac07480e10012037426180c91109013e0ae820119a623643668ce518ee306405b826b01d20384004824301ba130c20083fd0dc6221406482ee809323543da81f70ebe1f9c0e384b88073000c46a8821006100d607680eb159d000e4108057000500c63e486fd0f6a1d843d740039042006c00180770062013c46b803503f217fc1fe805f0dfa216c56f80491196083403582010756057403f83890dae1fac2ae860f0b0a048c02d803902ea1a2c11581e906860f741e98139018a159c087813f061a01ba03fc03500fe161c28f407f904200d437e802912b501be23082f280d71bf446686d70f7613040d084248093216c37e84cf08be15a41bf84c91366060c38a8458806b013c66988d70062000c1748c771042306464a801b16162e2c03588cb14fe0294106808f017a04a40788163092e01bc61684630fae2a741fe8b4715322a0448e80e5095e01fc14a84ab0802017463484bd039a130c021894118f6298c460808315ee280c0b081c103722b2456388a900922a442b3803507ba07641fc40838dae012a03fcc9505d231dc2318c1902c6125c61687d702522a64540891d01ca12bc37e88cd15ea1aac36b8a0302c2230419a81cd0986010c4a08c7b14c631a43b386fb00a101be03580031196023c10680a5009e235c04988ff0632228c063819e80d7208437e86be802b12d42f686ad0f76005423c86870896027a027c031080a064a018c8d9009e01bc001801b00d629fc05e88cb153a2c2c01880190dfa3394410857311ae0c4c396808f041a02943b686230dfa118c61683e905d231dc60c8c9517160a5424b8b4703721f5c54c8a911502247407280090986073425e8c690f6a1d9c3d7898f021a1cc2037c6fd0ae60ba463b803108c630b460c800311b21db400d8b0b0032188c5c584970fae01ac53f80bd11962d1c54c8a81123a039454e8821009e0834052829509561d7c04783e919ca32540dc8a91019a2bdc3b9806f168e058456384890f3a1394043406f918200b407f8c6880d71bf441086be809f006c4668c951832000c0188c2d08c62a74355876d15e22c2c57a87730032008431184550fae1cbc46b8cd3008e1bf42b9404797162a045a3891d02c20352018c00311b2208406188cb0dfa1afa001c6fd0ae6101441080470006118c6168c1900362c2c3098b5d001600642ec84550fae00c467282e918ee32545c58a81123a039407f8c69005a230450c804f1716184c60c8003185a118c202803119ca0ba463b801b16162d7400580190bb211543eb8a81123a0394410804701fe31a42fb875f00222bdc5a3808c809f29fc05e8b4710bd011e37e80470ae62e2a023c00308c630b460c801b1616184c5ae800b0032176422a87d7080a00c467288d905d231dc64a80470006118c6168c1900362c2c3098b5d0016125c3eb803111b2235c3668cd30dfa10146728821192a027453f80bd02520a2c540891d01c228645a3885e808f2a0463484bd14f200fe0e684c30011006657081288013235c66986cd00c1000e00186fd0ae5000e023830b0006205401888d90486101467285f700362c2c3098b5d00160ba44108c19192a2e2c24b806b14fe02f4094828b15021704037801919a200fc03f8c69009e002450c8b4710bd013e18580a511b217dc1c1860b01da013c32586f7014224444e48091014625ca03fc5f70ece272c0a583f10ca2124400a403f810a2bac50f401980362e2c0358a7f017a184c5ae801914322d1c42f4019800600c446c83c1008e20842fb806f00320ba460c801b1616184c5ae800b1716125c0358a7f025202f41458a810b8231dc202815d0dfa1eec2dc803f0ece243c4c0403f98d229e4503875f19ca325405b81cd0986135408d894118f6))) (q (ReplayFast.packedGroup 6 0x232c4fa8019000e1a440c9804d0b16003446c83f101161d12006c193043a053a003c8d704620b0426e812102f6065406283ff05250016410800d18d2000c1d8800b1716001405280a909a602ac465845f00260294465845f0156134c054882100060ec400b89c9001e208454e80a9015602944658a7d000e1534440801b0f9e134c00187090a2213241c485bd0af61b742d1859f1196117c2fb86a701ae17543148466801f198c1e2800e802f0294465845f1042236442d81830dae02ea009c01300060ec402288cb0e1214440ab88d71102009a009c0131392198c1e2800e80270294465845f09a6000c46c885b001d00163758004801f1f3c385837e800f272400183b1008a0bfc46b800f00062d1c46b801b0e120974178800719ca00a2007c033078a198a003c6d708be216c0c180ba800b0014003800f11962e2c005800d18d2208454e801319ca0074410848509560f9c001800b05fe080402289f50026220454e815d076201340de8809006a008c092809b045a005c1a482730eee08ec08a831f06c5007600d8b0b14fe04a405e800305fe080402288cb13ea220461683b1012e32545ae85d90c2617dc0268a8118ee1a241748a79024a2bdc33c8a0308c6048c5a3885f1432295401687c7095a1e64244847f10f5005e1ac80230ffe0d241f284950d89004e54e8192801f1af4003800511962a7441080030bee1d7c0c9800b05fe080402289f5073e0e7438483fd080200340ae83b104da09bc0078709017d003e04d81730cf200f403a808107121eec02888f702b602d4555898506f204e408b82c5019e0d2409e83110335001e46c8a9d032600161fe8401153a2084006815d0006011400582ff1716235c002800f000a1f3c00d845f11ae057400183b1008a080400582ff10b600cc130825d12421b8400388a300ee0a542888251035e29440ab400f91b233940078003168e235c634801b0e12098412e801314fa00a403b82f0801f281c1e28032800f216c2fb86a700490016001800b11ae08c41fe8401153a20840068c6902ba0ec4022820105fe2e2c00d88cb14fe001418980d9168e004c50382c1078a1bf43a8800711ae0c4c1a5835706b60cfc1ee860d0196259415d82b70eb1001e6728029090a232c10681bf038206f408686b50e7e0914230836306f21c62002ca7f0006002c17f8201008a232c4fa88d704622a74410800d02ba0ec45c580051196000c130825d006a2e2c00d8b0b14fe04a405e800300160e7c5a38a991502030413088d910b60bfc1008045119627d446b8a9d10420034634815d076232545ae86130bee04bc44d885f143211f400e81af052a00c404d817302ae14440f4807b00ce039c504400585821bf43a88005041a12140d281a711b2216c00181bf0382005c16b824508c2003c4c8821d03d20892002cc2d0006025c23187d719c6236400d8b0b025202f446b8cd318d232545ae85d90c2617dc44d8a8105d22d1c42f8a1914aa11f406f80050bee1b5c025400595ee026c0b98a0300c620c41a4800700c2001425684c30f32073424685e280532c2c09480bd15322a040608c2d192a2d74309885f1432295423e896502be00fa009c3b111ae08c406c831305fe080402289f502ba1c24130825d007a0e240098a9f0682055c08f881d07ba0de40bd80630336032c21f82bb00520c1c188403d84c20bfc4fa851100f6032c07681e9141100d645184848063235c11886d70062144454f880f087e00a2018c35d1111009e34f84ed09d6042c52587f0804b226c2b088290f4a00f40b9401d99a6235c46c8ce31136158441482e903b614a42c0806109861b7c0e6400d801a101441080fe801b00344108038801b000c00588d704621d9c0ae83b1008a080417f88cb014a27d4410802511b20c4c0a680270006235c41082ff008a0804052848304621d9c0ae83b1003600c446b8313029a0bfc02289f509060ec4130825d001a01040658687003a00d44cd881d057212ac4bd4031940e0b043da83cf0dfa0f143a887af0b9a1f3446b8313110617dc4e086471296169431385df079618ac2e983750b2a124a013c17302ae009c50382c10f6a1bf401883c504461d4408986bb0f5d00e637e809c80670b0437e87511365009e46b8313029a0bfc02289f50ece1c2400685110082259440b801d061e01e2006c8d704620ec403d82bf141a1442005c6fd001623543b385f28017000c00588d5006600340134033919a00cc46b8767110617dc03840338006019446c88210049009e33f88d4801b000c00588d700ca236446a8767110617dc44d894a801723540058821004d002e01c801b161629fc09480bd1196029446a87671106319c5c58003192a31dc005820d168e2a640608a810066233457b8201008a0ec40ae8405052a280c0b98679104210041fe84ab032e048c012890314f23394023847d110a130c004875f0fce23dc0064047968e23543b3888302c2225445487b7090607841bd4033880a232c005820d11aa1d9c410892506ce00cc006827b04a615ac01b82c6805f3394004400b8ae2000c00588cd080a0574100809b012e2e2c00d8b0b14fe04a42ec8a810d12184c5ae8c77007202f463388d5192a235c66986cd168e217c50c847d01d2208420083fd004a0bbc67280a68017002c46a867e801710145c580390006) (q (ReplayFast.packedGroup 5 0x110c4cf4007880a0014466800711b217dc36b88210095001e2028005119a001c46b88210249001e00180971716006c00288cd0d562c2c57a84110a7610540038a7f1406008454086890bee184c00e800b05d231dc616800d00060ea400483130cc60edc00583fd0462001c4658809002a083400c800f000a23344108124801f003c0a481ff01de050c009876b08c20c3c00f400d96ba02b450c8a5502aa00344108124801b2d1c3cc84ad028a20840064007800e001446688d70bee20843af8010800f006c00288cd0f4a1a9c22f85f70c2600740048b0b15ea1044355853b082a002c5c58003012e32541d483130cc60f1434a855b000e006c22f86a7000a233400183a900120c4c33183c50d2a158c00587cf003e202417f801507d201dc4518635065a24cc091801708d5001e5ae85d915021a2400388cd0bee20843af8010800f001c41087cf064615ac04487050045001e1748c7718d229e45a3800710be034a011c27d1049007e1d4823105fe00ec13986fd0ea208d200ec82100ad006604780f0802b01dc404893080132084004400f91ae2b2c19883be801300144668015001217dc202875f00210026492870912ca235c00a801b000a23343d288d906263394001800b080a0974130893916162bd420886ab0a76105417f8b8b192a31dc174800f114601dc1f48511026a24cc5a3812315320304540801714fa280c18487550056002426181cd08fa00e46344017914617dc1068013011e0744347864f00aa119a007c01b119a000c5858af508221aac29d8415012e2d742ec8a810d1223343d28613185a2c2c57a84110d5614ec5a3885f143229540074015880a00540028125119900560018b8b000a232c12e800b002e24c400c807b00060bfc2fb80150ee222741f58872802b01dc00a4017873e101400580031716001449c87090bee007434781e5003e1dc43c287c90bde08540918016803f23340018709002a1d9428883890f3600da00ec40500062e2c00288cb04ba0984384801312ca005200cc25d0161005e034871f0ccd005600d8a7f16ba000c04b86890bee184c46686ab16162bd4208853b082a280c0108a81185a02b450c8a55001e1b5c0254013914617d2007c46319a6235c6168c9511b2339436680d10f8e12b45a380b2801b334c64a84af11ae073426180430172051c634805d000f00bc46c40058016208454e840107fa00140078003076202a405580a51196001c12c800c801f1bac0074007800609640ae83b1008a080417f88d7000e08c4405801f00fa159c45382c9071200540ab400f8006001412c83fd08022a74410815d07620114100800b05fe) (ReplayFast.packedGroup 2 0x46780030002290a001c00311a617fc00188d311662b9c46940038812000c37e85728007101400288cd00061b5c2fb88210095000e001800711b2019446b80050e5d001e0038005119a002c00d8003014a232c22f87cf0f4a134c35388d9101208841c48a2f1042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000800a000008080002000000008000800008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000800a000008080002000000008000800008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a000008080002000000008000800008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 107, 123, 157, 175, 183, 205, 207, 219, 234, 243] 0x804000800a000008080002000000008000800008000000010000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1b61742d84b) (leaf 0x120810))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1de39c678af)) (.fork (leaf 0x1aa2744c895) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc35867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ca1d432825) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1c22844e891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x12622c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da374688cd)) (.fork (leaf 0xbe16c2781f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21d432835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb613425843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1622b448831) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba354698c5)) (.fork (leaf 0x1d21e434865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22a453889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d239c728c9)) (.fork (leaf 0x19e2444788b) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb8d6a236)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1742d855) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1f63dc798e3)) (.fork (leaf 0x13e2744d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f636c6585b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x103e00260))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x720dc1a833)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023e460881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19623c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb0d5a2b2)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be3446788f)) (.fork (leaf 0xe61ac32863) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e2844f81f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1dc33857) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2d452895) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ee3646b857)) (.fork (leaf 0xe21b435865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762bc5588b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a224447889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11e80c)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b232463889)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x121892))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13225c4a889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b23544c859)) (.fork (leaf 0x1021c437831) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xde19c17827)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c234467891)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15629451883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da39452865)) (.fork (leaf 0x19224444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1a233c668cb)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x10aa13) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21dc39837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xda1ac32863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3544a855)) (.fork (leaf 0xd618c2582b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x18620c21803)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23a473869)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xbdd742e6)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b633c6588b)) (.fork (leaf 0xba1542681d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e638c69873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21d439835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb212422809) (leaf 0xba15426845)) (.fork (leaf 0x1622bc56831) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21a433865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x5602c)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15a2744888d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba15422815) (leaf 0xb4d62234)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de33c6584f)) (.fork (leaf 0xd619c31823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4e891) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce39471863)) (.fork (leaf 0x102a03) (leaf 0x13583a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722d44c839) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1b43582d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16625449883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11f80e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1b616c2581b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x114a27)) (.fork (leaf 0x13e2644b893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1bc3582f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xca15422843) (leaf 0xda19416825)) (.fork (leaf 0x17e2c45782f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e2344678cd)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x128820))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023f47a8bd)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d2394628a5)) (.fork (leaf 0x18624c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1f62ec5589b) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3746684d)) (.fork (leaf 0xbe15c2781f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba3344e85d)) (.fork (leaf 0xea1942a835) (leaf 0x133836))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b23544a855)) (.fork (leaf 0xde1b43584b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722c454889) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19e27c4788b) (leaf 0x125643484))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xbbd702de)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19e3346584b)) (.fork (leaf 0xfa1742d81d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1762744d893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23746d89d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105603262))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622bc568a9) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e635469853)) (.fork (leaf 0x1ce1bc33847) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2444688b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb2d5e2ba)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c4784f)) (.fork (leaf 0xe619431843) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x112a23)) (.fork (leaf 0x17e27c4781f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ee1dc33857) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822e45a899) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ee37c6b857)) (.fork (leaf 0xda1ac3284d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xba1540e815)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16228448889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc357f2fc)) (leaf 0x19a31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d232462889)) (.fork (leaf 0xc21742d855) (leaf 0xced96242))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1b22644a889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c6985b)) (.fork (leaf 0x1e61d439863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae354698c3)) (.fork (leaf 0xd219c23827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc60881)) (.fork (leaf 0x1c62cc51883) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x1378be))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc6d8d3)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be344678c7)) (.fork (leaf 0xd619c32863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4b81f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xee1cc33857) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023e440879)) (.fork (leaf 0x16a2cc52895) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235c69857)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x19222424809)) (.fork (leaf 0x1762b4558a3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d239464869)) (.fork (leaf 0x11518f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xbfd782ee)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1da3346588d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee19c2b847)) (.fork (leaf 0x1622bc48831) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e636c69893)) (.fork (leaf 0x1d21a433865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x72064)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2744680d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xb6d66234)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ca1d432863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822844e899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639c718c3)) (.fork (leaf 0x2022043f841) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2ec5989b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2744a893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc758723e)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1b617c2d84b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de39c5786f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1f23646b859)) (.fork (leaf 0xde1ac3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2c45788f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a233c668c9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x110a1f)) (.fork (leaf 0x1822844e821) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x18622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ba354668c5)) (.fork (leaf 0x1762cc5589b) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3446688d)) (.fork (leaf 0x1be17c2d81f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422744d88d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1d432835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb215c2a853)) (.fork (leaf 0x1762d4598a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1d21a432829) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x640a813024043084)) (.fork (leaf 0x1722a452889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c72869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb9d6c236)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1742d84d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63dc79873)) (.fork (leaf 0x17627c4e89b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x131832))) (.fork (.fork (leaf 0x101147) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c718c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x138840))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xb1d5c2b6)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1de3446788f)) (.fork (leaf 0xd619431823) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x116a2b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x110619430))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21b43582d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xde13c1780f)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16224446889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc2d7e23c)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a232462889)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1422644a889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63746d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x620bc1682b)) (.fork (leaf 0x15e29c4782f) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233464851)) (.fork (leaf 0xde1a433827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x15629c51883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ca31452865)) (.fork (leaf 0x19226444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ea3cc6a8d3)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021842c821) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc39857) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde1ac33863)) (.fork (leaf 0x1722d459895) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1322240c809)) (.fork (leaf 0x15e2b45588b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c54869)) (.fork (leaf 0x11218f) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x11d88a)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19a32c6288d)) (.fork (leaf 0xc217c2d84f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17627c4d893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba36c6685d)) (.fork (leaf 0xea1cc32855) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1942a845)) (.fork (leaf 0x1822c457891) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e635c69853)) (.fork (leaf 0xd219c32849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x5b036)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2b44888d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xb5d64234)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de33c4784f)) (.fork (leaf 0xe61ac31823) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b43282d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa611421803) (leaf 0xee15c1b817)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x13a2644a893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc658523e)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19231c62889)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b235464859)) (.fork (leaf 0xde19c2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15424845) (leaf 0xea1941a825)) (.fork (leaf 0x17e2bc5588f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233c66851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1141a1) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239452865)) (.fork (leaf 0x13224444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1de39c678c7)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12589a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ea1d432835) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1b23542c855)) (.fork (leaf 0x1e62d4598a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea35462855)) (.fork (leaf 0xda1ac2582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12620c09803)) (.fork (leaf 0x1d22e454889) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x126645274))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xbcd722e2)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 3 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b63346588b)) (.fork (leaf 0xc21742a84d) (leaf 0x123816))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63cc71873)) (.fork (leaf 0x1762744d88b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d439865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622bc56891) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce19c23827) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2744688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11a804)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e32c6384f)) (.fork (leaf 0xe61ac33863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e434839) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722d454839) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1da1b435865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xea1541a815)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3946686d)) (.fork (leaf 0x1a22c448889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc4581300)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d234464889)) (.fork (leaf 0xc21742d81d) (leaf 0x122814))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b22844c889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f636c6985b)) (.fork (leaf 0x1e61cc31853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1622b41882d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1a433827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023f460881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15623445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ea3cc728e3)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c6384f)) (.fork (leaf 0xce19431843) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4781f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xee1cc2b837) (leaf 0x134838))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be3646b897)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762b45582b) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x14224447889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc0d7a2f2)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba344668c5)) (.fork (leaf 0xbe16c2b81f) (leaf 0x124818))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c23746689d)) (.fork (leaf 0x1ea1d439835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822c456891) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1111d3)) (.fork (leaf 0xf21a432849) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x79072)) (.fork (leaf 0x1622a453889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2b44680d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb7d68236)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ca1d436865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422744c821) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ce38c51863)) (.fork (leaf 0x20220438841) (leaf 0x114621440))) (.fork (.fork (leaf 0xae15429813) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17e2ec5583b) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c23646b859)) (.fork (leaf 0xe21bc3584f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xc7d8830e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1b61742d81b) (leaf 0x120890))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc5388f) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ca19422825) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x10f1fb)) (.fork (leaf 0x14227448821) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3a472865)) (.fork (leaf 0x14622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1422744d895) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1d432855) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c456831) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1aa34c62895)) (.fork (leaf 0x1d21a432849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2402803004003004)) (.fork (leaf 0x1622a452889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x19e27c4888f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb956b236)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e334658c3)) (.fork (leaf 0xba16c2a81d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f63dc798d3)) (.fork (leaf 0x13e2744d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635469893)) (.fork (leaf 0xce18c23827) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023c470881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15626c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xb155b2b4)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1be3446784f)) (.fork (leaf 0xd619431843) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1be2844f81f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1dc33837) (leaf 0x110619268))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1da3345688d)) (.fork (leaf 0x16a2944a835) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c69857)) (.fork (leaf 0xe21b43584d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762bc5582b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14224446889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11e88c)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d232463889)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1422644b889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021c434851) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xae12423843) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c2344668c9)) (.fork (leaf 0xde1a433847) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023fc778bf)) (.fork (leaf 0x16629451883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea394628a5)) (.fork (leaf 0x15226444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1be36c678cb)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021842e821) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21dc2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62ec59893) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x12222408809)) (.fork (leaf 0x1762bc568ab) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d239c64869)) (.fork (leaf 0x11018f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x11d80a)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba334658c5)) (.fork (leaf 0xc217c2d857) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e634c59873)) (.fork (leaf 0x1762744d81b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1d439855) (leaf 0x107607262))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda19426845)) (.fork (leaf 0x1622bc54831) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635c69893)) (.fork (leaf 0xf21a433865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x5702e)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2744888d) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb5563234)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de37c6788f)) (.fork (leaf 0xe61ac31843) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1822844f89d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021f43683d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3345686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11f88e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce33c63847)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae2644b893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x15a29416825)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c66891)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1101a1) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239462865)) (.fork (leaf 0x18628c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1be35c678c7)) (.fork (leaf 0x1762ac4d83b) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1da3344684d)) (.fork (leaf 0xfe17c2b81f) (leaf 0x12581a))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ea1d432855) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762d459833) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3544a855)) (.fork (leaf 0xda1ac3184b) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11620c05803)) (.fork (leaf 0x1d22c454889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a473869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xbc5712e0)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b62744d893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1722d41c835)) (.fork (leaf 0x1822c4578ad) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x85)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x15a2744688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb355f2bc)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19e32c6388f)) (.fork (leaf 0xe619431823) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be35c4b857)) (.fork (leaf 0xda1ac3282d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x13a2540e815)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da394668ad)) (.fork (leaf 0x1a228448889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc3d802fe)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b234464889)) (.fork (leaf 0xc21742d84d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f63d479873)) (.fork (leaf 0x1722844c889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e61dc39863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1a433847) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023f470881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1d239c728e3)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c6388f)) (.fork (leaf 0xe619c32863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6789f)) (.fork (leaf 0xee1cc33837) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023f44087d)) (.fork (leaf 0x1722d452895) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762b45588b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1d239454869)) (.fork (leaf 0x12223c46889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc05792f0)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe17c2d857) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23746a89d)) (.fork (leaf 0xea1cc2a835) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba16c2684b)) (.fork (leaf 0x1622b454831) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x1d21c434865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x7506a)) (.fork (leaf 0x15229c52889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2744680d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11b806)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xca18c22825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1c22844e899) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x2022043e841) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1622bc568ab)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c23646b899)) (.fork (leaf 0xe21bc35867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23bc678af)) (.fork (leaf 0x1aa2744a893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xc758730c)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1b616c2984b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de33c5786f)) (.fork (leaf 0x10f195) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc3584f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7a0d416825)) (.fork (leaf 0x1de2fc588af) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c2344678cd)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1c22844e821) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14624c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1da394668c5)) (.fork (leaf 0x1762cc4d83b) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da374668c5)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1d42a835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba16c2a853)) (.fork (leaf 0x1762d459893) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3646a855)) (.fork (leaf 0xde1b435863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22a452889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xba56d236)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19e3346588b)) (.fork (leaf 0xba16c2681d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e635469893)) (.fork (leaf 0x1ce19c31827) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x20238460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1d239c718a7)) (.fork (leaf 0x13a2444688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb255d2b8)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1de3446784f)) (.fork (leaf 0x1c61ac32863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023846f8a1)) (.fork (leaf 0xee19c2b837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ee35c69857)) (.fork (leaf 0xfa1b435865) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7a0d40e815)) (.fork (leaf 0x10f1ab) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a224446889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc357f23c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b232462889)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xce595242))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722644a889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2fc5788f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1a233448851)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c62ac51883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1922a444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ee3cc6b8d3)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17e2844f897) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023c440871)) (.fork (leaf 0x17a2d4598a5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x15222414809)) (.fork (leaf 0x15e2b45582b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x11318f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbf57723a)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1da374668cb)) (.fork (leaf 0xc217c2d81f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b627c4d893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fa3746d89d)) (.fork (leaf 0xea1cc32835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbe15c27847)) (.fork (leaf 0x1e22c457891) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c698c3)) (.fork (leaf 0xd219c32829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x5d03a)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb6565234)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xea19431845) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4e821) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639471863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2ec598ab) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1942682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10f1ed)) (.fork (leaf 0x1aa2644a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc6d8623e)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 6 4 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a232463889)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x121812))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc2782f) (leaf 0x130830))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2ac4782f) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c2344678c9)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14e29451883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15224444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ee39c6b8c7)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe17c2781f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf21dc39857) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x20238440861)) (.fork (leaf 0x1e62d459893) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1aa3144a855)) (.fork (leaf 0xde1ac3184b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x14620c11803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xbd5732e4)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1742a84d) (leaf 0x123896))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b62744d88b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21d439855) (leaf 0x106605262))) (.fork (.fork (leaf 0xa212422809) (leaf 0x20230440841)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635c69893)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x87)) (.fork (leaf 0x1ca2b452825) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb4561234)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de33c6588f)) (.fork (leaf 0xd619c31843) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4e899) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f22e45a899) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2b45582d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3945686d)) (.fork (leaf 0x340580a012223846010) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc4d82302)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d236464889)) (.fork (leaf 0xba16c2a84d) (leaf 0x122894))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b22e44c889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61cc31833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023e470881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ee3cc738e3)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de37c688cf)) (.fork (leaf 0xce19431823) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xda17426845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ea2f45a835) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xda1341680d)) (.fork (leaf 0x1762bc558a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1101e9)) (.fork (leaf 0x16224447889) (leaf 0x13c848))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc157b2f4)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da344668c5)) (.fork (leaf 0xfe17c2d84f) (leaf 0x124898))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21d432855) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822c456831) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235469895)) (.fork (leaf 0xf21a432829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2102202402803004)) (.fork (leaf 0x1722a453889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15e2444788b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb8569236)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ca1b432845) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822844e891) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x20220430841) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622bc558a7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2744c895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xc8589310)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29c13a44cd96561d92262c55d0a41130e3f889c11335130644c889d06bd12fe29084bd872e0e541ae44bb956a09fc589827a897325dc55c4463870a0e041ae4389868a118a1b9c38b07120d721b8c37106e60d8225bcf7b1f1510ae2158dbe896b10ac6de44b3885636ea258c42b1b7112be2158db6876f0edc66b44a9876e335224ec3b719a5126e1db8cd089330edc66743c98792332224bc3c9198d12561e48cc489270f246614491879233021e5c3cb1955123e1e58ca8891b0f2c653448b87963292244c3cb1945121e0058c9a890b1154623448388aa3112240c455188511fe22a8c4088fb0f4c612441d883a305223dc41d182510a62148c0688af10a460243cd97ee115c1e68be888f3115c5f24477955e1742191caad06450196556806488d7299440489ae88d302a4224810e88cf299451a4465914222a421e840a88c7107c20644618c7a29fc3ce445f87220d7222ec7ef1382208222dcdd11016374a215cdb3000236d21fcc1e3156500c6087803102290fde045808287a3307404b8c1e8797327c1cc8ca0879332f465f816b8d722acc0b58ab4877732b45858cae833b336466d818f831e067455886d715650ede665839f1999038631980e1156d04266458c8916063182083c10718e9002e0058c8518ea053c005845308aa32140848c37188e3164005845507a632140848c8718da31bc6308c55188a116c61a414f98962c04626410998ea30b45798c2e8017117408484551892114c61d842b1856107460d814f07760f241e583d1076e002c7c48f871755002e0058bb8876f0edc5e343d187ee2f421e5c3d117bd0f261e58bee87770eec5ff414f87f23032084c45508a60f4c20e842918ba317c6258c4d188e30dc61c8c2d184e30546038109079a0f245f38be917c62f5c0a78bd482132fdc0848bf088bb115422983d318e231cc630845918b2311c61c845b984a30745758c1e88b331846258afb1899115e22b8bd306ca2f5222bc3c917ad115661e839b187d114e1e9842b18510f4e229845507a60f341e48bf917f62fcc5f38be917c62f5c0a58bd488ab10a46044453883a305a215c42b08520fe4605442b883a3062214cc010006300a20ecc0f06ea30421fcc3bb07a62ff21ddc3cb07762fb21e5c3d107962f721e8c3f707a22f3a1fbc3f707f23e1c7c28ba887f3002c5db43f7876e2f121e9c3bb079a2faa1ddc3cb07762f6a1e5c3d107962f321e8c3d107a63e147c18ba687a7002c5da43d1876e2f0a1e6c3bb07922f621ddc3cb07762f2a1e5c3cb079a3e0c7c08ba4879b002c5d943cb876e2f021e4c3bb17920f241e58f7f1efa2e821e5c00b175d0f261db8bbc87770eec1e48f811efe2e8a1e4c00b17610eee5df83b7955a2eea005caa9175900260048b5d00150ece0048b5b00150ec60048b5900150ebe0048b5700150e860048b4f0015001e0048b2f001500160028ad9000d0e7e0028ad7000d0e6e0028ad5000d000e0028ad3000d00060008ad100050e660008acf00050dd60008acd00050d960008acb00050d8e5578aab15890d865568aa915850d7e5558aaf15810d765548aad157d0d660058aa700110cde0058aa300110cd60058a9f00110cce0058a9d00110cc60058a9b00110cbe54a800a865b2a44005432b951a002a194ca8900150c9e543800a863b29bc005431194da002a187c81f000d0c3640e80068613206c00343079032001a181c817000d0bf640a800685f7204c00342f99022001a17bc80f000d0bd6406800685e71f7400142f18fb2000a177c7d300150bb63e8800a85d71b3400342dd8d96001a165c6c7000d0b0e361800685771afc00342b38d7a001a150c6bb000d0a6634c8002852f1a5c001428f8d2a000a146c693000509ae348800284b71a3c00142098c3e001a101c61d000d078630d800683bf186400341dd8c2e001a0eac615000d06f63098006836f184400341998be2000a0cac5eb000d05ee2f4800682f3179c00341778bc6001a0bac5e1000d05ce2ef800682e31774003416f8bb6001a0b6c5a30005055e2d0800282a7167c00141518b3a000a0a7c59b0005052e2cc80028293001c2cb8004828b001c2ca80048287001c2c98004827f001c2c88004827b001c2c780048277001c2c680048273000c2c58000826f000c2c48000826b000c2c380008267000c2c28000824b000c2c180008243000c2c08000823f00242bf800a821700242be800a81fb00242bd800a81f700242bc800a81f3144400440f586620012068c32d000902fe1958004817b0ca400240bb864e001205cc2fd000102de17d8000816b0bbc00440b382e60012058c16f000902be0b68004815b04ec000409b82720002047c1370001021e09a8000810304cc000407f817e001203ec0bd000901ee05d800480f302e40024077816a001203ac0b1000901ce057800480e302b4002406f80f20002036c077000101ae03a800480d301cc002405380e20012021c06f000900fe0368004806301ac002402f80d20012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xddc208445388222cec20543d389b62cf426942e9883210d420a42df85be0ba43e28ab285bf0b7c55b43cb8bda2af21e4c18d054d0eee1b285a482ab05542a68ab0876f228c44f835e833b044c578811882070fa41f28ac680170eec3f483b70792107465d83cb08fa067400583d308a6115464d8c89193a312c22c8103189a322c3218c1e8207309461c8487189632240818c2c890f311c61a8c4518b631b40838c80833b067462a8487021231a223ec487021211f46368c83001632723f4c19319c90eee67c8cf70fd2339c1dd8ce88fd3107465b84970952123e0c98ce2883b123c3f484811906107423e8c6e8fd332642408c7d18ea325c6458b051911120620e8c6b18d21164214c3cd18a110761e6819d18ad0f3624087e90fea107421487e307991fd61e88c228fd31f4461947e397e2018c5f947df9b4a001c6d347dd9bbe00146f047db9bda20a46f747d99d56113475447d795723c844f68f1e8dbb2ae47a5853d1e9112167b583b31ed9120e7b980091ee911f60ce8c5b090a1f442298c36833b120c0ce83d108f906763e88c34832733640c98cd9033a2adc36e8cda83272ac466d8193157509d613a8ab48fab2acc28287d30a82057c0f881ea8fa72acc0fa80550a7d0a6e6ae829b1abd1f4661680ab185d1f2e6448c8b0d0619f41b1404b8b762aa402547c9811a020a0f3c379060a0f120f1c82d126616b442740af9566078c05781e68f6f16dc49985a28f5f24cc2db882b109d1eb655e88a10e491e862d886fa8f1b1ad4391478b8fda215a3c3c93f12722b223c2c5ff0ec91e0655c830d05fa266a32bc8a70bf617ca311c6570c991886310862306bd1dd63b587690b191dae3b5876f0a211d8655a85670ec21dce55a86cb0ecf02841b04761956a0584366475f957a28d45ca8a3c88bf0e3422f427f84fe2ad23a1c53d157114962928abc8e7f0f5c05f83dc8deb1bd4558418f831e1b7455b453d94a614f455e47378ce20d8a393c21904360d72392ca4f12d628fa390c7af05922ac238fc4e309de2b1a38ecaed04c51c565588183156205340f881c88e1b0a140a68264854b2adc11581a305ae0a92381c16704e9173e10d808280c7173c0318ab28def11d4239835c8dd313942788ac68daf225444b83628da3266455c46cd850a09f2365c27504f602c4364c28706c11b1e33f868115911b164e189bf137a27041b186790cf62b22361ceff138a3c02360c90d12220d8a35fc71d15651af655d84db16821352343c94d12b22b222d3c55d0b4d12e625c866a8d0b1a143438ac88d2b1cfc3a18ac88c1302bc1b0456d917215b22c5cab70db21d443c9458190560d7a157c5f11371046e7a8856b1ea500e655b87ab007100ee3d5879280732adc36986250f82167201bcb0f03d100960128ab4806b14444284025804a046a015cd151a5500a66ae828b1abd009601a803b004e00940218609087a045c01580390b1600a401b8ab1055e16042c4861b0d2a1aa455c46bb8ce61ae633a85f08237010c01380250c1210f408d8ab48d67256c492411b95660b8408d46af956e1b4c3cd46a7957611b4281866a83330664146835e8d3b202450085848d332aec23686978a0a19aa34ac8250c4e2144325866f0a2107760f081dd0c8d0a9e1538ab68d272acc0f68b110a7d1a464d98b8d136d164614785908d1f1b64345c6a30d3519ae2698aba8cc73ccc1d78f34855f1eac3dd82af156e198659382a68cb31a8c1af4645956e0b542c946379cde0fb4738463386f6149230fcaef0225187651c8b83147d186e2078b47081518667228e568c2f3adc1d08eb88c0b3d5430246158fe62ae2309c38f0815184623685208c1302a455a4607956e18c453f87968b4316847af46058b423d722fbc9bf137a2b222f8ca6314be2b222f6c529164a14822f5c307061a2132154cab705522c8c2b742f585ea0bdc42645e994f6298c3e38a968bcf1fd455c42c395621bd416186f285bb0b7455845e593622e7c4da430383be0c0c1b142b385662ac22f1c6210be50b7616e82cb0de1178629d85df843a1492181c303061221322eec7450d35176e29d85248607077c18145d19566142c29f45b98e561cbc56445a7843a14aa2d1c84f172221322d0cf5907623d6a159c2a105661bc22cfc7530ea20d7a2c7c8b30b1d16763ca8b830f35166e44489e510a116663d586250c91165e5a4840c8b2b18ac324457f926615fa2c9cab7045e15ba2c3c9330b0d164612d86f28b1f22c41af41ed83da2aca2c6c88711122b222c5c9491266103a157cab70f760aba2c4cab10de62dec378458792920e0c206430386060d8a2c2c879172221da2c1c7ab067d16064f58ab88aff25241bb84128afb1fcc52789988af70aa455b457996ea1a8c1af857390461f9c427456f854a2ada2b6c8b706bd157e1d8856e8a9b1abc55c433f926618c43244339867e0ce41ae454b956605a428283f889cf0d24273454987321d34350869a8a8b295451b454395661adc38e42af842e0aba2a0c3eb07ce0d8229fc1e7156514e60048a7913fa298c54b45378ece144229ac87b171a21fa296cabd147a2e6451c451392f225ec1af4511911622141b144f7956e08d40d182a489eb299455e44ed88da156c29044eb9296255456444e98abe2ad2273c34306b91386559872716f21c8226fcab50aba) (ReplayFast.packedGroup 6 0x2ac2019c00f001a0d9402e83390065020e1ba80cd011608b4041468f8e66082c3fb45e3956e1b843e086390f21177636f896f07321adc35285dc8bb322cc2fc83750e9e183c2f145d7873225d43a8868e8ba725942ec45719412175a25bca691179114654285d280cf1144033404d8ae201321e6c3cd120d115e1e68c7908ae1f5c6484489879a122425b8c7a8cc7198c36e47dd8fba240a4b8cefb1e1d25a677d8f0c92cf3b4c774495d9da63b9a4abce95096525567368e82929739ac74149439cda3a0249fce6b1d0124ee7228e589273387c719492d9c4238ca493ce211c69245624e8e0a8857360c21549139b0a10aa487cd5b1add24366998d448017002c691490980163482483cc7909110f3648383cd18a5241e6278c6689073d8c24144a99ec2120a24bcf631ecd123e7b08f668197032c685447981963422005c0cb0016343220ec47919e1032e483848f0952125c065841d1971241e23c8cf4920b11e467944839eca120a2d0cf570b411b767a386dc92073d1436e48179e86205a3f4cf41102d198e78e86628fbb3c6c33147d19e321f423eccf170fa112d678984b489673a9c25944b19d4a12c230bcea30c2e1f6475846178c2e3afa24ecdcf0939126e6e6849a892b372c24a47db9b8e124a22dc4af0fb61f746e2845b1ba91f763ee8de28fb71f6c6f8442b9b2a10aa245cd93091511fe6c8847e8fbf363423d44af920212bc3ef8d8b0fd2366a3efc7df1b5124066ba88ff9ac223f66a688fb9a6e23e669487e39a26126667f8491832633aa244cc8f08ad064e3eb8193093212446588c8d0911064e0c98cdc8faf31dc25bcc4f18c50f465f183d0890b2f841e84483896e120c2428f708907120c7bc44b7896e1f5c2428f6e8faf120c7bb46638cc63cc43eb8f268cc7198c79d47d18fa23cbc3eb8f248fa3198c79c44b5896a3cb43eb8f22896b198c79b44b389661f6475a44b38c2e3b0a258c4b10fb23aca258c6171d81127624e84b108b63772258c7dd1bd512763ed8df88937126c24e845b1bb512763ee8de889371f6c6fb4495892a126c22d8dd889371f746f344958fb637d2249c493092a116c6eb44958fba3792249c7db1be510ae21584930fd2368a249c7df1b61122e25a848b0fd23682245c7df1b5d11fe259847f0fd2367a23fc7df1b5911ee258847b0fd2367223dc7df1b5511e623c849d019632d424a44798326338222bc4570936124c2458cb288af064c66f43d188fe1f441e8847b08ae11e43f148f592e22ae2479cf2914063caa365c6cb156912fe55e855d097d173e1ba80a30b9d05061cc819702c605023f0c001105e20143f0478d95661ca43c647a186ea022404145ed956e1f042f64445888a244c208471d95621cb43d0465786ea195a386c285029a1c7438648f181be08ac16b81a305611a2e1cc868a91d70dd405380828e4b0dd42e746cd8e4a2af2363cab502ba1b32362c9bd137e1b1c36243a1874224244b448e986ea022c1be80828bd30dd42f14009801217a23e6c2df0f991176002845c89db13b455e48d187ba2ce41ef47c981ae0dd4052837d04461f22466c3e115e20f6a0e3c64b16d619420e2cab1038a2c1c0e345918b222ac230fc61f022d16762ce8ab681830e6c06045278a4e2af2290c521157914a62948abc8e471c8c55946fb8df62ac2465c0010fc120864cd8ab887630ec45384575800a20821d9c3b30ae91e5e3cb8ab68f271e4c55b453992b214e217fc00105fd17be00185ee91930e844b448c787320502367c39f0d9d230e1ba80828a2b0d9401941e983d22aca1d7c3af0a2907960f28ab28397072c55848c1838a2ac20e0c1c1156122d60e38ab08393072455844db89b62aea26ac4d51575136626c8aba89af135c55d469b87321a6a13cc279156909ee13d8ab484ef09dc55a427d84fa2ad226ec4dd157522a64ce8ab89147267c55c46f18de22ac237cc6f915611bce3798ab0912f268455c489587662a2a448ca391579223e51e8abc911b002454b4815946a2af23ccc799156d1e6e4cb8ab88f2b28fc55e45f394762af22deca371579148e2918abc85570aac55b42ad855a2ada2bbc3750be512363cd8ab689031e5455b44298f222ada0a7c0090aed012602485bd1561032e24680cb192604246448c8b192a19dc63a8c7918ca10a462580e11899032e40a848118ea053c40a80cb0852319c627847f0fa20f4423d84570fc611e45f08add17c5053e6308c65029e10a2065cc4b01963132433c21710bb0b5c1584843956e1e4c5bf8796907f2adc3d5858a8387070c5584353869a0d4c1ae483d81ba03641ae483b8f4e180c32648379566065c0b183f8906b2acc0ae81f103d9207e170805b021d1cc668787311a2115f62be8ab8903b00242bb45a586ca209c2e585a4903724244878ac89033136c55d47e38fc62fd2240c48118f91b7636e8f4e902f1b747a64815890231fa1e8c3d118411f463e88c30902706240c8845e90230d1455d480f956a02a41708274901b038c11187fd86ea0e143e447fb8b7621523fcc03106c11fde39c821306c61fd600283608fd3366416f8d968f8b35b46a58d528f17388c4468e248c87102c57c84148bdb18f43c8454d8f4a1e4a1e9cabb08e214141e944d38a221e2c1b1448781be0ac20f5c1eb156511f60b38ab488b329345238ac888ab))) (q (q (ReplayFast.packedGroup 6 0x198e47986628fa323cc3e847d991e61f624b3cb2d12cd2576596895c89632cac25844b396563a5c2594b6d965a3b3a5b5cb2d1da12da6314862d06bd2d9e4a388948ac7158c280844305ca053a5b1c167118d2d561ae845f063e0f5a029c1c300a607223b8c18f1562063455d41a5834606941ae471d805235aa2d8cab10e3a16c43968b548edb1dc43b6836296bb0d8c4e887ff13692d6e501866a86a320141a84b59914a229c1af4b578a0a05941fc4af3949e2bca37dcab10df62d565ba86f49637079458d81ec87e72aec285819f0cd50fbe1f783f3158d0d061a0834706b9115621184548bbf2af42ae85de96a7322c33b8c8888af391c31b845696a32ad42b3816904ed2d3e4e8896b0d212d264b589d111452d1e55b819b05aa0ab25a0c7b50de5276677f89d91e012cfe1e8848507ee00ac248873119f92cee26a8b5509ad2ce64188b3592a62492599cab305aa2c9e0b481ea8b2f208c413835e881f165c2074909889a254c30d400b890a24245998cfb165e2c9c0054b3388f2002a597cae319cd2cb676288f51d8d12166568155195d0f461e885bb09092cae74d89491d312c9e20e80ca8c7718ec2e38a04964b1cc46744aaf946228a44d749db81aa2aba4ecc9db13b20d8a18bc31707ce233257dcafb136d2c8e2118416962f1f9c368403d807a1452589c0970c060f0a588c6710b662a5c586cb690c952c2e33986751591014601280510a292c2642a88570b7627b40e149bb901226ea582cab703362c0e16d82a893db27b455c484f956227ac356858885fb214417e884e86370c6c17f4b018082145257dc2fb135d2ab62888aad06c52aae7208e551cce2aaa57cc51106c61fbc42b4af392d62242568cad110ad2bc62ad852a95832adc16a8ac095d71ca41b14ae99de63c12103cd0f040e344222bce4f079b398c73c4109879a042422b4ae78122264239dcd0f0e763442571cd0f03f2344256fcedf1de52b76054810e95b3123c25447e59a1e1ce468846c19cde1b0473843518fca232a1a5c35106960d72116c22b045a0d7256bc22104460d7243dc87b171621f215dc2bb05d6179256acd0f0e663442569cdc10bce370a555c955120e255c748895d09622aaa568cb6310a92b3e34d835e959b063c5584acb85b6043a562ce671cf92b0e55b82db1583066c2b74abf8a0613722c9c2d70b252abe211840c955b1fbc4294aab92d23b445538ee315533bdc7844aa78fba1f642d087e9091e18142544aa588222cfc2064aa39a7a354a550c7410de1269e4d38aba953f21445c28852953b173434e41958b662144537819516d2193a54dc5f90aed2a6655b856f162e0aaa2d4c5a9077505e6427817910ad2a5e2d986710c9d2a5655e8225152714ec2914a8b95162aea548c5b713d6213a547c60f0aed2a364a085b70c061ed43244a8b8336142c3354a89901e2a14543c16b135d2a1655a856702d2203a538c0df05ae043a537c19502f2192a536cab913a2277a535c52114d3157455a4a57819e034c1ae4a538f4a281c3ce4a4b9406135a49bc929126e17da523ca030a1621da522cab9114627440bb8a3f82f61bc251ec279161e09ea51dc233046225f234bc1830d2d28e6501850310ed283e47a8a0e946b2af42ae83ca8c471b8c0c684288bf72af42ae85e08bd317ec31185e8944f10a45be8796943f08a4113897c943316b41dd4a158e420adc3cb4a13956a0a140ae89aa94231b8436f835e941f269c55986e309a928360c4835c838f1b144e885b1038d282e21e80c9082d282616a82b0940f1b6c36c835e940b16bc1dd49f782ca231a044c391019e02220bec14702fa231a4facab5050e028413c49f38c7a1e9c33785ff126619324c5c83d131527c655c8a5d0fe620824f7c6d90d152796300866f0c99278e1b185110ffe22024efcab9112e228c3f786ab06c50c1e45183070da127764b6896f06bd275e3f388ca93ab066c0c18ab10f4a063c24649a992da26a2392c0d50e4908062ae856b102907ee0fd82010a81274e15c80d5042e0ac24e8c9c113860d8a4e7c19b03062ac40c7803a939b23d42368ab914a216f24e5c7e70fc1272616f82d50f2d271e55881f5008a07124e2caed078526ae55a827d15ea09fa01bcab3006e14fa29ec53b0a7a16f24d4c7eb0fc1269e26a8b1b09b9269618282fe934300f406981810a29267e18f82fe933b178455a499b8a7602341de45e18bc22af23dfc23304620d723cfc7bf0f3e1e5a4ccc1f103ea15024cbc163118d26560e08b15038526460f881f506c1263606f898b887a105a392c2d5057a05fc1584089814e0224392453d8a7a2ae24c1c147038518d631a857692fb0d541ab835c92ef25cc4ba835e92cb25cc401c8031195241e31b8e7c92072adc36987a50f3124067258e6491ff392c72f48fd9c5238f222dc45b1c2523ee6ff8e128fbf37fc70c47db8fbe1f6a47ccd631aed22f66b18d7c8fef12646a747e39a72353a3ebcd391aa912462488d2a8327064c68344af99da341a249c1931a0111ee6768d0088b7116c23d8493095e372222dc45b1c0111ee3c8847b1202363a3c8c6dd11fe35e236ec54d11fa35922a6c49911f6354224cc49911f234ea24cc4910fc634b2248c3f70932345a1fbc1930922340a19cc37500260dcc1fb41938912064c67740cd83362adc0c181a10a9a) (ReplayFast.packedGroup 6 0x30ae15b8a08985316dc5584c27928216dc3244545957a22842a24acb80c22b2a612cabd14fe22b440a4c238c4a1e9c3ce47a184520e5c05287a0936301840ce45c78b8e3032391cab30b8a1c8a274c4e90ab626c2610cabb09e6063426a4c1f9a1e1d046884c1d8052359a60dc8310b9621da5cdc9af173626c260cca4f17112afe55d8abf16321a9a058cab505ae09ec058827484c7098c12f82c9012e192260bca7f0b3e2e2260ac2d704e91a2e4ba868a8e9f0a241418ac684f32ad4142816104f11d363a6874f06bd1b5e71186d71c49304e1c98814982302a421e83d695a736241648d8681972b4c0658b1f1a09032e0658d1c963f343c6888cfd163e33ea607ce39072638da606c62d1431302e4bb8ace98132ae435687f30f371e6c5cd86d0976f0adc06f818d10cd145e3a18517111d2d8e10c847116c51d2e5588049058a072a308c7490e962ad455e855b070618422d4c82d0b512afe2368abe86732edc19c4bd9957220845c388a297a307dc0f98ac680f70d84364809300f62f445ec80c08cc3066c158457b887a00c215ecab701aa0af455b86610af5164e2c98ab69413085c5044c0795621ca435486f8884b10945634c05812e193a601c7e715212fbe300866f0c9d2bb61318aed04c9081655b80df160907f60fe82050a812f8e1e18aed07892f862a383b296db2adc1538afd0559243e4878d4b1aad2dae55c8a510da1259e49588a11249075632581d50c912576008801708be0c6421c83d68ff3117c21e873f0ff112ce2598966892b12cc4ae447f88fe125220ec41d1a392b4e0658d1e92cf2dac4b3461796d63b9224ec6171cea3a3a24dc49b15a612747064b57893638225a4c49b1c0d185e30b8b6c89633a4c25847bb81c62f8a164c2c90f762ac258dc13d17c12bce5a48ab892af25045f7408f83ae023a040c09b01011b5655b87c112ad18ee36a863a86a3208c1a84a6b832e2d5a51bcaf315791a5e34b8aba92cb1d2455e874b14d51e7e3cf8ab68c6b22c44b245fd8e8e17f431a49cb957a293c4b58a36898725b44e5434d89862ae219cc00d06710c6e1a6831a807b016c01e49a5868611bc4d2427d916e09f22d2c5af0b4927de23889f6944f2c6c55949a9944e2ada34dc7450d421b6434d489f913e26a250dc74314361492257c485095d30061bc83e297ff05ac13f82d715692ff65328794822f045c57e811097f7037c2084bf994aa17ca5fbc46f08e20d725fac7490b792fce55e86f70a452fc615a86e897df180c5f54bed8b6621525f5c7f314ba234a5f4cabd11362994579431b88de0c6a5f3ce9109612f865f08ab880bf017c28a4be589f20eca5f1c0e506b92f864e886ab10411cb6352869a8e471cb43914bdf80ba045a5eec441082d036e06b80db06b92b863f98a90920b04545708116818b24144ae403d818a060401e4bdb87ee12440158ae319f52f66038807504c12f5e73c8bd596da3a3430b4bd3956628f651e8ab497a301e403f826080f701dc03d826096bf19345af864e95d71cb45754bcf991604a46444b4b94b222525a1ce23168638922c0c82d0b01149e55e85231696149a5b7c95b125e24923cccab708522dbc3cc418b85ae04520c3c18703160d725e6cab10b6e1eec3794bcb9aa6359a5a0cab10b6e2d025e4c0e312f92f1e0fa81cc8d930a143644bc587062f0e29d852a915f22ac457835e83532ae45288b48811f023c01681a897831ed45de499f88de267a1b3c30506cd2efe2e586d5077716ac1dd45a58daa16925dec9330b6e192a381cab50ace1c0a5ddc0d7177302944614bb7818603141ae4bb59cfa3c245d9ce911dee12c45d8cb6b1dc52ebe0548b36975b142c1fc47a98f52279c44a4bab86160d825d4c09704bd2cc659883c08c7f190431f835e95ef043c57b811093ef065c4fb4ba7956e19045c94ba59016233259bc3dd166e0f6a304c1c900a6182201dcab7140e00ea5c9c13302422e4c55b4b7596ea2ae25d1c80b06422de64dc8b7913652e8605483dc97331e9c301864897271e94503879296eb20845ba8896972302a455a4aef900e232a4b9ca51148109f64b9821084f32ad413e8aef04f107a655981e915c207aa108c82b13ad0836106821102052e2e16f8b8b15692e36500846a962f2ae41af8977162d2e2e0548274810302040a08ab48b0716dc2c14b8992d62994520472195621c840a38052970b02a40884b8187820f14046830506b92df60898073021d0c263c58e2c82f3215c0bc830906c52dee4a483770829082e6878d110416084c1b04b7388922dc605483d6938b0de418289c503cd1cde33787368167070c05988c0934b0de418f89a4965b029c47446398c721b6c2e48a0496570dec29d83bc891b037c070848c955724f44a38ac8954f2adc3188a7f1085255e312848c91e723cc5958b2d1c62390c7168aaa922b23cc55349059656255a25ac8f30969185e5958616890b121448247db95a61f6a24acad30929126e569849a88f32b4c48a441d890a11e21e8c4850839064e1e884850325032e24280ca88b70f442428ad308b51fde24283d10fed153624283d10a99124e1e8848509251e4624283d10f211b761e884850dba35da248c48507a212421fbc48507a20fda244c48507a21222084c48507a2042224cc48507a212646aa490d801624323eec8f30fb9)) (q (ReplayFast.packedGroup 6 0x2ad2631c43d18c5185e30b8ef688a7038421e845288ef018c23b4d4f856a0ac26a6cd0b11f105de0bb86489a8f202c1ec4cc799d22ac45598cfd15c634b2184c309198d351670b8d309a772b5c1584d39956a00a46b3411b9c1e1e2c08d42fb861a0bea69bc83d0c2534ce6bf848a9a333464661468f8d1e3442698ce2d198d34be17084689a5b11ec0154d2b844e08a41ae44d39282134a694c20311a5349e2d989d09a4b2c8413b4d23956a0864690c163101d347e21e883d08a5347641e8bb8922b38bc49f8cc1018a394c4b48e671229097e12f8b0704c1345e0158d3e86470f6405b83229a2b26440e243238e7e0f5c40583229a2728f4686c73f0d91342e01587e29a130ddc683c5410ecd340e21e80df08a5340640b860499ff381470b4cf98be2290267bc9d1136933d602081c4976b1e9c62347339a1e3444105839b0e65046e70b811a922b2ed448a476787c20f7418a876688ff35ec23f4085810a230a679c0a9016104c60988ac699e3153c29885248f231e443ed4cef81b202940874aa992d22ec45548914890f0adc112848696072adc06f8b0299db202c1eb44d38a22134a675c5b310a1339655a80a9156a1d3c168827699c70b7c5c58ab5164202a413b476b9ca2398c31b8e788a6f1dac29b4ce181522bda2dfc2df085116a62df85a891fb0d7c2fec60f0bf923ee47d88fc97eb2af452a8bf4911b1f0c4464cdf8d462da266eca130ee5336e16b80df0add305660a8ab495f72bec5754cd9844a1e4a66bc0df0c252b0e55b80df158513161c784c499ab2adc5a98c488b27037c2c94ccf843e08bc3c94cb799f632dc559417782ee19320ecc1d9021d1b2e39f86ca890f0b6c2434cb78926333a401c631196d1fae3f5880299a70a4c1b04cd192c625442fb4ccd81da33325a3cab7042e2d1a56cc663102e2b6260cc89b1831333e0158b2511e5333607581c298fb0e6c4c84af3828e0d72440cab9027a050c3558af28fe32ae43f88c7c8e731fac40288ca8d9b15ac2ae86cc85f70bec44047338e661ce41b14b63828e2d8a54fc147118d2a4e55e83831525134e54f85b309a5332e21e8adc99930ddc1c44c8f96be193c2dd81c296532ca41b1404f804a013a22dc45b11f9312e0e881c896cb18bc2d68648910321f45b2888095b316843028ad8981f05ac34847e98fd218125edc2c9056e1e4a032c06300c923ce6478c4b17b5046e607811b11e52cfe6478c4b167d245608d891491fb303c47e493b981e24ea30ccc0f0c31064e625819288b7312c647845a8fef312c64787f68a9b312c647854c8927312c24947919896323c3c846dd9896323c36e44919896323c24843f798960fda084cc4b021100ae647802a8933323c6258498921b323c486400b991e002c6998d468b43046c2d0460582361812663cc0f1c8133166478d309987323c6974cc1981e390a65fc2c103e6072265ec9410b761922594c7ff13c62d9443e4775901226e229bc7750a6e1632027c04f0a29148e55e85291652148a65dc649067e03842054cb98c4a1cdc3294cb78882102a57fc40d15fe105265ac44101be102a659c6b513862e3a019c35d107a01040194cb1813a0442657c04101ba00ca656c0e101be1e5a655c041186d32a641e840a8c2710f43094ca7845a1c92652c0291a910a6614682990da1328e23e8b8a99431a945b54c9f852a2b1a45ec8bd08fd327655e8a5117e9326e3a187f3112d32662f98b9d1825111e223814e97f32af44508bf896872d0c707411b82362ad20fecd590f8907ee0fd81fd0205325e50887c10f3932563268b610ca1324e07084410c35324655e888f112a17c2149c2931569323e692821f1a4d323655d84f3134d1c7655a8d4b1aae1c7210fc21f1569321e096811098b7250462d4afb8e021c1c57d4c85989a2132641c3770bf532065d88ef698ff20bc418835e98fb2ae44e08896941b06445064c7b8e1a099263cc8f90fb5020e053837d01052efe3178831177d09963648361012609925bacab913822dd263bc3df15ea0f82639c2f7061a2de25e5cd35005234f45e5430f956e0b5c06f8a9885f30be41878b7898e3070c0aa882098df27b426b4c5d8c623172636c35f115e232a635c55d101d31364998949082909fe364827e89131224625cc4b01c23132634cd3f1aa63072319c55d0c6530560548c1498cf2d2470d4c658846318e064841098bf1f0c4ff888c8bc315741bd85e096a71d143a3835e891312240848b5318e931763d584808c7720b431d4c5b8b5a215262cc4f309ad2e3e4da8b8f136d315e0aa86d0884b2adc15b8ab7044a0f2220dc41b08490fd604f83f480930124023885498ab172c6294b718ace2dc2629c62f14313146190856716e5313e1f5809f11a1312655b87a71085311e55b87491085311605483d8988711fc6b38d7a968b01a401f811087eb0fd446843d987ae2d141ec4c4188ae2f52569c541062e0f7404f836088ff2b4c23f47db95a61f6a245cad30915244e569891288572b4c215445b95a6116a5b7c62716dd30fe1b0854106160f0a61ec6271266249261dc37905ff0c4c17f4c3987ba0f6c226880b110130de06e805b0a292b9e1e283c106162b9a61ac52f0a662f42619c533076530c6054818a985f2adc36f85ec85d72f6418382eb06c515a62ac8569111d30b620f8377082d) (ReplayFast.packedGroup 6 0x324a70fc8a1087a104270cc5b50df530266048ab89c2b167c1004e138336135a708c94915fd207610e8ab4887f10fc2ab881c9b9b1eac6e649cf8c62273a6f4c2df1bd138362cf85bc9c17186449f4e09843a28f2703c9e91289336610f8cd885132ad410e8551051209ea6ffc013002e37fa700c2e7029d37fe23a83f29bfb05741b04df994ae103241bc2e1106d37de01c8cfc9beb05ac5cd4ae192822b82604ca5d1811151655e874914fe1512604cab913d63022223c565088d371e55e874914aa3742658ccb11b8d37ce4a085b70b4537ae3d58dea9be32ae44f586a312ea15f26f7c2e1156937b663f8b6e9bd72da43c941ff83fe0d8260cc2df05aa1eac312859c91fb1d2460c454b85c2152a1d8c3b11591130626088fc9ba7067c6e94de982d61c4c1fc4de782ba0a026edcab505c2376a6f2cb2f1a312d7e78887d8838f071c362860116bd378e55c86a9138622a26f0c5811521377e07a86c89bbb15545634c598306316225fcab5043a149c25f81630282091c4d54ddb956a156c0b482749bb31e945a987929adb35b455a476b8a262bba1f9c50b07e6374c33546059cb61dac4838bd5096218126ebc0610aba34bc6eac0a912ba20f2654c4411951374e0cb835c92f325e41a84dd18be62e7c2de4099907a02626e7c7a71b9b18c43c94d679ace122a0a6c14d06c1372e5088db49b032d246c0411b9c36046a6e4c5b30ce2192a08dce5b0235361e3168d869b8f04b41b04dc593a22082089c1d102252fe62d9864a95532af453f8bf892ab3b5472d8e6712aa2aa254cce2f1275046e6fd878b1c0638bc49d811a923f247c48e8428846f2adc11b80d7153123ee707878b11f5370e4be8cd69b8325042d685a298432aec2738c209b7f118c6bd4085810a0d726dec43d0192104224bcb691891120e24b84829b77157425e852a9b7329fc3594d9d8a22367226fc82909a913262ae821d1562060c264897d014e28f412182470392073c0e884de9b630e3c6d84dab956236ac0be4db79046209c57e4bc5843a2f12098c13119152a764b08a9c84cf051c1334db58b9630326d9c80b101230426d8c43d174136be1aa8d1d12f91ace31e86b29b5b39e42584dab828e073c0e44da986f62a52322cab70f7619124f0c9e1137a225a646c3451919369e3b584b09b4b1e8c3264da381922f7215ecab7031a0af26d0c3650421367e5ab8e1a9b3b171443e4bb988ea1bdc25e8bb8959f2844567421193ba08441af4d9b907a2f723ebc4950fad3666558847f176e35c20bcc9ed09e6225c36882cb02f1365e6bb83468d0b322c3428c8883c727b427981e296c7180447b88d2930706245b1435b9562139c1ad89829b2b35dc4da4d938a760dec2d34d9197b60972690c619198635925d0c55d17412bf61af89dd0d4a1b42156cab7031a109457e82ac80df01bc37b4775956a08c62ae82311a410e761ce83a907b912a65328774891f123c2544d8f83c21e12554c0c5120e2aa26c6cab70e921e9c5534d8b8f7630aa6c4c2e1015210f436547d789621f5a6b1c225056e036c6b145db86f6176a6c3c9410b5a2e626c2c7a70da9360e084847a9b03386c6bfce2f198535f61c18d7b883e2bfa68dc0a3118533c61c185da890f05fc2434cc19bf61b72652ce691cf9327e21e8b7a90cf18fc4334b7b81522412573c83d103d083e687820f1a211b763ef878b1a61153669a854d18f2329436e429b9aba357c14d8c9e8d1f1a3c68746cf8d561b3a218c43115cd0ce600980150671244e4998b7a8937244c24d442b8856126a23cc91308f116862158478892f168424b448f8b42123a49dccc1127533166608e5499873304729441d883a3312065c0cb1989122e6c0848a997f346c6614cab8ad62ad260bc8ad182d114e318838f08a530e63188452900703844014b37966e30e244cccf115791ce64b687388fd722643f54c938c62324a635cc6b1569326e65f8ab09933326455e45e18bc22af262ac82d18a931a64f68c9a8c6718cc55e45c78dc2171a629c4f313da18542d14b1b82862c6a61dc82d18a51e8606187a08c730c0461d40ad904e18e2040c0ad010129ae5358ab297532ea455a48f998d22ad23edc8f90fb52d2e1c18c648b7f043c53885be90cf24ac59a4187856e061c43345cf8d8a23242fb43478d8a27443008c9483030d1c0c04099956a10f40548099103e1efa0ecc08d0b9d026621e8ab505c202a40ec8c6a810b02640424945928a2d2a615c17f18551b7636e87da830306046554d79812603026bbc7b10f4617da658c12919612236533888c9aeb0e3c6314d739ace22f25d4cd4b18d12c1e1648b0717521922433c0df10cd35be386853b00f535b62ae8cdc855b2adc15b82250559359649f8e67018a39f4554cbe70faf3bac55c8ed50d862aa2015c02b0fad23e63fb802911f12b6e56d8ab695b31f6425a8ad88c0b2ec476f8ef71de63c2478287d90c092b6e117830e879b0f3425848b583922b6c45a441386ee107c20946218e6e18843274b4d969a255a40bcc8b025a3222302c663096a168440b84970c0a120a6b1c2db05611fb63f6888510a904c6644812f825e04c26a6cd4d0fb5334e0e581550da10bee3ff82fb13710a461488cd29ac327043ff89b89ab710f45d04d5585c2043a57bc0a905c22bda6a8c149027e05145ae4c1d983a)))) (q (q (ReplayFast.packedGroup 6 0xd8261ccab70c4a312261bc18d0dc62ada5d5ccfb15662ac467387311a592bbe3f38aee975324cc5884ba5901620241ed4b8394022e6a5b9c73908fd2dae05584cd14792d8e04b80950b052cc655a80a9147925ce3a48972850b0a146f34903956e1d2448182df04f52b2e0ea8aea94df010c01781109477374c1fc4935926a150447d83c501262eaa515c15504d6364218bcab30306141418b87d302bf2acc4c8836102be07a2511c06310ed28863568b6a829b144c1af856d0fc104064e3814d193503fe07f810111810ce6052833893b3055435681c88c47060c3118ab292ab29444aa49d78e920d7c4bb86a5159d25564568b888bdb2adc50885ec92232acc0c1850b1825241635b8ace906f20944b3430d9566142c030883685ef15745b9407d85ee0c344d9407980f201c41ee407380fa01cc1ee48fb96620efa47cc16b04e9234e00f8019013e15041ee48cb8c0624bc32648c581c2102a3e2c45f16e11e260fa802f03891ce624484851a0a34645d4457d93da15f2340c31f16e119fe55e8a7f114216f233cc83d03b1191e2db89eb0df912662118da287f7110406f8aca87e325045b14179957225ac53f83f1072605e421e8c6487e32ad455d83f102f22e0c47d83fb112212645598cab1a451266044897c87f729fc0bc84231ae90fd655c813d13860a845a743f194fe05e4211837715fd0ec655d818309fe0d1e27284d6859713fc26b417994fe0d1c07083f519d22ac45598ae319fa31842448cc7068e2ae4314862d12ee038455d818311f60b2c1d889410fe629fc5c18829068a0d5c5f683f112fa2fa44e88821087a117c052841107f61fcc4a08bed13a2288c5ac869f04b614441b186910ff61ffc22e817911a10fee4488cab07390fd621e861a87e318b41cc8b6916b21ce21a3cce9156633f45588ae31576060c47d8c610912331c16583b11e7a0f440658d051a32350c69f8d590f8a250455c87f31daa29fc7428f11170629ec53a800b121e0fc41a38e0f0f160fd4414834506ae0d546fd8bed08f2276449c896b17d2349c51b8ab51a9632ac47c848b07f632ac55d8505103211c4252845f18210fee775811b08fe35c411683fb010230521fdc3551b150fd61f882cb15722e0c51b8a7514f629fc5c188fb059633a45598cfd15622b8c55d818318c2122466383b1068e3c4451083f512822ae43f985b30c9619fc34089e10be10fd61fa8ab913b21e2c7078f3d19d20f440658ab115662b8c67e8d051a32350c6308489198e34fc6ac87c50016243c2828eeb17d2352c47c848b093624e46558ab51daa2ac47428d990236348c0c08dbe87eb349c26b434792822ae43f98ab115662aec0c1850b069e316433584d711ea27b444b834714de16cc42643f199d22acc67e8ab115c62aec0c188fb18c2122466382cb076229fc53d8a751456288c4538393114a250455c87f315760fc4414834517da34a455d835506ae226c21e839307ea16b45ac839909920d7405283a911a10fd64a088c50c910fc621e8ab11566250455c87f308160fc455c8abb03060e6441e845307ea2ae436283fa87eb192c2d989d107f50fc61af85ad118a192208dce0f16ae046a0bccab103060fd40bc83f11a29114e55d846f0d2d0fee44b882113da096c26b8a03136d0ec64a08ab90fe629ec53a813b0c020ec40a281430f963cf41e880cb1a0a34646a18d3f1ab21f146308ab90fe629fc7428f1115762e0c005890f01c21e3c31486250c5a35c44bb8c751a66126424d845311360e4c2328b591c3e30e41a7839907f637ec707897d1a722d243c580a508fe386c4968e031c5e385c49d8d31198a25541d488d088a70384300894111222d8c46983771222080c21e8cab174a191c20583dd0b7620a41aa80a51196114c46143b193ae19345158a2303c219e4101867b13c2365c1d844d3887a25f41ff80a5120913261c98e1f15fe0d5441e445387322da2165c94115721fcc47d8a2f05962d8c30088d3122236c455a42cb945e289451688fb15622acc55d818314fe2e0c53d8a7509a613243c4862d0c522ae43f98ab306a22da416584531302302c0b58ab5043a31aa229c82104b61a42165c94115721fcc36888970596274428885b308a62132264c94115762ac426489ed18a61fc42d98c3689930d444a08ab915622aec0c184c912822ae43f98abb1406292c40c8829068a0d5c37b837517da34a2264cd61099230dc0aa85b31aaa2f62264c94115721fcc55d8d61099214742398475186e222c2d98d1f18c634da264cab11576060c4d3881906ae2ad451d8141099236ea693c94115721fcc4f68c531a4e225a269cab90fe62aec34c850508da20a41a2881913da1b4444b82cb09a53556362864a9a530d1c5a78c371042221412d8c5b06bd2fb64458bec98c720a442a4c3795721fcc1a38b4f06c60a86150882093af1804694864c916b0ddc631460d92c2183447740a3814635520e9c8b51561044e0e9811291f7293c55c4443888610dc5e848c386ba25f461b460b9bf623ea1b9c60b0aed082e40289d6801b00341b98207811a230a0ffcd0f1a22082c55887311566081c0ff4e29956a05744074e2799562ad4054873e9c4b0ddc4c5440d94ae108c1bb840c9c472af45328c24982707d402c8036943b0e0c60949fb911227ec43e4a17942e28743484e21869e) (q (ReplayFast.packedGroup 6 0x153e2a78ddc967b2af45ac8bf4963b12245d548f3967e23cc5584b0988be347a50cc82714312bf60148ab495df16dc3d5865286732bbc23a897d0a3e0ce2577c47508e6295c28e8423087a105a1b6c44d06da1612538c0630b9a0b5c0874a47887a30b245dc1251c65107620e8d0f01960f446748ce7163a3442372cab315620614372437f86fe22ea515cdb7157127fe6c48ab493c3344c55a49799b222aca080c101156124160928904851b0a3451546778cee32c24accafd15710d6e59e835a925705fc6b1491f95a22c2239cc46d1c55124624887389187374c461491b89222dca264c8a1099124366f58ab691e304f46ce43f387e62aea3b5c1370ed5125e24b8ab68eb31eac3ac489d99362ae2446ca651c4d152e2a58ab28453304c559400d84520032105c96d041522264b68aee90cf384c55d47d79bfe2aea3dccdcd156d1e266e78ab68e9b1b846da46b39b0a2ada326ccf11579176e2ed8abc8c7f278455c461d991a2aea2fec9ff111916fe55e888f172e16f22b7c61d157915ae3dc8e06888b22944bc4409913a17f2203c94908890f7e04988fa87af2ff455e4329868a35f2192c01d003207fa191c023003e07fa025c04b157509f639f8990828f0c2c1f38be281e319cc6d2404d8c9a0b24647404b81e22acc204835506ae013420385fb06ae0d54393804a809b2adc1168ac080972ae4194804b115a0e6413e863f14fe20a44a989331249012e0258a510e920ca41cc80f1156609f431f835702c629fc02681470f4a1ab44f58b930db616bc5db86f2828f2ac40be88f508ea223c2b58d22809b1d241cc801314fe15b43a68d931ba1012e05480f115660ca40b18405080e10240258d35121a0ca40788ab31cb60d3c1a2827d1052102420384050ade18dc72383990f1637ec7078cfd080215742b38f3d12d601342f680ad156233a45718c2b07a210746b88d051a823c4468c890f0e3a168469989391692186470d893f1c5e330c73387d71a62385c701847f1a962f2a026c16305c217d41ef404b809a0ca41cc8829080e10140788357069e0d1453f895b009615b461e404d85c217d42df404b87ae202c1ee8ab3032e058c41485c9015a291c558817d028e260c4cc84cb064600dc0e281d3064a1e24026804a8bdb29fc2b68e1487bf284c13f854117c602ec1ef456f82c60e6453f88a112561acc05482e10bea2ae42b786cd0b7f3434140427d900a09f22b7c7f3114229fc31a8866865310244be80a70ff90c762b2855317a103c66418329157603c453f882912b6101c20485c7187a15b41cc81d912f9062e53f85c71c85061e2a08c7681e3320c1948a7f15760c741a78405080e102441480a914e2018c50080f10b0a20144998631124a22e46e5856d073207644be40f1957615bc18e8405015210240c5832906aa246c07888f1057223c41648013110a061c55886d3177a16dc33e8aeb0df62ae2078cabb063a102420280a903160ca41ab8355045a101c4be8daf012e03c41948abb063a063455880890b0503c642e80f1056e2ac22b7c5bf08120c7455d835706aa08b42b782b710b916fe55d834510522ac449985b710a227ac55c40f1812e03c42c1456f86522aec1ab8355063a08b420381a3031a06946d78ab1012e02242c14329863a2aec1ab835508120b5c116856f034a029c406431d880e17ec18e896b15710c76414831d116e082c55c431d95760d3c5008e49156e29fc1ab8355080a101c2048829111222b445c89191422392c48f88430bda0b7c3e187bd0bea02a42df85850a6a202c6d98c7716e232ac2ae83e7111e0ca42c68727063a303c13f4889956e20a444487531b96167a444cab715760d3c4148a7f12661acc054835706aa1c9c724892512b225344a98405080e1024421820119f239343d58ab10f461ec45008983111221f42df870b136a35dc55c4e4d92fa0dd4508842905be17d43654e4b9052372c2cf4889911216342f88b79063a290267cc80b1012304222cc45919f139263188ab69c8b163434385348b7f018c2e5859f0b7d390e2b68c3c8beb02a42bd43738bea0dca26ecabb0cd62c6426e4995932a2ac2150cab913860a844db469f8d3e2f6271ccab912d6294453649e993d2292471c4e419ba22af265bc96b17f91f5e76a87d6975732dc5d54e3f93a222a2706ce0d15791f5e72d890708ae1f5a71ecdd1157938ee4148c589c731ee444a474d91ea1bdc55e874d0b79376655b8a071bb138de16487ab055538d62f385a2959f038462346b18d621a7c5674e338d6e24144c389b697c313c45f0475985922d1a3abc7590eae3252716c42108322f42420c8450a2221040ea4e2b8ab62f1270fc74914a2223a6fec7010df926ee35b898713750c1618283bc9bcf016429f4dbf95660b6c3e94dbb95621a845a04da396220d8a6cccb6110a507e60fc81e89b2300dc0f580591bf935662f383c29aab37a40f2cb1503c934e63d3864b0c9a16cc2ff89d09a5b024c694c3eb078116c655887ab0da616c213fc27f1569349e55b8a7f0e922e9c6ec4d158e922944448467f949e19fa663c4490221326e3568a51114531c61648d7718e10de61bc83050785318e3a1853b111d12f600b8011097a15741eb4c5993da135205fc74314a2148a058c2e1156900c606f843d071e2ad416b8c111b6202a401880bf0162) (ReplayFast.packedGroup 6 0x151e4e1869e8767151c163842107652e7e55c8a4f0c7d2c3600a80131a39057e2ff8582803f01842e8401b8306008c00f801b0a0a057a54fc475153d2aa63188b988a8b2af42a28b9f1551193e586864e93e32ae435289f097872ac4099812113d616bc52c40d781ae07625d6c44101be0e0c20b4115887a0452145c28b15692b2e1bd8bc283cb07941fc43ef803a0c546784215842a0fba1a3c4fd068d20b6172814e8cdb1734336438d887a0e3420545c7905a171a47bcab319f61cc421340f98dd22b1c26d80f903a51bd656586f48c1b23dc3064aa592922a92280c18317590b3e1678d4e89f713ec2808ac68ecf150455a8d0719561d9a636cb1118e50f7e2a083df06c12c7658e87e29867365c6bb8dc8918f231c2ae8c3280eb2ad4050807504f530ce1bd8d0695eb231c5594767956a1d9c63b8af510160c546fa827e81730c6405c8c76808b01145584c1b99563052157c5f7055d266e6508ab8900f201c63645ab956216ac37d49739012280460d44f992d625ca15fc2bf09f230ca496c38b1335249e493892d1686386a25ec44901520c6425e42ff86260bfc07a88cc88f7122423d466d92c219b2675c0f703392be62888ceb15f124565a489391c36186448a4d1f95721fbc4e088a88ff7347c3fd4e15843a2ad260ecc1d08fd384e5f6888b0b66347a11dc23b047a070a706c6c51a7137e64be8642884f341468c43418682109c6fc48a991522ae2679ccf315691ac6092813502721d443584acd94062b32703c96b1c4522d645a804b141537fe528896b1b7537ae1c78db29b730d3c55d42d9976e2ad2166c2cd05b22b1a3cdc79b157135ae4128db89aaf2af43df84c48b27164c55b4d459aae35aa03fce0f0f16351203ac07500fe0f726f3c6ab16b932661c9837b1931377637b8d92830f0ddc0c348319bf62d244184dd1925e373e3018652835f06bc5594dcd8f6229d45b34d638e6e36d2690c34f1ac520c676a8e0f0f16386c49c8d2086e320c4706436f86e20dba6e5c1370bd9127e47a8a03093e26e24d9c8f502d6129c4d94b558e062d525e1c55917851ad64e186b50bc9349669285bc9b5336a455e4dbb9956157444748c782ba07c457241af82ca07ac0d788c6932f058c4cb81af03d536de2628abc98e738e43378db48973170c25c42f990020be4639845c80b301640fa81ee808b01140fa88c09b6b1e9c6cc4d299a522ac26b0c96b1ac11a9e55d834f0d4d369655885b70de12f962a38be482fb058c0be4b0386be16045814b77940e1aa437949458d52191a193cd770bee279419389448a1f143c0a748bd957a1d44711471b80c6280c38d83f89153225c5bb88a88dfb1ab437e47f78fee00a445e4d9d93da29b2690ce2f1a41342621c8d088d771aec41d45998b6e166228bccab0a2d23ee2a088fa9b3317fc64a4d919406136a6c4c5ff06c536165588a07168327ac3568b40990f01546434d7d956a1c0c4ca4d798bf21922547c8b3151d25e60fd89789adb2acc0fa8de69ac710e44894d3b95621b646dd4d298b6e1bca5e3c045178d097650184dc80df0974037852a94cf202453389fd1371213e55887a5109d349e63f895310ed334e1af85970e9931f62d985bb06c631f46694acd89ba2b343354d259b262ad24e7c19b139e2ada048c0911a51347e5c388509a271ab452c4d0d916e22e455b8a071a4d33e65288ab8939722844e549958ace2d5242bcab3033e016c2a540499562012442b89ed132933c61bd854107c52c060c88349160132c606f84649357085c4d54c9d957a25ac64e4c9b956216dc427420388c6107c1014a0582421604502443f85b2141c21f435395760d4c3354ae5956607ac57281ec98ab2aec23a8345134d2ce64ad882518792c8e4f68a0309b52c0e457888895af0dec2de404f86ae013a2bdc0a50af500f61ab803c957f27ac0de4a3990a228865c3885491070adc69d464181c210f430d462189fe142456344b9911614d21d7cab501c230aa05ec0bd075d128655a80a904fd0fee645867719110af61c180be84eb2aec1a78abe8407037c5ee41df9a4a09d20deca21157106de5ea86371cf1069e0d381b70c822adc55d819b160506de62a8ab2834f326c3208ab712a62aec418880914ca0d940a981a710ee0d3c0db8a390cd612e455c89c31372128423784a715ae30520dbcc9b02a622b44a988310c8224cc55d8b3912462adc21e80df101221dc1a78883110a222c0a88a6506c606dc09981250c1a077c5918620836f080c47780ab037a06dc1fd8ab50c9e2acc15e8cb09473202443b8a650a1628e455986b517362ae2658c5a51561080e10181df0c9e2c8e1bb8b229937190455d8ab714022acc06f8b04967322b44a98933106218bc4924641915a29fc32089331671281636d8a04991f02846bc4c8d8aba02a4170873f0222320e0398360985b04a40604c13995615645cd4a599562281c3794895928229644f387b111291b4655d850508da136a14cc2990da20a5c3c94c0f903a35b2605cabb08e219aa2a1cab30b9a28042a1400993fa002241bc95b106d17a645385e897fb0b8403081ee97eb04e409a815518162ae24b1c5f9192900264b18008979725f42054b27956614145934bab95360d7a5cbcd9910ad2e4e405880918ed2dce070843d082108062ae82010ada2af259fc43b029d))) (q (q (ReplayFast.packedGroup 6 0xfd62808ab2803f007c55943b983122a7a1d0ccb715790e5e2628abc870b381c55e436d86ee22d21a6c67f15790ce670f8abc864f296c3d442ff858e2f8217dcabf15710b160928a048277272c55e411f9a2a2af2085ccab166103f609d88f081f7042c08f80fd01f633920ecc0d903b10afe099876a84672af42ae8233072e1492150c3911619006e00d8ab2851b10bc15f427d92ea1ac20bec21902f9013e06e804e84b7280c1b6420b9046082a123c8270e9908de3698aeb0df908d641588ab1111074e4128b3483a32ac43d28d12839310f457b416d9a6610aa089c109090903fe55a8d4b0052351207cc5570e9d03de4c1899481e325ac6dd404d94de2d140e0400781e22acc33d8007009a2aec07b83931136229445380ff06ae0d5407c40ff956e08dc06f84f712f903e621e8cd3073220f41ae8d2b0af6029453486ca81ef03c45598abb009a226c450843d0cf628a45188a33145e229c4528393196223142328ab701b2037450886f71c4610a426e8ab51406157460880a91716202c5aa8a8681e303c42ae8ab481e303dc11380f081ef2aec264889b128203c428f88a10cf6060c1c980f7107a0ffc17f869901f103de50f861281e32aec02688a1000e19ec07885a5145228c45ca88a7114a0e4c0e8839916b20e640b6859716d225042d68c5308ea060c21e869f09b6280c0e480c91b7a03dc08980fe839316b423a8819039223aa0e8c8a1157613244a4889b072607441dc8dae83a334dc23982ff157611cc33d845301f1072616481d482db13cc62a40f995721fcc1c988a1087a2aec462867b030616945148a31146628bc5ca8b5b0542358426a8c590afa314c30a8c7d16b209ac5ed40f1956e08dc56182351b8501e604f80730221013655d804d156e0b7c5198a2f00f206ac2144079809a2adc16f85a50cf628c45198a2f114e22945088ab3030601e428f894101e205541358b5902da05443cb8c530592312c26d40f18a3e060c2be8a1f09a901e633d88a7009a2adc4528a111566060c51880790afa03c4239835509a903c65178a3305be013455b88a7114a2844559867b146201e42be81ab0f2e0b242d2818301e211d440c40f191420e4c2648d37077236ba03cc8a7009a2adc4528a1115660b7c2d2867b146628bc44d839302aa09ac5ac836502da05443cb82c900f225046294079830610f40e481d109b6135c28d84750dee36bc052807904f9013616b8ab4800f001c5ac8ad10b4a19ec5148a31146628bc4508b95114e2aec02680f1030603e419c84d5058a287c40c87a112f903e655d869f030600240d58ab901f22aec1b28c550c3a11cc58440f98b2e250444a85ad03a61fcc70d87ed07ea0d8a078cabb1566178c5db8ab4809b185455d4007956a0e4c45288a711422e54518867b0b4a2b441cc8a2f0356150c514800715762ae410e81830012151c3f98941112a18fc026851908da096c337860103a603c44f6881b112e0c9c668828c809b250455d8ab90fe608740c180090aba06ac2d3861d01f21b4435e84df134e364417d8bed12fa1cdc1b180a70c0228f4123804c851b221c464425b95722b4400481ab0cf628a45188a2f172a0a3409f834d04b62d3a146cab90a8e144444a89410e6e20ec1b18a971b92025c45f87a3051a2f6466885ce83a72ae43f9863f128218044f28bef01e216ec40d8c7112a20e1207cc941157227b46348c530fe21b1461985b3110e25441d08362800f2aec55c8183001202243f9897d067237e431f84d518b2169c219843b09e231a462b8531137e074c07c80070f0d150e55986df15661f042a14ad1956a2b6c33d48eb95721fcc62d82a10a21185627989ed0c2a37022d2c67b15c216945688a33145e228445388a5072623ac0d5803a95c32adc06f842515752b4645083930b4a0e6455d843d0f4237e22d2c67b114a2d645688abb01be16945b484248b4b16942438ab295a322945198a2f114e2adc503890c8cf719ec5588df091d708943d58399157606ac61380971b5e335a391c0e1007519ee5588a33145e229c452867b1562229c2cb88a10726340c5708ab88cf72adc503890c87e3226c52787f307e10e16443867b119107661c281d881471104051401395662804391400d802600323a5c6b71719143e55982df02d63552227c6b70bad0b9e173844f0a1d028e03080a283a70ce41c785a711d614c45588bd103061d2c62981d28feb2f3c40b87f50f95245e4a48917082128862888a2115f1012656880489b5710f422a414f8a12053a40ccdab103106ae55d8ab501c20dec0ec81ab0c620d5c30948b5884622d21f7c02307dd34be0308d2e9c8701d41b04903956a02a44818ab505ae2e4413d47eb86ee051a31ec63d14fe20da3b5c1390b1e1daa1a8cab914a225ac71c8363170e2c6a179c96d0fd60bcc1a84e338b6e0752647c18f09ad0a1e14383eb191d14a655e838f0a5138ae41288b7041506ae37b853b0b4d021622f808480cf019c0d54d57957a0e3c2924017802e003c0098abd0dee355a713c53b08da14aa611c6df18450096012835c9c47087455a48eb815a37c41af408b86aa25f452b808b11d5386e4a08bec9beb2c8c44b4d9794ca345268ec9eb155915d63f783ed0ae9220e16d888299e31f9c1af4ca18a2214d450085c513c51a7e55d81830da119e61aa867912f9) (ReplayFast.packedGroup 6 0x10455d40f3926618c416f8063012e0cfc32980e901e6196c0ce40418f4e04744cc853b00820f0208ecab9005e01d40c286310e320b7c3d38063144e1a4c29f8a030a1213fc020853b1a5a0bfc412816b12662cac1e085e701ea040c2d18a9110aa0b044f6885b10c218245cd8c13124a08f451485248083025c04a833e805f2aec03a877d030a18c438c82df00c613cc55c802f0c3a23d40a3853b05fe34b44c8853f0a1213fc08c85e70202040c1e0808d008104060c281010dde06f42ef8ab4822f051c6968991030a276408b8251078104662798b2b125a010612a825100821bda017c185157a32744b58d0d06722ad441a8147114e00bc12083de822f26440c286eb13b204041638102808301040e6409d88ea11cc4954075956a1e2406f8c2a80df04f40a1806b82920d42029c0df1ae1010e04e811d023100be65586c70ee5009e499856d1ad5007655d8601003a009c06c8075003a010c01781170c02037c55b801d01c2010c017802700a60e0c5da853b00dd014e30080df156e2ac400e8043005e014c30080df1562007455b824701b2038450680010b3e188c16f80a914dd014e02984e509e22ae403580a906ee044416882e502060f74655826f04d225ac0d641178e8a2aca03acabd0dee0e0c29d852280d701d401fc8230c690076300801d01b2037455e8abb0dee08746db401d822e20a47888abb19d20f4463a810909be0c9400c8ab1003a07044c88cfb1b06345c0fe8ab300d201ac01f860109b6243c40b80c901be318455b8d7101c2246c699849b0a32208c413859f19aa153470285010a8e209474282130702062455c8dfb19821b0c03a87df0afa396c34080a90c6e399c7758111128639f416f82e517ce188c259805312d213c476a8605041a09b43054213822e208c30080e100322ac400e81c113222acc06f882719aa037406c8abb00d200fc506872700a62bb42788ab900ea02a41bb811105ca09a4109426d863231da109c20d07b90626279841f06cd045e55d8019156200740e08991156601a401f86011572045c31a8074822f2ac455d818900a613c40e08069007e02a408b8111156e2ae44b582e501520ddc106882b07ba32ac1378269035901d606f8ab7048e03745008a6512d601d43a4849680eb1dbc50e8c6300de20542df858f137601d2037c21d00de2bb413682690221072e45681d2835b0ce457641898c022aec558818d156e03840c481a1038206b400c801d13222acc109883d000202a402682df085213842e5859e83832ac40e581c116322aea300cab10c02240c0e581c116322aea481c03f00d2187a300c02f0086187a24bc5dd092d12be67d8ab30c02124c257475f8ebe001c52048f791ea28b429d852291e711b467b8ab891e32ad46a580291a991e1e3c38ab691d7048c6e848c99aa6231e0148c4288ff34d423f48bf887a338245dc56f130a2de210acab113d6301c5758e1906c5083e6878d11041e08540ff4723979e07fa2d3c7a712c5147e55a855d0152169c51a821d049a29fc4818bd28a3b2aec28584dc88672aec1a787d6824b1e9c6e74075826a04944ee843280632ad4117803105ae10f403a4141801e1efc0a040359c6600d20e9c93303a508c63628db4841708c4712406d80da364c55a41379aee1672036c06d1162082c55c406d95722ad423a851d0a3600040998137027201b469b856d0e4501b623a80010a3a146c28f806d1c562ae2036cdaf107a10f44be806d08220e9c1ee48b5883e3892455c4bf1a162f3c34746358fce18d20d0c18f03422ac461b8ab28d5f1abc55b48a79562060c27989c68a8f2a644418546914b122447b8ce886430c842b38449188922266c18d0a8c0333ec30045a59afe1694441cb431c2d20b602e846886fb063415b82b0840f029c1be8206816716ec059482b8aba0e3c1ee481b81ba2f7a257cd17164a12ba40cc6ad15711fde55889eb1a511fc655d897d0d311fb609a81370ea624323f1ccab18211ea655a80a9150a2c845a844898912346465f8b1f08f507960f28ab28f431d0c52885248f0f06ac623476f8ea2167c2c7820a8ed72ae43f78b7487cf0f9c559447f8056310c23f867b805219ea3a6cd19165e042218ac439003a0c540c343e787d60f9c4bc474b9a162cbc25f474585c22e12391c43d01521604108888919d907ee55981fb03d11abe3d586ae8d7b0dec2ac8d2b1c4d074655889eb03a11ac626f871c8d3f156c10e8e268d0f1ed464d467f88f6342a2d7c44b105907462d781d08cf73524685466f8b6e24cc4284615956a352c0148d531acd04260848d19197e2c7c6c146018226341465f88f719d2360a0b6c4db09be243c38e816c8bc7231c55945cf827222ea104c76903c208243b78ac90d0e23220c9c113032516967188cc28afb38c466245479c6224ea298ce2f198914665ab89268a032d5c70e44f79692249a245cd69091511fe6b4847e883b10746a1400b883a002a065c0cb1a81137e0658d4289b7032c00544bf91e61f8a257c8f31a7d122624484ae890b12242424109821212ba248c9971565075e25f8abc81170ddc045408f82fe220a042c83d0109019e24887f680cb037c391402d83ae00b4047806700c913263a28c22898b15746f54465824a2fd221dc63116e510ce09c8904885725ec3a543ff92de151a1a3c3471575)) (q (ReplayFast.packedGroup 6 0x23ac554407782e205bc092402f86ee20943d38631005e252421184210806106420083fd013a2c540f981f705be018c05d80770c62018c53f88ad124a199c0774077957a153c08b865b0c962ad42dd851500ee2aea05dc02f084625242108403083210041fe809d00c602ec03180ef14fe266458a81f103ea18c43d380630cb6199c61e85a70c962ad445b814b0b76061c18e835f0a2a0f741cc80a1014e03d44c840bb8cd226641fe81f303ee108420c8abd0a9e0f8420182df16fa264405d80d102022aea03bcabd029e30d403b8528822f0b7c56e8ab482032af420c814f1c5a30d42af824b077d03d6189835c81df0b7c56e8ab481cf19f46da40d38d5a191a04ec09d157503060778cea813b00bc3d386311292108c201840107fa018c16f871903061a4c29f8a03144e05ac04e8ab50f4e18c44a4842300e2100c1fe871905be018c0c1853f1406289c0b5869315ba196c2e48ab9192a2944048409d956a2af403882df00c62b7455c865b0b92192c64a80910b761d0c15e851500ef08cc37b407182e22fe2028c9eb0cdd00be0178ab514fe17ea024c6ab17b1010e0b78650805f018c38c802f029616ec0b780430b6e01c4028807713321d0c55e89330c6238f42b688b7117225ec447832d15720c9c3528be317b2179c3628d3912b2211441c825304ae012203bc743157a011449982df0f4e14fc34981ed140605ac71e856d12f6223c1968ab9064e1a9403b809080a301c4017814b0c621e9c028809d133226441e280bb15722af452880c119562994466409d8e320b7c031804503da05ac349853f140601c455e802f0b6e24cc0b785bb02961e9c55c832714a225ac64e80c10ada0cb435280770121026e55e896b067101de0e2876513da14dc17588a3137a0822038c53b0f4e18c403b8071039e266401785bb00a20f041e2899106022aec046823f0772230a03bc0771575024655c85ff0bf227444ee8de717b101de038802f0b6e16ec55a8045038a131c6c9405187d601441e04071957614ec31880430e320b7c03180450a7e2ae44cc850f12660f041e285e7104a094411f8255123e219442d8861182624947138aaf0a49014604b82df00c602440388077192a196c21e8110808b0614022404380a22af429d804301360c2c0fa81f107bd026e021899917c501460178043157229440b7896b00a2179c185899107362744425889680a326645f1404380862aea022c17f0f11010e01785bb02961c6416f8063030613cc513816b00862af455c8c9d12d615b434d81c48087060c279802f0b76010c37681c48087010c3c4809d1529010e38c82df00c6060c513816b09e600bc2dd814b00da010c37681c4808713cc0c18ab914a218c43d381490ada0d7c27c85f9153632ac55a81c5199e20645b5402f80a2054c0218933008a2af401782ed104a2ae4528832701820cb4188858d147101463d3804301e624cc0228abd005e1e2406385ff0eb61d7402889990786179c04d8ab902ea0d444b587808137209442a40518e3205fc16f80630a7e280c3498abd104a014442a8851170e2ae2028c51110b60aea021c7a701e6011455e802f0c621e9c67c805103ea07c44cc809b187e0de455c80d302a6030455a832d02a60f0c2f38ab9157a33e41768e3d12d615b41358821126e010a069c78915760a4c55e82df00c625ac28b8ab5014209ec11682a3160101460228abd19f200bc17686310e320b7c3d3806301a606140a9877d1c7a22e4686856d0a2609ac55d852d156a0cb441a8ab900a20f0c2f38821126e229c02140d39576011455e871905be018c3c4817f0a7e280c67c86931c7a07b40b5802f157225ac0a48d51067215b455a83650b821db4085822d05460d0c52340c1957a0ce42f988b912ed010e1e1830b05be018c61f82910736028407a89d10182192c2e180e7008501464538540808b2aec0178051008a14ec04d40518a760142063c9330c620b7c031833f0ca6196c09180c7033901463d380f31266060c318871905be018c1e083bd1332179c51386930a7e05ac50188250b4621545f689ed10b6218455a8925106a012c5578541023a148c3198a0f08e623cc3df81dd01a6014207ac09f1859026e4cc802f05da18c438c82df0f4e018c1e083c50862025c18586490ca2264449481710cb60784094819d0d12037c34687890ae2054c23b4045957213cc38c82df00c6289c0ac815301ea14ec022896b13ba0dd404d40458f4e1c64318818309e62ae403182df144e14ec0178119078a0c2c2f381e70a7e13fc2848a030d260bb408b84f303060b7c55a855d03121e843cd8251181e1bbc02240f58a76056438c818305be018c29f84ff0a120ef41e085e701ea0fac27982ff0c3a040c47a81008313025c0b587bf04e22c045d280e9173626d4324832d126d04660c183ab156a04646c9409b91ea283c293809b09cd056631887a70f12062412c871903060b7c031853f09fe142451381ad012e0a3427981830756040c15a892d012a095408c8c210c922f1c0ac8934835b079c55a81631255062629d83c103061e24146871905be018c29f84ff0a12040c15a802f0c621e9c1828cd912560a54133414992de1cb208ecccf0c6501d64b789ee8083060c2e8402f80822af43d3802f126601d40a988251572294464e856d04d60ffc3c28a208083) (ReplayFast.packedGroup 6 0x2d9a092c93d110e214208ec949084600d208cc63114fe072a05fc2ef017d045e49e85f681db200c07640f5883e0cec6cd40659c060192076ce110c9103a62e484c0819f345c46440c394fe273a021c171008503060b9816f0de102fe4de89bf0d8a2aac193409182d214340f24087815220d46438c8c810710f455a8775107a2b72017c669005d01e66378c6c808f2aec0c184f3199218742e1804718e62124425864e808f107c1bb804701d2333406780ed010e0d04460899906f1019628085a480830ddc4ed8725010608ac4be402f957600bc742871905be1e9c031843d19de045c020882900ca2b8c0c1807901ea037406480910ef6244c0608071017e01040ab87190f4e00bc55d882900ca018c03c80f5019210f4048891300e211dc2e987cf08a22a0c16f8cef01ba030419581830dee21bc4358e3b01862ae45168a2514ea38e411889b881872a0419987cc817f2af479e80bf19d205e472380df1ae2032421e81250231024655d80411052055c03280630e322ae403c80f50192037c0c1843d05be1e9c3c983770122055c414806305be10f467787190f4e030c489886f10d6208c038832708ee114437381290dca0a5c14789af136a0cb47064091957a04745288e3d0136239c655888d11a62ad44c88745106a21bc0f6867706c205ac64a8003012104a62db8d791bb103d6017843d0c3501e621e82df01c22b7455a4065808200bc55885b7105210f43d389131572026436c837718ca32ec2fc85968083045c017806305be10f46778abb1d0a1c643d380410efe1dec3c18d7100ca2af479e807915c6060c05f8ce902f2391c1bb8c6501ea03740608ab90d863bac6fd871919fa002c63a81131a0a1d3420e890f0b42360c68b81fd1a6613dc63083771daa10f47888abb0f4e04641cc8125027a04fc0b885c100e21f2c2d38c4d12360d7c1a78635023504966fd871919fa002c63a81131a0a1d3420e890f0b42360c68b81fd1a6618dc55a8ab912d63c4455d871905be018c3a28163061a039c38d883113a212a472d411986ee018c16f843d19de2aec3d3897d107a244c0388ab5157210f43a280e71c720d444e88c6f18b222143ff845d093e02dc47087e281832aec5358bf712fa1a5a05fcab914a200bc21e87a70d5a27ac323837702e6319471c8d8f1b6901e6020877b0f4e026455c4065808200bc03c8ab100c60b7c0608ab90e3210f46778abb03060e3c3bf8ab50eea01943a2897d1a6e05bc073847318b202fc47b8a6c81eb10f40318118818303046ba40798e3201043bd877f005e018c16f8abb0f4e16dc55c809900cb10f45a5818319de2ad43ba8745106a25f469b891308e618e433b864e8083045c6fd871919fa002c63a81131a0a1d3420e890f005e10f47888abb1d0a0b7c0318065156233a457181831b06345c0fe847901ea2af479e8ab91daa294409280df019235c46308d3309ee0ddc08e8eeb0d8625ac04d888d0b7e32ac03c8ab51a96264441a83fb0082019c08d412580c610f408c411d8306152c55a40f580c62aec16f843d19de03d43ba897c81eb1c640328ab1005e047406f806305be10f46778abb030603d406187a70f26037437b812302a603244898acd00e211dc2ea8451096e1b9c3728297051e075c09c813515722944235837f1a49048e0a98ab91576250403b87f314ba11dc22886e70dca04d409c839912b225f462c411d80c60b7c21e8add1569046616f8add156903d616f843d01c22b7455a406580c60b7c21e8cef157601944be8ab901ea10f455d806500c60b7c677877512f903d604d8cab1a45019621e82df0f4e018c07a8abd15721ab452889eb16ce019416f80e115ba2ad2032cc9d12d6026c3cd889d065a0bc43628ab515ba22fc2d3806481eb045c2db802f00c60b7c21e87a7071e190c4628cd712262a34324809701ea2ae208bc02f15760d1421e8377083e105204ec3771af500be412809d005e2ac43d38ab901321df455e8a5114fe18c46868e3c813b027401789330cb62ac43188aef0bf217fc55885b70f4e206455c89eb1786361437889dd0fce05cc71f409d805e02743d3877b01322ae2080c2c3006903ce59189e28133026455840eb811a374a04ec09d005e2ac431882df0f4e018c55c86ad126616dc3fb80f30efa03ac07aca910b6e179c3f3803b0bf219240608b2a81df0d1420f898c81d72ad455d837b068a107c10584730a3d02ee45781d2813b24bc301802f156218c404e865b15dd0276318802f15620b7c0318a8d0b6e0274064819c81331ab43fb4045956a02a42ae8e08805f2094318802f125e011453f80990cce2ad405d85fa818f156418b4099808a29fc55e8a7714fa18c4017892f00ee1c6416f87a700c6026423b85d30f9e10f407740c3957629ac3f8409995721fcc52e8abb030624bc30187a706ca16b46c381e3013a067407680c301d6302437b81c309aa05543b2853706b62152022c02f008a0e4c1c78abd14aa3902022c02f0c6201143338ab512ce17ea022c02f0a8a2aec318802f125e01dc38c8603018e11dc2e987cf087a0b7c3d3806319de2ae43f980f51572297402286310f4e0edc1cc86a512fa121c14c8c5918de11cc04c40f5924a0cbc07740c78f4e054c2d680c70f1103be55a87cd15ee0bbc46540bb8726249453f838f1579027649786310f4e))))) (q (q (q (ReplayFast.packedGroup 6 0x31d421e822b0e92181c16f80c71dd62ad46a580cf0aba2e84701814f07d2385c698820b15723b54361849512d23c440bf8e4708ae12c45d88ef71e121f6433184831a0212d47828ef31dbe127447f804b0c160ec43ed8131191632242108087020a105a115c5e1156905fe0038b4c818f0dec62780c6819b03346c68abd06f617ec55a40cd8c621e9c116822b156a05fc0668a7f0bc1033655d8ab50c6203343a485e082ff2ad40bf8a7f0bc105fe55a817f0e9217820bfc17f15760cf4116837b156a157428587b905c2323c22384ef07ce2eba115cabd14fe1d243038d0d107e2e9c55a8abb0e92030c53f86310b0624cc5e085f90b02144c1bb89250402197c057c50b00c2112417080af0ba21d140348d0682ff2ad455c822d157605fc488822a846318c42c18933058a17e46788de082ff160c4f585f902fd08b655d850b0f4e2ac40c1822d157a29fc3a4860705be35b455a8af5157237fc684422d95622aec0c18ab5122208ae22482e10bc5084e3ba8dd6831318940a181888417396c483820b1ccd083672d8637127d082e29888830af908266458683191107d6054843d15cd07be0f28dab129216dc01a41e5887a2fea0f1ce0f0f16116a0a9ce0f1b3e054a0eecdd51a5d075e1c783931b8d072e29a887d089a351a086c10d15a5072602d822c838b1a0c32741bd870e2b5a0d4ce051c2e0c220c2c78b08b505d66af828b1ab90256211809482e72af44b58d96812b02546ac82fa82a71e2c6bf41239daa396c31b8d6481d3379424440c18cd631bc47a8d1e814f24c419340a18a0a060c0f74089963627442888a6d1bea38ec59440778f4a27ac37e40478aa214aa021cab119ce1cec44440418356002c55d86110116275434c835706aa1af2005c0630016189407081bd1569002e55a800b01161e9c0218abb00162504031838f008e30245588041043e1d244b2801708e601dc0918a57014e23a203bc65d107501060058abb008e022c2e68c091562018c020801700ee0284044812281430e3c51a40778116002c55d80470b9a250403b80410182302455887a71572026452e87f3071e15743018cbd10762e644f289d101d223d458d863f13be3674420873713ce20e40e280050ffe11744858575161626444fe80a1166d010e55e8749088a010c2e485cd02a62ac40bc81730f2d010e0058abd0e92022c3d38063037a0724656848d151a010a0b9c0df1855054e3a4800b1282180c0458aef0caa195c289817482471bdc4be89a081d30e3c51a404198122ac455c87f312821e9c003863d12d62e7c0bc8797112a13e402086ba81832ae42e4840905e6277407489f113a20fc42f04047871e2aec005808b0f4e018c0de81c901b2037454686f7156225940c1848d0e1e048a021c70f02f1002e031800b01c218940de8ab480172ad41b68ab518c212140608ae30086173467e8d051a32137c0a98ce908f6345c0fe800b121e391c0c28f3d15763c4455e85c9157225ac52885c318e62e1c58d818913a22f6435280270192396c0b980df1ae234cc24d8e8506c61ffc288857506ee18dc32e843d008e31dc418836906320c3465441739d0a0ddc31b81d3071237ec23c88311a6630ac6b84153830a2af402185c30225032655e896b0191030602185c906ee061455e874901161e9c55880c102a6108c6de41539562061455e80430b86044a09fc7ef1345044e55c89eb18e503262c78d968183009c36c84608087010c55a4071868a0272021c1d71c1e31d408984db087a1e9c0458abb030a2af43a4837713aa3c443c58f3d1dd6018c0b98af70e8a0b8406f848d18c2039c6b8860702a61c3c7428cfd1a0a1d3426f890f01822b8c41a8ab91daa01ac3618a5112d614440d48ce91b06345c0fe8d33093624e40e5813f000616cc03880430f9615044a4891312362c4c414834506aa046c2f380c910a50306031843d15ee1d140738185157a1e9c5588ab914a225ac4f586ad018229b20e5cab902a611dc4e8845117b21b9c35286e483532ae452881530f4e1b6437586ef0352072c58b41d7887a1e9c0458abb030a2af43a4837713aa018c1a7850b1a42126463780711c722ad4073874483a710e40e7c34f0c3506160d58185156907364148912839717e4021418586f615740c28749133906160c28abb0387364c23a847306f619e469b4185830a23d46c941859266070c55d837b011606140e58a7f0bf5072e3d38797139208bc06f837c830b2ae40c28a510bc1070e55d8063037a036406e86f71b25070601588c6837b10f40b940998342060c04c408381062ad20c2cab90f4e2ac42db89eb0d5a1dac0c280c11b1232e20d6c933154901ae09e806a833b26044c48b96831305146b14185827a050c536417f92662ac46c28d3b0fce37820bacab514aa1d2430187a706be281c35085490b3a3064266816b135505ce1708adc81070b8404140cf9a96033c55a41718d6205b4699891482df0b5406f82b082b31d2453f895482af345c30a408b957600bc3a48abd156a1de43bb821f05be1e9c031837b157202642ae8397002e1e8447a84730106196c2e185c916a61f9c0ab808b1342295c59686f682af2ae46da87571b89028e41e80a306b9052e1a7851c817f02fc69c40c982e21e9c064883d00e2169c1cc8847057e0d7a0a4cd310af904e63d38a75149a) (q (ReplayFast.packedGroup 6 0x2ad40e48a84807b010455d8ab100d601dc2378087007a329c55a4087887a2aec0208ab1075e01ac03b847108de036c16d8ab903360ddc0778c4f010e186c0f28829099625f44a484d30af6029407388d10a820e9c1cf8bbb14420a7405940878f4e010455d83af00d601dc16d846d157a1d2455c8a5111ea29fc2b489cd062e22e445b8a11048e275c389879c80ef029c03588f5008202f403b837715721ab452887a50e92340c0f280df087a252420589eb17b216dc4148881137a04740928af90f1e06ac64887690f0901de03b8abb0082066c0438ab480ef2ae4053874914fe010405e800b00d623d45288077037a03bc55d40d181be074a05ec041156a2ac406f8c2a814f2af455a855d008208bc16a8abb033601ac23984750f76355c12982b08113034405e4049957227440248510810f0ae406a8a0880ef18c411889eb0b6e057c5e08a6d0db205ec03b406b957601ac1a28041083e0ddc4c6406b956a010455d806b03360b544e9406b9572053c4f5808914a21d2435687a512d61e6c3f380870082037c55d814f029601041d78377157227ac0448a5111021e9455a806b028203ca043cd3b014e2da42fc85a7010e1d92079c43d03de20a420540899b520102035cab912d629440208abb075e066c0c4806b011238ec68f8c6d0e6e20cc2d38a2a811306240358ab912d629440208abb075e066c0798089089a244c1bb840702fa2f22044ce1315f22e1c044415186aa0e32079c4b9031231cc03580f2829f01045588ab501be30aa0a0c82500820ebc1b680a915721d2453f8dff12d6294402082db126610f470981bd07ba0fb408d83511b6a039c6438b7b0a820a8c142412991422dba017c8b914fe31fc3188749117222dc2b68a53005e1b6c1dd412385c62cfa08dc7ff110a1172020cab506da010208bc4750281044e6fd8e0f0f163602074ce0300fd03362258e00815f3c241058bb2808301e402040a795721ab452887a713d62f0c69d8b168117252420f8823180501e66f787a88083010455d8079068a027203cc00b011601047428c611ae237ec55c8ed512d629440538625031201ac36b80af14f63c4403c8511019a03a42db89eb0ed622740898c6d0e6e26f44df85ef0e7a2aaa074c3770c6e391c70786c3156a3bac2428e5b156233a457184890d6205b40b88d3312723cf463386190aba28946bf893f1cce031473e896917ce2ec477b8f090fb2198c2478d01096a3c147798edf17aa115c03f8e031c2a033c23d8db3101e33f40b58b82815f029c312808b157225ac6fd874900823a143d38d710f3e30e43cb87c7015e03a44f5889d0272045c63640e998c2121467e8d0501d205b43588d3309ee2ad455c8a510e9203c431287a713922aec04c86c31daa3bac72d8ab119d22b8c23d80cf1c0614042a3820d018a25a405f807f0416115c5f38bd517623b7c77b8ef31e123c143e88663091e340478884b4819b062403585110c4a1e9c3018941151a2e640bb8c6d02f220e45008b28815f189455c8a5112d61d244a087f3112a1d7c41d8b9f0d71029e0458ab914a225ac55a80411d0a31842428d711576396c63a80cd181216dc4f5876b113a391c44081390c6e0ddc3e5819301d21ac40b68d33014e29ec78886c5015e0d3c69088030c9d02be41881c31e79029e6b88c61090a31d40458ab914a225ac066876b13d622043e5819301d205b46fd86b11a6613dc020837705f61f9c55a80a9087a2aec3d380990d863b5477587491d0a03c424b88d30e7e33f405781ff0926033c788811b014e3cf2066cabb0f4e2ae404c808b156a37ec0208e8518c212146b88e5b156233a457184890d6205b469980cd1e22053c723863702521214244816d0d6234cc27b86191e2231d455c8a51156a142c109834f18de030479e88810f96048c1fb80cf00c904a641880a71e7903366b88c61090a33a424486b11a6605b45588ab50152010421e8abb0f4e2ae404c808b14a21d247428e5b01e204a455a8ab914a21d240788c61090a33a4244816d1bf61ac469984f715622b8c054843d18ea1b0c4b58ed51dd6361c0eb87f3112a1d7c1ee8b9f14c6297c0bf86851e7a2cf41fb8399019e077406641299c8e18dc1bb88d30e7e26440948f111062029c79e414f815210f4528896b0e921e9c6c381790bba2d645a68db106ee224465583dc82530b8404587a7157634bc567801e819b3c4408d40bf86ee10e44888af51a0d01e655d87a715720264285834f1a4201e2053c1c31569022e55e838f156a02a4170855d1c2a09ec12685248083010455e87490f4e181c0458a7f0f12033455a8ab9013632745318a5f0e9229fc55c8dff14a225ac31887a71266209405380bf17b21aac352856d02a20754327851105de39144fc80a90395041663a87da808301046c685e1156901060208a7f0bc22ad2063c35f140e0eea043c1e11489010604380cd0b0617e455c89eb104a24cc0af86310f4e0104162812913ba130c40282f1123221fc6f18510810f021c53f8104810f2aec558808709e6031a082c5e11569031e1a28c550c3a11cc45a4087819a20943188087175227cc4ad80410a6a22141a885e11569021e31b8e5b019a1e2c7078c61090a33f468280e909be2ac45718ce908f6345c0fe84db121e35c4699849b127237ec6338a99127e0dec55d81830f4e) (ReplayFast.packedGroup 6 0x338c6d9894d02d63652026cab902be054407d821300f618dc72d8e471a6a318411e8d3d090a032c38e8615156a00a46a58d53028235c46218153158a071424d81e90c3224fc7078ab3156231d46748cfb08f609bc0d48e4f1cc636b425984f3154e0b2405486c312d628047758a7f04fa1adc2328d51009a1f2c3998c7b03c608740eb414f9c56091c2cf8aa70f621e8c412893312d6280453f86310a721e6436f856d0bda24946d9894d055e35dc4fd870b0bc9050607780fa826f256c412818a80f725ac5598a01156a29fc4a988ad085612a423589731012299462f841f01de01ec0b5871119c6372c693407b826e01ec41781470b3e326203dca01101201ec53f86d30282053c3888d2680f72ac45328a7f12a6317c4b988ad12d618c409b882f18fe167c1b982710a7a28544e8821d0e1a000c03d4137940229fc3188877124a1c2c49481368427084c07d815f02a22acc55a80a9134a0d1420f87eb04962ac44c188b484972ad453f87ab0da600e40a78aa705be087c3818761107a17d2109c0fb01df0ddc07740fb82be05443188ab91c8e383c69a8c61047a34f424280cb0e3a071467d8ab31bf61e2c4998825023211e449c8f111cb6186431b893f04d22ac4674847b051635c46998113158a0a3463a8ab51a9609bc0548d530c16092c47f80a51c9e369c731821306ee2ad42b38983087a2dc434088d107ca0fa405e804b0ac60764506835d009e15040b080fb09f61ba425284d8842712cc0e88eeb0c2e1b0c4b88f0904262b62146c24714fe009c3a88c2e85172acc55c815f02a218c4499882504d22ad45db8ab084d31eac36985b713d638cc01a82fd15d625120a8c071156631842428d350196071411e871d1a7a2ae40af82690c6e1b0c7758e851c8e383c6fd878b050a11e449c8f111cb6186449f828b1572057c55a80df02a10a2e6b88d3302262b145f384b312d22ad46a580291aa6310c0528e4f1cc62f5c30b8f0915b2084a0a8c2171566280421e8b9103ca05445db861b14e2252442e8ab10b6220a460182c90da6113c3c685b71a3a2da47194285940225ac65984a913822ad4404842b048e00fc2c7859f00822da41b983630a2216c42e285b310f22edc4af894f1aee210c53a86c50bee1cd42f7427192d6119a137cab50052352c69a8c6111e231e40a2cad5097e22ac0a287ca84d71eac36985b713d61e6448685d70d4637f2134c07102be2ae412a8ab284cf3b540ef4255956a159c1238377087a02a412a821913061c0c6518ab105ae1eac36985b70fee16740708629122e15e212bc98304ab159c1bb843d015219e430d8aff107a0c7c4cf83a3180103560d181a50f7603520afc255156e057c55d41859c1e061212acabb156e2ad45db8ab5156e085c12a8ab915662ac45df85b713d62adc16b88251266037c0a582ab1c6e1dc45e68c0704ad09665588bbf0b6e27ac41289330b121aa412bc5790c5600d212acab7156a085c0a5815181be1f240a881a483cb0ddc0f242538f9612fa128c2c90b11093655b82b70791092e4638ab48483202450085c501fa1a744148908847f18dc0f7423d890a229211bc41d0e39075e4b488ff03860744241861703ad08ce7078dfb18ce029411841f58c1607d2118ce03041a082c0ef422f9cc612cc5eb861703b907866fd8e5b014a380c10385470416072c0f0422d9576138c16541ed83da1222115cd0b0e461d2a109cf051daa2b7a0bfcc810d8605fa103c78b0a6107e63c58a9883eb23fc0e8417f92d205fa0f0c49503c107be4a18ca503bd07b659784268327042459780a6817718c405d417f83263c240bf848e83bb25c40ee417f8fb205fa0f4ce0f0f1624e20e4c1cb1cc603140e481e192d22f9c0e18c810906075e78481d683bf03145f38969190207760e18f09091e075e3ec81bc83a339e424e41cb9cce252a0e4ce671cfd071626d890e83873cf43ee41bd9e7a1fa20c9cf3f0fb905fe79f87e882f7025c2bb417994fe2af208ec41f023904d609a85ce80d72b940354171900e0d7a0b6c7a5046d057e1bb80ee824715940914011802207d2069c7b501a502460488ab2824304840e8414f98ba2ada011c0230629052e66d8ab682831fb455b410d8f821322079c1df156903a62b285ae81ab086c10340c796762aea05ec4f1076502ce5b480c6814f064c68c40a59bf603a2024c88b0091027e4b08584812b258443f408f82d607e2043c1e9156216d45504077956216d451f406b83d207b45018a22808310ac669403d8aae0b9a017c5b30389006e55d804100d601dc00d802f01aa2ae42368abd08de11c447a82fb0fe600f455c846d157a23d452886ad17b21d244d6852c807b11541bb8095081a0f1c406897c805f2ad40358abb00ee2ae400d86ad0f4a00bc2368abd14a2141447a804103360bec4f581890b6e2f643f78237166600f455d804100d601dc55a846f08e2362a01ecda505ba1d041b1401b8f4e010455d8ab1075e00bc035807708de11c4282819b05b6036c01e846d157a1d2455c8a5111ea29fc2b489cd072622e445b8c971b7e0c5c00d87d5013e04341ed84a307f100f621e861b06ae023a017c06b157601dc238804108de036c017843d0c361f244be402f807a2aec0358077008211bc2368abd0e92141447a819b14fe18c44e688b9116e00bc529869b1bd2))) (q (q (ReplayFast.packedGroup 6 0x14ec148834f1c42142c0d68bdd068e135c20c812f0a9e0b4c05a89b0825f097c04688c30b7606ec13140f995760a5c549847508e620f43268115017a0e0c29d829100260d3c2208e21035a2f7420c8ab503b215442ab8bf3141a01741a3861f0a2a03e409785bb180a097a157c0fb19d10a5e14b8abb055a364c55a42ad870611d42398d37055325f40468dae854b03643fe429d8b6e1eac54881e30c910a5e55d829704a22ad214bcab9022a0a4408c8abb1566004c14b83830ea21d4c5198ab505ee0a644058da0852f2ad45db84bd03b2008c14c8297154d0a660ec8ddc852f2834164804f1add0a5639486a90da6191a149c2b701be2172148c115055a2aea147ccab0d21098655b81e9160a004a096cab113d6168c2bc87e714b1045608a853b0c662ad208acab1022a1eac55c8abb156a1ce40d5812d04c225241c18d9308e611d433c8e2484c325ac55889eb0b6e38cc3258dc90b4627443f787370d520acc50b8a44825b2aec55a812d002609460ec80a9087a377406e881e825b045455d8ab503562ae41c18ab10f5627ac2db834f08823134324864b012e11040ec853b0aba02a46ee83ef01ba207c40d8ab3025a1b24128418b9dd61b0c57440218032008208acabb0706045455b8ab9156227ac2db80df040a2acc00981ad03d2189c55a87390b260b5c0c5818f1c6e12f44b58a65051d045655d8205156e004c08a8ab484a3098c130815504a1045616b8d930f9211cc23a81151bb90a3e17c86f484570b243d58b6c80432ad401089f5161e3372021cc790456001402141238a12048a0a9c92f02a62adc31287530bd21e5a145cab701b62c12140c75311662052115cd35156a352c014822a819b14142b080cc84a70ddc21e87c91795010e6738c610086094a115c22b18f1009e056862514fe20fc013427d91722ce2138c829104a102a0d4c437035109563d585b7087a244c1e78cbb03c6168a125c9b307f1040655885b7020108be63084851a6a032c38e42138d92053a0bacc61090a12240f68df719d1042657e8c42809b34d463a8108805734d4015804c8213042469e8d5302ea310a0e7ca7f0882073a0fcc0cb038903de4098caf01ed07a61a781d683c7179c04b88cf077d078636981a10551075e06f84410c35072621a81a98832105a0c5c21703b206940a5417f888220f430d414f86c21504616405780ae04b466341418082183c336411581b620b2016ccfb005a2aca03dccfb156631845588ce908f601ea057ceeb02fd004e0098ab5157a157410e85da80f7342c592807a809b359c33d848a802701340a08ab30316004a03fc95f0bf900b65588ce70e6219fa009c01312d62ae2009c02d15762ad439c804d02822aec009802d157201fc1428ab280ff2ad40578ab50aba08745598a01035601fc55886d303ae1aba057c739157501fe55d80a9087a15741c78ab3176e053c0ec8ddd073a03741ab840e805b2acc026814115762ae41a6802d04aa01340a08abb15720d34038402d80262aec026814115662ae41a6843d005a013455c8be91cb605041a686c3156628047758ab515762edc6b88247088a084c63a85cd0c4a150c5ac835f146e195c655866506ee36cc2c2402d95621eac36980fb091a0d14209401382822acc0098abb156a1f0416f8739156a157405480f302d608741c7843d171a1b2c2fa80dd01b23772009cab9009a2fa455a81411566013455c8a4f0026159c671847d022a1e0c3e08b7f05be10f455d84a7095a12ac3e280dd06ae332c2fa84dd0059004e55c804d02820d3455987c118ea2aec5f48e5b00261e0c6b8822f156201c407d4013957201345f48e5b0d862acc5008eeb156a05041a68e85149e1f0463a8c61090a34d4065823d0e3a071469e8615093607a46a58d5300523c447078dbb0b7a338c1c9816b1b66354435a87cb163a35cc6cf81f9015e383c69a8c61047a34f424280cb0e3a185455a80291a96354c55981410f8231d45008ab9009a293c6dd8ce302d635442de83931b661ad43e58b1d1ae6367c0e2849b03d207e467d8be91cb61b0c775834d1d0a2dfc7888abb0fca16c40098bb719d235c40f187911c0a01fc1038e5103923b52057c6c1127e3b540f080c5102225a465881c31ae2120c63c81bd1c0a06a4057422f8d863bac109ce0f1a6a318411e8d3d090a032c38e86151a96354c55a80291886367c0e2849b03d207e455d824b03963a14788804d00e218dc07d8ac519d22f9c109822e815f02bc3ec402d805a19aa135c1a91c9d092e7078d9f040e01c405242139a6a318411e8d3d1a96354c55a8029188633ec559847b04de381403f8e5100e2182a0b0ccab04ed04563e082df0b7e16f41c9843d0152338c340873f02c220f42fa8c830229075e06f8ab5156610f40548c1502d629c435f418b8ea21d4c2228cd282bf28044b58cb282a722846f641518346302a039cab701be0a9416b82170ace10f461881450152117c039873f0d920a040b087f8828b0b5c06f85f482832aec0a080ef156d05060268ab901f62adc55882b7031a2ad410b8b6c81f71fcc4f58df2809b01342f08ab4809b013455d407b98c20514685404d82822acc0a88ab9042638ac0af82470b3e2a9c53f826b1e2224cc31880fb104a10f41bb828d12d6280455a841f0fd6053c16f87c316fe01342b685ed124a) (ReplayFast.packedGroup 6 0x2ec0178c9e83432aec55a838308ea19e20cacab5157636dc07186310c8211d407180e1070625f468d8633076a10ea00acab51b6e2ae400380e3156a2aec0048017070600542ee834f08823134401847508e632a46cd883d14ee29f448e82351c1a23d42ae863301520e941da83e317722e8c1b288ed16a62eaa05dc1891b4500f67068b78802b038c55c80070706002455d834f10062ad405d87a715660c3404c82e10a1600f40d0801f18de065400a847306a506562208c4d1952366c4908e2d185206520d0cab90132142c0604017956a2ae455d800701c61e9c004801b156606842ee801714f628b45128a75035601b466985f9192a1b142628b78802f0e3c55a855d15760e5c00b852508e636c41d283ad1b5e38920d0cab50e722aea072c2750d4e068408a40e395762ad400380e3157204540d0859281c72ad455b8abb035a03940718ddc835b109455d419583aa06541b1418b8d8a3252004c0070012062c0c88ab8831706b40dd80071566006c0048abb00da2ae43a48a511b0a22cc5c4417d940e28641af410590822c8c71d887a818b281c1af85971819017e01f8d848063006c3a4862911662a6c0558dda801306b4003806f0376017c12381ad000e0024018842b14ca163c27c8ab880632aec1c1869f1569002602f81ad000e06ec004855915760e3c7134009957601b455c87a70f0e0e3c2ee8cd300621e9c0d585f9192a25ac5288a010e92062439b80090ce219cc33a87ef1ac238e431f8a2913ce1162018cab50aba00c202fcab9000e017c0dd8ab3003606b455d81830496002c0d5806d0e9229445c488b31daa23f47238e0f0f1637ec630848519fa07b426f81c5156a1ac423c89390c32352c78883830d86202477581191d0a2b8c062800703762acc00d81ad15760e0c08c847508e620f41548612818b011c2438d71007634cc674811308f602d406780c5014a25a472780f917ce32047848ad903163b7c087860b178a05f405e86790aae0ec45ad8131013e0412125cab5157611b42ad8bc4837706ec125800703222ae2125cadb156908be6308e4f1ca2391c30580fb18f233a425f4143929224cc0f2413d9562050c09e8b4f13d60aca0e4c8850a221cdc6cc41bb95662b0c55d40fd9402202407e85dd048e32841b181bb023625b44ee88dd11aa2d4c5b48a9a8377280440480fd194227441b18b7911b6046a0dbc9d106c6127c06041ad8a7618cc55a41a99cb618dc1e6416f98c208f42578d17191632245e7867d0d1d028e00d8ab280bf001c55a805f035a2ae455d8e21000e1e9c220805f156a0d3c1c1819101461d246238193087e037c5d6818d059e10840ac8347020636c2051c00700be064455a8abb069e0e0c05d816f087e037c5d6818d03521084051416f95762ad40b7800707060d3c02f844109da177471087a7189a31243a381b70b0208d45818a110b5a30342d48b650902075438889d10eaa1c5c3828b8f0d9e23d41b18521100213a20dbc441069e186c06e80d90dee0e5a0d6c30f03222ae2051c347014505be1a78db1097a005c31983a51c4902ee29785510a49028e1668d4f158d011e297804680bf2aec559850b156a0d3c1c180071572017c55d8ab9156a0e0c559850b069e001c0db8433014610fc0cd8a8b10ce31bc47a84730c8a1eec0c4816f035a2c4453689d10f4222a42a887e7045e07245f840a395662aec55a81b715720e0c285834f000e2adc3d38189013231bc33588f50375017e170830d15861e9c00d809918de007c26b866b08e632a441e80a306ca017c05d81b51a7508be5588d850bf216620e5cab305c20184404824a83772ae4690855d16221e8453641b781c218945604193996a231462441918d0e2ac2097c5f90b2904565a08ab0805f039c0178362821f24040db40f98c6e329205ac637128502be12f83c11bbe0ef2003c007157611b456540539ae2014c615405d8b761fea003c0070bc22ad2003c05d016a02bc55c811500262ad42ae838f000e2aec0c18c6b1b6605ac07c89ff009e0a6207cc96b12821fcc55d8a650c1a11ac5a78a030b66386c629882909ad017602e853b0c662ad202ecabb052202bc05a8ab51b26146c23984751282189402e8114816b14ec1c18ab50bbe2aec05a82ad1c8e03e455d80b508e611d408a8ab50522004c6c58d7118c2121469a80cb015e05d438e8d33022634f43c58e0f03f237ec2d089390c322b8c76a8f1115721b0c7758119051a009c72d8cfd19d218dc0e5847b158a11fc24a80a512d2393c7318dad19023c2456c818b1dbe074447f88f10c1503e655a83830a76177c05a851b15762ad42398475022a0a4405786251a42017621c834f0a760a6441e80a90322013c02e851507de35bc2dd86c9160d02d66c98ab4815f2aec14b8a9308ea02bc4be808d054102be14b85e107062aec14b8a9308ea11cc41e81a9022a03e41d880b51c1e31842428d3503f237ec2438d710b421e2c49c8ed50c9a02f463a8f11157235241178d3318ce2a64057811501f22aec14b83b1017a2a4c23a8473107a19341c1853b087a0f544c582a508322fcc2a7805b05a6043a057ce5b0c6e22642aa893f02620a6c0c98d3d1aa6310c70180a5041612540578dad1b4e398c3058e4f18f2391c15784be816b2aec08a80f903060a5c549847508e620f432680bd0706)) (q (ReplayFast.packedGroup 6 0x1616f86fb042a1c1c380800505ea17ac3b085e481572ad41238abd007e167c36987ab0b6e167416f80c501aa039452886ad01a61c042eb89d70b1e2a6c2fc80ab099a12ea072c01303b2260c0c1897d018e114c0df88c281ab213c37d87090025031655e8a6512d61b4c3d58247007e167c21580411402163c1b984a90ade2bec4c38646818311041a78503011d01f62db841104e2047203acc61090a2acc67e81ed09be07146fd807d1ae2168400a8075003634d438e8d3309ee34f472d8e85000e03ec72386370c3224fc0628113158a2f9c25980c0818b2acc062801500ea006c55a8ab300c2142c0c182e10046244441a8037036606c413240c580ea396c6308485156633f40f684df038a37ec03e8d710b42005400d8d350e3a34cc27b80fb1c8e186431b893f1a7a3a1400380c502262b145f384b301832acc7428ab51a962a140148d531dd6310c36180a51e220302062ccfd18c2339c23d80751cb6121455981ed09be07146fd807d1ae2168400a801b1a6a1c7469984f701f6391c30c8637127e34f42db8007087a0ddc31b8e471566006c69a8e5b1d0a37ec55a8d4b150a0b8401480231aa63bac50986c318863c447018065158a2f9c259803118821b7447883250e76307c0ff8767073621c468e407793d616dc2d1864b1c6600d43f7887110da0d8c4dc898900ed02b63d585b701c218a4316857f0259023e30d84dd01b203745fb408b96d216dc05680d480eb022c07d8e4718c212145598cfd03da137c0e28dfb00fa35c42d08e0f0f1624e430c8007157a00fc00a87ab046e2a146998eeb02261b0c4048f1101ca060c07387490d5a002c0b988b311c60314503858500ea191c501808e81cf2a147758ab51a9618dc7428d35005234f46a98c43014a393c0f78ed481cb001c00a8f1101f6391c630848503da137c0e28dfb0b42383c3c589390c3208dc69981130d86352c31b89eb1d0a01cc69a8d3d1aa604240528e4f03de3b52045cab3156a022c1a78a851012001c55e8a6512d600541bb89eb0f5616dc043813d0c521d4c4598373112214443a18d2104aa21444388a8881ab258455e835f0b1e183c547817b112223bc3a183ed03c60f044a485a2819b03e405a8be709661b0c018408b95660b840c1834f0a16007c0dc84d680e72af403988b102e5021e01f896b13d61eac2db8a590d462da40be859710ea21a40ce84a8810311041a7861b01b203745fb83f3070204146268e3480fb2acc00a8007157a0b6c06f866100fa2acc0668505002a0ddc06f843d04e20794045842102860b6c330819b04a60e644fb816516d2093c0fd829c80fb0adc1bb80df087a09c40f2808b13d61eac2db825307322da408e8081027901ce69d81210191005655d80e5010e2ac400a8ab9156e063c039801304b2066c1154073956a2adc06f80d5031e03f455c8087156203940a8893313d616dc0038abd05ae055405485f5105a01cc71b81e1000a1fbc17e86c90df621344908bff12d61cbc395807d1126039c2f840d5802a035410280128103020460d40d5956a2adc06f80e5010e2ac40c7863b0c4e03f455c8151126627ac2db8007157a0b5c0a58155015238dc06a82fd0b1219244ae892112d61a8c0cc8200831f0814559418b83a200c20aacab705ae24cc55889eb0b6e052c06f818f1c6e0aac37a8bcd0c5e18ac32c415193d61f9c3d74117973a17ca082c381063503f60728ab9010e2ac40038abd157603f400a8abb020a2ae40438ab101ca2aec1bb8ab713d61edc2f38503069e0c6c1028ab304b20b240a887bb054e1f240d24105840a004a07ec96b14ca202407e8abd12d616dc4f58825024a1edc4568933138626141eb8a7314f2248c2fb87b3006903f65bc82051565039e4a389e881cb005455b80df04c22aea071c9ed149503066208030810f2adc15b8abb031a2db2023cbe7096600c630b81dc805f0c941918186802f391c6048ce8802b2ae400a8191156e2aec06f824c802b2acc5618aba80133b5455c8eeb0d8608ca003c007002a005c55c800707060054355800911ea270c5ec8a1b0aba2ad200bc06f1525005600380e30f4e002455c8017002a29ec5168a2514ea00fc0d5802f00622aec55a83830d3d00c602088090bf2062c5bc402f800e00240718abb156a005c00a8a7f14f628b453a802f157206ac06083830f4e2acc04c808715660b843d380990706011c57886d10a0a1a640188563164e14cc1aa805f088638b40d7883d0821021e0058105010e06241284087810e2bfc5ad89491c1a12a2060c47508e620f41c186790c2500be0718009002a29fc53a8a25145a29ec55c800707062ad455d834f10060394174802f15720e0c1a78a7f0f4e026428587d70cd611cc654402f956606440e7844115fe036406e8c4d08421bdc706804704ba13744db850709fa2b1c168855d015223e200acab51b6e005c55c8015156a2aec003838309da00bc54e80e3032a23d423a8473107a090433c89090d3a018c06080e7087a187a060c2470bba03f41b188230b2e0be408d8b530bf2235c46f8576805f2ad40178db6810f0d544148ab305c2144457c887b0a6a2d845018d91080e2ab441e811702c612440aa8086805f2ad400380e31576005c55c838309da00540ca8ab308ea11cc41e81a10b0e002c40489090b0a280c3d380990182) (ReplayFast.packedGroup 6 0x464123826900ce25ac5008e2b0b3e2a9c164870d003a32ac078813504010076054837703b225746838a0d009e2bcc00e4059802a000c0038abd004600c455a8bb7051900de7288e5b00ca2b140664031802a008c0018ab10f560962011cdfb0046383c5598015000e2af40018119003631842428cfd03da137c69a871d1a7a18546338ab50052352c6a98ab912d638ac01b80591ae2310c70180a504161e2c0e2847912722a6410682e114262a147758ae30d86396c53f83770c6e02f40648007157a005408c86371ae21b0c72d863114fe318441b80271c8e33a47888e4f08f600c2064cc75019232ac2a98f11018a1eb4249822f1c8e00c2064c0bd156a02a455982e10306048c4ff8d5b147a1f4c1f284ff0e9d031621e8123179e205c098818706c207dc27f84e5011100c673181a911e212cc0fa8030806f2ad400a8007157a000c08c8ab9104a18c44998ab1018a1eac4f58bbd02020ddc21e82e101521b6436d8c870bda1b2a011cab30a1600540018007157a2ad406481830452018401b811903ee07cc55a8377024627fc2a980bd00462b1c4c88127050d03366d388ff120212cc0c540c9956a2ae45598015000618c40038ab10f562ef4224806105c2032408c8abc8193008c0548a130cee0444062cab102a227ac00a87ab0b6e18c40038abd14fe24cc412803504fa2dda001c0031571024e55a843d05ae05146798e4280b3037c16d82b70cc101267888e8504cd00f652489e71b99000e1bb8637000e2af400a803d00b2006c55980491e22383c6fd8c61090a000c674848909be071435884790f1624e41238cfb08f61d2455a8e5b15623a145db8d711a66319c54c893f01262ad40ec8377015210f42b389830d02265413c8a0d009e2b4a049ceeb0d8625ac2ee808f1c0602941058be7096600c462089410c062d645f58a3707da32ac6ad408f956628046b887a71a9630740678d531a221f9456a816f18ea062436a86ff16b9012655a8003156202f46fd8c61090a33a424484df038a1ac423c801501a235c469984f700b200f400d8ab3064217740038abd12d61b0c775802306ee18dc0548439069e33ec23d8a510e921e9c72d8e851a4201240c9864115fe29ec53a8f111c1a3b545ec8763197632542d6808f019e380c2808547127e077c56280651c8e2d641ce8cab023d023e19281ff041e1b240498c2c80b337ec6308485000633a424484df038a1ac423c8d4b156a00f455880071a6a00a469e86151aa613dc5db8d71188601640098a851bf6380c28085471e223a140044059800e000c558803d00ce1b0c7758c6119d2122424286b11a6a34f430a8ab50052352c6a98bb71ae2310c6fd8e030a02137c0e2847909ee151c106808f00b233ec23d80a19e2237ec55a80291a9631842448d351a7a354c5db8d711886380c24286b10c2a140426f81c508f213dc2a38e850046074c76a8231198223c413781ff020e0a1a02cc34f06ee3b5457f8ab50306142c02486c31dd63a146fd8f110762135c0ef84f114022ad41708a1306ee10f472d863708321d9c562874f00b20194085816b1c8e2e0c1d48b92811f028455a406786422ad2024c50701d100f600a8007157a012401e8285156a000c12b8ab0807b012400a8007157a3484033896b14ca388404781730136239453d8a750079023e0018007002a012403380571daa391c6fd8c61090a33a424484df038a1ac423c81e91ae234cc27b86191c4218dc55e8a6512d60be478886c31dd6352c55a8e851a6a00a469e8d531886380c03281ef1c9e1b7463c80c5002a001c0478abc818b31d425f815f0f95023e3e08a6512d60be40af803f0e6e0502033c43d00062ac4281834f011d01266fd8c61090a000c674848909be071435884791a962ad45588e85002a001c55e8ab319fa2a14571847b1dd6055c68b86c300ae13dc6a98e470c3218dc05081131e220314005817311b2046c0248c7518c2122424286b108f6055c0898dfb09be071423c84f70c32352c55a8abd1daa01bc0f787cb1c9e019c05240c59a962ad47428d35176e00a46858d711ae60312024ca51101225ac21e862512c2062403780490176073443f40c598f202943058e4f0157043c06640a186ee2acc09182e1030602a421e834f061a007c57f817f133238b418c85531801025e4c181d912f9016e0ec816905c22fdc461805b036a028203ec5dd019101d66998ab5176e35c202bcabd14ca25ac527889b0add00166268e0c80070ddc21e801513d616dc00180e1122e15cc0724003800a0ddc055843d002a01d436987ab052a27ac2db8007157a01f406f80d901ba167416f8ab5015235f44b5844f000625ac3de87c3087a1b4c4a3893d122617dc4be805701a61cbc38085f10d21015e0098713051e348a001c5a3006a192471987ef0b2e17e41b18aeb0026000c323871313c22624147400580ea001c55e801501a200e41bb834f01561b4c4f587ab0b6e348471080ed0c9638cc2ce809705be1f0c55a80a900ae00144b580c514a21ab409c8e0d027e05b2062cab5004602a41bb8aff087a1b2413f825f029e056c1d2826d02fd02ae21e80150f5601d414a89eb000e2af41bb80c5007e039403e80df015503961bb864116d20e6415440c5802a38840038abd00ea1b4c3d580d10b3a34844f585b70b4603143f780c10de9)))) (q (q (ReplayFast.packedGroup 6 0xb46558a6314be30444ae858d06d6283441e872700ba1452016c96b14fe14b401181350ad900ae55b8003042e2ad200fcabb00562ac400f801d0006001c10f8ab301862ad4559806105c200c2015c01f003a000c10f802b14fe18c44998ab902a200ec45c882500a2218c492402b8006085c55a401f95760814559401d9572007407d802b0f1637ec63084851a6a07e40658ce909121c7423c8e0f1272007c69e8e85000e000c55a8d4b0c2a085c10e80291aa6319c6b88c4315323c44004402b956a001c0018ab9003e0074015821d005a03ec6748c6119f611ec55d8ab10d863bac050402d800e2ae400e80fb00062ad410c8abb069e2ac41bb84390a3a105465483a9017100ae55c801f1566001c6fd8c61090a34d40fc80cb003a03ec67484890e3a11e469e8ab115c633f423d802b09ee1b0c7758003156a087402981c111e2380c36e85010a8e082c1068048803b00742f08ab4803b007455c804d1e22007c5008007172218dc72d8e470f1600b47078c61090a34d40fc8dfb00062aec01c8d710b4224e430c893f00261b0c7758e8501962ad46a580ff005e0874590802905c234cc58f8113158a011c62080a51886354c69e848902ea33a463a87ab014e0a543fa87cb02ba05846b0404d99fa00ba01cc2a30442094a017c0070c6e396c723878b005a383c6fd8c61090a34d40fc80cb002607b438e84791272186449f8d3d1572007c3618eeb1d0a000c55a8d4b0c2a085c10e80291aa6044c6b88c43158a02946208f11008d00b663084851a6a07e46fd801d000e2ae400f8abb01a235c42d086371c8e1b0c7758e851cb6032c0018ab51a9603fc10e80291a6613dc30c893f005e3c44026823d1a7a354c6218e0300ca2b140238c41198231e40278c61009a34d46a58ab50052001c55c801f157603446b88dfb047a34f46a98c431c06396c742802f1e22000c10e86371c8e12140fc85a1019603fc69984f70c3224fc3618eeb00ca2b140238c41198231e40168cfb007233a423d80a0809f31d458e807b0b6e1eac4f582950f961fbc69085a2809b007455c802f000e2aec0688d7118c2121469a80cb01fe34cc55a80a9000608646a5834f087a0ddc723821f0a160184170804d0306013c234883d0632257463b827313322ff2027c0070c6e396c63084851a6a07e46fd80d11ae2168427b8619127e00a4001821d1572007c3618eeb02ea34f46a98c4300ca2b14024404d956202b42db87ab0da61abc38486fa805f001c31b8e5b1c8e31842428d3503f237ec55c801f157603446b885a1019603fc69984f70c3224fc55a80290006086c10e8d4b087a1b0c7758e85156633f403082e103da34f46a98c431c0601945628f11008e3104660804d1566142c1bb8325064600bc683831904e628ea026c8f108f6339c0c1803187ea09cc05f401f803e01e4009401f800e0c8455a401d803a004c1028aba803b000c55b822104460d2c1bb8cb4800f2ae400e80070006087c1c2821d1569001e0018007043a2ad200ac219012e010a003cab9003a00c455e8007002a00fc00f8abb050a004c0018ab50432086c4be80439576060c34b845300b6031a00fcab10b6e1eac4f586d30b12035466f859c802b000c10f8ab9003a2ad410c800704362aec4be8015157a29944b582f9088200fc0208a011012057c31488b306e612a42888363117615bc0bf897f0b660e046424015802a030455d40158882000c55a821904362aec4be8007003a2ae455885b10b6e1eac4f582950da605fc6498381189a03b437a83030235001e0018ab9043e2fa4559800700062ad478880311ae231842428d35019603fc69980291a9633f40f68d3d1aa6310c6fd8e030a020054052820703f2168427b85471d0a2ae47238e4f0d86007c55d8ab303062ad410c821b12fa215c2828bf70cd5007e775823f1da9001e63084851a6a07e46fd80311ae2168406580ff1a6613dc55a80291a962acc67e81ed1a7a354c6218e030a02151c00a80a5040e3c440018e85003a2ae410f8ab119ce03ec23d8e471c9e013463a800700f22aca003ceeb000e010c305401580062ae410f8be91c8e2acc0018ab900622ad46fd8d710052352c69a8c61090a33f40f68d3d1aa6310c70180cb01fe34cc28081f90b4213dc2a3821904360d2c55d806105c22af4032804f15c602440c183f5003e29940b58809173600547278cc111e211ec67481b91495005605a80f90029013e55a801d15621eac2db84410006086410d834b157a2ae40278ab9156227ac2db8ab301022aea027c08712d62994314813d00ee05fc1c08c4c809b202455e8a6512d600fc55885b70f5627ac1bb808b0db2164434540318006088455d801d0546094a011cabd022e205200ec003156e085c55a40159dd61b0c024400380062aea003ce470155000e55c8023002a000c003801d0c622af453f874918922ad46ff8119087a0ddc054873f0126043409b401d80b231d463084851a6a07e40658031004600540018631000e2af453f89331bf62ad46a580ff176e11e46b88d3309ee007470780130f16209408c824718ce0b8454c82691e22284c674843d01522a140268eeb014a08343618e2b0b3e04ec72380bd0c6e0ddc01b860b04de0fdc40b80c50aa6278200ec015000618c40038abd14fe11240188ab5176e01640118933104a) (q (ReplayFast.packedGroup 6 0x87455a400d95720034635816b15762ad42ae8d23008a014402385e1002a175c3ac804906f6364c29d82e11c5202a4001806d00420d2426884e7099e00c41ba808d00360d7c01588fb00c61724202853f00d20442010cabb156a00342ae8d231b2611cc45a800280372efc2cf8aa6802b0dec55d8ab50aba348c022805100360a0c05482e10512008471480031562229c00a84f3007e150466e89e1085a1884466844b17a202243a74047871e2aec55a800d0aba348c0228047050602a4170828900061484292847304920d1455d80030246014e4c582a10836374c116404780922ad40258045050602a417082890aba348c55d8003071e011c09188a700aa1d646c984730106262c027841b033608b2028c55d168e0a2c121839508e614aa006cab5015215740248abb156617846c9847308ea00340098ab506f6000c55d8d9308e611d407a400d956a2aec6c682d7001a036c13d8245056100c60188ddc802b2aec5588183000613cc453837b0a76051c00a899119ea3772027cab70c4e29fc2c58152809b1b0c76b4049800601c455d4047956a08742ae89fe8083383c67f80408087383c13540418f160522005c33106b2002a01fc42f058e2f9201ecf0b16bd00ee7848b5e8073381428040379e22070a01ac217052500461408abc801f003c008403382660482006c1a3034a036c00640318716035a017cabd148629843ca402b98fe02ca011ca0d003b076401940178fd60f7a00ac08d043602ba005c4eb12522492004cc510722112405480f6800f1124030833d06dd00163da85b7126604ba001c003156a08740038005157a01ba002c003156a087400480050046001c123807d157100160028abd0006087455a4005956a000c10e8abb15723b540118007156600540058eeb000a00240b988b300be2b8c532809b14f60e4c02b8e471e221e9c04c896b0d8604647428c61090a33f40f684df038a202455a878b1c1e000c6fd8217043608646b8897d0b4224e430c801d002e31d40158ce908f6345c0fe8075022608fc72780a51236322c64482090cfa06da015c0090046046457f8949007a25ac00389eb113a383421e88c4802f00140048809000e008c3d386250392025404f80e3002d0076011803d12d6002453281191012001c26e8b5b04b626e462688c51c1900565598007004600240b988b300be2ad400a8002802f001c55c8a510012008c31285d90b2e1a944cd8307106602ea004c0070046006c559800903222ae2004c0090006087455a4009957a001c011801b156600ac6c68637000a1e2c7078c61090a08f426f81c51bf635c42d089391d0a33ec72d8003043e2ae476a86c312d63c440048ab5000e008c00d8ab3157a00ac6c682571575002677582371a66319c54c893f0012077c047801d08f6005c089402b8006085c55a4023956e000c10b8ab4800b0014001821d1569001600280230006087c5f48ab88047000c011821d1569008e55a8005000e2af4011801b1566361c001821f157217745ac837712ae28dc1f68cab175d008e0018ab7042e2ad2002cabb000a000c10e8ab4803f2adc6c680a2803b396c31b8ac4800b2ae4001821f000a007c1c28abd14fe001c001801b08722acc6c682a3053e177464e8ab50ada1b842e3801d1875007e0018ab7042e2ad200ec06315b900166308485000a08f426f81c51bf6000c55e8ab3003a007c0118d710b4225ac3618eeb000e1e9c01e819119f63a14528834f1c8e087c7108c491e2229ec0158e5b0c6e0ddc21c89131c1a3b545ec86ad0ec633a4076817708f616ec01780070006087c0c486b31b3a1b8c11d402f98ea05bc0fe8d3309ee186449f81df158a023c032402b957a000c011821f000e38846248a7b12d61e9c01e8a51069e05cc03e83930b5a03b42208763189a38345ec40238546074a00fc0051566001c0608190803b0d3c0eb8ab6800b001c0018ab5042e2adc00d87a701322af401e850b069e00fc00e8005000e000c55a8217156e00741a78219008500160b98a65072622cc04d804114f614744018007088200140e5401d80362ac44f58072800f000c0038abd043a2ad2003c003003e001c00e8ab90006087c53f881d0275007e55b82171569001e011801d003e209401580070c6224cc001821f157210f431b8e5b1c8e1e2c7078dfb18c2121469a81f9019609a467484890e3a11e449c8619127e34f40098ab115c63c441238377156a352c03c8615042e0874590802901520b846a98eeb1ae20a3462186c3140231d4052802d006e32ac446860b04ee23c40ae81db07f60fda011c02b003e004c67e8f11005e2b8c0188eeb003e007455c8e2b0d86001c31b8e5b1c8e1e2c7078dfb18c2121469a81f90196004c0f6871d08f224e430c893f1a7a00ac53f803d0c6220944998003043e2ad46a58615042e08740148d531ae2310c05280370c1623c423d8ce90b6e1eac4f5859b135200ec0928bbd05de22e42f880228063007c03c8012805f007c009801d14fe2ae4318882512662ac42db87ab13d605440288101006a0b7450382b31172249442f885900f21792015cabb003e0814009401f803a00ac53f86311572007c49980070006087c412826906ee2ac40178217156900be42187a3005e0c8455a402f956a280410f8db91722091c412803d157624cc10e821b0432) (ReplayFast.packedGroup 5 0x3bc00140158bc22ad2002cab9000a2ada006c007157a056455c40059562045436c8ab1000e0014006400f86da2ad2006c0331605002655d818d0069001e55a801705c200c401e8ab7001a2af453f801f157225ac0048631107e0094011821f142601e4655801b19fa003c31b8e5b1c8e31842428d35019603fc0fc8d711a66126c0148d4b003a339c2448aa3188614647058eeb03b200b419288170056005400c8abb0006142c003830d0632008200ac0390082010c5628e63035212cc00a81d111fe06140138c74805b003c001841f0fd60ddc55a801705c200c401e8ab7001a2af453f8ab912d60024318883f004a008c10f8a130ea602a42a0827f06c22f8c4e281630bce02141b2814c80572ad40148d7118f2352c6308325102e23c425f847b1bee31d2012cab5002e0b8405480f302ba348c0068abd006200f455b80091576000c1a28123087a0ddc0ec83d911a61cfc1ee836107ca0fa402a8021016e269c38f812b004e1d12010c0251185007655a801705c200c401e8ab7001a2af453f8ab912d60024318883f003a008c10f8a130006003c05487ab087a0ddc20f814716c6009c5de8c870425006e55b87ab157a25ac00d88b70041008e55b87b90db6080200ecab5002e02a46918003087a07640c083d906ba02dc30e400f802e01e40068abd00622adc01e8a7f0c62002441f87ab156a2ae4027892f11421eb409d889f0ad6003c3668a63043e1d4c691880f038e00ac63f845f02d624946d988730bc9005e0188ab700121eac0068abd007a2ae45598e2b0035002655a800905c2007455d8003114e2ac420f81810fd6005c10f8a13094215041b08163138a021200bc00300122ac40c0801d157602f420f8377156a048c0c188a709e6003455e8031007a2ae44b58ab714fe005c38a81f10582008a00bc41f06ee005c2a085171ab5008e1648ab502ba2adc3188abb0006210c17081eb142613fc10c823902062e0200ecabb000600244538ab5001a2af4018803d15722adc53f88a1027600dc366821f007500260068abd006200f455b8ab515662ae401f80031576003455e8031007a007c0098ab100122adc55980a914022ae43188a7f10860b2400e870d0432008c4ae8cab048e00b200ec031156e003455e803d14fe18c4559884303b20ddc0018abb003e004c5588009087202a450084f31572091c0168cab12ba341c5068721003900fe3a987511c56334a011c1d91576008c001403d957601c4001403b801e27fc691845e806f2af453f896b1142293c44f8371025100c600180ef1575008640288bb0fc1005630b8971006e120c0de803b007a013456f400d801a))) (q (q (ReplayFast.packedGroup 4 0x72014c00902f1009e37c85ab132605c2005c335066e002a006c1790019006e00d88bc804b069c55e4023829a2af2010c58f1579007e4b58abc803b292455e401b92f62af200cc00700ae2ae2004c009156900560b58163171a2aca004c36d0011004e2cf8abc800b0ddc00284231416012c55a400f957a29fc00a8abc800b002455e8007023208140024009801e0022002c005000e2ae416c8009157a0e1400981a70b3d004e55c8235000d0016002801300060d1455b82b7031a2db465782210405005e4568abc802b22b41d0400f801e2aec0778002801b2af445c8753102900261c78005156a0024001841f00262aec1a28bdd03b203746ee400995722adc0048015149e2aec001806d001a0ca200acab5043a2aec00183450eea0e5c1c780450bbe048c44c847304920a0c029400d9572001c0d38c168013000c55d8329000e002408c8ab680130e0c29d80091576000c1a2841f08e611d4712400995260f2c1138003083e2aec1a28007079e079c4c5400580062aec002834501390016002800d0012001400a82251576037c1be82d71569002655e8d8d00122ad200ac00d1b1a0052006c00515762acc0068ab30032005c0038ab702b22ae200cc5e1156900360068ab7056e2d1c55a4017844a001455d80df05b60df2002c0051576) (ReplayFast.packedGroup 3 0x241e9806b14ce1a52008c011156e2aec077800280232aec0018345083e0ddc008802915fd004655c801f000e00c455d801100fe00b400b80050c62003c00d802518fe00bc558801d0046002c3d586d3131e16e4013402d9576000c1a28377083e2bfa00acab9000e00b400d8003083e2aec0cf819708c62ae455d8007001e009401187430026179c1de800101d500260048167002a2af2018c00909e900660048018801b0024006400f8012003a017c009005d00460048010805b00241c2401b8012006a012c0090049008e004802280570024612402180120082009c0090025005e0048016803f002400f401d8012)) (q (ReplayFast.packedGroup 2 0x445598809040a00140008ab9003e00c436c86db00420034108400595762ac40028071000500060018abb00e22aec0088ab3040a1eac00c80070006202455c801f0062005c002863100520034015800f0036254c0128c7f002a2ad401780b1003a004c011800b03b200044c789851326009c37985bb1186) (ReplayFast.packedGroup 0 0x55a836d00062aec03880071576))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4800000a00000400000200000000400001008a000000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4800000a00000400000200000000400001008a000000020000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4800000a00000400000200000000400001008a000000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 85, 87, 91, 100, 122, 157, 182, 205, 207, 231, 234] 0x4800000a00000400000200000000400001008a000000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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

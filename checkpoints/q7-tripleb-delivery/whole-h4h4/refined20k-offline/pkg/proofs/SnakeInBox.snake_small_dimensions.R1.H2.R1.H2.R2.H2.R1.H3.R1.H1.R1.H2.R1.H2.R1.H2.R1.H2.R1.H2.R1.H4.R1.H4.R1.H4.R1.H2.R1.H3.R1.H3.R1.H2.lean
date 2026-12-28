import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b6334658c3)) (.fork (leaf 0xc217c2b84f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b23544c859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x17e2bc4f88f)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c234466891)) (.fork (leaf 0xd219c32829) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1ea39462865)) (.fork (leaf 0x2022043c841) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe619c31823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x106a0b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21bc3584f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x720dc1a833)) (.fork (leaf 0x1da2f4568ab) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd1d9c244)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19a32c4684d)) (.fork (leaf 0x10218428821) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ea1d432855) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ba354668c5)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61bc3582b) (leaf 0x130830))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62bc568ab) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d638c6586b)) (.fork (leaf 0x13623c45883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc9d8c240)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x5)) (.fork (leaf 0x1662ac51883) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0xb9d6c236)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x108a0f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1de39c678af)) (.fork (leaf 0x16a2644a893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd8daa248)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ea1d439865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1de39c578a7)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x19222424809)) (.fork (leaf 0x1722a452889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x13224444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xc658523e)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be3446784f)) (.fork (leaf 0x1ca1d434865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1c22844f899) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023846f8d1)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd214424809) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1a224446889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd55a3246)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3344684d)) (.fork (leaf 0xd619431843) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xee1cc33837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe21b435865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2b44680d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xcdd94242)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c66891)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x6704e)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13c848))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11d88a)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc29833) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xea1cc32863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdc5b124a)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d63346588b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422644a889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21d439865) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee35c5b897)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233448851)) (.fork (leaf 0xf21a433849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x18620c21803)) (.fork (leaf 0x1622a453889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ce38c53867)) (.fork (leaf 0x18622c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc4581300)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c6388f)) (.fork (leaf 0xea1b434865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11a804)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc35867) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xf61cc1d833)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23bc758e7)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x123816)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da3446684d)) (.fork (leaf 0xce19431843) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e2844f89b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21dc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ba36c668cb)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15a2444688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xcbd9031e)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x4e01c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbcd722e2)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2d44a815) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12589a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21d42a835) (leaf 0x13683c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1de3ac578ab)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635469853)) (.fork (leaf 0x1d61b43584b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xca12422843) (leaf 0xde13c1780f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19226444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ca19422825) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c48821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x125643274))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb7d68236)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee35c63857)) (.fork (leaf 0xde19c2782f) (leaf 0x133836))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2c45788f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13625449883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x124818)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe61ac33863) (leaf 0x129822))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1de3ac738e3)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea35462895)) (.fork (leaf 0xfa1b43584d) (leaf 0x105603262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x122814)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a233c64851)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da39471865)) (.fork (leaf 0x2022043f841) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61cc29833) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x10714b) (leaf 0x2023e440879)) (.fork (leaf 0x1822c4578ad) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdd5b324a)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 9 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d636c668cb)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1722644b889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ea3545a895)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e234466891)) (.fork (leaf 0xe21a433849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10613f) (leaf 0x12620c09803)) (.fork (leaf 0x16e2bc53827) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1d239c71867)) (.fork (leaf 0x12622c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc357f2fc)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be344678c7)) (.fork (leaf 0xe61ac31843) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e42c839) (leaf 0x139842))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb2d5e2ba)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21bc3384f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa212423809) (leaf 0xea1cc1a833)) (.fork (leaf 0x1da2f4588ad) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15e27c4780f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xd259d338)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba3446688d)) (.fork (leaf 0xd619c32863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21dc39857) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1de39c678c7)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ac3184b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15626c45883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xcad8e240)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x104a07) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbbd702de)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c434851) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2fc5782f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1de33c5786f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd9dac248)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21d432855) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1622bc568ab)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf61b43584b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22c454889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19224444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xc758723e)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ca1a432845) (leaf 0x12b826))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844f891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbe15c27847)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de3ac738af)) (.fork (leaf 0x1a22c448889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd5da4346)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe619431843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1dc33857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da3ac728e3)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3746a895)) (.fork (leaf 0xfa1b435865) (leaf 0x131832))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xea1941a825)) (.fork (leaf 0x1d62ec578ab) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15e2444788b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xced96242)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c2344678c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x79072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x2022043f879) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbfd782ee)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61cc31853) (leaf 0x110619268))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf61cc35863)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144681286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdcdb224a)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d633c658c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x12781e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b22644a889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b632c4d85b)) (.fork (leaf 0xea1cc32855) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x17a2d4568a5)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a432849) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1322240c809)) (.fork (leaf 0x1d22a453889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x18624c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x11f80e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de37c688cf)) (.fork (leaf 0xda1a432825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023f47a8bd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb4d62234)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xde1ac3382f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd212422809) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1e23bc758af)) (.fork (leaf 0x1a224447889) (leaf 0x141852))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xd45a1246)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19a3144684d)) (.fork (leaf 0x1c619c32863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14227c4781f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc39857) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1be36c678cb)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d61ac2582b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62b45588b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x121892)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ce19c23827) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x5602c)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbdd742e6)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61d439853) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ee3d479873)) (.fork (leaf 0x16e2644b893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdbdb024a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021842e859) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1d432835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635469893)) (.fork (leaf 0x1d61ec3786b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba1540e815)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1de3ac6586b)) (.fork (leaf 0x11e23445883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x120810)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023e478881)) (.fork (leaf 0x16629c51883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61cc3585b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb8d6a236)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2c45782f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16626c49883) (leaf 0x142854))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xd7da8248)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xd619c31823) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb0d5a2b2)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1b43284d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd0d9a244)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21a433865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2bc538a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3b472865)) (.fork (leaf 0x2022043e861) (leaf 0x12de54278))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x11e80c)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23646a899)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e638c69873)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12689c)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d6334658c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422644b889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1de33c5788f)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c234466851)) (.fork (leaf 0x1d21a433865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x20220438841) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc357f23c)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a233c6588f)) (.fork (leaf 0x1c61cc33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be27c4781f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e434839) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb255d2b8)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21bc3582f) (leaf 0x107607262))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2c45688d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1da394668ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd1d9c336)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da374688cd)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x128820))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ea1d432835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1be35c678c7)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ec35863) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe15c0f817)) (.fork (leaf 0x15e2b45582b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d638c5586b)) (.fork (leaf 0x15623c45883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xca58d240)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12c828))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x85)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d639471863)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13b846))) (.fork (.fork (leaf 0x108153) (leaf 0xba56d236)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c437851) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1aa2644a893) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd95ab248)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d633c6588b)) (.fork (leaf 0xbe15c2781f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xea1cc2a835) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee39c5b8a7)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d61b435863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xba1340e80d)) (.fork (leaf 0x1722c454889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x10e1e9)) (.fork (leaf 0x15224444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xc6d8623e)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de3446784f)) (.fork (leaf 0xd219422825) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4c821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13a844))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb6565234)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3646b857)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd216424809) (leaf 0xea1942a845)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1a228448889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xd5da4246)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da3344684d)) (.fork (leaf 0xd619431823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e27c4d897) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c237c6d89f)) (.fork (leaf 0xee1cc2b837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1be36c6b8d3)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21b43584d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc5588b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13e2444788b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xce595242)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233c66851)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x6a054)) (.fork (leaf 0x15e2a4538a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x2022043f87d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbf57723a)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61ec39853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xee1cc33863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e27c4b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xdc5b1360)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722644a889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d439865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1be36c4f89b)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21a433829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12222408809)) (.fork (leaf 0x1722a453889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ce31c53867)) (.fork (leaf 0x14624c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xc4d82302)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1a432845) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10ea1b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1181df)) (.fork (leaf 0xfa1ec3983b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb4561234)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1ac3384f) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e23bc758cf)) (.fork (leaf 0x10d18f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x123896)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a23344684d)) (.fork (leaf 0xce19431823) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be2844f897) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc39867) (leaf 0x1378be))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1da3ac668cb)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e636c69853)) (.fork (leaf 0x1d61ec3582b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2444688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x121812)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ce19c31827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x4f01e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xbd5732e4)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23646b859)) (.fork (leaf 0xf61d439853) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x13e2644b893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdb5af24a)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a2334658c5)) (.fork (leaf 0x1021842f821) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1d432855) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1722dc5a8b3)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61b43582b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1922a444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc8589310)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c4784f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023f478881)) (.fork (leaf 0x1c629451883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x125643484))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb8569236)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xa213c2684b)) (.fork (leaf 0x1622bc4782f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac678af)) (.fork (leaf 0x13625c49883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x124898)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd619c31843) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xee19c2b837) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee3cc738e3)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea35462855)) (.fork (leaf 0xe21b43284d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x122894)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21a433865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ca38c62865)) (.fork (leaf 0x2022043e879) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xc157b2f4)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc56891) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e27c4b817) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdd5b3364)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b63346588b)) (.fork (leaf 0xfe17c2d857) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22644b889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x17e2dc4f897)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e234466851)) (.fork (leaf 0xe21a433829) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x14620c11803)) (.fork (leaf 0x15229c52889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee39c71867)) (.fork (leaf 0x14622c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xc3d802fe)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de344678c7)) (.fork (leaf 0xe61ac31823) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb355f2bc)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21bc3382f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1da2c45688d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1da3345686d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xd2d9e33a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 9 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3446684d)) (.fork (leaf 0xe619c32863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x105139) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf21dc33857) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1a233c668cb)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15426845) (leaf 0xee15c1b817)) (.fork (leaf 0x1d62b4558a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xcb58f240)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x87)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021f43d875) (leaf 0x128649276))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xbc5712e0)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12581a)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17627c4d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d432835) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1da3ac568ab)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ec3686b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d22e454889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3b47586b)) (.fork (leaf 0x15226444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc758730c)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de37c6784f)) (.fork (leaf 0xda19422825) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023fc78881)) (.fork (leaf 0x1c22844f891) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11b806)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xde19c27847)) (.fork (leaf 0x17e2c45782f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x340580a012223846010) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xd65a5348)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe619431823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc33837) (leaf 0x138840))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3cc728e3)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1ac3284d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xde19c17827)) (.fork (leaf 0x1d62bc5588b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xcf597242)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e2344678c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e63ac71863)) (.fork (leaf 0x2022043f861) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc05792f0)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61cc31833) (leaf 0x110619430))) (.fork (.fork (leaf 0x2943283505a09812c2100a) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdcdb2362)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 33, 45, 53, 5, 101] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c678cb)) (.fork (leaf 0xfe17c2d81f) (leaf 0x12789e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1722844c889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xea1cc32835) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x17e2dc578a7)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21a432849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x15222414809)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23a4738a9)) (.fork (leaf 0x18628c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11f88e)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be3446788f)) (.fork (leaf 0xea1a432845) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f899) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb5563234)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be3646b857)) (.fork (leaf 0x1de1bc35867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba15426845)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e23bc678af)) (.fork (leaf 0x16224446889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd4da2246)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da3746684d)) (.fork (leaf 0xe61ac32863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1be2844f81f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xee1cc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ba36c6a8d3)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce12423843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762bc558a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xcd593242)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e2344678cd)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x5b036)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021fc3783f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11d80a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61dc39833) (leaf 0x134838))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd219c32863)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x16e27c4c897) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdbdb035e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3346584d)) (.fork (leaf 0x1021842e851) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1942a835) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1541a815)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de3ac5586b)) (.fork (leaf 0x13623445883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x120890)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023c460881)) (.fork (leaf 0x1c629c51883) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61cc3583b) (leaf 0x126645274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb956b236)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb613425843) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd85a9248)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe619c31843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb155b2b4)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21bc35867) (leaf 0x106605262))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622b45588d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19e27c4788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd159b244)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233464851)) (.fork (leaf 0xd219c32849) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1ea394628a5)) (.fork (leaf 0x2022043c861) (leaf 0x13d84a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11e88c)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc56831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e638c59873)) (.fork (leaf 0x117197) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xdedb624c)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 9 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x280a2b6c7090e1a13ba2b5c2570352092a2b3c67f0dd1159618a86690d4e198a2adc19d049d154e1278ac9049115461d583a70605152650b89c5149d151600489df146629522a1c861164a2192296ca0714e914ae534807f04ae03a2294c96f12e20c0227cc87110d60c1227ac5af10e220ea279c4270a0d13be47084ee86bf248448d8a8086bb0d741af82fe89e30b4446284ef91ca0c12276c2e105fd13ae3798b110dd913a608a81170605139627d834b86b60d6417f42d194e6230416888c4868f0d2c1a382fe87b3222c1ec431f863e0c9418144e39dde3bfa1b1c3631aa113861b18d4e89bf0d8c6a644db86c6352a26bc3631a9103f607e8c6e899f03f463644c581fa31aa25dc0fd18d112ae07e8c6686670ccc63044a58666317a251c33318b911b61998c5a88d70ccc62c4335866a3112234c3351885116e19a8c4088af0cd461f4455866a30f2229c37b17c511461bd8be0889b0dec5ef443586f62f72216c35717810d961b28bb088430d945d7436986d22e8a1d9c36917410ce65c983b306722e1220fc3b3170110764888b2d1229106e5358093082b104c0834401913e0f6649a890e87af1bcc58186f08797187c3c643c786aa0bfa1e2c6790de10ed637b866f0da10ebe32a865715010dae0858a6a86c735140008d46805b29ac083802d02190d861898895115629cc03a806a867725cc4ba8300812f17ec04b8a6e866b30e418a8c3a8667315462b81558d0a0554537433198e231cc196c6a314d903f6631831918c903ce60680f3181d002e0058c1f181a303c196800b06f20dec60f80fd17a62f8c5fa800b18422ff4603432d97ce2abc5f440fd981e30345e48aa51795002e1da80fd06f62f941bc8bd706d62f1c1b28bb706660cc419a833b06c20cb40058efd1df62d1a005c00b16a90cb61968b6286c30d845b6433b86762dea19ac33517150cc61988b9a86670d8c5d440fd86f60de41ab836506d22fe45fd8be717d22f8c5e98bd517922f2c5e18bb1174603f419c833317062e145bf8b73031a2dc207ecb93171a2e3c07e83ae876b2ff460543b387662dbc1888b7087670ccc5b943af8c6229aa1bdcbd9062e2f6a1bcc35706d62f121abc37906f60d5c19c8333172a2e5c5c78b83170a2dfc5b9818b16e10dee1b48ba486f30d945d9436b86d60da41b18ba686d70d945da4369973a000c5cf436597560c4c5d6436386620d5c5cc4331866a0cc45c4433586760cd45bc433b86c20cec5b5436186c20d8c77d8ef916890d8e0058b5286c30cb45b0435786620ce45c34331866a0cc45bb433586760cd45b4433b86760d5c77c8ef716850d5e0058b5086770cb45af433986620ccc5ba4331866a0cc45b34335866a0ce477b8ef516810ce60058b4e866b0cb45ae433386622d9419983351de63bc459e433580162d2a199c32d16b10cc619883331dea3bcc59f433380162d32198cb5b065b29945ab400b94c22d22004c00915fa002a194c00915f6002a191c00915f2002a190c00915ee002a18dc00915da002a003c009159a002a002c0051522001a18cc005151e001a18bc005151a001a001c0051516001a000c0011512000a18ac001150e000a189c001150a000a188c0011506000a182ca6714c629f2181ca6514c229ea180ca6314ce29e217fca6114ca29da17ec00b14be002217dc00b14ba002217cc00b14b6002217bc00b14b20022177c00b14ae002216cc9e700150b4e3fb800685a31fd400342cf8fe6001a166c7ef000d0b2e3f6800685931f0c00142c78f82000a162c695000d0b0e349800685631a3c00342ab8d1a001a149c68b000d0a463448006851f1a1c003428d8cc2000a145c65f00050a1e32e800284d7184c003425d8c22001a11fc60f000d08e63068006846f182c003422d8c12001a114c607000d084e3028006841f180c003420b8c02001a100c5dd000507de2ed800283e3176400141ef8baa001a0f6c5d3000d07ae2e8800683d3173c00341e78b4a000a0f2c5a3000507762d08002831b167c001418b8b3a000a0c4c0070b3200120c0c0070b2a00120bfc0070b2600120bbc0070b2200120b5c0030b1e00020b4c0030b1a00020b3c0030b1600020b2c0030b1200020b1c0030b0e00020b0c0030b0a00020afc0090b06002a0aec0090b02002a0adc0090afe002a0acc0090af6002a0abc0090aee002a09ac0090aea002a099c56f001104c62b68008825f15ac004412d88360022095c2d300090416167800482070b3400241018596001207dc2c9000903de163800481bf0b1400240db8586001206ac293000102ae148800081530a2c00040a7850e0022052c16b0009028e0b480048143059c002409f82ca001204ec1630009026e0b080048133057c002408382b60012037c135000101a6097800080cf04b4000406581560012031c0a900090186053800480bf0294002405b8146001202cc0a10009015e04f800480ab0274002405381360012028c0990009013e02f80008073016c002402f80ae0012016c053000900ae0288004805300b4000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2ff4600836917ce02dc5f4487d833a09bc128487b85d60bc417f487794ea28ec393874090eb14ec0a9833490bf032c06382fe90b7243c5948914906b328437f8ca2906710cc17f4831801215642b8410d821a29aa2d3c3110ffe17042d3482f94d202d408d80e6878b1bdc1e2482b91ea23f45404829935a2cac4d247c38f862e42226c44d182d14462888ec2904f14447604821889a30623d8c7b117791e063c08bcc83b7075c55a81da864f36dc1938db88ecb33bc3b28cf0903f381c4738e088ed733bc3b58cf0903b00b4181481b90320bb448847f79a5609cc69447f599fa33fc6778cf119c62b2c66d47f39b6e21cc6dc474f8e9e29ba3f8ca751336280a3f7ca6901ca2aa407147ed857e11e23f1c3e907f2163420e477b89f21dec18247db82a21e8c53747c994ea16cc5408a1114091f164ed870513491ed6153851f08b91cce47188df15011ab6151847f08c1189e53480ed152603a2302c80908a316b441b427b8d4e1ab4180427384e609ec53787b514d510b60de81bb05fd0e962fc864486f7181453a43798d061ba21abc42f096e117219ac4d90e650cce18885a681ab1adc358830080df01bc06a82fe8223225c449830081fb29ac1b58aa3022103ce4db89630e7503c61d483a514fd034e4898b2f121d002e3e287c901fa0ccc1b28c53066a1144216800b06ae0de41bd8c35184630dc5f38bfd01e22f9c6118bb901a629a2078cbc117aa03cc5f48be7184a308c5e48bcb01e2189c53540f397c62f445f08bf7180e03cc60d442d885a2fc45fe8c0488a32ff42288c07183a002c61b47c9866231f23e2cc7f191d11a61988c7a86cb11a43e2844d183a0d942288c088f8b30cc2268c17181a303c6188c251566308a226c36517fa30121b4c33917d90d9619c842d17e50ce622687c50f920d941b487c306711f263d88bbe8f8b1e045e747c3971a171c5c747c19a6e001c69c47bd9ae200146b947bb9afe20646c047b98f7229ac71c84191c6d1ee671b89471c71176674989bf1d2914462ec8ebf0a223af22ecc5d914e91ece76f83291dc1114e77380091dd111462168bf708a61e041bc8bd2885b11443d987b108591ece3c08bd08f632ee4534808117751e7e6b282c11ac507ce0f98a6e8f0f1634180880b121d1e16212857a844733bc1118cf08f032f2404a8bca8b1f29bc34187a30b1d01de03b806a88cf10c414f84668eff0adc17582948efb19e4377477b8fa620fa3bbc92b12522a0216fc00105be0a7414a41ef8dda0a440f783048eb729ac114825d0c8d1d6645f8a7285231ba414886ec8e8f1eb433e86e88e8329d45008b31140d0f1e1a883c683fb07f4537473b934e2c644d745018a0229d239bca6b0c3e1ea43224735872e03dc1ce4733857e11ba398c95f12c20c02366c6cd14d906860cf81a105fd12e6274803701cd12ce25984b914fd14660d8817b0ac609bc12242078a32081c0eb470f82a207ca386c1a100d51c26101819f0272076a382c80d10260c02381c47f09020c0a223c0b9017a0bfa222c447088a0bfa380ca730faa247c44a8a190dcd083e5358649041e1912373c8c114e51b8e286842f0a0d1b860f981f901321b5610283028d93278437441d991f6240418241d583aa2a6c0ec46c5856a11fc360c479156e11ca300c3410c011aee498893b15011ae615a83b707311a8e4548623121d1a5e387870d15011636454858c806700cc534469590020c022eccebd1d7e176450f8a728d271db43b38a808cbb132c32e46918de22c04377468f900625cc4d3468d8ee22a02345c96d12d60c02344c4f910711a1e6538cba8d0b33bc1048cf08cc31a6c2b3465f927a246232ec2bf0639043e0878a6a8cb7232453945978fd627842cb4607884e181a2d9ca2f0b65195e2cd88388cab29ac13a81108c9b3a9c1908ea88c872b1c123464194d609bc08843ad9c0e0eb4704463f94d609f4088463d822229aa31dc3050c731f4c46446318f5a1ec41b5410b945e28dc2cd409794d62a840854095812a025c535462f9bb637ba316c6a113b61ff44d4462b9c860c6c722461393b626c2305cec90c15184621c84fa8c1f2b94281460d8eb229ba2e7c5cf1da5182e2e78ed08bff17fc5394609946628ac54046078a1a1412302c505158a13ea301c24915860912158ca6d0d9a0ac436545c58b8a29ba300c50d09fd17fe1b98ad306e917f634e879b0bf71be437845e98d42276c4d445dd8df21bf454044e78642139a2edce79090639ea273c4b108f612fc27345d99d7a148475f45d590ce2c0c43245d3906e2c9c41a45d191de2a022e7cecd06463b3a2e6c801114e1f243e345cb8e5e1cb418045c98a5228022e2ca3b0d061d3a2dac86f138220e22d9ca37150116ae3958729060116a63fd85928b4b19f418045a38d4226c22d0ca6f0eb22c7c3a8459f927a244a2cec6e9162a1baa2cdc86d10de2a022ccc46115a6118a2cbc85f164e2172278c4f114e5165623a8ad908ed164e44f8935122d164636086c507ad163e537872714761d3a2c6c8a70601162e2b18589937a1a844ed85878ffa26a22c2c72714e9151e19185468b0709d4127458189fe29d22bfc7f90f9a20da2bec30509f21f7c432457b88ba1194050847f060513b617384ec8af329bc51e874e8aef0c5438f86690cc515d60a9846e8ae729d438f856f943a) (ReplayFast.packedGroup 6 0xf8a386c09100e61c324eeca751432257441049c9806a05e401849ad87f224b453949ab85e60bd417f499f94d21134493891f01ca267603f8a7292cb25944b383008ecf166c3b384f89327205c48749919c2638541d68dfb1bba379a4c4ca73123e1b9a4c3c22103a1152623e852708f10ca649283290f2e15224c2ca6901da2a7407349838a760544237497f94d2048c4b6c07b01d1258e72e8e6e89bf394c71784de92bf382c70e495b8f3e37f24a9cde31bf923c66f18df691df36f46e948ed886a369a475cd911b4d1f066c88dac8f771f043dd48e799ea3422472ccf51a1d238625c8cde91b3332466f47f799923392255c4ab19751f0e6428c9a86630cc464a47bd990a32523d9c7b111e238323d8c79f11de37e23cfc79f11da37923cfc4d711d6375226bc4a30fee36fa251c4350f7a36a221ac79f086a128c26b8d5a8f3f1e7c6c944358c9a10d44738d208c9b17644728d0a8bb315044708cf68a8312e446c8ce0897312e43e18cca897312ac3d98cbc895711ac2558ca888d70cc42358c96866311541988c86883f007400d8a69016a12e2035c313017201d40d9806a844f150411343398672304c20f87b11855115619c84550c9a3052288c5d90a2123ce479851092a339d4742494f9cee3a0a4a6ce751d05252e72c8e689293396473349479c4e1b824a2ce031c31250e7028e169283380c70b492f9bb637c2494cdb31b91248e6da8dc8920f36d46e548ff89b636721b1cd1506c523f668b836291f333b468044cf99d63402252cced1a0511a66618cd48017002c659433988d20ce45f7446997d6300a229ced708a5108676b8eda86cb0d9464e400b86ca002c64f4369884232221b2c8f908d2133c252836906ca314247cc421191923de2108c8a88a73b6422945cf9d96173a288ceb90a21209e75a88268bb33a442ec48f39d1e17623c0ce8d0f011ee674587808dc338d437044e19c661382315ce310c561ee471e462b8c563922478cdf511df3784476cdd111d736ec3fbcda50f7b1e7c6c744db9ac2136a262cd5f098912ee6ae84ba8f773564251479f89ae1eec3de8d570f3e359a3dec7bd1ae91eee3dd8d8286c7349c1b1446d9a4a11b222bcd2308ad1f0668f843489af239c26b87c11a3a1fdc69647c18f8234ea473cd0711cb33cc470ccdd11b3331c3e1ccb90f673294255cc9308d70cc464144559852107a198c7b1066212ac2358c4b184e1152198c33118e91ec6608864d97d62ffa1d9cb7f0765138e5be83b288a7138c22987b31dc9114e2298eec89c7138c32687b31dc519362298eea8bb3193475285d91d3519363268eae8f031e0475185d91d311e063268eac8dc31b843dc8e408dc318ac72644e189c21ee471f44e18c56392a26fc4df0f7238ea26fc62b1c8d136e26d84df0f3e35ba26fc7bd1af9136e3dd8d8a898b131426d879f1ad9136e3de8d7a898b1eec6c444bb897613143cf8d6a898b1ef46bc44bb8f76361a251c4a309761e7c6b444bb8f7a35da251c7bb1b090d8e1b184a30fee34d2251c7c11a8511b6270846d0fee34ca236c7c11a81115e26f84570fee34c222bc7c11a7d10d626d84350fee34ba21ac7c11a79108621084c506d2313c2514421866231e220fc41f097611b422b8c4c883f0cc463b43b3886a1e043d884210766107c3e14419928e106453542cb89f20c1441e82cb10c513963708a6e829b29d429984e4826f0c540b8814d026d1f1e000880b0fce1f1a2efc3130bc6177a3bec6f70ef9235e1948a4e91ab0c4c039806a8b0f26f42c3477f8a5e1fb2364c0010efd180602385c70d91141653a83410a1a18045648504919f180453a48cb86260244035470d86261c3214ac001053a10a414a48c9863623d44a945cd862a05bc0a781368ae300042e643b5876a29b2141c2730505156e12b855a89a329d450d896514050e7e1ce8ad9073d01de0628313011e0d0c0d3807688171344004840b0aae15c2463c3a115460e6a462c9111616245a3bcc2471576092a30ac5e7062e1de447e86148a071edc00489e3128a295227fca750a062ba427f48c394ea141456484fe812f025c08740ad862e02b2460c50314e913ee27d8a748f7f141453a47578eae29ba3a9c75314dd1d563aa8a6e8ea31d445374007800e1efa369c6d314d90dbe1b78a72917f00043e34321864227a22b4c3290ad103a60748a68917b0c5c30a48b7918e29ca45ac8c314e5151649d8544915b000414a48ab918a29ca2ebc0030bad229618d895291470c5409b436d86da29ca1b8c37114e50dce1b98a7286ef0ddc53944238636108a1bac37514e51a6618c869891270c4c03540e381c629a2076c0ed14d103960728a6881cf039c53440eb81d629a2018c31100610b5600282d482db0c640b6405d80060172331c3150cc507e60fc8a6e83eb07d45374289800e0a220fdc1fb14dd1b3e3678a6c8da31b4453646cb8d9629b2444c329149d221e5038a74910b002452a4883940229d2440ca0914e921fe5028a749043280c53a4109821229aa083c10714d513f627e8a748c970c4c2ef46458c8a29aa324c64b14d5191e3238a6a8b6319245354489801215c2242c485091229fa22dca6d0d4226f4367444d8b6229b21b4c45b089a30b46178c2518462ff4534811d14d630346098c0106d22f9c3108be8889b1134606882114d2))) (q (ReplayFast.packedGroup 6 0x2ef624d89bf13512eee30c88a9121d2ee617f83c705760e5a5dbc3030e060a9422f416f82de05cc17f4bb594d203045d9ca6907d62c625d8c49b137e26a2558c24d1562093a5d7c17b02fa0bfa5d6c68519f92eae3f38ac4964322d459088aa913b226c44e8300975329ac05a810c974f0ee40808302974b29cc19e85510bfd2e8e01a80e49743170c4f0885c87730ec41dc8a7e973f29cc03f851f06d92e76527853b0e4e29ba5cdc2570ef12e665378a3b0d061d5a5cbc17504da09325cac26f0166092a5c9c3b3170211ac41a8686972324d448c46e780fe02043734b8f923e24425c6ca6901ce2a6c0754b8b84da093a5c4c3271b5636346ca4b7f8b9e209c3058b7e970f1e943928b26970b1fe43ff8300950726f45414b7d8bde1d4a005cb8118fe2df40054b839c9e110c7284b81988e05046244aa393b63a7a54cca99154629ca550caa114d12dfe76e845296fb0da41b24b7b8c3217cc325425b84b61a84536413388de11cc0998a7896f3132c2574b778c3a16f45114b75906a32025b9c2bf16e3132c237403f807e00cc01844dd89ba13344d44b6f87e20fdc53f4b6d87fa0f8a5b5c92707d223125b4cb1514860c0a5b3c863052213e2199c30101aa18742de833296cb0ad41d388c696c7309408e8c2296c3011c535893c96bf0fa41f141f183e2063418040c3818603044884b5d857e10141d04b5b8c3218741804a93952629ca5acca6d0df6116e350845a96af0c0434586810ac92aee48f8aba8c7718ec5374b5592ba282a15ec8ad05720af45a9c9db10b907a6536830104f619a40f4418b831a062c3224b5194ea28f443f4b4f947a14f41d04a5794de17bc52b403d806600f40184b4d899a12ba547c40513b62a3a5a5c9bd0b45268e4d18882969305d413a8602968f26fc41c46eb93b6170c42e42cf90720b3c41b467394da1a841da466786020354339866685730ae445646798dee19e43754b4585261baa292c7030b2901b6042806c8a1314942848506968719443278a808de71bdc33b86f296831bdc33b83d6952313e4548483d907a20fa4e3c871138d0ed653686f70cde0ed457f86d2967f12c453f486784da219a588c53b16212cf637b830496671be437647cb8f9622fa588c2c1162108b6116820b0c8d2cc67368e7c965b05242408594965733bc3b78cf08a2b29e428a8546965337ec7074b278be61d3a19ccbfd0671138e22680e48767138c22683b2964b13e452d4b239b2a36aa58dc9a310412c66074802f01c92c56539807b075617fa589ce07077a382252cc87114b12bae29d82bf072e2bac1d146678676199a56bc47315ae11da588ca7908e52c365358093020d2c2e3b98304960726f45364a7b94fa1b3a12dc25b14f51c1e650870719452bf629e852f10fd2bee6628ccc95f329bc33b86f10586183257bca6f0cee1d5c16186f095eb143c2834af390e22972576c40915d3043c39a84e895cb045c5354adf84ea0922332c27b0cc923264b98ac4847f08fc3b4859b11922a0256eccef0ee633c24c5c15513160b0456041d99c0e07647044adb8452082c4554ad5932a2082567c26b046e22aa566c75505261d3a564c9bd134d08e632d82390dcd2b1e15d846e958b1f3445f4ac384ce09e453c432189060c82560c52708fa11ca55dc7d703d52ade12d8a6d137a0ed2559c1b103660bfa557c1a5034e0bfa553c08701592a964308b2310c5271e2d789c714b518b64de862c9547354c1548d54954338ac4d68e2c9533354c3eb8d5494f311f453c476384b2095453f46658cca198a3aec75d0ec52a4e3e9883f05a6196a548c3050ef61f4c41ecaff10792a3e20c840910c22a362e18a6a82473094611812302520c0a545c66306012a2615d86c0950f2a1c53546678602199c3314a8784ea041a3b1c76315012a166ff8e1280db01b4449486782ea09123efc4f9060a1f7c43341e98d9607a43684a8384f6269a22dc45b14fb2c343664a7b94da16bc4de86fb0d9927664ec888494f311ec53f4a778ec20c12538c27714fd299e1378a6a94cb26f435089d51351298e34d869f0601297e6668ce294b329645918a5e94bb16bc52e4a61937a20e252fc5bb13b6218a52ec9bd14b720e4590883a94b316ec4ed886094af1d843aa4a558b5a0c02263c47b098e11da31dc7610be21d520f5c83703d620fa278ca7309e213bc2f3863a898313042574a5384aa098c12540bb817602fc17f4a5186021acc1994a4f8a5e14f44414a4d93ae2212525c0950b41292604a808f0c89291e3c88a458d3a1e32500c50d1401290e53982a5074e0dda3b6c17b02fa0f1a3b3c4f90eda1d9a501c9e106f1051e5378203028e280a359c6b30d5e0c02519c09501261912518c409016a0f8a4e7c9cf0dfa1bb2515c26d04a128a642e8861059a07ba513c6a90d4a0c02304c4eb0dfa1be43044a238b5a0cca4bbc42b08520bfa221c977088629d2386c35501761c32510c7910d561e32290c5210a1a21fa29fc5330a7e220a50fc191032a1542504c257018206741284a078bd6177a502c1a7034a26aa501ca6f03f62a9c0fe4a018a4220824ffc6ab137226c24fdc2e3017e2722419c431106527de14d88ac93e70aec45646078c0e29d24f6c7a514dd06de53a853309f606e40db82fe93d30a7c4564441888210fc17f49e780fe0dba4efc0cd0812) (q (ReplayFast.packedGroup 6 0x25260da8b948cc32784330494794ea208458f88808ee305d45c545cd827a173211fc771047d207653583c708121cd440e4557928e155a370c6e10aad12ee370894888af115c25d494b86ca32c22abc5571295325e2ab8e6489b718ac7058e20898b131454c84db1b3d31ae2628d9a8faf13146cc462b8c561f5a270ce2509c1033e0678c6a84c309845344a0584ae28140e942b9802a0ae2550c16b12e62a82553c021154d32564ea89691695324e53a81ab17d530f643d82ff106630f25bbc56304ae03040ba8a2a93cf29cc28f89e68d3f1a7c5bb40ff81fe009407a8984975716b453647f98ff22eaa464c8031191272617389c8885310a415d89e896af29a41f4852a887f05ac5ab429b887e0a6a5e8c2e108762f4261ac5ad1869323e218833f053e1b22590cb2114e5323638a85e10bda192a465c1b3019e0d544654b87970e29ba16fc42906a20aec16f4c8b8e3219a435286628f8723dc3e1496d92da29a2644ca6b010e0432622c7151889321e40b881506010426535810f155a0422642ca1d10fd320e21d843d05fd31f638e882098f7286453a4c799c4613822b9ca7512ea15ca63bc5c30dd131d6025803098e729d440b8c718676220a15cc441057131b66368a7498df257450c888098db223c50e8b518e2e2d42505c88f141531ae06882fe98d329a406080e88cdb19b43314c6792d229d2632c6fb0ddd2896512888894170cec50e87171415038e0758aab01c5195632a8a6a988b17946224655808e1952631c40d07c53186535826f019a10340864b5782ce058c3898b56818b031406482fe816f02dc5344a9594d6043454a810e952f251c4a441d794d6043454b863c80a3014402a81d698bf29a403c862698bb383c59ec7d71c3e18aa40dc91f1035066e650819b19450e3e1c78df280c3017c03281d680b3016403081d689cb008400c8a6f04de1392392c6fb16791c8e39287230601316e010801f00321b545534131901e24f4487412f826204bc0864ae19b6e2b846dc495f92be137a1c3c3871be531665358413009a043a62bc899068229ca34ac8070d292b9e53a84fd15ce230262ac93d0b862182322ca6b127a1912629c755161e1d4a628c48102962b5a093ca6b04de0432090ca790242049c3814105820a0c0a627ca6f19b21d946718cf895b3133423a8ad9184d11565348bfd08a931363a98b070ead2a9e2748aa68dab080c36a4c4b94d202cc2954c498a26141a623c6f70cee1bc227fca750a62068c27f4c45914217dc325434d99de33c43b5877515010a6e1a6829b05ae0ae261cc17d001a0b9c01a8c388f0b147c1528784890b046408d848509d12cfe25a8b3e8feb33fc3fa8cd919c5310e1a085330dc531061268aab048930fe44f893910b530f615b833f13d12e3e44a8b8e987710ec4f94c3985fe111c0184c37883224f40164b2b96562b741824c358d3e169a387ca6f0a761c3a2a3c0c518650eee1dd8546933b29a448f899c9867023c4494c31815e02c417f4c2f87e629fa616ce231ce21384615c5571cc530a6266846e984f133423b4c218c4a188c1804c1f94e60a9454e4c1d80fe02044c44aa9820e2aa40844a0b947a282a54eca7306ee2a741b84c1b854a0c0a60cc9271221305e0218096982b29cc56d85de810302045344c138e4e28ec5054c1180060edc1814c0b829e11ba604c0371719301e09e81d285270a4c37747e98fd222fa3c3c401126a20443c34c05827a1172601c9d5180320145a54bff937a26c25fdc02b01f92fe64de883697ef00dc1814bf5924e247c1b74bf384e61d5a144c11905112fc634e86d095cb187c5354151947a05423ecc61f15ca29a22b8c7d90ae105460a88a6e97df0dac029810697db18942c6462197ca00b439a8302816f02dc3108a6a85a71fcc6e041eb907e07ac169830497d728ec4414be594d60454044810c97c71e8459944c1896213025f0c33d018210145af4bdf88262f7604983968c9329ac2d88b070c912f6e0e9809f03ad2f660aa868308e52f5e2e185b097ab046408d8a7e827304e45e9c14511452f4619f82bb13ed04ae0958302979f1ea45234bcd901e2f0a5e5c4b70f692f26030805903a1172653a8a3b0b910fe61f483f90ff6245a22ac33908aa2d8c6064bc78c361aa42dfc5bf14452f165398bc506d92e7e539807f173e147c5e2cae306dd2f0e49e861f121d2f0649384190786245a5c1c31906092a861548b85117d251e550894689bf2e0c55084de8c572a8431548f7970223da3ddca990f7510d65c08a99076610d46d644bb953212ea2eccb810766176468744c59532131247fca9911fd0da65c0836886cb2e041b2479f87662a645c0879f1bed128e5c08a990766128a476c3b317022a6447648e197020ecc470454197020ecc2a047b187662a645c087b089af0ecc5c08a9909ae374a198c3b317020cc2326cb8107661932551c3b31702176468444ab97020ecc255446b97020ecc235445597020ecc22a433997020ecc19c44b997020ecc25c8ce488d3002c234495b97022a641d9895a91e72a8c4794511954614423c0caa30f011ee655187b892972e0c4a5494997062522270caa109c11b865508e290dc11f5e5c18e548aaf2e0c72b453794d202d41f280e885531f5c1548a72881f14dc264840f04fe155c244415182a2228a5dfc26f0ab5) (ReplayFast.packedGroup 6 0x1d1a1d9c95f07660eb46ee434b86961b2226fc8270c150d161a28cb517ce18aa1d9c34517ce32d44a584df15320ecc5c087b31c392a8e65a8be7172523be1a288ee886b32d45f3894b086917665f38cb50bb124be1a2892e8c5f0d14317479f868a2f9c65a894b0f3d23b65f38cb511d923865f38cb511c115065f38cb50a811ec61a28cb517ce252c3d8433197ce0cc2326cbe7196a193250fcbe7196a2a8a255cbe7196a12aa235cbe708d50ce65f383388d0f32d434344b9996a2f9c25c4469996a11a2005ccb50016330c66b495b868a32d45f3894b12b5173e50f85ce8c17287c3054d67868a375a660ccb5198132fe65a8cbe94ef0d146ec475f8d6a26dc4ae87fd0c2500ee01d803089af1d7c53b41438286228a251ccb5068a2f9c25188ef15c2135a5bfca1f0a222dfa6b2c4431699358e3428cd8979f148c5e78bc499cb33ec66288d8979f286403f8a7293bb29d444a89dc95cf14ec6724ad38b86083c514422f816629ac06080b7045e249c49e880f1225086610c8a7e8e331c645e749339266340a11ec5c313b61bb2117c0b7048608f405e80b912ee08bc06088f900fe32a4539422f817202f44bb823d048608bc47c80c1016e32a2117cd63017202f44bb80b314d608f4121822f016e29cc14f8ad3088e35745738cf714d9239647284569ac702e405e8977018208f412180b711f232a45cf4d6192d221da6afc41912720e626aec13d172d2f5e535893d17ad04163d28711144100e603180390209356e2d783049ab3083c6914d5794ea22546424ae19b422b8250fcec50a7a3b1a3facce90fe9064e50f819301e10886110821d060532de0d488f8996b32d40d58cb6975b29bc66d8ce71759355653a83530a66140653a850109f52ad62328ab508c1354e36a81da95e314cc5784d51986a172a6a7cc2b1ce1353640588110601352e13780c5049535161fa8d449a93239c3dd4d47854e351a035c091068601aa6a3c50d08c9351601b830e9a8723c44af4d3d8fc2218a4ecc3f51a79219e2b18866927f24fc4ec4d4197ce29ac6078b6308d504de09e813697d3227453941fd8daa07f222ac45517cf2f9c05b8be89a13333c6718d0899d7024c6754af58fae36ba404c80310120c02578c42f0aba0d4c57a450195e2140238cc7190e360c0245ac42f11f11d665398759165e22d269fca73123e196a34fc8070d3d28ae0ba8a2a9817110415f8c0a9a7b29cc1538b9e8d5b0a8c3568ab508c92e0e1db88fb170534ee2e3810e98370c0c152857a97bb14ec5ee42d59836154416a830297bf0afc29d8bde9a730eac044839e85ab1c0c16a4d3788ae33e46864d35867e0bfa699cb5b02612b8e1cb8ae3073122064408882963b15445b2839d01120c0a084c039021118ae4a5862b17022a641d987b31c41115e4a584568f77252c3dd446d929611b247ec94b11f90d8e4a583628947252c25148ed929623b226bc94b09ad220658e888083631c3c0d88a6e97072e0c18142ad855a22b2698c9db01aa26c2697c3f514e534b64b489d3135d34ae41984b7095d34a60608a689a4f032c02380309a4b0afc3bf809b08dd348e49e8a289a4306a412b824c9a3f29ac68ec093024d015e1d08057072d221e297853d110d15be53a88950add258653a889f110519b64b0866c9a3706bc1ad808f11a9346609f848108c5345e40f8df295f733f43fa876515f53456535804d01f92fce124864317e5343e27c877b0b5e296a632c50f0a5e0d4c0d48506972f147c0e94aab8b763192433cb971556219a685c5c30f520a42684c68519f1341e48f87fb122d2bfe36986d195fe1b42681c78f0f262a02680c5bb0df61bb267fc16302c218943c34cf78e3a2f3a67ac05918bd33ce03c80ee83f329bc13781f9013207ca676cb710996026c23c435786ae12dc050846498b701e462d4ceb84de07ca335c6f70d9d19660b181670d3619ac33e865889cb021c2724ce582a630a20ebc08703ad338640b8ca2939b201448f88c4936726cc4e689b08e3f1c7c390830099bf19bc3af86f70d313376534825719ab29a408a8c5e985f0fec6174caf8cfa198a654c805171d164e40785929947187465343d9901e0f62650c09308120e5a55fca7512ba32a24a5cd1b04c234621b2c94b06ca2a2c64c436586ca32ba545cca119462afc64843459b9e37341a2889914e519664b28a8a8ca7194c32c8304851b08041468300983320ec4cf883e93db0fa460c461b84e60944301819d13d90dd61f183ed07ca29fa07bc0db01ee0dd2157c2af115915d629885748c2f20144aa89d5136e26c2030c6170c360c02028c05900c201440564b17935e2c5c4d24ccb8ac605d41284aef94d610240164471866a136415f8aef08e13326139826f151a1bb2321c643049128fe3d7893b147e22125aaca3b0e2e286c5aa4cc78f9a044445f4a2b833a28aa65ecb3d1977383c708881f1be623c265cc9db0b4523a612b8447048d174647485d099670d1444a8a729963095c0608246995322545654197819a2d220c9c193032e1542653c89f1272243a54fccef043a33c21bbca7306ea2a7c1bb4ca5902a205c2d54aad93aa168a126c247155a0932565ca19128d23e653a850f15cd129647c84a519de33c46738cdb1596336264fc345067a216a64ec91f112a246264dc817134d2e2e12b81a904a1)))) (q (q (ReplayFast.packedGroup 6 0xb6430f889512210b6616c8a6882e305c417f47a5827e075219bc04b13f50b661a9842f034629bc48f82ed0aba225415484d5137a201406082d90d5620144de891f05da157444a82a91ba229ac6318307107e214c61c897513610b6620283e3060e20fc16c8b2d0efe0afc297812b008a0cdc18e43cb880a0f8a16cc805137a1aac4b48c131362283c16c89d11c1a1aac393861f0f4a35bc49983ca9c1b29ac0cac17504ea2e2a0c8c191032a0c0a61cc7fd111e30e40b287e512e620023fcc96f0ff1382e43f8b3b104132265358115191133e667c846c9c0b110c4d24da78fae369a701c21502d91e663cc87569bfb2abc6654df99b8a24ba6fbcddd11e137d66a4876516090ece3cf83b28b0329d4213852f0b0137c658288e10eca35226f7c7d5106d25e64bc883685d30ba46bf4a419b421fcc477493781ba043a442c3e514f11ebe49b8a410f5e22126b6caaf11d12a365468644965725944a3451d9656000c41344538a3a35b2210c42108a537b640289a89bd71f344c44de58b8e13a43184dd18c3e37426f1c089021d111627c84449aab23946aa84569bc3170c1074ddb8eb608b45904dd9847207ac32d46c98d921d5a6ebc2f3186626aa32fc61f0cbd375670784e09ab329ac3d4893d1ab1318e05a8c6299ef31ac6d744458b76218a1a5c44506952c262cd85d4954b13e43ef85bb15491ace584860c86f31acc18085c10f460de2057ca6b015e33da6e9c0b70c3e33545354c4f989e34326d4c3390f79369e6d78d779b8a32b269fc3530a5e13ea68dc8e7069532f64a98cbc9a2724d46834cf7811e043a672ccc5199a1fdc6d44cc98fca2322663ce011c2533060208702987330845c84c0b81262a5227fc4270a1e13fa582ccc50a8235246b18a1e949b29045264223923e34fc58288b6843333bc6788223043129de009800f18152006400816b198d19660b587290cb1173621581a50b9923f6008800f1871131647e84c486c70d8c26248ff91fa23fa2e7c36311fd10862e78420925f29dc4974cbf94ee37b2656ca771bd50d961b28cc088db344c2364c87995a32fa01cc93d00712bc63fd8da68667321c19946678e3e199a480c90114e523ee47d8a72818f031c535495993a635da161c9590585068e0d18af098cb109c6324bc78c3e33da51fc3ab0a760cf4202808b057e0e8a15cc0110571278e4f18a3e96ef09b46644aa182d22a82553c01f154d1e16010801d0f091c560ce8b768e27225c38a466d8e2619b249fc7b7127d239e0578d1a8fff1ffc5e348c991362322214c33f085117662ec8ce4851b079c14647bb91ce1eea5c8c91f172130965358bd51751305e5358117182d308e03981d28373309461181b9024513f628784fc943f287c3dd4dc18f461c443c641fb83e601540fd4d0999f223922eccdc11a11115e2ec84569ba324e46b74dcf8d0e1fda473c8e10d0a239a6e1c91f100a245a594cb2909c1359e6e18d669b9b13a454a4dcb8886109c63e4dc98832034a5a2c6b5168937066aa8cf89b7f24f43754dbd89f231526cdc4131b3523ee3e988fb1a7d0ff61fe8a7e9b77246c49889169203179c4808b208baf16ec2eb4d558eca336a0dcc0050ca506de5548a6a81bf037c535406f94ea0d4c6aa81b7037201ba6dcca75036a15842804aa9812609f45544db78fce2e82169cd6705a531962b08c649b6b36ac6d1425184ce2abc1284db3984232a26d6c047078d36a6672868519f12c4e5898a6a9223247c40289109b4f24f45ad8c9c996f32dc53a47b394ea14bc3d943a1867a03c41d04125824a04826d2c9bf15693446688846c97070ee41cc43bd877a2e0a655ccab197d2cd64d48b3513491c1e3838b2a959729d44ae8aca9b370d6c6cd47158bca1c526d1cdc11acd367e53a8a1d0e42208269dc0b7195117b604a8d3a8bbf17b42ef4d9d923e308420e41af8f7a1a1a0d6c1ad035e0bfa1eac41907aa245a5bdc91f11891c5638a8b7a977f02cc5df4d9b811e0e5a619c85f186536663438cce9b271ea463b4d918d0e23626b0cd6114e9363e6cb8daa970724045c14d8b9b82359c6f34d89904e00145954ce5999e33646278ce319c9361e6fd8c5c9a1b343422b4d858d0e333c671412b8742015c09541f9812607e26c1ca750e3e15ba6c0c51d14fd35fe15b88ac8c9b19343dd40c7818e023c0834d7d8f462d020e3c1c3038e11726bdc61f127a35ba6bcc0891529272602380b1139135de4b48d758d562e4a1a5c34b05fd037e0498aa8807329ac20c8935021a13a401c80df073135ce61089109ae324d4407891690fb02cc12b887c980b143c6024d6f923e201448c4327864e36326b6c3ed0ad123be47588ee8fd31f343f44d6b818202cc05b813114d535a63898715060133ae5548a6a98fb29d450e8c7c99af20144d84cc395260c1265acb0f0dd9324e0438302982306a40ce8c9314dd19862e1866097ff04f44514be799d629ba3eeca0f10fd1f2e3ee87ca97271ff45ff4b8184da29ba5bfc67d0cc52d163d1878c96272f5407e466d8d6219f43364a99885a13ea4afc78116fd252e0688aae91db2c4c18183b79c0e0edc70448bf936e1ff44d847d19c0e38245898c1103b10b0e3e887e7117d0a4e1618292904f33bc1108cf08f670d4c1bd474793422082364c2c3168900ee019803a8c5723b4477460b8b86) (q (ReplayFast.packedGroup 6 0x382e15486e68e671ccc53a44e199761382080ce0b14e90146539807f06de0dcc5ed810100a1257e5348b1908a5217e4ed8b92881b103442f44759cfa3ac44af412588f22ae423a412194e60a9c4f3411f8242049408f870292db04544b646658cea199214bc297055d388e1378e21956609126fec2571bf9387e14f845e9ba3222c6e84e1d8c3e386649e80d296732ce44d4407d80fa0eac1b94e1780ea151a14ac2bb0529384e20c840510b507f60fe8a6e9c1b0bfc0b7804b031d36e653a83531b712b263558ac89bdf26dc39d4dbd8ff636f20d7cc9114da31fc41a81ae9bc712fc2648bd49af306a42898bda821b29ac08d84030219130635284c09ac727544b48c009aab207c6ef437185520dc2159c2b3060534ae15f8cec9a4b0c0c151857a81cf29a401b811701cd346e19d89bd197129de181870314ed00c624a80309a27384459e4d03924e1072674cb190aa1339644a8a73054a1a1a618ca6b18620bfc02380fc990b171c42e47c78a520c042c687c696ab16345aa4ae995d229aa553ca6b022a378a108c08f11250836553820d042229fa637c7fb19392ce659c89a6873b1fec687405380c6014c1ce4c5982de31d257dcccd175a33a457d4c1382aa1a0c0f94065926a203c3f5885c80b7019402d837097df0c045ad8a2297d70cfc15d88c6815b0eac0448115015919162e1864497bb157c43f4b9d8a760e8a5c8c3c717b9217e53582ff10be01245f74057857e015a2ecc517182512e622a88f7193232ac66784b90bb209925c3ca6d0d3a0ed239bc09501261cda496c92d07d23762538c5411aa9290653581151af1287e66d8a1e93a30bfc4d58d2692c329ac6078b6306611da63b487668da3363452044fd94da177434e84fd1a061b4227eca6d0d3a177427e43ef87de29a2499ca750b1a2082471c83514d9026e052809b03e9206e53a872717d51f6651d853d14de024c39a47338e4e220a366ca7514722582343ccb3074e2a72126c5511539073e13d89b08333066436641c5839e0714126445784ae06745ca42c3883a245c4058c2085032ff45348a6b181e2d8c582426588aa23dc64c8cab0f7a1a1c6728cc50a82115c6b188e483732ebc43e41ad82aa0b0423740fb965e1e02057ca9f0371011613282ed103201145c78a75085e099417582f105da20640228b8f14ea206c44c84a901f502364e18dee808b109413282ed0c3e29ac53486250c460bc402281ad112a1ccc20c80af0a52023453788771a360c5461087cd0f8d02be13282ed035a225439984190c3e29ac0268a690c4a188c16d891f05e2206402284d5011a29bc39389d1057e261c2a482c314d2187c53580b7015e023c3ec81150232046c08387030502238a161c87b062a30843e6883d10a106b6132861f14d629a431282eb05e220640228a75035a24cc53888f91a36125418a8c0518420b0a538c265008a0bc430f8a6b14d229d44e8c4d513a2346a499c111062a346a159c703056611e2132c93314e2099453a8b8f0ff52cae09f848108bd261e53a8a19130d29c649986250c46099453a88951a0e215c4e4c33b1ae924ce534826514ea27245358275081a24cc12f80b517ca29bc68a8a7112d221da538c117009a135421282bf0e062cb42a48479063a13a429a832b17a915363fd8b9088a7080c028425f896a153412f84529393099453a88951af5261e4b28820891f04f40ea426584ca29a2246c48d091e2f52471cb3f15690996132819514d514264458d12843b04fc10e81d084cb157c13244c192e2198a132c42f04ca32dc44a89cc84cb0d4c0d4855d04ae10bc0ba80c1199613041328277080a14241ba46578ffa195a058c0b10061237e03c8986820b187c08242e986a20ba2457c62f1281225e3c988de8fdf0994538430d912e3762185c30b061a1fba399c819123e245a369c6fb0d9d1a5e45788b110790a3e14786ce8c0b287427844fd9a061b4a16cc8e30d2d03ee0d684fc808b0aa416c8a75008a206417682db112a247c48b883d10a10236535804d04fa03ec675808d10f501162128044826f29d438e856e808b011409b893314d1090e50e8e0a80a31b540288302826f0b6453a8137112a273209bc0450e2a29a207dc19f026d02a653a8a191655011616c8a7514de1814022896910ed011626a8a6b0826013407d82a9057e29a459680a909d202bc0b8873313920114695808904863162302c2d914ea29bc302896910ed181663789cd09aa18145688c448c0b31bc15f82d914ea0aa426a8c45137a112c48f8ad908f218140aa8b9d0a7a2e1c19d4c6f85b2225453a4c2782a6309a622c1750ac612ba46fc92b18891a5e46f84ef0b5e1a5a631ca750e3a3212622ca15111111464038450987331bc53a40a181420742609c21b03a102a615480a9053a1cca022c303063e011418e4733923e1cca598c62318892cbe73585db1661113e227847882e305e40b84733863a1fec439883c843f0c1c1848b8c8437087c10d83028e171c2c3994ad78a5e3492499ca6b009a09f449944238236108a53bc149184d1a5e34b86cc93f701e4076405180f2014244bcb2f112e044434a845085b310bc0d482d90abe23e216cc2d914d629a40cac55f016606524e8c52f14ed03ee06d80fb0639075e535811503ad1e960a4848115ad080e10187a4926729ac20980de85b3) (ReplayFast.packedGroup 6 0x21bc43682f70d1a1d9a3efc7fd0fbd34b6274821b056a1b02303c1150112044a1a4c3490c0d07ae13581ea9a53008c00e824d14e534766df89db059a315268dcc99195507e60fc8a6e99fb0b844564ce98a3e080a673c06f146129163d18a4499c31e9c3ae4cdf91320d4c4624a1994ea157c0da817b02fa129c0a6426384c609c453f488587ea28621f6c3ed1109314e613812508e605546294ca38ff6197a64dc19d04ae092a62dc3290b35316653584091a39309662d830284d309a46124c5393ca31da3a2c6ed0e8a1bba624c6ad0da9311661084009503276c40789a88a0b29d429784270a091c2e16d870a8317059453587ad066624e40c547b799ce33f23d0c7a10f6e2a02605c8051bdd2fbe33b8cde97cf36843f98db487fb29d40da83fc874b29ac3d683a4979f276c63b4a1994322f3a48dc921123617725e9c9b719ad28b651d8be693ef14bc62446118c2229d2472c0c114d10ade15b89f689cb139453743fd94ea14c41fe48e191c21a144724a11942228b443f4b4d8b863562533c5230a1e0402521c9bd14cd1ebe28684f28e1712dc5bc413b82762f4a2cfc4b71699054629e8151118108be1178a688adb29cc19e8a4289171fec2cf44878ada1c2a156c299055912162918afc828704ec0a1421b890a121c2458bd4842f02540498a6b0f52187c54642158436085c10d82150f5d085e3d78217060516c630b8ad683db083c2d881ed06092dfe5318b7e97d329cc29182a717892efe0a5847697730f3c49388c4976f14ec5dc4bab897e11ec092491396b61a544894b85816a02dc48749d993b229ca3bfc4cb08721dfa5abc3410aa20e8a279c52f09e51846297861084271d5c109874e968b29ac2e1875a95bb0fa42714ac5829e1652551caaf196129c62d6808c8b6f148c28f850f14e6225408044eb8b6e1bec275496b94da356c51c44ff92d613fa533c80514cd1ace05e80350d65299e3558b3893ff020403f8be90c95205e45388a90b1a09ec64d4815902a205c6c1456984b215a2398c73113fd29464ed8d00947329b4350872514f528ce53983e91749289e13780de940724d44458dc2849309cc3d1824893c714a43664993868220824c7c2f50075263619d8a7491bb10942668b2d14d61b1453b84e910d3010407e482985c631123f5c41710611ebe26184d314fd1e1e67483728dbf1bfc1eb4525884a1492309cd2916ad174640786128b4f27541e24579970a2b1227bc1ab09ed079e12b8aaf049d07964e9889f126a07944148a3314de289c2d388110fd628e40b0816303ce328c3c3891703ba249448e891f10d22174539857910de1fac49a817514da280c3be89e311b915e64c987af14de1a0c534857914d229bc0598275009a03f408a8117126a227c36f886f0fd628e436b879d1502174427c87670632263c34c898d0282110c4ab851f176d264e49a87eb10d221ac437889f122e249451c8a0313c61a0c3ce86ef0ba21c94536457994de02cc51c82570b0606ac3ab85790be21d9a46ec79d09f217462f885d111b9079e44f893503ca079c4c9482992d2264c4e988289467079449a889f13a628cc53485a708ae289a519c969132620a60f38828944f07946708a6a93a32cf4411c3ad1c1d165e19e8b5e831717e40c541e5913e24d40f288111232079c4e98969172629b20f2c8110fd624d40f289350b2e0bb44e845978ac629a448f8a73126a17045f0859683cb34b44b489d3104626940f2886889ef13dc44149d18b82165a35ecc9f13bd169e31286bd1756169a354c6a91445115e22b8abd177d25fe15f8413074524b653a842f0abe32da420c7d31081226e5368a270d95159e2e189e10acd225e49e8c6e8f6729d421c855d0f6517ae2c68a748bc317842f5864a911b0afc4c141af88aa06ba400caa314d90dde15f83768ff334645688b2a8fd31c9c5a247d98d0a2b745374769860216f452841078b8e170c53381068dc7157c371473786ca31fc1b4472d87d624b2186c30d14e50b6616c8a6c8e1303046fe46658d2a2fba132c7fd1a35094e538826484a3094c128440d881a29aa25cc1670cc912ae25584b88d67004462c417182e22742343c8950d0d11160bf844480fb01f4539464594721f6217bc2f70ed1130639684c08a9b222c2a6460f9a7e29d227fc88d0fd10ff653a860f09f50f866298a6e815b01ec05643df94de1acc3ab43db938a225a1e9c89b0ff10f3627f8a7487430594400439987fa0e821bbc53b073106160aa81850ddd0a8653982a1074e0dda1cbcc0b14d5049e22680e481ef14ec36240d78a7a14cc6ab406f94d2035c1cb87a90c3e28cc49e806f14660bcc1ef812714d101be5eb806f1032327453983d3079a0f6c1f0806b1356095c49e861f193a29cc2e1873712fe03dc5e38a6c81ef01fc58c87090606154407b8b9c872f29a45358a3305e60f7c093c70d0371035e51982f505e62acc1e983df07b60f8406b8a3305da20646df8e2b146614ec1f083df05ea0bcc1e983db024e2ebc3868a68824f0b0449e85c31566388c1228273072e191206bca6b0a32024c6eb8d4b024e035c5344e2b80de206430c861d1a3629b2111c22314e501be51982f505e60f7c0374e29856a11ca713c2b5029613a2519ca6d0c59236e4de86a113510e5e51988db072d2bbe535809315dd389653a85ab0b91))) (q (ReplayFast.packedGroup 6 0xd844e68a72805b29ac209826f018a00b2038c1b514c1018e3508a6c80bf0534202808b057e018c465835500be2e72031c14d0996109444682bf19f6158c0378411095e112c17480cf0a7629b43508db9080a0214038808b04b605342658425111a0afc67d856300de1044257844b05d2033c536853b1b72022c03183b118c229a429d84cb057e10942a48bab1ae6098c5e3864284b70ddc206891f112a374453486431ae62adc12d8604881b29ac137840c882301c40a6853b1b72225420280850116132c212888d057e1db40be8b9d15d6017c46582ff05d20aa41118d7314d105360a681d714d1053629d82bf084a33ec265888d029a01c444a89cc829b29d450c855f036a053446082f1089231221cdca7514323122131c2590ec6098c2088830810b01c40458019084a14ec15f8d010aa228fc0428a3f084a14ec15f8d0100321544038808b0736006415f841316ae24d465f8a74873729ac6af8cbf0a0902161bb839b08320d0465f8a7480e3022c00c84cb084a223429d82bf1a0229cc6478551147e02144ed8a73147e109429d82bf1a0200642a88c8f0116132c4468d5f00e20bfc2828311100a2eec19d8b4b14d90216535841312fe2d5c5718343101e29d417f8049080229a405b8aa680e3022c6af8a73001a01c41a180850bfe249c6558915016e06cc4494cab913e29d421688ce9893157c21784ae930729d421c855f13060532102c2050e063122643ca730a3e0cfc14f8a9d16561542558c5171b0121a6535811710d1252e558894b0c052a2e2128ab488ab11546558c8715161a3256ec07f15b936c66e78d3713c6366e3428cd29ad30fa44f34d0d98fe0ce267dc4cb0249265e1ce8a91132e270a673c04d0dd12eb629782bf1b3520ae4158724882f23845d643fd94ea157c1fe427f882e09fa20ac04d0829228649a88a1121d22b649a88ac99a733646c84cd18832102442d4ad188c62b4422f4ccf94de336c3428ce319f132fe44a8dc296a7203c5a94b4d94d6187c5a64339867232ac6438a8b1b51326657f8c99190e19446408da8995b200447084a51036375a635cdc7195930ce6e38cbe925f371c4974b7f9b8a32fa3b3cc6b0ecd2c3e6358db08faf1f5c3b349ff8fae36c2236ccfb08d9278e67d8d0c8e6f1cdc66848f78e6e334a005c73700150d961b28cd091c30d94669480186ca002a3fbc8010fed236640088d88f872004667445588aa1f0a3cdc45511ed0ce619c87c28d5f1c7c35744ab8ac61db41e542fd8956238217cc16113fd0bbe17c82ef05fa166c3fd883c8f1f35a45bf46b192ea1ac23c6c9e314e9167e212859e8af305ac2bc476980c21da2129c4ab04a51a6e34e879b0f1e1e322bbc69b0aed1f761768b0e8fb71f7453a4433829e1f6a09dc43302f604ea2f0c6190bc12fa619e8ce6944f28745f447af86821eba4b6c96d14d11fae13c87ea916b22d453a46b3944e29aa16ec2dd0d6512e60b584b8931f0d0c70b444582ee11123aac75514e9038e0718a689103220453a42e781920b9c0be803a90070d5461940cb8196263a27bc44309ed13fe40184fe969b2d345354deb94e61a7c0888deb060137f664c88e319552aa62048aa89beb276c62a4dd79a220d8a693c6a1134f26f440289a6980b29bc66d8685099d0b9601a817305ca349a57fc33911ed11c60a98470903729bc66c87650f6d1d564b4881a856f0cfc15b46af86762dfa2b3c6af0f52159a2a0c5410ea9287e57f8a6c935b29a44d680e8886f10dc60247559bea287a11bcdd714e5082e10582370ea937be27c883c9baf0e9c60f4dbf907a29b26dac83b10720aa45fa4daf9ac629b265dc95319750de64f0837899cf0fa4673463f808218fa31cca730632006c18283bd0c71360e5378a6b012609bc0fc8620800f1e540034d738042006412b86d500f206740ed41d794d602cc13781d6902b268440a4c438c3e225a126ca730682093254cca9914e9208e6ef8a7312a6208a552c0b3169122b63fd8aa4855f10941798299055d113e22788ac97f729d419d856e94c3157c6214809901229825cbc07f172d00be0178bfa98af315c6b3ccb314e9356e53580b309d219025bfc3010cd22dfa283c55f0872141a475cda31ace2b84475412194e60fd40904d5994d618642f98a8c8b0329d42878580810b02141cd479994de0bdc3cc859a8fcf0b043f38ae6974729a403f83f504ae2e8a4fbc4390abe27da619c015002630ca59dca75026e2cec6ab4d4b85e610a2680c14b090211ca4fbc1a913ed32c62b18cb09907320c5b9420780fe081a587c56317c1270e6808b0f1555226e536816502c2270c2d6889a9a7f25d44b989a11ae51dbe5358409018229022bbc67d0aed08263b7820914dd27de1a089f698c729d44478c6289130b0468e427f84fe122246acaaf11a92fe60908b9f05522fe2384c2750e111f7651787dc832f158c0cb4c1192d23042679c11519e534764078dbe99c3203c68e4651992220d468d42c58ca222f2155c2c505561bba66bc2d1159e1c92660ca6b08fe1204274840901fa2f94660475d8eba33845264bdf897e132453f4a2d927a2eea491c419127a33aa2f0c8a90bc106be0d788d8863b14f4516410982120c723edc1550fb61ba2483c12b08f11ac63588cd68f7b227c6598bde8ecf241c4918ae11b5d1a3622a87bc85ef) (q (ReplayFast.packedGroup 6 0x29ac05a80d718c614f46608c268c77109426688288bff0e5422444d3937a1e44495442b8ffa10ac18244b594d6024c07b8c6a889313643d2442b89f22972201ca6d0f221ff45c387a314b2276c31d87de872f18bc4a143859b1a32aa175cd9517ce379a12cca6d0f2219c444d88050d56287c36e86d70e621c6c5ce421b843603f2115c6db16a5035e55484251a86035c3af41958c3e34a206bc0d70c3e0654136822f14d221a45548a6b05d6024c1cb822b0ff6035c53686250c461a2a115cae701ee133429d815314ee2cb42638c89022a31ac20c8385112a341a06bc0d7072e2f1c536420d927a31bc5398d29193e2c5206bc397032a09b438e822f155229a41068a7301ae20141158a6d12b20e5a115c8dd184e32246608dc8841b2aa40ca8a6b05d609b4049822f14d20434434822b041a0964536420d87ee0832175c4d305d50fde25a851b07ee15a212cc959072d08ae1cb8a6d14d22aa40ca8a6b04da08bc4348093021a15642a78959041b03dc29d815314ee131c03d83ab04190656554865f14da065453783970e3a20c430f86230c4a08ac418861f14d229ac1cb871d14da2aa411781950cbe09d443486250c4609646598bed0806055419d8c8a88071334539859511ca112c224805b01590966117833b14e6203c25a84cd165a29ac13a88690aa2280452787eb11ba34b4520807b011219545e085ff178a0294225842a845708ac45386ae845708bc2668b2d14d229ac13a886914e6154419d8b3b1402293c115825504b2306c3f58d2d17d6263c2014b3b94d229ac407833b1402306c5208bc112d920c65368791072e1c745228a6e8d4714d4418465f9b5e0e5a303c2a908bd11c6209804d0c0d10b621687ae832b0e5c38e822f155222540ca8b3b1aae14f42388a69102a2f0c535827511ba290420c86a301a618945fd44719552133459686c5072e22541178805123e29a432f8a6b08e209d404488dc905312dc4144403948230c42018a7908550656554839714d2225448f8ca3032a29aa6afc4b7137e0e726a1c92d155134f64de839c872f24b4554438594e629ac04988dd021a0e5c1d5807b070a17fc1fb820c9a6b0cf40378b5e998329ac13e8cc0980b002c6024d29924e0fa4245439b8736251a68acd8d1b421fcc6d34cfb8a7a14bc6ab4ce7815a0c0a667c55117d5241e18182b5120d0e7648f839c99772ff44b049c193821aea655cd9517cd0ee61dc8422925724ac512499197fa37c2345c6ab137a1a2a20ac41514d5033e6f989911bfe2dfc0678c32993313e469e8304992721a41814bf19b4233dc5f84c6b94d602d42384ac5901e36ea215c42b1589264e35a8dc08483315c4c9423b848208ec3d74b6599c6238c6cc4aa994da1622169cd971b560b4a315c7f30c55121653982a516ca1214694489999e20824677440f884e2264554409794d6025c207821a98c32c542924bf18fe635da5ddca731bbe0eb46a14aa994d62cb42748aa895cb104c5728e12973b188c51048a18c4622825c4c1550b2922462f2889116412d66610854c955329ac13a822f01f90f2e5548a6a81770fa405d82ed07952d5e1098304969723ac6f34b0d883224f458646db94da1b6c5f84b3d9b32333a587cda318651a2e4e9868b13611816539888f0c092bae35589bd13511e963d282b286df29cc1fa807506dd27fe67b89fe821336540844ae19b32373a084cb0f02112b7e294887694c3272c4da89a8947f29d429784390f7d0dbe53982a70a1a0dba31ec481084e052c2988472810f29ac04381150c79289e49383e9122d18fe00e801b14d613a405a863e94331c0c54549ff9aee2e2463549fb8d0a34da1a1c3431679260e2d78b5889e3222c27843bb877622da06fca6b0812037a4bfc4190812341a4beca69022a27ea4bbc81f1be637ea48acd19183518163028a7291cb133429248c190fe040429e88dc80cb274c0324899884e1b12449c81b198a2bea446cd9513fd208e2e38ce68f8325f44c0883e8f6b29ac13a8d148dc70d04371447194d610246e6441b9ad229ca206c40d14d9104634e8d7c881b1e445c3440b837a2eba1d8cd970f810e6e1fa8a2686ef226444a84fa868732ec41140a5868634d2050c0a501410d860598ade86ab093c55e824a85d714e43f541fd94de324c0fe40578a5e015a16ecdf9019e24ba131c4550ca2320212dc2ff12ee04f43da4245906a36a46c8414d99223262084cd7718d6033e5708daa818b0b7417f409194d6012420d4085855a2eba031c2730f52091202fca750a6636e2016c2bf099600b42128cfb00be1c0c04880c5010a158c29d8b7302aa11c4446806313b62f3c6c982730212126c22582e9019e022c7104109857e132c2128cfb00be1c0c0168091018a02142b184af033a0afc265842519f6017c381802d012203140428109057e132c2128cfb00be1c0c0168091018a021429d8b7302aa11c40318bcf04e6102c4ed8d930ac629a40608a5307d9042647284aa818b00b415f842519f6132c29d8a750abe06d446084490735024653584130086024c084408594d2021453988951399022e0be803e810b00b415f842519f6017c38184cb111a323c0358447175e00fc61e402d89961094446887b005a02e4534402d857e132c212888d19f6017c38182eb05da21ec04882f11566260c0168a6900d6) (ReplayFast.packedGroup 6 0x1fc53581370b1a15940aa8595098e2b1c23e84470c061b741f887ee872b29b413d880f010e29d40208a83067604dc12b836114d50e3e02082df010e29d46b5838f072a25cc4ba8d33169229aa1cac2fb14d90e4672f8e7f165e14443c084df08410e3e3168a6c85bf0b7c02080c1051609b42ad42df810e29d4537871705be287453680c1112a15bc2b9897315e229ac1728275118218b216fc2df00820304145826d0ab50b7e0438a75071e25a44b982df14da0e44537439384ea21a21c8c7fd14e60cf41f489bd0182095c28f807f15ba2fe46da8903120a1b7418c8b2d09f21374646827a871f0bec53642dd94ea28f416e432b8d4e205a16fc08714ea0cac4b9897513b20a2c16f42e594d6102452042df810e29d416f804101822bc4535827505ca079a036c0c1155e0bfc1e3806c871b0ad416a432b808229b40438a7513b2287444a856f128e06ac53788671b3e15cc19542dd85ba29d21a4c763049d0cae38289db162d0b7644f888085b329d40358075073629ba04fc09f0b310ac619585350a362f5212cc08714ea21d4537871714d602cc2388869082a17fc12c428b94da05d4316427d810e29d438b8a73113e24d451e824d1ad6289c29086e484b329ac4348485060509365ad8ca684770c4c33240cf96a229d204bcd8d1be60e146ca809705ba033c3af87b08457137c21042238f5a2a32043c08714d907a628585688393177437a40878392021c0f48895044615844e64223839207a40d48223018234ea111c0411735086e5c68c5f17ed07a60e4808703d2201448f8cde83d306a42c041c9884e29cc0d4852f010e1ebc4678561039227f44b989751a650726539852f03521b8c69341c18166160a0dbc44b049906661d78304830f31fc22a41839d0e1ee20b9cdfd082d05be29e846e826f18742df40e38ffa2bca06bc9210f2e2892043c04114d629b413a80b301ae157c40789bd010e2ce419682570aa5021e02080d714d609d4059825711ce154c0b9854b0aaa14bc220808681af01045358275016615aa043ca6b04ea02cc0b782bb1512021c10d40978fe62dfa043c183030e11ba032c3bf078229fa026c8f109b5010606b80411ba2013406b8a0300810136026808701ae010404b8a6d008a01942e383ca810f29b404b80d714de010421f8086812f29b402080d7012e24d44458d06812f29ac06b804d0082011449a888b0f2213346e5809714de197c2ba854d058226f407188c90799038e61086690455025e026804101ae222c6e58c6d166215742a686251416183c06b804109a626f43558791009a24d404b82d918da1574445880f170a372c297834904461f345ac86690d9607041bd81c90792138a04bc7a71499013602080d71ba2010406b8a030ede010406b804d111604dc53a89730ae630842a6408789fe2d62026ca6d1486021c26c8a6b009a103a043ca6d148629ac06b8041101e222c49a8b851b96025c02080d7010e222c6b8892107b2203c5628dcb14d624d45c28a6d0d56298453787110eba33ec3c1827507be21a40aa87030b2a1b044f282c107260e4442e85c7150d025e535827d01ee21a4181863d165a0b041c889e5190a06da043c097010e29ac06b804114de2cc438882591116372c4078935170a29b43558791137a2b242698d6f0b0e18944eb82d904460aa43e987cd16b207a414584d707be143c595827319f61b1464940878082035c284880f01ae24d4535823b010d025e29881530082035c4458dcb101e29b43558a6b137a137423b8703012618fa043c0d70082222c5c282750ac22e2a020ca6d090e2f1c2438daf14d60104117827508e229ac13a822f10d21a3c06b804114d6013413a8425072a1122020c4871b5e1a3c2438791080609b406b893514d6227c3fd8b8514e60fe42128041012e0c5c03d8c89022a021c07183d10b8e100422689bd0f161b2c158866909f231143f38864812f29ac24380d70d1e1fec44f8935084a2e142018a7307ee010404b88a119fe099204bca6b07a2066404b87028333054c266859480831a3c3fd848701ae227c49a842514e60fe453584030f2209b41c6890f0f1616a40a984cd02ea26f425a8041031e1bfc0cc8a1f104a0e3a25ac153099a31821c7c6690baa1f94622438d899a12d204bc041012d0e1e535838f070e0e343628b2d1b991ec625d87b08dcb2cb44348b688807121c06b893501ae1c745378a3d08051a3e243871d0d5626f44d38ded0d1e25d461086e514410e565358413072a33aa414ca9718f21f0a400cc7f0671103e297840e890f141453942d994da0b643378487143d1e9672f87a48fef36843f98928896b2cb425a42eb9b1a0baa3d8c94d18f2192c6a784211cfe1ee426f43458f6238441a244db9c1e136a3efcc971ce51f0e615894e8f4b30ac73947879c0238523afcdff12891cc66ff8e14899f2004267400b8016133a234c469099d129640084a48e37002c252470b88d21292325ceb111e51446758851089bf3ac426f45158102192a09ac1350a291b763c38a728db72b7c53a42f982ce0be2351c4c90d450d261a48a748daf224453942fb8d42217a177c2fb05dd062e0b08163031515e6212870a8a7305a42bc43f78a9e0fda045c2f1011509fe29c827e8bc319c43fb42d78e42178215bc2d7056d1a2e4ff8bf08ce311543e1465f884a))))) (q (q (q (ReplayFast.packedGroup 6 0x176c097455387622d2a169c5531a2e15820c1cd4f0f86060a115cda105a5060e2b48183045515d63be8b01078915c63f98b0e8adb1fcc28545419bbe362a0c5c18b141510d65708392852b0d6414a415984a615046cb8434826b056c0ac813487a329d40b183d0830739fc0c1456b9cbe258a2b4ce870c9515966fc875e8ac324bc3af455b8c5e1d7a2aacdf91281154e49789428a4319c43fa451b91d630ca288c8eb1bd1142e6d18de88a13148c4c086068783215c1e0427d84fa29b209bc807026d088e1118a6a81af26ec06b450390ae1ba227fc55f0c2113d60d882fe83fb284453a4019803207f2272cbaf0af1027e1378091013d137e65a86ee83eb1be437e882a813f1024537809304de06c45c8409b94de052c04d809f03e9136600f801b0292239213bc277070911162228a908123024453544d381120aca268c04301f901a6178806910f5131e6f983ad150901a60348c82896b257460544879be62eea241ca750906220a242ca7512ba220a241cb3710fd0b7653a833b05b911d629a8b3e88e319c4671446d9cd6176c4a6833488d729d438b8a1b0cda24ca210cc5d1aaa1082224ca6f0be21d841f044419be60eb4594443f8c2e1adc5aa442192a6274220bc3ad198d10561048b0a881f1474251426d98fe238c582414794de09b40ce814687cf0d1c1f383e2880704f40d288a2880312dc50c43f9994a31ca1efccc518fe1154666846b198a238c6d8407d94e60cf428f807d0ada0c0a195c9bd0656269a1a2cdfb0fe6362a0cdc3450f3e37741d684da8193331419c8ccd08d617846d88d3703360862048c0c90121016602c830287b31c9437643d182ce1ca42e443cd991e10b21e5c07718790f0635d88590f3a2cca1dfc431053a0ba21d7c273104507f6537826f033a007c01084e5157207f21cdc3ad14e6226454f87d0872b2bdc5ab41118222177a1c9ccf91b3611b2158c2b111e10b4e1698de68723276c35089c2871f024c083874d0e9216721c6c9e10d0616721c3c9e10cf10e1620386a283ff26e465c40d18ac605f4068860280a729ac137819d0a76102468f80cd01260f1c02987350daa07fc0a5881c819b29ac13780cd15dd0d2627c8841060903ee73080fa866b396c2ed8390825f39fc09740fb9cd625447368e810a22108407d84de863f28dc28142df9cc21f7a16cc5dd07ad0b564ed895d101e26e42d142b19b4218aa147cad314d50a2e4bd897884d709ac1f0427d8dee0a3c37742638d0627842e187ad0b3909666a58bae841b1e6c13141cf871a0c0a0a9ca75114e13420a7c9b9039d04be3e1847481ef377468a4041808210942218d2714d903161528b9e812f01fc58c408784f62e4a020c087008229d44b48c0314d901ee1928d448083021c53a82df008221d426c8a6f165a1c5c03d8a1d112a2bf436289cd01ed01ee539808714ea010443a8a6f0e2e136459682df14da203c04b80c500420c5c03d83ab01ee28b4106861d067604bc453858d04f619a4657412f937a203c539808714ea21d4537871709b20afc5b58a4f14020db419a84790552055424184f50aca34cc2b88aa1060a135c42a884b0cde1a645c986bf107503165368041101e29cc26c8b2d057e15240438a75018a22a4453827b05f60cec09b8a6b01ee02cc00e86c5054a1a1c3da82b105a9031602084d9165a021c53a82df1ad604bc4b989751a6629ac06280f6825f0bec53640c584ea1b1412c838b0829025e4078a7309b22cb40438a7507ea03140108b1501ee315c0988a2d025e025a062c08714ea203c26c8b2d057e0c7c16a801d018a22a4453827b01ee0bec09b833a825f187419d40f794d602cc27487b4818b021c53a8d6b012e25cc4ba8d33072629aa04bc2b7010e29d443a8a6f0e2e293c16c8335029e0312020c08714ea03dc020809704da22541458d6b0ab504362f28bfa812f010416f808714ea03dc44a8d6b0ae628746d085db1cd6386c63f83691a0a29bc38b8c6d128e2afc4b98e5b1a6629ac6078b6304ea0ce44708cad103634443fb8097010e29d416f80f7112a15cc50e8a6f128e25cc6998a6b0e2e2bf43628abf1ad60a2c66e804114d609d4434830304ae1fe40e58582812f363465f8af517fa10643388a41189e2304743809681ef203c0438a75051629b4020838f04fa09b407b853b02a6131c1c2897312ea0e1c454858d04f60c444de813709ba29ac5968595158e02cc04984e908fa2acc086812f06910e1e020827d04da35ac145855a870b0bec536427d871e0b7c407828b18fe29b40438a75008227641c2895d12e625d413e88a90b1a09ec188813714d602cc13a8869190e079a1c2ca6d05f509f60438a7512ba396c4ba89731bbe36841b48cd914de1d9426780411a0a36342e787f3125218bc53983ad0bb6386c6b58d3317fa29ac607845516c619c447087f5189e34441c28bf11bce250c663882914d609d453983ad101e176c73580871c36331c63c8d4f1cfe144421084df0f721e047438b2f093a397c62e8dfb1be60e1c13e438f8516021c53a8041071e06ac38b8b8118810e3e407828b14da021c53a8041071e22a4453827b072a0e6c19d813714d602cc5a4439b94e60104145808714ea0e3c45488a7072a0fdc4078a6d137a09ec26e8b2d0736021c53a8a6d13de0bea1cdccb3110e095c55285cd0a3e) (q (ReplayFast.packedGroup 6 0x14cc2af8377123e14041ac835b175e31041378a6b100a2312005c2411be6341401f8ddd14e6363470d8041192229bc66c87650016173c16e8a75112a1c5c1218e6b0bb603cc25a89cd1cb62ff45358c0f041a168c4b08b63112611c46888d370fae04242ad8a97030631e43988dfb11c6154c6f885891901054e1d78a6a81e700fc53982dd14de29d438b82431aae14f444a8a1d128e110c48f80410ff6197c20e863f122e29ac20c815316361fc407982bf0d4e2dcc265885919da11fc0aa86e909d20a2a079ce5b1c3600fc6ee82411be636346828041192229bc3b28cd90016173c16e8a750b46206c68887d714e61fec31f8c0f14d62d8c38b8bfd01e634dc084855b152e225450e87f11636247c48b84191b76197c3f982431cd6355c5178a371b422c8c6c58dfb0f0e31e46a7846d18ba344c70383b711e2240447186d11be2320419480e30bba34f431c87451bca2d02145c2730c622f9402182b282a729d4539891f0e02054c4b381f105150b7616e8a6d0b110b7601f8a73125a32a44028a6f0e2e225450e891f13b629b44de8c0101c62a4c4fc84d707c22b6c0fb8a390b5a0992120c03f14e601c20deca6d0b5e1bec53e8104819f36a42c3403f807e14140678a6d19fe20144508264836f02dc61f8a6a819f033c536858882e7314415940cf8a0a033c5368068819f033c22b8a6a819f00fc282889f14de29b438b8a3d137a1a844fb80cf0e721cf439f83e10d9617dc2d682dc820b1a8c53640f3841a3244198847080e324d43fd891f1116245a01fc03f14ea03cc6b18a6c807f00fc03880f3100a299453640f381e6162453640f38082324401f8105036e1e6c4ed87f31b4203cc6028cdb1cd60eb46f98d8d1c3629b463f8835137a01a416a8c010ca205cc3468b3d0d6229ac6078e5b12e623fc3088af516c601c45fe855505fa2a5c5918b0f098e31e46a7846d18ba37ec6c5850b1bbe1b4444a8d9d1a0a1eea0dbc02d007d03ce079858914d903ce01f80f3020a276c0db87a300ae29b20dbc03f020a115c535806914d9041653a843907f900fe01f858914d900fe01f85051ac629b201fc9db14de03cc01f87a30a0a29b402bca4700ae300201fc1b7008229bc66c803f1a0a04145b18da11b1a168c40d8d1115ea27dc0de8c0f1cb6386c1d68df30fe636846c68c910eca002c2e789290aaa2a5c7358a6d18fe19a441a8d3716462c3c2638c791a9e11b462e8dfb0a16264436841bd8a0a01a453641b794de276c0db895d17a61adc4fb846a836f27dc53a4105807e1fcc6d08d8d00823244537876519b2002c68285cf125203cc7358805075a37cc70d8a6b181a05341cd88931a222bd42aa8105136e29bc4028a6b0f5a35640db895d1a6227dc0a941b793ee29d2082ce5b0a0a176c54b863f00d225346ef8c811a2a1a34263863d18f234dc6a78b231b1637ec62e89f7066903ce0d5871714ea0d0427f403f807e20142828c9514d900fe53780f30e221e8c01f850514da291c69380578c46189419d403f81e629bc38887a30a0a0414282822f00ae00fc44a8ae4820b06dc0828a6c836f29ac0958a6d0a7a291c311862506761abc453873281e714140798d6314d903ce0798a6d0b1103ce28280f3036e104c0598b631a0a010402b81bd0a0a29b403441bd981e04ac72d8e1b075a36346488a6f0eca336400585cf073605344498d110fae37cc38b853d1aae377c4578a971cd629b463f8669106a34dc08484c718f2353c2368c5d1bf6154c5fe8df08257109415f84cb0a920fdc20980b309a61a9c3f58117008611ec07e826702562b0a0ddcc791bf6353c62e846c825703c45b7832e80af132c6478425068214bc02b855f15ae0acc045842c81e706dc4028a6f136e19b407984b50e2e257450d81bd057e0904443812b02a6181c69840f394ea0d040db88050a5e06ec0798513118504ae26584130166157c3bf843915ae04ac04583cc837729d42978341057e231c5d684130166132c2af84390f7e13ec1b381bb0696022c5368b1d0d4216c20dec66d087d06de5358505036d01a634f880500d106de4028a6d0d3e01a65168264807f1434213852f06820afc2af877f0996323c2838ced085a06f42058069017a312401f81b688e311c45ba8d8489a7109420982bf099633b42698ae28da70fc456146c1975e091a35fca6b127a3782353c4cb0fd91a8e2d786d289e3247c278469994de1eb459346898ff61a22347c7ad168115d635089d50ae915de34f87130ff6247c2bb878f0d0e1f346f74687943a179c16b8dea8847115c53543af954e0ebc5f2432f865e108a342c98314d917ee3ce85fa8cf337cc1d68d868ce332445368c7f106a1a346c84669829a32445368c7f106a36a46c2465f816602dc70c8a6a8c97331c4bb878683cb0794294462f981a31fc6d4862e8c7f22545bd463d981a0ce45b2462f91c63642121ca75112a090a315c8c5122e237420c8be48c2f0aa455a46118fae238c59e460f975e190a303ca7502c21c84499412f8f4a04ba2ffcda119ee15a22f8cd8b0fe517864e980868b93238c2c341118e46044418045bf8e6e1c6a2d1c18711ed0e6e68688f685633174689839b0561161e570858193f6334c4f14541950a105c40f85408ad7336c5378685099d024613780908ad31fcc2aa45619b42363c2b8412f8ad6) (ReplayFast.packedGroup 6 0x277c514820f01c224143cb8a171376235a031ca6d0c5a002c537806f00c500fe08a803e80c7014c537887d14da014c5378a7500c629ac4de8a7313b61ac43438dbc80c714ec02089db0d42002c06083e9067a2fa469a8b6d14d6101c68e80910582190c21283f704aa2eac5888a7914fe03c4629813503be018a047ca751026203410b405394da014c31640578f4630845104053801605f40bd84a7095a128404d835d00a614bc51f8a990576113a029c04113b629b4350805314de270c38b8057011d026e02089db14da1a8453a805314de270c38b8057011f26f4537800b0eda01044ed86a103ae30043588973011e030440784ad0d420fa42cb8d4b007210645478baf14d61bac424823a811f29cc04d8a1d01a6247c44a840903e6240415d839f011e2eba02bca6f0942129c005804102e629ac6708d1d0f5a0c141608bcf14ae05540b74053937a05ec0be89db0016030460086b112e6015c539822d15e2014a0ebc71703ad08b63fe8a5914e6247c30242178e3e1d1a0fcc481177d06f60de8cc283e729cc50e87170ec2240456d8b4f07c1073e43981ce83df171c2e18aed14d5075e51e8449115906ce4c78258836312dc153841f0af505ce1f582e3007104966828d3703e619a2070ca6b0b861eb453a87170ec21afc2f78b45045a242c32382c5063e193c3e440d3923e1fec4cb409b94e6247c44a8a1d0ff629ac3d685c30e261a3c49e81370aee376c54884f90df617541eb82c90b49024634e8a6b169a187c408880b0e3101ee17684aa80d7024c20480c10a32158c0be8039176e06cc46580e11729015e03582588073158c3b689de806f06f4536869f0b8624d444f87fb16b60c042fa82d70a2a15f41da824104c2049a005ca6d05c2358c536800b05c200dc3c889930c461894132400b80720b8401b8a6d178e002c4ed807b112a1c74488878300ad01ee5378531036a29ac0598a7307ea14343d7834103f208c40738b6880730b8401b8a6d178e29ac53780390f7a01ec2b98c7d12e636ca03dc00b05c200dc5368bc714d602cc537803903ae01ec04884431a4d024601b8a6d05c22f1c535800b007229bc0488a7280f729ac3de807b14e614ec0b9407b89960b6c21284b7054e01ec0924039806e29b44ed880f15d629bc01b821705c229b44078bc714d609bc059803914e622542b98c7d12e630840698419186e347c644803f093a128443e403985c20b54212800b096e29bc01b82170a76203c4ed8bc714d609bc05983f5054e06c40f7809b006a23f418785c710e600e443041ef94de085c0358bd109e900de01b82e11ac629b20e6c99512ea25cc35087ad0e26062c19985bd0d8e1bb20cccb430331062e38986ae8263194c295403794da00dc40789db11b500de1708131112a00dc00582db039a157c0f784e5052a00dc0e6800b05b607bc194818a852b2eb44e68a6a8317002c0e680370262157c17082db03de1394189818b005a29ba0f7c359053a0ae2098c00b039a00dc539829b0abe13941a7836e806f0b8415b8895039a002c01b897312ea34cc5358295065100de0e6800b006e0a54194403794da010440782e1197226d415b832505aa1a8400584b7143a276c0e684390abe29ac6708d1d1bea24f42e182c1069614bc0f782e1056e2254098880f0b8624f406b86a11b76276c0e6855f001609cc3d686290f4218cc5378615006d07be2ce81ef02aa179c3ad846f0eb2128415481a9086e23a2192c2e114da0b5400584b7064a22540e6843907ea14341538d4706ae11fc19a897312ea34cc53584e90a550cd64ed8c00856f29cc4fb81cc84b722bc0848a97150a096a021c6a114d6104c0168425057e29bc38b8afd0fe22dc43538ced02aa11fc0a98303008509366168334839b29b42c48a6d056e035c40782e1112a36ec2b98a1d0016010412686a113b60d6c170800b049a29b416a81cd14d50d6e1ad89731332370c49d83670e2e1f6c6ab85dd0e8a170418085e5131220b453d436794d6115c537435b85c2225450e8a6b128e115c53742b793b2002a126c2e1049a22544e6425b98f2060a126c9d90015060e73585db030505ce21284cb02e6305c20c8dc281230adc0488ab304de01ac15b80930e1e0bfa0fdc97312ea268412641cd884a12dc5e88bcb030a1e140e6813f05ce339a0f9c45719b107a64c786c0809f24f42e18db717421f845ad804e836329bc137806b012606c4276418580ee096a075c7fb0c7d013e2a1838703d900de0da8c4102f614c40f4842510c2217416082cd17561c940c2847303f607cc237847d0e06132401b811f06962ebc223804f14a630bc075434b86b20a7467e434583ea22aa197c9db0c150ca62af8d2111ce2eba122ca6d18fe09120f4c3fb097a152c0f442fd937a1a1417e4325901e197a170c2e114d90bf62788a7280bb170c3324043806e0c94021811700ba18c436f42e1925a162216ecdf31bba1cc41a2429585c20a52120ca6d0cde19aa092c53b02e500fe38184250a4a389c092400b807e002c1208a6d14e6225448f841d0c461894132428b97b20f5a121c1550a490906496858914d903ce42c85028017090401f8a7301e629d444a800b123e1fec462845714d50906536880511b6276a079c0f30b1229b2079c03f14e6002c079800b007e29cc3fd863f08ae29aa079c42f036a))) (q (ReplayFast.packedGroup 6 0xacc139811709a104ae5348007198a0da41b28c0f06722bec25284c514d62d8c12987671bba176c72d8df31cd636845f8855b152e25346c7822b1bf604ac16e824c825733146f982b0824b29a40038cc506d20d94607833915f612942628a6b16c6094c3b384251cb639ac29e81550cee1d343a18b7303b2336467885ff17e2193454b8a85045606ea044ca3b14d2001c6628c7f06d20d94607833915f612940bc84c50a7a28f4535812b0fee36841d68a6d106a276c1c88c91018e00bc44a8e5b101e386c0598b631be636343f98cbf123e0bec57a841903be34fc2aa838f1a0a04945fe8a9719b209b42518159076615842b684c708820222017ce5b1c3629a40038cc518fe0da41b28c0f06722bec5358b63094a29b46f98e6b14e6377c4ec83ad025636340178da10fe623fc6488179125220d468a88af098e2ff454b8c7904a6353c591846d1b1619e2088cd3d184230d408840ef892612442ca40a381460742031c11b07e203ba017ca6904ae109436284d909d229cc0598985089a14ac1f8807f135a13343f5807704ea147c1fb85cd0ff600bc659821700c60bfc5f583ab032a2372031c4cd0fd609d453480b30a3e0fdc212817504ae160c1b081e717d62a24214829f032629e424a845d037e018a10bca73006626f42a88371106d00be534821100ee09d405982570a5626145b5802f199e30c2108cd2d14d1083e0ce877083fb30345358cc50b0e34dc19880af913202ba0f9c8990fb2362427c85af0df6175a0f2c1a51ab9077e44c87d91521075e68986791bed07361798c3a80bb1db40be832d14d2030412b8b1f175e2abc18980730e1a0384108860d14d619f402e41cb85ea0bcc55789ab078e01cc2a341c580f226b20dec3db0d3a0b620dac03d060505e66628aff06ca053457d8c9114da31fc41a8da9086904e619e83e900fe158c060825700ee102451889ab087a05ec0d2813916322c7201ec2f502f200f20d6c45514be001c6624097899e12943b28cc506c901f6539809700f9062e03c811501d1062666a840082df02d41f480e8826b29ac5b18c0f000e0f7a086c2b50d8a11fc14540df8dd205545b980de81e3335c2d040e184e61e8c1aa40df90c606b437440d78182197a063c9f905f629b204fc4c904fd026e64882448123378c257408f81b6040c6294075898e01d2044c679025d0216210867880eb2c8c16e406b8d9a22840f2406384ce0a2202fca6b17ca02241338b828017363c2a983271b15001e00580070ac618b4536405796b6088a029c9bd14d9010e18c829115f2171c04a8ae880830fac17189de806f257445f4007808229b400386a1156e26f401b8bef0632002c06089db0d1e2d043fe82ab04e609242e38a6b13b6002c06089a9094e12b420480fd018e1db404284e8806f00dc537805f001500de537804114da001c350800b006e27542ba85a70efa09cc2e380de806f29bc0208a6d000e1bdc350800b018200dc0da840d156e25241258a6b04e608f201bca6d14de010c316800b0182001c020840d14da1a8455b86430a761bdc0168425095a05f4250803700d6276c5358b770d22092c0aa8ac7156500de53680070dee018c2d686730f2a1e5c4478a1d006e3324047871f0cce07f443f86d7146a23344688b08808701045368a6f000e1bdc350800b018229cc5f48a6b13b62ddc6858c9a806f001c53686a1156e002c06086f700c611344c283e909c601d42068643137a0c644ed862d16ee0d54256817d02f6129c5d781ab068e000414b86b109d200dc535400794da001c0218d63084e32da021cd6314e9001e0058c6514da18b40208a6d00a629d404d87170ade25cc06b8007012222542b98d570a7a110c04f8057123e287440289bd057e002c20286a101821fc45b986a702aa010c0a9830d037a1c0c15481f301160ba43b68aa281af1a7c0c5409f80161f74316409b94da001c0058a730fba18b2048c053000e29b4005809f14e600b453a8895143a251c38b887f0016101402086a10e921d3404881cd15aa29ac41186b281231a845404053800e29b40058a6f0a7626f404d8053013e29cc50e8091112a0d4c0704091800e29bc04d800b013e014c06b809081c32d7448088fb12d5035e5398a1d14da26f444a869f123e15cc343896b005a0b4469385e50675027e0378be08137017c005405394de001c005806f17c2014a048ca6f057e027c535406394da26f422d405394da29cc50e82fc800f29b400380630352014a031ca6d000e018c5368007101e014c2178c9511f1018e031800b101e0d4c048852f0a0102464ed86a112d22692031c9db0d42203c53a89691349014e6b18a74800f001c632800a800f29b43168a6d00c629d4029800b000e0bcc17a89bd0e2e276c350800b0d6217444b980571545001e53a8063001603040488a6b0812165c5398a1d0e2e225443f8a3714da0b5421280410d42276c4e180530fb620542b780d70ae625cc4cc8057123e026c0c487610bce08e45908257038a32c415488f504ba07d412481cb000e117c2d98c5b0641026e539891f14ea2874536896b06920b442d6810c812329d4031871714da01043d6809114e6287440a889510fe1f6c51b8a730d42170c4e7823d13b62f8c6708d2301ae0d7c2f383448123010435085c30f5a273c53a89db00160fa419e893d101e) (q (ReplayFast.packedGroup 6 0x37c0a3408984ae29cc021808883df01cc40141e9898e0b7207bc7f31b4236346f98af50aaa15941d680f6838b1f6c53741c1888625a43818e28837b08a413541bb83b6074429181ab10fd06de1418225044e0a120dace5b14ea1e944b4846c830b06a40c28a74833320d45364195816606da0c2c1ab033a06142414193941a29d20c8ca75035606743a08185805e29ba0acc89f14e903160628a7282a703740b84139923e1fec48b4137896e3492092c02f024904c6393802f10fd04ae12b81c0824b16ac43f411194de19dc3498750821b0cb434e8246809f198402740fd96b603f2085ca550ed103f64ed828e81e729bc33b82090ead03c644a89cc81bf001c12b807f1af200bc09f851f172e028404181ab01be110c4b488050b2a279446d8a6c81bf220c1958a6c819f29ac2fc81310c8d020e04c808303a1031e04180a30132147c0e840a3800e29a204ec09d014502265578b96810f2abc60382fe80fb02cc0f4405f8672324441a80ce80bb02cc679402f94da00bc316405786ca2bec4718d1a809b008c00f81911c05010e539829f0835010621284d90d8a06d2017ca3b084a29a402680c10ac6203c0178a6d04ae14f4021861b00821a84536404180820bb43ee857916e600b45bc8a7302aa26fc44a8897123e017c09b861916b60cec03e4041947629a412b804d0182158c017853d084a010c30d880f14da010431d84d9137a04dc02b802f1476013431d805d02aa136453480070e2a095c06085630a7a1094021861b163e25d4331814100be29cc03f8d4b172e28cc01e8aae80af1634034891f010e2bc2020c02f127a01045368a37145e08f43478bcf0b86338437e867d0e96015c3238973033226ec2e8408792e601f64d88539058e211c41f40698182095c53983e900f9017e536816712ea05ac04389cb163e12e44de802f127a203c0638a37112a247c68789470bde285411f860c80bb28ec026827714d2097c212802f14da2c7c29e8c2915b2047c160805d00be25d425c405f947629a4026825f084a2b6413b811f0a7a1334563802f008629b402f863b137a29a40608563101e22546bd891f1a1e2a8c18b803d11c9017e3098a7280bb184c53988c915e10136017806914d9010e0ba832d0942276c3d68c7702aa2dcc244846e808300bc536806914d228f4536802f0a7a04e453988970d3e1864132402f94d600bc212804114d2097c0174041824a14f451e8a3b14d229ac01781391bba29cc0598563101e10240038cc518fe0da41b28c0f06722bec2528a6d04ae37cc0268089192205e41c889db106a1a846d484c5071e2b8466c809b0082132c25f849109421fdc44a824916821f4416a88af1cb6010c535840901660c5c553805f0b8e0b045b340438fe6010c02e8a6904ae0fac20f405d9a2a247c54281df097634240884043947629a451e8a6d14d600bc29e813914e60b54350880f146e28bc18187031432043435682a90df21bf44de8777107e376450a810a808329b429e8a3b147a00bc02680890d42276c1c88a6914d602cc407840901be29ac29e8a3b147a00bc026808914da102453480b313b60e3c3508b1f022e03cc020853d00861bdc31885c70e8901065368a69005e158c5358a3d01e601044de853d0d42276c09c8a73101e03c444a891f1a7a1ac42e889eb12e60c345678adb0552073402e40f194da28ec534802f0ac629ac51e80f3008226f408b853d009a022420480b313b60e3c350813914e6203c12b8a37145e092406580f114d610242b18a69016611f423d80fd02aa2b1c201825103960dd207ec47b08fa158c5358409016616742e380fd04ce2b0c1ba831b05e606f455140f188ee11e40aa82bb0bf61bc42ce8aa30dfa17040f78d750eee272404a89f513d6343c2f180f081bf04ac18b8be5154e09cc13385c716821d142ce80df060a1bfc0aa88790b2a139c1f683b9158504ae29e8a3b06060ad423f8478824b09e41c2411194da26f472d8da10d42276c6ee8a73018e28f46f98a3b1cd636345918d8b1bf637546a7846d09b623c435885d10da225cc6a481111a0903ce5358a3b14d2045c536853d147a00bc02680890d42276c09c8a730812158c0598257146e28bc3b683510492032c1e38aa3155e09445ff81550866171c087838908f229e418d81bc811329ac2048a690166095c266827505ca0844665886901fa06946d68906809b28ec26c8a6d05aa28f46f983190a7a28ec5348a6b005e04e45398a6d072207646ee8d2b000e303c0bc8a9f198a31fc19c88e3192236a457084090166276c1c78cd9013634245f88a8506d20d9457d84a5098a1fdc4578e5b097636840638e6b009a29a409f8481011214f451e8a6914d600bc09c891f14e5022629e8a3d14d600bc09c8a73112a007c00d856304ae12dc1f582e308022b440b984af0552148c28b86e71bc631a2026cd8d0fe626f417d86b1164625cc6c581111bf634146ea8d491a9e1b44026846c805f29b416a880f147629a453580b304ae031c51e853d084a00bc44a808909b21b1413a84e90c56071446e40898a7a28ec51e80c7005e22542128e1b14d229ac0598c0f18fe29b40038df3192205e41c889db106a1a840798a6914d602cc04484b717a22e8c0c240f39bba32fc48f82fb083234fc1c78d0517fa336414081250256132c695815301e6) (ReplayFast.packedGroup 6 0x1ca401c8a6b16b6001c12b81ab196200045d7807317b605f40bd80b70ac62e6c196835504e629cc212806d00ca29b45a080d31abe019a04fc33b128d019e08f8d24807301245378c6514ea00640d58cb100ce00640d58cb102e600640d58cb1093612b421280b704ae0d5413c826700ca241453689bd08a20aa455a83ed0071019e2d58001175e01cc4014065809229bc6328019035632c4100890b121a24145368065009229bc6328019035632c40bd817d04ae001c1a38b9708b22afc20d406594e602a430e8a7102e629aa024c0b70092187c00c81ab04ae0d54139886714da158c08682010c3a1c34081800106020a1c5e7404994d6115c00c8625040229b413287b2803329b40328a6f025a00640d180cd0c3a0122032c0650a7a00bc53a855d06a610bc1bd4019825a1c3405b81a300320f741a881890c4a29b40244019803201bc21289f3034629d4096870d016e29b4081862504c9012653a82648033242c1548019000e095c0ce829908a602fc6a9401985521c3405b81030c3e29ac00c8007025a1c3405b81a300920f740c4862501b501262b181a304be04b4386806f00ca14f448480b70312187c3128a6b0812024c5188067024e027c1608049126e02c2093c53d05fe0684419813d024e050c5ff815103c21882081c5630311006600c890d120a29b441e80651216024c20485230a7a147c53982390cb613e4469817f06321ae41de8c2481b729b453a82648093171c0248b52813f29ac049840919420e8c3c684251a022eac04f815d174d019e53a853d02fa0bfc419812700ce1b5406d81030c8a11ca0c4c2570c1d04b631186190845049e0cf848e823f02dc12b8bb280a302dc5ad81c314d5006608f8a73054e047c53980b707d60144535806518ca29d40178a6f08ae070c31286231216049c0288a6b00ca319453a802f0031049e2008965110a208208fc05114d601946328a75005e29bc22b86250c46242c4c3825704be047c05b83eb00a229ac0328c6514ea00bc53784570386109429e8dd30c4e049c0c4811b023216dc28b82a317be07e4181411f816e0fac0288a6b00ca319453a802f14de115c0e186250c461094485890500fe01e454d8a73130e049c108840080a310940328c6514ea00bc53783eb121602dc30f86190c3a001c12b85631936190c138817d02f6047c30f80b700ca319453a802f14de095c2b1864302f605f464d8271033a294c003842507d60b8c03f852b040e0d1c1f38bb5025a12cc28f8cf500a2277448a411f94e6261c25b825f03da01cc17f829d156a120408f41ed833a2ed410281da823f11fc08f821a8387045c60441b192a613820c5c2a91176279a0adca6d106a31fc1b4865119221a342c341378812165a093c61f14d602dc1f58dd301cd019648580650c461894632810598e229d2032c56300ca0bd417984ad154501966328a751216220c4ba897316b629ac22b8a6f032e120c4cc899b0886268c12b890d120a02dc536806519620d540708bbd04ce09e457b810507d60fa41f6861703d904166328a751216220c4ba897316b629ac0328039196101966328a751216220c4ba897316b629ac22b8a6f032e120c4cc899b088621fc29189a30ac6095c4868905016e29b4105818b024e02dc6328a751216220c4ba897316b629ac12b820b0316120c12f899b088621fc29189a30ac624341548b2b04422ef4258860304ce09e4082807f189622ec1b6806509d104164858c65090602dc12b887f0a46220c2218a7512e625d41058b5b14d6062c1548221096e266c2b18457032e24344d18bbd0c0609e413384b104be24140828a6b04ae062c0d2815b07fe046c417853706ea070c284870300660f1a093c1b101ce20dc0f6844d024e0c646238b8d038613a4124847f1762118a073c0e70ff204da0d8c18b00fe06c410b42218af611740e18b188417069c6328a751216220c4ba897316b629ac0cb84570906097c4cc899b088621fc29189a30ac6095c4868905121202dc53683eb07d20f241e183e5020a2ec45d782331a320abc2748ba906d602542e383e105260af415481ec820b29cc537897512e62d6c53589691332266c2218523016e29b4301824904ce2b0c57b820b092207b43e98509028204145c48394841729cc2578463156a2f7c0df82a91a1e149c10583ba83db25cc4ba8451106e0cec0f881f7116e07ac1f0415f94d6170c49e8c5510ba0b340f6415d82be057413440bf8a46307201ec0bf0079085e09388368423148c7054209981e20020a7c80f13a6053a0a3c17514da22a4453889514e601fc65983e90ac6051c5d284b109b235942f0414781460bd404440df94d602cc43440c7818e26dc407895d114e22a469840c7912a29cc03f8257014632cc0f280df112a32cc09087fb04ae028c539807f0a3e07445cb81a7033a06ac67281e51152229c0638895196604843fd8a730146095c5cb807f1152229c154829f155e082453689bd028e09ec5c988531831082618887fb04ae014c19d8c1910a626ba063cbf500b6031c536820911520c44045833b0655082661e832b137a09ec221833b135211742d68853168d037e05980b7088e29ac14f8d2913cd031e12b80a300fe079428f82210606037c063809d09aa323c26c8e0d04e62e620a3c89514e60cec28f831103a6323c55740df94d2)))) (q (q (ReplayFast.packedGroup 6 0x29a412b86ab02de06840328a72834329cc4ed862701da113441c8657109e2114428810104fa30542224167845e30d40ae80e713b630040dc800714d2162412b8153084a203c0a881b31a0629cc0db896d133a26b458c851f09d21c0c48a808301dd049e5348589186a054c407803909b2054453981c102ce0684073812714d606dc2748c4a838330d40ae40bf817e05720dbca7313da03120d4c80f13b62d3203ec25700f900fe08b803e8173008400e81c114e9005605c801511a906460d481b6813f027c53440c983520642051c0a3019107f610d8a68829f25540a74187830e07f205dc33d0175082e6338aac810f001c0434207800e281202ec25700b90656060819514e9072601781c882df05bc53441cd86a207320f2c00703c908162a084c68277069409d4203805e1cca100c1a70a8d002e005822a812f025c2b541fb981e03e460641f9800e33143cd836483eb00642a641ed98fe017a0f0cbaf1961001e0038a6880cb019453a406180c229d2063c0c714e9072e44a8a74826304c453a4125824a29d2078c0f114e907261fc8a74805f00bc53a40eb81d629d20e1c1fb14e900de01b8a7483730b5453a41b7982229d20d9cd3f14e9068e6b18a74834328b453a419f988629d20c4c2f914e905ee27b8a7482e7225c53a4041808224b20b8c7e914e905ae6378a7482bb099453a415787b629d20a9c95914e905466548a74828f164c53a41438cb229d2099cc9d14e904b65cc8a74824f1f8c53a411f8b8a29d2086c5a914e9042e2d58a74820f25cc53a4103914e29d2080ca0f14e9039e4548a7481b7285453a40d38e5229d2066c72b14e902fe3978a74816b225453a40ab92ae29d2053c95d14e9024e5098a7480d725d453a4065942a26ec3c9888880c3290c030861f112d0186053819d00c222541178a69000e29ac137806b12fe16dc68f820309d201942b18a09016a1db421882ac80cb01ac48f8895083a010444a8101142a283c053819d14d2001c2db820314d6024c03289e101561a74137822f0f06189431185290a7e304c2fe83d70dd21bf448d85dd0b8e1aec6dd8d5b0c82210c002811d03ea2292055c0a714d629a411782570e2a28ac049806513c21a740538895045e01041ed891f00d60f4c3fd841d07aa04046ce8dbb0f06041c507867f0391029e0208d6114dd01ae1e980a680c302fc40c80610f122e3a030c04114d2018453580bf103222546dd822f04ae040450a806b02d605a40b2896f0db61f1c4418a6f116609bc20e82c3161a1e2c3c185c70c1212a4515406b817e16dc030822f10320104035889514d629a400382571b3a2e3c4bf83150d4a25c41e887830322220c537853d063a1acc6c181550c0202ac26082ff0282308a05fc06114d608bc40c804114d2095c17982e305ea2abc38483d30d3a029c05f83d30ac629a40b1816106f229bc38681b8817f02d4537858f005e1a0c36d81f701c2104452283d70b22084c3618b24816b158c38681b8814f1e246a8406187a61ffc2e580b505da0f4c40c8a69017e206470e804110ee25c44b7806114d2001c12b82f305ea1ffc36d889d14ce029a05fca6f0e2a159c34e89e10f52170c085889500c213ac1e28a07193102d640c8e1c814f0c4c2f98515010d027e12b807301720392020c04114da20144de85e881131a84536406d89622452020c1a90abe01043d78a7280cf29bc33b86c880cb1eac2a2404994d6170c3d68d590b3a19f46a64041900a29a40208a6b18ca06a42af8a6d0a1e13cc1ac8329171e18943118264808b3354073404198ca03c201ec01f00360a74200403980721c5453740398e2a1ecc00c8039127a00f419e8c6f14e500e663287b3005e00645368a6b016a065c204827505ca1c9c43482570ac605d466581a5034e072c2cb8a73112a1d0443f84f71aca203c4df84b7138e327448f80390f6629ac00c8c9d1276247c50a8a0f14da065c0228727016a0b9413a802f06a20f1c618817116c204742268923106e20e404a838b116222e4427879905ee213446e88bd0cf60b2a01cc9df007234f42ef806500020ab418184d90092389201ec93d02ea006412b80c10ac6186c033803d001a23542e18a48807b1ecc0518019007a0bd44d5813d18de022201ec0670ac60304051825704be1ecc00c8c6f14e6106c1f4807f0a3e165c1528b1506e6021c20383a907020dfc1be803d00820c0c09f8bdb010602840268399028e3042033c7b30032010c4078c9c80cb29ac0a98c3080931aa42d6884f107100e653580b505ca102418c803901ba13a4156817080732a5404a8acd04e621a461882ad0605006600c81ab009229bc01c872714ea157445a4039803208040d58a6d18ca32c453a8039036629ac30e826480730124537801918ca29d439480b70356095c1aa82730ac62e6c658817d065a001c100890b121a29b4539803914d618745ad8001175e01cc0ed80650a521f2c34184eb0eda105452588d480cb00640248a6f18ca29d401c8a6b0c3a0804485809f18ca00640248a6f14ea1ca401c8a6b16b629cc29189f10742001c12b8019035632c40248a6f18ca29d4394803914d62d6c0008baf00e62f6c0be80b70ac62e6c1aa8273084a1db446a809502f601b40ed80a704be0b0403287730b4205544c581b702ae14d40994065809229bc00c8c6514ea) (q (ReplayFast.packedGroup 6 0x95c5cb812300fe079453680e7020629bc154829f088e2abc58c8033124e26146df84e910d6303428e88d91a9205bc368867900b504be5cf8d290c3a03ee073815c80b7121c16f812f01f6053c72d405594d2001c05a8a7304ae2e5c0d5821702421fec03f851f03a20794537802f062e2c5402d8bc911be015449382a9053e36fc2238aaf09f20c4432a81d70cea313209ac135039629ca09ac069016a29a410b810301ce242c5368039026a29a403f83e90182095c28f813f0db904d65348a630ac601fc1f48a6f186a0c0428f820713be0cbc53540c385d619e203ac0a703fd0196534816302c21a5400c8a6d0b82288a028ca6904ae01fc03b829f010d010e0b2816102c616f43328a6c806f10642048916801729a40b181610d2a29bc017800b036606dc11c803714e6040406d891f018629b434f85ad137a2024540899b0b8230d4437886d0032245c20c893b0d760bdc2ee879d0eae1bb40aa8079099a29042924037836e06cc118806914d20c4400f807f00ca0294291844314da26641fb869f14d602cc10082ff053e10a45fa84a9093212b4228860308ca1b4c0c5400b94d20c4466c801f000e331412b81991a0a085c0ac80b51be629cc6ef8069075a01fc01b8e5b14da01940118d8d0d3e29ac6078b63040208f457f82ff1b420d9404b8043186a1fcc2e78c7f1c362ff44948d41026a06b429088af0726002c3458075152e110433c81b505f5002e534861d02ca058c5fe8209003e34140cc8007198a161c6c88a6b16c6303c05a8ddf14e605bc0058d8d1a920fd40d08051104d00de4ed8036847f29bc01783170486084a0d8c50b036211046ee423d83ca0f2a02ccbdb00b101e603c8a68803f29b400f82fa834329a405a8d2f034108ee010801d054610020d0c217016a0a82020cb0f0341008e020802280c30104030406b808201aa11cc04118cd041e0208106803f010400f41a38082068a0aec04102b9031e02080c6839701040e54131808204c20dac041036906560208194824b0104092420b8082082a078c04101e104160208104839301040e4402f808200ba119c04104b503ae02080ea838701040e141838082060a01bc041006d04be020812e8463010424140fb808203ea117c04108d908b60208484845701043aa42038082080a0bdc04102f505ce020817282d701040b540a9808202a2114c0411871089e0208aca82a301040a841478082051a0a1c041028508960208abe844301044a34133808204ca10dc041192a29d210bc0411acd04b6020812c842301044d14205808221fa0f6c0410e81075e02085ea823f010408f410d80820432085c0410215040e0208102838b01044c64101808204020acc04102b1039e02080e681b7010406d40d38082034a0e0c0410b09033602080cc816b010405a41938082064a055c0410155029e02080a68127010404941bb808231ea0dcc0410a5906de02088828367010443f41a9835606743a741a185a602420cfccbb14d10216288808481b31afc1ce40b99b4236343f98b230171010602080d883133314471840e82e3192c20b8a7282df0f7c59185f0815f3364662862f015d059e0f68a6c82af33645378c9111261edc3838d1a806b0fac01a80e4815f30345358d49015e09b20a9c44d12f9052e5fe826c827b37cc4768a84824f04241cb40e99a9202fa06fc55b1a2e0e5a06cca6d0b1102fe6f986d10ada37ec0eb40859bf6021205ccb0f040902466ef8a73075a0e5a03cca6b04ea037a034ca6d0b11019612b81e4803f041c035801e80b7016c0e8401f9842007a022cd090332364201fc9a9166a38146d240239ace0484534401f94da29a43558589186a049c0ae831301ce007c49e819f179a328c539856300d204ec49387dd13561af40d4401f845e30d4093815d14d202fc12b89bd14d6059c022816f003e01142c48a6914d6059c12f822f186a049c0ae80e7017e054c4de85230a3e145c43f8a73005e247c53780651bc600fa00fc045003e008c2c48a6914d6059c12f822f186a057418981b904ae054c21289bd101e045c08c8115023613a43818a33056a05ac48f8157017224c449d8a191a4a118c1548299028204f4177883713560bfc27e84e302fa0c8c1e78090808b007c011858914d6059c61a812702ba039c668822f0372276c53480bf04ae054c21286ab101e01e44ce807f031224645398095126224ec0ab81a1022e046408d80d909d21c0c15a80b914320aa460e81010a460114231814105de13f205cc4250922152423a84788047049c35589db02aa2aac61a815d01ce06e40038a690b1202fc12b8425137a203c09f814b013229bc01781710f4604c40dd83d7072a148c4ce86c30ff20b3a00fc58914d229ac0b3825f186a049c0ae80e719a208bc4ed8c01037202fc0a984250d56203c00f8079133a01fc0c4891914e60254498893b02ae068408b8119023602e43818525027e03bc25f84c91562118a00fc589000e29a4535816704be08bc61a812702ba276c60081b9017e095c4de8153101e06cc12f80e7084a0c6400d801f004604fc24085250bb203bc6f18a190b32118c1548a730a461cb407441b3817205ba0d0ca691752043c13985c70dda31640e285dc82df26b403240b994d2045c08c84e9022a046c29280b90a4e2f7a032c80f01ce246449d8a6b0d36) (ReplayFast.packedGroup 6 0x174c3ea800d14de00bc2bf87d30552032c008801d13b600c4566842b062e08fc2488a18806329a40598a6f012a043c08985f30bde170c13a8a6307b100ae5348a6f001a004400e856302fa02cc12b8a6d00c2065c4a5826304e6047c2f6838c80530bd44de865d10e61ff452d4027804e01c400b402794d207d400b4021937a396c3d28805041608ba00eca69035607040f0401794d2095c0598a73003a13a400b80690ac6001c03f89ad001229bc01080d3019a1a54013801f1a0a029c6c68cc5035607e438585cf157a04ac6488cd9118a303c57f80571a221f5c0a68a5f1c360eb46ef8b63033200a4167851d1a6e0424093802b14d229cc05980a70042007412b807f09d226b453780d3019a1a540138029106e1f3c026402b9cb629b454b8c7f05022ff42a9818902e20d0c63c87a5025900a64de8a6c804f11344c2402194d20084004801714de00bc0348bdd0a4606dc2b18abd14e602cc12b807f003a13a44d687fb006e2314013803b06062f9407f8aa6804f29a4539825700fe079422180b300ee021c052805113d22a742a88383021e00ac076402194d229cc12b800700fe002400b8a6f005e08c40f281b7088629b472d806917ba148c2b18e1b157a02cc00f8d05003a13a44d68077075a029c6c68ddf198a336440c887b092a245c4628da1126a303c3f9879b1be6025c2e78929115e2a5c0108a6904ae009c4c2402180a2117463f812300be05e444682eb017219e463c8092802f29a40348a730166007c018833f00fa06ac537825700ee2ebc1248603002e0294010807f003a13a44d680a7001200bc0bd8a6d00da29a41fb80a500fe02cc004825714de00bc40c8029004e00dc462810f00c602541c4838b0e9e2b0c5ec406d80760c0c18b80ad02a603cc4de8688806329a40598a7300ee005c0108e1b00d2007c68280a71b1a001c6628aa5192216fc2e7825700fe007427489ad075a377c0048a6f005e01b443d8da10fe61e6c49480571a2234541cb810d098e31e43708031046229b4049815b018501b653480b314e6095c03f801d09d226b4004806d0ff600da036c06d085229ca036ca6914e602cc03b8017004201a400f825700fe007427489ad175e35b401d8303028e34e2018ca69003e02cc12b81ab095a091a010ca6900d229cc4d58136802f29a40348a73003e005c0d2807c803b29a40348a73003e34141d38077075a0014010801d014e3634003807f1bbe0024662825719b200c45378009005e08c406980cd0d2a01d453640319cb629b428f81e507ee031451982a5183e249c1f88e1b067e02945d780230f361fec086809706ca2dac6f985cf00da29a45d7802301660024537802f04ea2a940958047186205ec06e848d00622ad2036c15701f6344426387d718f222bc2ab842500da086409086790f4a04b60d1822e81f7001c66283651b1a32440ab8d1118fe03ea090ccd9000e33145368c7f06d2194452f8d371b1a154c3388d48816b008400e80b481f7001c662819906d2346c00f8d0502121a342e440c786d20d9400f8d050fae344422a8afa816b125c50c40ab801229bc017818502f62ad2053c9d914d1004e5348013002e06940f0409d94d2002412b8185049d008e53480b30ab209e430140098012001c6628c910e6e007c68280231a222bec0cc879b1a35008e0118a6c809b029c06a89db17a5008e04e80e7016a29cc0ac804d098e007c6828007198a16fc1b183ad1bbe37cc53780ab016a008a055cd8d0fae22bc05581430d2a01d2055ca69026a02d453980071c3631e43708159020600240738a6300fe01a46ef801f1a0a331412b80930cf202ac073816302b902ae0eb8311008608f4607816705d50276073809c80ab29a400f8d05000e33142df8363033201543b3409d94d61a7c0ae40939cb61e94402821b045d013605a8023009901565fe8186809b02d46ef8d8d02120024003801f1a0a331466c804d14be19c44f1404d801232440cc8d1b18fe0da2004ca69000e02d4539807f00d2095c537802f0a3e015418c84d9043a04fc5ed80c703561fec04e85c700120c440238b6103ae29ac2a1868116fa13e2004ca69000e085c05a812100aa04fc3fd8a730a3e095c03f8bdb034e06ac04180a1009a08dc00d85d9043a01a426c8a6f005e2abc419829f08ce387c5cf8bf5096202ac5b781b90012064c04987c10b361e74096409d94d2095c00380b514e601fc02a813f0a3e085c11b801b0bb2020c04e80a102da2f6c03483f702ea03ec53480b514e6001c28f825700fe01545ed81ab027e085c11b801b0bb2020c04e821d00d213641fb8175003e29bc0178311017a075c3408bf30ea61d5c2ac8235160e063c2618b1281f72abc14f8467173e12c41f882150fde063a02ac217016a016c5368055026a29ac245861d01f5048e5348a6b00f204ac18181bf0159016e5348a7304ae01fc0f2851f124e2fd436e829f088d01565348055042e04d405a806914e6147c11b817501ce040c00f8a6f005e04ac0df80ad060601e449e848b122618d431b867d0351015653480b514e6147c10b823714da01541818079025e29a409a8007042e02d4090815914e6147c11b805506062ff46ef80c7003e3414662879b06ca31fc22a88931a2234542638df3075a36843f98d8d19b2025c2e78929115e386c63c86e10ff6))) (q (q (ReplayFast.packedGroup 6 0x162c31689bd0ffa29bc1c8801f0d42276c001801b063202cc12b8bbd092232c4124891f035608fc3bd400b800600245378227027e002c11582030262110c29184810d6a118c4df87fd09ba2cb2005c1970c5a29b2001c0030c5a29b2001c01714de089453480030166095c212801f047613a43138a69096e02cc12b823b09d2087c0fe8ab507e60fec56181c706a9000e53480030ac6002c00f8aa4804729a453781c10026008c00c8001186a042a005c017001229bc01782290015008e5348aaf03de0bfa005ca69000629b4537800b0356034c06681ef0032007400083011869002e5348003002e29b4011832d16c6002c5348a6f005e00240d9810101b600640b583c110ae216437e84de801729a40038cc5192216fc6c6873718fe0da4328889311fe007c6828d110fae006466c8a5f1cb606646d081f50fe605ac0b9868d00162bd46f980f7181e01140a58b230a361b440f4850b036212ec6fd802117fa066a011ca6914de00bc00b81ed000629b42b180b30012095c12480190d42266c6238065020a177c69e4003802e29bc112801f1a0a33640038cc5002e00941068a5f000606642c08c9101e2067a005ca6f19de33c444c87d90ed61dd41ce89c51381000e00f8d05000e33140128737002e08344498d11005629b401187f3004e000c48f87fb0016077c0128a6f01a6005c004891f083a1fec00f8d05000e331439b820d112634440188009027201c46c6888d1cb6007c6828007198a16fc2e787d71c3633644288da101ee2c8c54b8b0f03d231e40d780e9004100c641e87cd02160634404400b801204e449d87fb1b7629bc01781b30202036c53685dd0016213c426859b0f3a1a84376400b94de00bc004891f107a1f34531800b0209009e0018d8d003e34140038cc50e6e08344498d11111a396c2df85cf0fae247c70d800914de00bc66c816102d2033409280db14da1fec0388139083a24ec0ef81f707c206bc17b8d490d2e0ec42b88e09008207a40138a9718f20082015ca6911da1fcc72d801f1a0a36340038cc5004a16fc2e780171c362d8c3eb888d00e237cc2aa8a97005603ac6078c91003e34140038bfd04d900ae00b807111da1fcc70d8d8d00460ec42b8813d18f2009c0108a6c804f29a46f9825718ba02fc6fd8d8b1bba01fc11e402594d2007c00b891f004602cc004817504ea2a940f3809d0ff603ac01b8a4100f20c0c14c80b4804729a400b8007198a336401284e90fe6009c6c6802b003e341463f8369012e173c0638a69000e3314004817d009a007c0958a6f005e02cc13a809d0c0606ac5ee8c7f06d20d9406d854f004603246828027123e386c1db80710ff603ac09c84551b76303c49d88931a2212a45348df3000e05f45368e5b008e363408d8b63198a336453780b1089a16d45fe834d014623646a4888d076215c42aa81e9152e31e40da80bf10a226f452d402b94d200942748027002e007c01880f501a200aa018ca69004a13a401380170062158c015403194d200942748027000a045408e8117002e29bc018805714d2005c01284e90fe600c40038cc50b7e009c6c6801f1a0a173c002873702fa02cc30181fb15fe055c68887d719b2053452f8a6f076e045c2dd8d891a6e223401d82f11b422c8c0208b0f14d2007c6828cd9000e33140a68a5f14de16ec6c48d371b1a36845918e1b0ff6247c6488b63033229b463f86711a921b44288817118f21b84028883d0faa008462e8bfd12b5015e02b8a69003e05f412b80b3048e06ac53782490ff6247c02e8a6f005e21c402f800914de00bc033884d0271017e182821302aa1a0c24f852480bb29b441e82a90faa126450c4057807607cc536404d803e065a015c311005601c402640518012213c6e1403b94d2007c682802509d200140038cc519221cdc0be80b30c0607ec57f81571a22009c6c68cd9029a297c69b888d002e04543f980311c3616fc2e787d701f21fec48f811716c606640588a6d18fe1134140808d17fa0ec42b88e5b0946010454b851102e231e40108cbd137a37740e78a5a806329a4013801f02fa02cc12b8a6f0492008c3fd891f0232045c08a811b05ea00640588a6d089a00c401d87fb109e04ca01dc9bd107100c648f87fb011a29bc1c689bd084a174c4ed82a90b3a28640aa8b3f056a2b02013ca6902fa23f407a801f14d202cc12b80230c060d542a7848d096e0a8c055402594d2005c059825700620094173823b18be0c0a012c025002e00ec0128017004e00c4026ca691b1a007c6828cd918fe0da404b85cf000e33141b28a6d0ca2224c68887d71922247c72d8e1b1be62d8c0cc80f1100a303c0ad888d0fe6038c14081df0762146c02081e917fa2a5c63c84a30042144465e80851bb900ee0758a690022003c0068275186100c61128a6e805706ec0048a6f015205a4092402594da005c537800d00220074004802f004a06ec102402594d200c4012817d019600ac1f5823b00ba0c0a015ca690062011c5378563016605f412b82490b8e005c17a84090056276c2ce8155001a004400e802f00ce00942cb80cb0012247c4de803b02fa032c15487d3009a0c5c215404d8e0603bc50c403b8ba603b44be85af01020c0c45b8005037a0c12018ca690ac605f4059825714de092453488fd002e102417a891f02fa02c4226802b137a) (ReplayFast.packedGroup 5 0x112c53681b7137a11442ca81c502aa1a62006ca6914de06ac0e08cb08017002c0078a690182022c537800d002200740be800314d6158c3d6891f002e29a406082f5080a05f419b804b18ea11340148a6c802f005c2658a6d0af226f40048a6f005e08fc10887fd13b62bdc687400f94de0034008801d001d005e0018a6b14de098c536400f94d2000c5358a6f0f5a00bc00c803914da170c4ed804900ce057a005ca69001629bc0068011003a003c0018a6b0182095c2b18cd9181a2bfc04b8009000e33140178a731bbe01fc1f480bb075a368400f8019127a00e46828a6d02f2026c0b383630fee33dc34585690b860e94542803501ca363417580330fe611046fd8d890dc2352447788f109b608b4010400b94d2000c5358a6f02fe06040058a73003224f42dc86490ca6184a005c00d002229bc00e817d000629ac2b187ad001200bc1088a6d05ea002c2cf8a50801706040bb817f0855000e53480030012001c12b8a6f005e002c539806900fe005c28f8bdb0142020c0c2817b01de346200bca69000e002c539807f0006002412b80170a4606445ed401794de002411c82208017002c0d18a6c801729bc00b80cd0012000c11280d30016006c2918221088604fc24080250006005c4028a6f0012089406980cd0016006c2918221020e03540e28481004600f414e803f13b50096534807304ae0c2c2308309060e027a011c31114de00241108443090229b417f813b028a16544f288da80371fe4221842501121f12005c8050016110c21280530e75002e0058003002e05445378481100a002400d85230442041c146802314da05244de84dd0b29008e534800b1c3629bc1128e5b003e34140038003153e33640598017035607e43db8d11198a11a42628d8d0fae04fc12b8b971bba03c440280090442082452f8d370212037c54b8151019a07140ee8107051a247c2408319035e35242a9817118f2060c4cc899b01c2376437482a902aa03bc545401b94d2002c0788c0f003e34140038003153e336400b81ab03f21edc6888cc508d213146c687d7123e29bc112813f04ae2e5c6ee8481100a396c70d831916c600245ed81d51a322cac581808101320aa455d88b703b213bc6f98bfd01de0f7c1194017800629bc00582250902201409f8009005e08140db85230886041c0358ad11a3214244df8151123e20dc0c681f1020a07dc1f08a69063200240038257043a01fc0f588b6801729b4534800314de0024113813f05f618b422181070902002c5688523003230d4092400b8ffa086c17d8107088618b45378009044e000c017800b1a32148c0d981250622008a005ca690016)) (q (ReplayFast.packedGroup 4 0x7c12b807f03ca20140ce845706aa29ac05b8447053e34a406b8b9e80070004534819d0e1a0782000c0050002000c5358009127a216a002c001000629ac0788a69000a007c05b825700161de40018a6b0c3200240038a6f14e601fc28f81c9177214ac58c80c500b1002e0018a6b0c3a18640048a6f005e06ac082400594d200144ec8001000603c4535400594d236340008c9119b2001c6628003181a053452f801f1a0a2bfc1b288931a22015470d8a6b00120664537802f01e229cc6ef8bfd030e04240488a6d000a131c63c86e10016000c5358a6d0d3e29bc066815c801708b40108679015e154a002ca69137a1a84000800314d6002440288c5124a24740788a730a3e2dac003807f00d229bc017893f0f5a095c0ca85f91272070c4cf89ad163206dc60089b3035604440e980590282001436786d9019d00060348a6914de000c53580011be617e400c8222800329a4006800b000629ac53787ad003e006401c801314da0f1c6ac82230d7e025400a82ff0002298c4ed800314d6170c49e8a6f009228a2006ca690182003400c817514da01ec1f5800314d629bc3d687dd14e626f419685c30de60362006c01f14d2158c176800314d60304537800d099610140058009005e004c5518cb1078e0efc21883e31afe064425783ef0552) (ReplayFast.packedGroup 3 0x218b4536400194da26f45348001003e115c535800314e620140ce82570d42082c0168d1d01ae24f465c82c906aa083c035827301f9000e0008a690006007c034845714d6039c08180d514da010c0ae400380d20004534801f033a001c03f825703b6201422b800514d6078c5b58003118a00045348007033a33a412b807f03ca147c48f805b018a029405e895e80070004534801f08ae29ac03f8805033a095c060833d00de002465885630032000c1aa832d16be073421d8273011e10645eb86d5123204a44d64009800229a400f845714d6067412b871501821f741aa8a6d04e6013a002c00114d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800a0000000800010000000000000a0008000000820100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800a0000000800010000000000000a0008000000820100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800a0000000800010000000000000a0008000000820100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 59, 87, 101, 103, 156, 175, 205, 207, 219, 235, 250] 0x40008000800a0000000800010000000000000a0008000000820100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)

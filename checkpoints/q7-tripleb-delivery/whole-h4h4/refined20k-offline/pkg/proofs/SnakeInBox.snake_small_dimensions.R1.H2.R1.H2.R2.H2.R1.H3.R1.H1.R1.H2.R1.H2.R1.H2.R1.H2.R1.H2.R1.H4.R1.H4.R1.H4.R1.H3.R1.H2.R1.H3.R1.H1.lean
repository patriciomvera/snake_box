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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x105603262)) (leaf 0x17a2744d81d)) (.fork (leaf 0xae13c23843) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x14267d284)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43282d) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x139842)) (leaf 0x1622bc56891)) (.fork (leaf 0xc21642b819) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x14e86c)) (leaf 0x1da39471865)) (.fork (leaf 0x11e23445883) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x110e1a268)) (leaf 0x16e2bc538a3)) (.fork (leaf 0x1a21842884f) (leaf 0x1a233c2884f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1546a128e)) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1dc39867) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x133e604be)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x15687c)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12e82c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 24 3 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 41 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 27 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 46 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(prev h 37 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x10ae0e41a)) (leaf 0x1822844e899)) (.fork (leaf 0x19a17426845) (leaf 0x620bc1682b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x14968b514)) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x129e4c276)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xce19431843) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x152874)) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1a228448889) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x11762726c)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xbe1642b853) (leaf 0x14227c4e89b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x14b8e6)) (leaf 0x1ba36c6685d)) (.fork (leaf 0x2022043f87d) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x13a66d280)) (leaf 0x1c634c61883)) (.fork (leaf 0x1d21a433865) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x63e)) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62744d893) (leaf 0xffdf825e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 25 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 43 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 34 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 29 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 39 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(finish h)⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x108e0a264)) (leaf 0x13e26c4b88f)) (.fork (leaf 0x9e13425843) (leaf 0x13e26c0f81b))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x145e84506)) (leaf 0x1a233c66891)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x125643274)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb6d66234))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x150870)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b44e88d) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x11462126a)) (leaf 0x15e2b45582b)) (.fork (leaf 0xe615429813) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x15a6ad292)) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x13766727e)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc758723e))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x18ff1862e)) (leaf 0x5602c)) (.fork (leaf 0x1b22644a889) (leaf 0xfcdf225c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 25 3 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 42 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 33 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 28 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 48 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 38 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 63 7 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x10de14266)) (leaf 0x1c62cc51883)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1722d41c835))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1468dc)) (leaf 0x1b235c4b857)) (.fork (leaf 0xea1cc32855) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x13d8ca)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe619c31823) (leaf 0xbfd782ee))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x154878)) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1aa2744a893) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x11be3026e)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ea3946a8c5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1656c3298)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18624c41803) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1418d2)) (leaf 0x19e324638c3)) (.fork (leaf 0x1d21e434865) (leaf 0xced96242))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12222408809)) (.fork (leaf 0x1b627c4d81b) (leaf 0x102dfe260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 26 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 30 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 51 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x106e06262)) (leaf 0x3705e09d1342504601c)) (.fork (leaf 0x18e19c2b847) (leaf 0x4207c0e81b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1438d6)) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21bc3382f) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x122e3e272)) (leaf 0x1622bc54831)) (.fork (leaf 0x1b21642b819) (leaf 0xb4d62234))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x14f86e)) (leaf 0x1da39462865)) (.fork (leaf 0x15a2744688b) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x111e1c268)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xae15429813) (leaf 0xea1cc32863))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1576a7290)) (leaf 0x1b23544c859)) (.fork (leaf 0xee1cc2b837) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x134e624c2)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd219c23827) (leaf 0x11f80e))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x15787e)) (leaf 0x85)) (.fork (leaf 0x13225c4a889) (leaf 0xfb5ef3dc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 24 6 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 32 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 27 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 47 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 37 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 62 0 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x10ce12266)) (leaf 0x16629451883)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7a0ec1a833))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x14c69128a)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x12c651278)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe619431843) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x153876)) (leaf 0x1da394668ad)) (.fork (leaf 0x16626c49883) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x13783e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xbe15c23817) (leaf 0x1622bc568ab))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1626bd296)) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x12622c41803) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x13b66f4dc)) (leaf 0x1ca354628c3)) (.fork (leaf 0xf21a433829) (leaf 0x121892))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11620c05803)) (.fork (leaf 0x1b62744d81b) (leaf 0x1308b0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 26 4 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 44 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 35 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 50 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 39 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x109e0c416)) (leaf 0x3785009f1342584701e)) (.fork (leaf 0xd613c2580b) (leaf 0xda19416825))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1448d8)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61dc39853) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x13b846)) (leaf 0x1762d459893)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb8d6a236))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1518f2)) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x11562326a)) (leaf 0x1d62bc558a3)) (.fork (leaf 0xe616c29843) (leaf 0x17e2bc4f88f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x15deb4294)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x13866927e)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21a433865) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2b9)) (leaf 0x73066)) (.fork (leaf 0x17627c4e89b) (leaf 0xfedf625e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 25 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 28 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 49 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 38 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(start h 4 (by decide))⟩,(filled h 50 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x134838)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0xa213c26811) (leaf 0xea1942a845))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x14785e)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d432835) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x13165b27a)) (leaf 0x1722dc54839)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1558fa)) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x11e635270)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xb215c2a849) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x14d86a)) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19224444809) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x13f677282)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x13a2340e80d)) (.fork (leaf 0x1422744d81d) (leaf 0x103e00260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 36 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 31 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 40 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x105e04406)) (leaf 0x1ba2844e895)) (.fork (leaf 0xce15c23843) (leaf 0xbe15c0f817))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x142e7e284)) (leaf 0x1be33c6384f)) (.fork (leaf 0xda1942682d) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x121e3c272)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1b21642b849) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x16c6d129c)) (leaf 0x1ca38c62865)) (.fork (leaf 0x15626c45883) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x11161b268)) (leaf 0x1622a452889)) (.fork (leaf 0x1a214427811) (leaf 0xf61cc2d853))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1488e0)) (leaf 0x1f23646a899)) (.fork (leaf 0xee1cc33857) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1346614c0)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xee1bc34867) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1887092ac)) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xfadee25c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 24 4 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 41 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 32 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 53 6 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 27 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 37 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 61 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1338b6)) (leaf 0x14227448821)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1622b41882d))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x149e8c516)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x13c848)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe61ac32863) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x17a6ed2a4)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13625449883) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x11862926c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xae14c23817) (leaf 0x1be36c4f89b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x161ebc296)) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043f861) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x13ae6e4da)) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21a433829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62744d88b) (leaf 0x1005f93f0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 43 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 57 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 29 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 50 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 39 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x10960b414)) (leaf 0x3785f0a013e2584701e)) (.fork (leaf 0x9e1342580b) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x146685508)) (leaf 0x1a233464851)) (.fork (leaf 0xf61d439853) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x126645274)) (leaf 0x16e2d459893)) (.fork (leaf 0xbe15c2781f) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1736df2a0)) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e2bc4888f) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x114e2226a)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xe615c29843) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x15b6af292)) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x137e6827e)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2b5)) (leaf 0x6704e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12f82e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 25 4 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 42 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 33 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 55 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 28 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 48 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 38 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(start h 2 (by decide))⟩,(filled h 38 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x10e615266)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xc21442784d) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x15069928c)) (leaf 0x1be35c4b857)) (.fork (leaf 0x1ea1d439865) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x13065927a)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ca1d434865) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1816fb2a8)) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16a2744c895) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x138840)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1be36c6b8d3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x165ec4298)) (leaf 0x1be36c6789f)) (.fork (leaf 0x13224444809) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x13e675282)) (leaf 0x1b232462889)) (.fork (leaf 0x1d21a432829) (leaf 0x122814))) (.fork (.fork (leaf 0xca13424845) (leaf 0x15222414809)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1035ff260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 26 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 45 6 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 36 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 59 6 (by decide))⟩,(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 51 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 40 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x10760740c)) (leaf 0x3705009d1342504601c)) (.fork (leaf 0xd212422809) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x145683286)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x13a844)) (leaf 0x1e22c457891)) (.fork (leaf 0xc217c2b81f) (leaf 0xb5d64234))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x16fed829e)) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2b44688b) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1358ba)) (leaf 0x15e2b45588b)) (.fork (leaf 0xe616c2a853) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x149862)) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x13f8ce)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc658523e))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x18bf102ae)) (leaf 0x87)) (.fork (leaf 0x1422644a889) (leaf 0xfbdf03de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 24 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 42 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 54 6 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 62 6 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x10d613266)) (leaf 0x1c629c51883)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7e0ec1b833))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x14d69328a)) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d439865) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x12d653278)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe61ac33863) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x17def42a6)) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13a2644a893) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x11ae2e26e)) (leaf 0x1de2fc588af)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1722dc5a8b3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x14c868)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x18622c41803) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x13be704de)) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21a432849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14620c11803)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1025fd260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 26 5 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 44 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 35 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 58 6 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 30 4 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 39 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x10a60d418)) (leaf 0x14227c4e899)) (.fork (leaf 0x19a1342580d) (leaf 0xde19c17827))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x148e8a512)) (leaf 0x1b635469893)) (.fork (leaf 0xf61cc29833) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x128e4a276)) (leaf 0x1ea2e45a835)) (.fork (leaf 0xd619c32863) (leaf 0xb9d6c236))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1776e72a2)) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x13683c)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ba3544e895))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x15eeb6294)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021fc3783f) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x140850)) (leaf 0x2023045f8b1)) (.fork (leaf 0xd219c32849) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2bd)) (leaf 0x2102202402803004)) (.fork (leaf 0x13e2744d81b) (leaf 0xff5f725e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 25 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 43 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 34 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 56 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 49 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(start h 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x110619268)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0x1a214427849) (leaf 0xde19c27847))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x15369f28e)) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ea1d432835) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x13365f27c)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1857032aa)) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2744a815) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x11f637270)) (leaf 0x1622bc568a9)) (.fork (leaf 0xb215c2a819) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1696cb29a)) (leaf 0x1d6394718c3)) (.fork (leaf 0x19226444809) (leaf 0xe95cb252)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x14167b284)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ba2744d895) (leaf 0x131832))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 27 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 46 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 37 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 60 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 31 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 52 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 41 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x105e04262)) (leaf 0x17a2844e895)) (.fork (leaf 0xce13c23843) (leaf 0x7e0dc0f817))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x14267d4f8)) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b43284d) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1398c2)) (leaf 0x1622bc56831)) (.fork (leaf 0x1b21842c857) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x14e8ec)) (leaf 0x1ea39471865)) (.fork (leaf 0x13623445883) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x110e1a432)) (leaf 0x16e2bc53827)) (.fork (leaf 0x1a21c42884f) (leaf 0xee1cc2b853))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x148860)) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc39857) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x13466127c)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1568fc)) (leaf 0x2023e4748d9)) (.fork (leaf 0x16e27c4b893) (leaf 0x12e8ac))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 24 4 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 41 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 27 5 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 37 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x133836)) (leaf 0x1422744c821)) (.fork (leaf 0x19e13c2380f) (leaf 0x7a0ec1682b))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x149e8c288)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x12a64d276)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xce19431823) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1528f4)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x340580a012223846010) (leaf 0xf25dd256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x117e2826c)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xee17c2c857) (leaf 0x1ba36c4e89b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1616bb296)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x2022043f879) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x13ae6e280)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21a433849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x640a813024043084)) (.fork (leaf 0x1762744d88b) (leaf 0xffdf83ee))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 43 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 34 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 29 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 50 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 39 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x10960b264)) (leaf 0x3785f09f1342584701e)) (.fork (leaf 0xd613c2684b) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x146685286)) (leaf 0x1a233c66851)) (.fork (leaf 0xf61dc3a873) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x125e44274)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xfe17c2b84f) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1508f0)) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2744680d) (leaf 0xee5d53a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x114621440)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xe616c2b853) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x15aeae292)) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61cc3583b) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1376674cc)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2b3)) (leaf 0x5b036)) (.fork (leaf 0x1722844c889) (leaf 0xfcdf23e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 25 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 42 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 33 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 28 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 48 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 38 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(start h 1 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x10de14426)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0xa213c26849) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x14fe9828c)) (leaf 0x1ee37c6b857)) (.fork (leaf 0xea1cc32835) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x12fe5827a)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1c61cc33863) (leaf 0xc05792f0))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1548f8)) (leaf 0x1de3ac678af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x11c63126e)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ba36c6a8d3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1656c3584)) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x18628c41803) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x13de74282)) (leaf 0x1a232462889)) (.fork (leaf 0x1d21a432849) (leaf 0xcf597242))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1322240c809)) (.fork (leaf 0x1b62ec4d893) (leaf 0x102dfe3fa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 26 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 45 5 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 36 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 30 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 51 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 40 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x107607262)) (leaf 0x3705e0a013a2684601c)) (.fork (leaf 0xb212423809) (leaf 0x7a0ec0e81b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x144e82286)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1ac3384f) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x12363f272)) (leaf 0x1822c457891)) (.fork (leaf 0xfa1742681d) (leaf 0xb5563234))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x14f8ee)) (leaf 0x1da3ac718ab)) (.fork (leaf 0x19a2744688b) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x111e1c436)) (leaf 0x15e2b4558a3)) (.fork (leaf 0x1a615c2a853) (leaf 0xf61cc35863))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x157ea8290)) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee19c2b837) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x13f84e)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xee1bc33827) (leaf 0x11f88e))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1578fe)) (leaf 0x7)) (.fork (leaf 0x1422644b889) (leaf 0xfbdf025c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 24 7 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 42 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 32 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 27 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 47 7 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 62 1 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x10ce12422)) (leaf 0x1c629451883)) (.fork (leaf 0x3383705009e1282300e) (leaf 0xea1cc1a833))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x14ce9228a)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x12ce52278)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe619431823) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1538f6)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1378be)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1de3ac578ab))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1626bd578)) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x14622c41803) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x13be70280)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21c434865) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x12620c09803)) (.fork (leaf 0x1b627c4d893) (leaf 0x101dfc260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 26 4 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 44 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 35 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 50 7 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 39 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x10a60d264)) (leaf 0x3785f0a013e2684b08e)) (.fork (leaf 0x19a1b42684b) (leaf 0x15a29416825))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x148e8a288)) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61cc31853) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x13b8c6)) (leaf 0x1ea2d459835)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb956b236))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x176ee62a2)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15e27c4780f) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x115623444)) (leaf 0x1d62ec578ab)) (.fork (leaf 0x1aa15429845) (leaf 0x1de33c5788f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x15e6b5294)) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021fc3d86f) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1386694d0)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xf21a433865) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2bb)) (leaf 0x79072)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfedf63ea))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 25 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 43 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 56 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 28 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 49 6 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 38 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(start h 5 (by decide))⟩,(filled h 56 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1348b8)) (leaf 0x16a2b4548a5)) (.fork (leaf 0x1a21442784d) (leaf 0xbe15c27847))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1478de)) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1942a835) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x13e84c)) (leaf 0x1722dc4c839)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x184f022aa)) (leaf 0x2023c4768d1)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x11ee36270)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xf21642b855) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x168eca29a)) (leaf 0x202384688a1)) (.fork (leaf 0x15226444809) (leaf 0x1298a2)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x142854)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xda1341680d)) (.fork (leaf 0x17a2744d895) (leaf 0x103e003fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 60 6 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 31 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 52 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x106605262)) (leaf 0x3705e0a013a2504601c)) (.fork (leaf 0xce15c27847) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x142e7e4fa)) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21bc3384f) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x12263d272)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1b21e42c857) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x16ced229c)) (leaf 0x1ea3b472865)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x11161b434)) (leaf 0x1722a452889)) (.fork (leaf 0xe615c2a853) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x156ea6290)) (leaf 0x1f23646a859)) (.fork (leaf 0xee1cc33837) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x134e6227c)) (leaf 0x17a2d45689d)) (.fork (leaf 0xde1a433827) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x188f0a2ac)) (leaf 0x5)) (.fork (leaf 0x16e27c4b817) (leaf 0xfb5ef25c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 24 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 41 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 32 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 53 7 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 27 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 47 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 37 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 61 7 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x10c611266)) (leaf 0x14e29451883)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1622bc1882f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x14585a)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x13c8c8)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xd619431843) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x17aeee2a4)) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a625449883) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x118e2a26c)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1ae15c29817) (leaf 0x17e2dc578a7))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x161ebc576)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2022043f841) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x13b66f280)) (leaf 0x19a31461845)) (.fork (leaf 0xf21a433849) (leaf 0x121812))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x130830))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 26 3 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 57 7 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 29 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 50 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 39 6 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x109e0c264)) (leaf 0x3785f0a013e2684b01e)) (.fork (leaf 0xd613c25843) (leaf 0x7a0d416825))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x144858)) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc29833) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x126e46274)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1be17c2b84f) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x173ee02a0)) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15e27c4788b) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x114e22442)) (leaf 0x1d62b45588b)) (.fork (leaf 0xe615c29813) (leaf 0x1da3345688d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x14a8e4)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x137e684ce)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2b7)) (leaf 0x6a054)) (.fork (leaf 0x13e2744d88b) (leaf 0xfe5f525e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 25 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 33 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 55 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 28 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 38 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(start h 3 (by decide))⟩,(filled h 41 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x10e615428)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xe21442784d) (leaf 0xda19426845))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x150e9a28c)) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1cc2a835) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x130e5a27a)) (leaf 0x1722dc5a839)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x181efc2a8)) (leaf 0x1de33c5786f)) (.fork (leaf 0x1aa2744c895) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1388c0)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xc21642b855) (leaf 0x1da3ac728e3))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x165ec4586)) (leaf 0x1be36c4f85f)) (.fork (leaf 0x15224444809) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x13ee76282)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0x122894))) (.fork (.fork (leaf 0xca15424845) (leaf 0x19222424809)) (.fork (leaf 0x1422744d895) (leaf 0x1035ff3fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 26 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 45 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 36 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 59 7 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(prev h 51 7 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 40 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1328b4)) (leaf 0x14227c4d897)) (.fork (leaf 0xd216424809) (leaf 0x7e0ec0f81b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x145e84286)) (leaf 0x1a233c668c9)) (.fork (leaf 0xde19c2782f) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x13a8c4)) (leaf 0x1622bc48831)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb6565234))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1706d929e)) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15a2744888d) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x113e2026a)) (leaf 0x1d62bc568ab)) (.fork (leaf 0xe615429843) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1498e2)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x136e6627e)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc6d8623e))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x18c7112ae)) (leaf 0x4f01e)) (.fork (leaf 0x1722644a889) (leaf 0xfc5f13e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 42 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 54 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 28 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 38 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 62 7 (by decide))⟩,(filled h 14 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x10d613424)) (leaf 0x1c62ac51883)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf61cc1d833))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x14685c)) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1d439865) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x12de54278)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c31843) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x17e6f52a6)) (leaf 0x1e23bc758af)) (.fork (leaf 0x16a2744a893) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x11b62f26e)) (leaf 0x1de2c45788f)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ba354668c5))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x14c8e8)) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14624c41803) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x141852)) (leaf 0x1aa33462845)) (.fork (leaf 0xf21a432829) (leaf 0xce595242))) (.fork (.fork (leaf 0xca12422843) (leaf 0x18620c21803)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1025fd3f8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 26 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 35 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 58 7 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 30 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x10ae0e264)) (leaf 0x14227c4e821)) (.fork (leaf 0x19a14426845) (leaf 0xee19c1b827))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x14968b288)) (leaf 0x1b635469853)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x12964b276)) (leaf 0x1ea2d452835)) (.fork (leaf 0xe619c32863) (leaf 0xba56d236))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1776e75cc)) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a224446889) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1368bc)) (leaf 0x1d62bc5582b)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3545a895))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x14b866)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1408d0)) (leaf 0x1c631461883)) (.fork (leaf 0xd219c32829) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2bf)) (leaf 0x610a212422843084)) (.fork (leaf 0x1762744d893) (leaf 0xff5f73ec))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 25 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 43 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 34 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 56 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(start h 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x110619430)) (leaf 0x16e2bc548a7)) (.fork (leaf 0xc214427811) (leaf 0xa213c2684b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x153ea028e)) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc33857) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x133e6027c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc357f23c))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x185703604)) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e27c4c897) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x11fe38270)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1b21642b855) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1696cb594)) (leaf 0x1d6394718a3)) (.fork (leaf 0x1922a444809) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x141e7c284)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1ac3282d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7a0d40e815)) (.fork (leaf 0x13a26c4681d) (leaf 0x1318b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 27 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 46 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 37 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 60 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 31 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 52 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 41 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x13345bcc16303692a662038b6f15122a645a48ab309d613da5bbc1b715f62dd62668b73881219842034b71899a2d3a5b7c5d108c619a42304b6d951e2aba5b5c2bd0c720afa5b3c5db02ba2d9a5b4c4c516ad2d165a285d696cf0ccc1934b658b6616425b1c5a5089e16cc2c84b618baa2d7c31e822896bf08b42ea4b5d83ba06f25adc3230bb52d6627284f896af157c1f3840896ab17441c885a508c52d4e10a8211155928de15c82c1146e0b745584b51838e058c0dc4b4f82b206f25a6c1bd0c5e06da5a5c27d04f22ac25a4c5110a1e2aca5a3c2ad068e0c7a5a1c53916852d165518527168714f45594b4181a2034c5584b3f8c62128259ec31f1677095c12a8aac9673174c0c6861f03152cde28685d49547175c2918aa30a4d2cd6128824f15592cce119823915612cc64e889e095f32be44454b2f95f22222596caf9110d2cae57c888495c72b8c3d84b2995c61eba593cae30f592c9657187aa96472b8c3d44ae195c21e8a590cae10f412c7e570879e963b2b843ce4b1b95c21e6a569cad30f092c665698782962f2b4c3c04b1595a61dfa589cad30ef92c4657a8774961f2b7c38f4b0d95be1c72585cadf0e352c2656f8718960f2bac37e4ae595ca1bb2582cae50dd52b9e57386de95b72b9c36e4aef8d9e2bbc56d86c096072bbc35e4b018b9e021c14a80c295ff11e432d847695fb11f421d846895f7031c2e74af991022aec4414a098b9e030c50480c895ef1bd437b8ad7877a01f42eb4ad1878e022c2e94ad38ef22ae43bd4ae18f2e1e6456ec4430ba604442ec4ad98f0e186c3c44ad58f661ed409584510ba12b8e3d28ac10f4d2bce3b287630c261ce2537c74d017a1d3a57acaf50ebe1d343a78ae915ea2bb456f875f14de1c3c38f873115ea2b7c575875f14de1d843a287470e721cb438e8af30e192ba639186110e4929be3a7874d0e0a181c3834af595ea29bc56f872115da1c4c574870315ca1bcc5718ad515b22b745708ad315a2277c4ee868295a32b443484ad395a61a7a570cae10d512b7656e86b695b32b643634ad595aa1b5a571cae30dc929be56f8aed15d62b9457387350e6e1c8c392871f0e1e1c4438287070dfe1bb436f8a6f15b62b5c35f86c10d761abc53886ac94df1b3c36486cb017e29ba57acadf15da2bac3a4874b0e722bc4398871f0e222bce37e86f50c021bda578c7390e4618343924aef95de1aac55a86ac95df2b5c3574a6f8822173a56fc715157e1c5a576caeb15d21c02575caeb15da2b7c56d8ad70da21b4c36586bf0d821aec3578a6f0d592bb657386e095d72b943774ae995d22b9c57186e295d32b943784ae78db22af436d4ae58dce2adc3744ae395aa2b7c36a4ad595b22b543624ad995ba2b6435a4add95c22b743534ae195c22b8c4ee89db0d012b8e568868e95c32b4c34e4adf95aa2b6c3614ad595b22b543594ad995ba2b643524add95ba2b7c4ed89d90cfd2b7e568868c95bb2b4c34d4adb95aa2b5c3584ad595b22b543514ad995b22b6c4ec89d70cf92b6e568868a95b32b4c34c4ad795aa1a8456b8ad913aa274c33c4ad995a21a1a56bcad30d292b5656a8ad713ae275433d4ad795a21a2256ac69715a7172c3494ad18b8e1a12567c0090ca6002a566c0090ca2002a565c0090c9e002a564c0090c9a002a563c0090c8e002a562c0090c6a002a561c0050bee001a560c0050bea001a55fc0050be6001a55ec0050be2001a55dc0010bde000a55cc0010bda000a55bc0010bd6000a55ac0010bd2000a559c5cd0b92178a558c5cb0b8e1782557c5c90b9a177a556c5c70b961772555c5c300152aa62dd800a954f16e40054aa58af6002a551c4f5000d2a862798006953f13840014a9d89be000a54dc4dd00152a662238006952f11140034a958862000a549c42f00052a462168002951f10ac0014a8d8852000a545c42700052a261e98006950f0f440034a85879e001a541c3cd000d2a061e5800694ff0f240034a7d8752000a53dc3a7000529e61d2800294ef0e840034a75873e001a539c385000529c61c1800294df0e040014a6d800e0dfc0024a6b800e0df40024a69800e0dec0024a67800e0de40024a65800e0ddc0024a63800e0dd40024a6180060dcc0004a5f80060dc40004a5d80060dbc0004a5b80060db40004a5980060dac0004a5780060da40004a5580120d9c0054a5380120d940054a5180120d8c0054a4f80120d840054a4d86ba0022525c35b001129261078004948f08340024a4584160012521c1eb000129060f48000947f07940044a3d823a001251dc11b000928e608c8004946f045c0024a35822a0012519c113000928c60788000945f03bc0004a2d813a0012515c09b000928a604c8004944f025c0024a25812a0012511c093000928860488004943f023c0024a1d811a001250dc06f000128660358004942f01a40024a1580ce0012509c065000928460318004941f01840024a0d80be0012505c05d0009282602d8004940f01640024a05805e0002501c02d00012806015800093ff00a400049fd804e00024fdc025000127e60028023000d27de0028021000d27d6002801f000d27ce002801d000d27c6002801b000d27be0028019000d27b60008017000527ae0008015000527a600080130005279e000801100052796000800f0005278e000800d0005) (q (ReplayFast.packedGroup 6 0x2c645738ae50eba2f84587874695cf1dcc57287570e9a1d3c3b887650c2a1d8a572cbe10e861d045788be396161ca25f0cb0b161a1cba585cb0b17c22f8c5728ae717be2bba5f1caf70df52f865b9870a97bf2f7c2e786cb07361b225efc6c914261b2a5eec875158a21da5edc8a51586229a5eccbd90b9e24ec14c893897b324e45d4893a97af26042d3898297ab176c4d1833513412c1e4e08acd13852f4e4e48acf13952c3e5868733161e2dcc576870e961b2c345e98af7160d2f4e5b9870c97a3226c2ec820911312f3e03c855d0bad2f360c485d296e71c145b9870697971d8c3b2842508462aca5e4c07500e12f1e2af838b09f12f161da84a0978725b4175896e97830f5c1c48386977f245c48c8ba70a8e175a5deca1d144205f25ddca2d145205f25dcc58f0cd6165a5dbc3250bb52ed62ea8b33156201345b04a4584d629141384bb38afa15fc5574a9d88ca174254cc5d5052a01441124bab821a06225ccc2ff054e0ae2545c2a1057629fe16e82df15612e8605280a715592a0628a851715652a262eb85270ce214a25b7c5230bad2a5e0c4818b146606545584a838a8615245594b8b8b3a163a5d6c17d0bfe06025b5c0fd16d527fe16f80fd057d2e5e0ee812116992e6e18b831503652d9610385d493fb0b5430e82ce973b091c5ce4b7b8ad615cc2f34a1380ae0e742ea49fb87621022500ca0113f6284c01a85d116f6176c4fe83530b4a113c5b28b9b0baa08a42da859093fb2dec01a8a13140227ec2e785d10bb60d4c22785a516ca17542c885b5052a08a25bdc9fb16f6280450985d916c216cc4fd8a0114262dec2ec8b6113fa00d42e88a0f172e2ec41cc89ff0ba613545d6847d087e113c23d4bad93fa27ec5078b9716f62ec45008a130bb22d841cc8037006a17442d289ff0ba61354019855f00722eb45c583fb0aea2a0c54b4b8b806600d42e889fd13f6280401c8a13006e2dec5078b97176217645b085a50abe2e2c20e83db08192a5e5a484fa93ff27ec5bd8a01142627fc5b085d8950b1fb44014a7b9072066441d49ff806600e44fe89fb141e2e5c5bd8bb1006e157c4ff80350ba229ec2d28a85089e2a5a5c7c4e50a512eb62af8a849763032c2e74b7b972e00d42e880370066283c01c8abd13fe27ec4fe8ab50bb616945bd8bb1089e2a5a5d8c5d10bb616945bd8bb1175a17541478b8e97632ec42e985d10bb616945bd8b6f0abe173c06684d7052a175427d8b4915122a0456b8ba114fe0eb42eb8a8b048e2abc19b8b9904c62eaa540ca8909f2174c26b8b6f0bb61744204840707c22a045458a99155e2a7422785b30b252a2e54585d2976317645b3cb670bb52ebe29585d6975b157c5424bab82c60c92542c3db09f6102c20e8b4895132a24542840696e30bc42f24ac993222b244c94a7b898a133453d8b70950729fc541841a94f718b40da4b8d8b9e07640664ba7922e09fc48c4b85819a173a5bdc4c516f52dfe5598a8f89d614aa5cbcb97006a00e42e88037157a2ad42d2855f1742175c2ed8163066e176414f834516e92b4626a84d715f52dd61238322951b091c1924ba189f217441db83b116b213ac5d08ab3155e11f42258466974313e41db8ba096ef173c30180c697430ec45ac84eb155e10d45594b9794022e5c50989fb174200d42e885a513fa27ec4ff80330072283c01a85d1172e2ddc2af8a8d16ea174c26b8ad1006a27fc4fe8a8d0ba22a3c5bd85da951f27f44fd89ff006600e45078037006a17445cb8b770112157c27c8a8d16ea2af455a840916de176c1f08a99089e16cc2c98a8f16fd2b462e78ad1073215d45c24ba196c217625b9c08915a2173a5cfc8f912092dfe54e8aae953310241f085d309ae2a642eb8331054a2dfc2ec4b758c06061c2e78b7503692e1e4a18ac712892e964d68ba4951b00cc01c803516d2174254cc5d316de2a645ac8aaf08822a342564ba38b9e07740634b83855a0c7a5cbc035142628044fd8b9717522e0c2e88ba3170e09a45cf85d897472d945d18b8e95972b2c4db4ba5959626d25d4c579052e17525c1c0350ba216945cb89ff13fa2e0c26984db17512e0e01a85d11706113c5cb8ad101822e945b98039156a2e845d385d516de11945c6828f07b6154c2c98a7b153d2d9e14f8b6697072e5c56880c113fa27fc5c189fb1402284c2ec8269173d2db6194862b063d2a7e54f8b6c975306dc31481b297072e0c5d084d509b6174c0ac81b296e70ff42028b730cb210625d3c3fb0806105a5c5cb4909f52a5e2e88465152e118a5b9c3fd080a105a5d2cb97006a17445d28b9716e6284c50089fb170e2e2a5d2cb65171e2e8e14785d496e72e5c0608ad1006a1744019803913fe27f45b4855f16e613340db84db174217541478b8e974315e41cc8b84973f1754185822a973b0cc41914b9b86aa2e3a5ccc4f916b2139c2eb833b04b92e5e30285ce972b05741924b678bb60d1c5b34b938b6616425c8c96d05c225ba565c9b1159626ca5c2cb850b9d2e3e2af83db0aee153a5c6c5cf08de11b45c24b8b8baa09a4115830b0bb12e262af8b7c96cb16942278b64970f0d5c2af8b7c9707173c1cc8b82970b104c33084149707173c26983d908252e061f0840895172a3454584ac96ff0d14123832896af05bc0d94b778abe2ddc2628b5696fb0f6c2ba854e96f7) (ReplayFast.packedGroup 6 0x23f44854ca591c223ca651c8bd119d2f7645e88d296572cac5ee4ca1907a213a64fc83d10a5327658a882897ab204c4144b07902620ba589cb1310052f5e3e387de95ab2b543ec4af78f8e1f6256dcb0515b620fa582cb15160a20aa58acb1515ee205258acb13162a2012589cb1b16261fba58dcad516361f6a56acb2315aa1f22585c9e513c62ad40288b5300612fde244815117ed2b362648acd0ac616ac2df85c496432c845854b7396421d4c5b98bd70ed52c8e5908b23160e1d52564cac917a92c0e5648b0297b32f645814c9b92d225da64cc96b12e9325e4b48974992b25544ae4bd1925a2f42649c9131249324648a8922991f244c4914c8d91f2241a645c8d911d5322646d88ea990f236c4764c85963e231a57cc85915f1320e42d8af8990320dc4244c7f906a212263ec837109531ee405881e963320344104be197c21fea58bcbe10ff12c2e3a98b2296432c84585872a96431c9c39f4b3193722cc2594c9b9137931e663c87e295cf31e43f04be198f22f843f24b25964a1f2a63ccc7915ce2ca45908b1716321e4a63ccb250f9d2f7e59287cc966326ec5984acb935e2b2a5eac99f17a92c0e4ce8bd4980f266c6034ac992fe2b225ecc97d15912c764bd8b1c97a324dc5e84bdb926a2f6a5c3c933170e2f6449e4b87970e251a58fc897163d2c9e44a8b2697eb224c5fa4bdd91222f7257cc86715f12cbe4328b2e965b218c5964b2b90c22caa56dc827160b204457bc801162b1fac589c7d716372b543e24b238ed22dca56acbd715aa2c8c58d878b0ece2c4a56acad50f6d2f5e3a88b078e4e1cea584c6bb16112f4e35c8b0896632cc45e98b07138d2f4e5e989ce96632cc45eb8b0713892f5e5e989cc95932b244c78bd7130d2b265648996963b2c744c68bd713092c76564899497a32f445ec894097a32e1c4a54bdb97b62f6449f4bdb970e252258fcb1f17b62f444514bdb97b622ba58fc8b111712c9e5938b1f17a2228258fcbdb11592c9e45888b697eb2fd45938bd1113d2c9e5ed88aa97eb22c445a4bdd97ba2fd45e8889c97eb2f6c4544bdd916222ca57ccaf917ba2fd44394bdd97ba21fa597cb2f164e2fd44384b2797ba21f2596cb2d164e2fd44374b2797ba21ea595cb2b164e2fd44364b2797ba21e2592cb25164e2c5c3c78b1e964b2b543dd4b7396e62c9458e8b150f192dce56a87b896132c245b98af7160a2b6c5818bde97532ea414c85ce952f2a5c2e94b3d8bb60d1459e4c778bb60d2459e4c75838a04040c04bef922e24645df8bee95e304a45784c73956e01cc0384be98bb20d145f44c7195720a8c07b80f2973b176c1238331173a18bc1944c6f973a176a5e0cab517812d962ec85b50b662d9416a4c6d956e02140384b6b85be2daa635cab9025e042c07949fb87be27ea57ecafd0ba12d1e5a385da979302b455b8083049205845e44c698b9e285450580cc98cf1534332855498cb174409d86170279318e2ed83290c5e0c8a5bbcb771761318619385da98bf0c7c2ed4c5d859a176262dc4ab0ba5316625385d298af12a42e94c55894a174a629cabb09c531465668358989f2afc1ea4c4d8a52175a625c5250bad312655d81ec988f149c2eb4c45957a0e8a621c50b0ba9310655c80f2987f097c2eb4ac7958e0a6a61ecac1089130ee55b807098732ad40184c3785aa176261ac2d30bb130ce16885d8986305042e84c2f82761742616cabd00d930ae09b85d0985304fc2e84c27957210ca612c18b0ba52b1656281e69847089c2ea4c2188c6174260fcacd0b89307611785d4983708942ea4c19818a173a60bc0c30b9d2ba619085da97c72adc1d54acf959e0d7a602c2e305ce179258bcb17180a1db457987630eca1dbc20f85cf0e9e1d4c39e8be30e4602cc3924ae58e460fc43924c05980a2b943a7874d15d22b943a68c05182e2f8c39f872716122dcc57b8b0515b62f7c58186b90bf21aea574c7390e7a2ba45f14c178e46028c3924c1582b207640df4c1382721742608c55d07ce1532607c21704322ab2606c5cf03c6013c0614c0b8fce120c3f44c098192173a50bc5d5044a08a40fd8a1715612f7e5ef86cc95cb2b943ab4bd597aa269a603cbd513493016572875895ef2bdc37c4b7396e61c22601c5d3010e078c5e64c019312262c18885d897ff0c3418385e4947b03fc51e818097fb237411d88de97f720e425b883a97f3245c29f891897ef123c0ab8ab315862ac25fac86b14de21a25f9c845108e20e441d882d0c6620925f8c8dd0a26237a5f7c5410bcd2fb625185d297d72cec189826a97d3081c16a4be781620d540df4be58a7614dc2f34aef86962f32588c45308ae2aba537c1db03c2174c26c85ce95e3072c0da4b6d96da176a56fc12903692bb611585d495d70b3c2ec4af5956a0e1a586c45d08b22aba587c51d0a362aba569c5cf15f618140664ae184f609dc2f24ae391ba091446f4ad98a9e19cc2a54be197c22b645718ae116321e545698b0f161a2bd45758aed15be1dd43b187770e462bc453787250eca0fdc37b4a6f8dfa1c4453787250e461d943b187050e0e02ec20785ce94df1c7c386871d0e661d14537875a961b2c343968b1115e61d02587cb1115e62c3c3a2875d15ea1dda56ccad50f7d2f863e987d117c21f0456c87c297c32c643c88b2116522b9e56a87bc9633))) (q (q (ReplayFast.packedGroup 6 0x2e1e48d8d579aae24a45c34ba38b9e01545d14a25944a28ac0bf4bbd93ee27bc2e981d9152d34362408d0c977719146cb855f0a992f3e3b2876301b634f42e74d959b2e15342ae8d94944f365c2a685591b29368e6d186451b2e289c5e7854c944f0c745138ba9062a2eec5de831902f605f451581a9034e30242ba85710baa09b410385d8944f368c3228d970aa2157412385d69b470c5418e8bbd0c8a365c6d18315063a2ef43228d971456289c0bd81a9034e0f6c6d04da3830205f451283e907b6069c6d0cc091752361a6ccc8dd1b32237a629cbb309d2314a6cfc8df11ba09046cecbf10ba9366e46e864111bd366628982430ba9365e28f82470bad365612385d69b27176c574864318c1310e2ea85750732310a62cc5d1186217ec6144c5798ae199c62c4c358bb20b7c0838c349b23173c0ec8c0897c70f841d7849517c5363e091812715593636586858c9823091c2eb851f1821362e66b80e901da29fa66cc17b144e06026aac5d310462fec4168840984317441c88c209a4f321442a8c8b165e2e7c5938c8f118634a446a8ce711ce325c47b8c0112022b2c4878d27123e2e944958c0717b62c746aa8cd89b1315d42e74d6787d2359a6c3c5550cc6152a68acd150bad2f8e29083c517c5301606a80d7180a2d025f9c84717e6208c4164d858376182c0d94af5889a0e2457a4d83975215d45044d8195e633cc5594d7f8aba15325e0c44d17812eae2e9834b17552dc64b6896f17862dc26bec15302aa17926bdcd5512b535e60868c349aef0fd41f98aae9aeb305c3048c189ae709c431d826e96ef01345bb4d7189860eec2044d6f957a0a145584b8f8bae15645c74d6d98820b1c15f4d6b839e05ea6b4c3e71acf157c2a64b6987222da250fcafb143e305a6b2cd5f141229145584d638baa2fc44714d618b9e30245bb807f009a29fa6afc5cf01a202046044d5d8fce1fa40a881571561356e14a808704d535662af854e992b035406b85e495b729245584bdf83ea0ada5e8c5d1020200fc0938c1298972b045594d138bae344c6254d299a522f425c3cd29170d2f4e5e98bde965733945954bf599ca2fd2584cbd316122b6c4294b2799ca2c9a642cce519092b9e5e98ae6964b2f4c5924c7997a631e264ecbd316123272582cbd316122c1256acb0917a62b525eccb0917a62b6c4274b1397a62c245894b1b97a62c2458d4b2397a62c245914b2197a62c245904b1597a62c2458a882e98f72c5c63d4b19962e2c62600cc0117b12b266008ac8960730045814b1d98022c72673cce719292f6e6948bda9aaf339c4a84d5599ce254a6a9c4ef03f2175a6a8c10d1881353e2618d449423304c5088c289a9b04bc0988aac9a972ac453f81f50575352609981351559351e53d88449a8b134c22d84be9a8708242ec4d41989619bc6234cb18ba2011c0e78cb09a2b157468a4d3f9072069441d4b958bb60d245ca4d3d8eca107c3b14c21898e308269dc1d9014206e269ccb0917a62c6c6058a849a6f15741f2854c9a6b08d411b85e49a6715b42ab4b7386762dca698cbfd11a234be45d88be97c3238c4728bfd1176328a5f6cacb180e2e946934bad8666058c5d64c5598aa19b45f64d25975215d460d4d2d8b3a165a58bcbd3162e34b43ea8d2b1a4a2f82696cae717c134ae68187c099cf253465f894e97a71e1c0818788980330042ea85b313152c26584839317a533966728ce70bad34a64988567125d349e4df8b309a4b2c9463c4cc99992175a691c3eb07862f8a690c12906160bf2660c3ed072e330268fcc0b0f8534762e8803b05fe346e0808c12999f17542888cce9a3302ac054854c9a2f175c2778d1587762dba689c65d175d33c62ce8cf09a2313fc28083930b4e304a53ac5a709f52a8627d8aa109f129de53b8a75080d28ee51d8ab099c7338c2804d0f847a2ac2686c47d1565342e23f84729a1325c44b98b9112be258a5b9c07b19e92bce41c84b910752c865908af316e5341e10d821d1825341645f88d09a071f9c0a587e89a03245c144891899ff01046174c358bb22bac31e8c3499fb25644b14cfb8b9e021c60b4cf18b4a169c67885d099f31f9c24787e899ef203c40b4cf5820205ea679c839097620ea541c91715062462678c101057d2a1e5d78a8716dd33be0e981df19ad33b60b5816d155933ae0af8161155933a63f384890fd1339e44681f9111d339644684ef111d335e16d8cd699bb12bc66e4ce199c21762671c65709fd338610289fc99bf173c0ee8c1699bb12d42f34cdb921e247a5abc1d916ad33664ad896512e1335e16c85e499ab12cc5594c4f8966313a666cccd0bb1334e0ec85ce99a3205c4164ccf8baa0e542d98b36999b0b641848c34999706cc31181b898b7174c21f84b118b52dfe2eb8b4516860ee45bf4cc996862acc2758c4c998f0cdc5744aa98bae13b42e08b6e9807174c1a5810f18052a9e5538aa90b2130be2e88c2f0c3230c2662c3bf083a106a661c125155933061c68af4997f176c15985d8997b03d40858c409977116c2d9858c9973175c1d985c1195b175c2768cac996f130422a84be98cb17440a4804518c932d60848c4099670ac41578aac996317441828101185618846094caf828e052455849fd93fa1762656c5d70ab22dba655c5d905b60cfc61b4ca98bb20d2c0868c5c994f) (ReplayFast.packedGroup 6 0x35544168e149caf21446294adb950a20644164a2384e6288c56d4a33810e28ca581c96512e22c745814e5581ca1792729c1590672065c63a4c4984023122728ca231665393e1998101060a289415c4e4d860a3862725c5a71c312f9e0e2816317cd392617982f5156132d60b88cb49aeb021c6ba4c158142071c60a4e478ab2155a722c5bf0b7a179a721cbfd11752dfe32f8b7e994b328c6524e41892612545574e3f9aea173a71ec2f90bb60bdc7044c4181f231026edcddb0ba5372e1298dca9c7732545694a9d8ba212041c78a9c96af0f9c1ed8b570b9d38be3ea8e2e9c7315d42a94a97948a2a5a5f3c1dd17cd38be56a8e2e95530eec5544e379a52325a71acd01156238ce48b8285123138c60b38c389c5f2a1468f8ae497c323342ea88c111a22f82699c5191a6535be48b89191a0235bc5414e2d8912123c5594e0b9072382c41d4c3981ea31025b6c25316d9331e2ed824d198d28065008c389c57245c14189189c530f941c584089a2b13a468a4ba58a3215b42a94c07980e2e9258dc32d065e1792693c3db1c1f15c42a94dfd8a3215c46d94e079c0e37f26e7cdcf1c1e349a572ce0715ca2c6a69cce0715ca34e2652cdcf19492c265728e07161132366e78c8c973f373c5cf4c9d95ca381c64e4b0595ca381c5824ad595ca2b525eccae51c0e2f62589cae51c0e2c4a590cae516412a167038a84962b381c5728b1498f7381c63d4b179c0e2c5c40588209597383c5654ba59c1e2e92713cdcf11e9389670388089c47381c4034e219b9e23da554c5651551387e0808333058530e60248c3899ab12c466a4e1d8aba0f9c2a64b0b807e2c2a70dc0f7188138660808333057134ce2ae83e71a652fb61f384be9607383c5818bec9c2f29ec4114e159086203c5ea4c9f993e314a709c5d1008e174407b8c13860a304a6f1c0f91bc52b3e1498ace9c23232c6cd88cc9c1f17644d4834d13552c667038809163138364198bf29c1706940d08ab09c13058c63e4cb581ee32d2703c7fd02ca1ffa6a3c5d3104a20c46a34e058bb6094c1a48df29c07237428a88de9be7176c6f98c5e9c0335ec4b24dff8bb60d246374c6d83b2368c0dc4cc3825a330a650cca116552e865568ba1167631b26fecae5181617446ae8bcf163537ee0ec80b119952c8e5918ae58e461c9457280b30b9d332640c882d19912a361a48a8c9bf3238c6298d049bef15645878c669bb7021c6ed4df59b8623526f9c649176d37c624b8499155d37be1528c7c9a7b2ccc0ce8d3496472c8c5908d3d0e9d2ebe2eb8559175d2b7e0e2816315bd312e14285431895356e103834b1ab536266dc855f1ace155c0588d88965b314c4208850969f07145a74bdf82c60a7c1998cd914fe33c251cc5d1038a040463a8a111852336451c8a7f17be2ac2638c10d18e1314e6298b2c9657314c5954b2f98a62cba641cc5319052be66298af897572eac0b585d29897312c5584a358bb2081c5f48a3518b9371e0b181c71b8d37b659d8b5a9b23173c0438d909b1b16cc6c64deb8496147c2eb4d2798a62074640883115f233dc6934a2384e6288c1354de98aca0e442044ceb82020714675807502f531ce0b48257010631ca6f3c0ff05be0afa67bc84517e62fec67b4abd9a022a0c55e8a7e9bcb0ccc1a2825302c60caa6f1c33b02f537862d38581197e0ae26d2c3951b49332653d884095c7237446f8ae31a1d299e5338a6b19912f361ca848108e528ce2e981d9184a28cc5e64ddf946a30da6eec1930301376e0ec8bcc9bb3071466c4a2b8b9e174c03f81d9171a28ac6124bbd80fe2ef26ebc197032217926eac07f1709374e22f844f1b8e07142e84aed8baa30742fe8aec9503237454088de987b10ec258847d187931e62ea830f00aa306a629c85f18a62172672cce518f237443ee4c7998f21fd26e8c7e70fd2189c3ea4dcf91e223bc125851f0bad373627e86550a01340e3e18bd70ba21fc43f98d030faa2bda6bfcb0f1afd372e1238d971afe175a509c39b1426173a6e4c839034220ea6e3c1b50c1e06ea63ec5db0666364a640cc8118fa20e441d8831104a18cc4114b1f944a0cc46314bf582de34ea635c0f918d52cb65968bf495cf2b9c3fa4ce598f21fda593cb2719ca2c7c4644dc5964e23126e1cb27118536a605a8da89b832e9c2eb8a83091a122c5f74dbf9b7617626dec0b307ba173a6ddc3110b6e17526dcc0b307e2173a629c1d1099a1742613cbb3184d297e52f8c529a9f0f646a74db7851e2ea414a8db30b9d30461298c10998311346604db58bb216cc2ea82070622317265ec11f19792f061cb8bc09a8335042eb4bd797a62f5a6d9c55d07b615426d8c5cf00fe302259ccb390ba5315653781d918aa174a60cc5cf1762183c60c4aa18b4a2a825edc92b17b536be0298c389b5b07240e085e4984f2abc58684410926309a6d5c30105b20b026d4c0b71559309e21c8c269b4f176c1aa8bb69b4b120423a4b3983b22ce260fc5bf183d36860b181c702fd28761aa8d86944b0aa41558aac9b4702b40578aac99cf2ecc5dc4d299a52339a5ddcbbb0cca173c5d48da3062a0c7407c81010ba20d4c5b185d5144a014459d4d999b3e36642f24b1b96362c4c5428d030fa9289651281a9034e287a512ca25143a30640d68bb0970b173c60485fd1709287650e8a2102fd)) (q (ReplayFast.packedGroup 6 0x179a6b8c565071635c2579cca115e634fc5a787650ec62f2c0708ac31c15331e5908af694f32354725c8e71c4934b66fe874e9a6b176451f85d11a6a07140b18dbf1a5a1594276859d1c96117c22e8a79198e339c1d88b6f067a2ba463082591c61392e6df8e829a6b36fc22d8d349c630b2c7184d2d9b9a0f841f28bb31a592f9e0908be6947f0be451f4da991762f72524ca4903f609b2500ca01155930b60268c2c9ccb203c40b8b071cc9328e17c8a3e9c4f244448f4bdd97ba39c47138bf1119a328a51fc5d9147e36fc2e8845b1cf53a564078b051942385c5ec4d358b3a16425d7c559175e197c6264d3d9a7a066c69a4e37853e393251fca3f1c6e3a542ea4b4f8f8617446508bd919e639d673a87e69c6f0d546df85d90ba237342ac8db918ce0a7c2e78e370ba607645a74a4b80ee060a71bca3f0bb236fc1aa830f053e38dc5258da917f61f0c59287d50fba1564633874f16422bdc71185550ada173c6e68db917f217445f189611c9607645a74e4b8f862c946728b17103a320442688bb190a23344118831108a29346e188d5190e22ec1aa829f1b721564493834f0c5e21344bc85d11c9607146e781010666117c586858b05762d342728cef09f2367c1ff88e71d02388470a8cc91bf1292e3e18b2519ca2c5c2ec830f0faa1f741aa855918ce1d3c5908af71c462074640884d1c6e22ec6428a3f0aaa15b446685cf1b7e0a7c6e68db9124e0d3c3178bf912f2292c2e8880f1c9607146e7881708be20cc5f98b4d1cfa29340e988231b8620b446a8c87165204041998a730576366416e896111ce39847108e57117e23447388e14965311747358bb29c6f17646df8355053e17447258e4d1b9e11747358bb29b5334b4741857d1cd62c325a7ce4b08be2d3a70acb9112ae38546d48c911c6d35460918d50964f363c5a64e2d8fce38b43f44da9972226646008acb1662301c58e897112ca35ec5ed891f122223fc1a28c6f11f538c60e283551c6236a2675c9eb13c633aa735ca571cd531ae151815f18d5320e6418b2695f32be45934c8595f23212565cacb165138867108c8c9c2b38844814e259c422402573cae71c4933966728e24965f215c5974e238fe6388a52fc34d0bb12e866768ba0963f2c7c2ed4d419a82175a6a8c15b1aa12dd65ba85da96af36e45ab4a8d951a176a533ca6d14cd379614f8de494b7296c52f4d238a3a348a65ac2ab19692aa655485d698e7027c6394c4398863852664ccc91c292c2e0938b0a96ef173c0698b7697b32f645954ea185de0bb45584e499c9225b274fc4d1092212fa629c841193d310e6218cc89a2716242c38d1296132c246294e9d87c20f945574e9b8ada361a74cc1c502c606ea723c5711c8d2dfe5bf8a6699eb0ccc67a4e938aca16847494e97950a2c1a665c1d902de332a74ac56d14393a4e2658c1e9d2315642aa4dfb86aa05bc6fd4e2791ca389a58dccd71635384e2e881cb0246384a621ce07108139461038e5096932d246214b1b96363a32747c76501c21d8a73cc2951cf139ae52e8e6a9d1b0b0430c82ba961702bc5854d41877215246a04e558ec6038c72a4e8b8bb6094c6f94d6395822b8a703cbfb104935d66ba85ce996b047c65a4e818e721f0c7408a851586381a6cdce271b36358a6f2c3551bc92c664688e70987307645a74e7b9d0616442d38e7a94e70ce416d82ba9ccb385453d88409c7738ec2e74a3f947e17446df85db02020ccc22d8e649b9b15642a64e69852239a2744c5db053e3822681c91712323a1e14182870bc9304e2e88047182528fe51f8e871c1338242ed4b6d8bb60d145b64a7982c60ac41578da89d0f176414f85da952703ac6c54a3f8bb617442ec8a3f0ab236fc1aa81630a9a373c5498dbf0ba2176451f8dcf0ab20d542a68ab51d0e091c53c855906aa319c3a78b211a06388c2e881c5024e17646df8a3f1b9e15342aa85cf1b722ad40b181bd1d0e3a241a78315048e23ec4cc85a71b9a164253cce7b0b3a29e2549ce4b08be2a4c539858b1d0e2cec18a80f518720b1c15d8e6b19cd392e2c88e831c9529e6673858314f232b26e6ca931176249c2ac85d1038a21344bc8e6b19ce2c344ab84e512c22e4408084f91b9a0aec1c982df05b630bc58c88cd0a06232a744c5d1060a2f42743c3450666318a6e7cd2d1c96165a51fc29f0bb5293642a8b2e98970a246254e1f853e29fc70f4b1992121f0c5928ce51c4a2c642e88a4d147e07646be8dce9d0b1fc47114e838b2219dc2c64e818e721f0c2e88a8515ca33a45e54e7f824631c273ecc670a9a173c6dc81d9169939ee14f8e189cf3095c7344e7781020a241364d5181ea35425bac33716e928e61828a389ceb2fdc3f44da99b5206d2739c3051c3d348e1d98d229ce3238c7134e6f80ee2cca736caf71509373e2e988231b32373a6b9c16702d22ab2510ca21145a35ca735c3e11afd348e24a8d229afb245c48c8e35050e0a0c6be4e69810609aa724ce4912dd399e54288189ccb16346f0cde10b21398e5428bd49cc338544208a851a7e357272fc91712323404625c549189537e64288df91c4d39764718e2711fd2f865f08e2698b317440e2812118b1396e2ea81fb04662d7a6c0ce0b1586360272cc7e70fd2357455f8e2c9c2b206470a4bd18ba207145e84b039af626645814e159046) (ReplayFast.packedGroup 6 0xaac70d4def9bde176a6bacd750b9d36be10a8dae93cf279c72749e593ca294a52eca5d16213436686843b08d52cf66408b3c9d8b293457c4b3d967a2be2761c2951d7d3b0622d8e6c9ae72c845e949e38ba6208c5fd8c1a9afb35f40a6814f1a053a562a48d6296f307145bc4b05960a3a525ecc55f07ce283274ace9517b127ae4f589e31ae635aa547cdbf1845312e2eb8ac113e22acc6258a8e9d7f174c2e7808703b228cc6b24dd58b9e02840ec8dd49b37173c0508b769947328c6cd8e709b2f365c2ed4b5b8bb60ccc14f815d16b536962e780a116822e326d3c5db04a6369a60ac353182931c62ed833315d1393e4f581f11c9d33b66768c7115592f365e686671b493af625c81990ba53aee48b854112312a862b28aa09c8723342ea8c871916390c6e14eb983ea2ac2664c33319913ade069804d019d2d760908b5c998b13541cc857519893ad619e8c4699131f546058eb2967b33dc5264e2f9c5e2f524f6c9ed13ce176c1578b3c986717640fe82dd186532f61588cbc990f321c6448e1111a93aa614a808704023aa257bcb2315ed3ace3ee8e84946728cc2e94eb18a3e094c6334b6b96d62d02550c391154130862d98590973b176c1a2829f17392e962ae8ba49cdb16cc7414c1b9062211262cc5db068a091c6314d819d1e3602544cbb3151135666de8d670cea35626d9c5d90bb60cdc0b1824715d130f621f8c3c963317544658bf1163132be2ea8b5f184636fc6574ddb8ba60d246ed4deb9bd6091c6d985d6995f084c7414b839706176a5decbbd0ba527d64fc89f50ba203ec6578c5898cb169c2cf8c64941b153c33a854c959f10f42354a11820228426eec0ff1bb9325664a85db053e1762609c5d10202304a523ca4719e12d662b28b58992b06c40d78c7c980b301417282e91929294e07c89ed1ae60ccc66c4a25944a2ab459d8c4983e2312256fc35315bd2e0e1a28b8295df075c5774e99871a3a626d7c0a7007a36ba52aca5514a62ffc5674c51839a31426bac1d91ae92a1e28c8e909c3705cc70d4b158bb60cc414f8b5a9a2317641a3829f18692a4e14f8a92950b081c14a827495272ac453f8a9295cb176c15283531c1138666a98e1896e7073c5b94e2f964638ba69ccd3915ca1742743c2071d0d39866f386371cc1305e53d8cf30ba5334e509839919a6305a573cae70fce339459287c30f8218943f44e079c0e2a12671cce31a212c4e5898b149b5f279c6d74ea396263a8a6f6cded0bb5391e28c8e469623298458849ff853e176273ece7d0ba9332666485da97db12445f64c5798ae174a4f9c9f313de3572614c9f913ea3572743c34b04d92b865708e87175f2ebc2eb4a3b857e28ec6144b6b95822dac4ff8ab3067a2a1a60ecc1d141a306a728c5d51ca2081c60e4e2f9c5e39b25ccc33b03e62e62619c5d9186e187c6194b118ba22c442d28c20988b14446224a9383ee3a3251dca111475362e6c58a9301ce29fa610c43718413abe1f78ead8aea2b62755c5d1039e040468d8621185531e62ea830f00aa2c2463c4ea993da279c59d834904d53a9e5d482910a9d3a962ce8bb896932d242ea4e6d8faa17443e08c0b1cd9377e6ef8c5c9af317641a38d789813173c06b828d18112cae2ec8b2b156128de55881f5146d3a8e58a8e569aaf24746ab4c9f821e078c0c74bb18b9e03445d84b9982022e625adcb5b0bb529ce53985da9c2f03d469e8180961318fc6114c43853e17626d7cd4d1b5d33de40b8d47106633da593c1cb164d2c565918bd30fba3a1440c8b1518862a12544c59f0b1d381e5828e0697b320945ec4d6b80e635aa652c8bb194932e62eb851d197130ee2eb8c3b15ae15745444d5d9aba302c2e84d1b9a36174268ec5d1039e347266bc5cf14fe335c02581d501ba2bea732c1c702b234ea542cb2317a61f747428af7150a39944078b051612385c64f4c159a92305274cc5a91d312d6e1a38b5a965729fc0fe8c36991b15941c884069cc303fc16f82ba95df174c0878aee9bd30ec46f44d6b820235aa539c51f1991343e1228d0e9cdf03fc7374e7d846639f2594cb9f191d34f6119823917e634f273ec1fb183928865108ab097e7068c0cf8ab0997b059c65e4a358bb20d1451a4df98b82345a664c15d06922d6a567c343159d37b61a48dec9bab173c0688dd49b63173c0688db09c2b21045974ea18eca1d8c0708ea09b9f32fc2c64ea1979e3a8472a4a799b8629e26b8c3e31ae138c64738e209d2b32845fd8e9495d3176c14f834516b5327674a8c9d17f6328270cc4ed1c3139ee2e881c51cf538f671e85d89bc337842c64b6f86a6176a74cc4ed09f12bce2c084f8994b17544658bf1194939ee0808c28966333cc6ddcd3f1ce92afe5718abf15012b0e561891e9c7b38f42ed8dbb0ba2146c28e8b3106a62c3473d4b318bb60a7c7044ca38baa23345fe8b1897db134422d8bec9c7b17642ed8e3d194617442ed829f0666058c74682c518c1346e0e78d1a9d03173c3a78e8095972b2c5984bed89862fb25d8c081176138e62ae8e38958b03745624cff8ba238d46be8cfe9cab39543b24e07993e381c5844d359b8a23526b1cd63150138f671e8d349d03208c2e9880f0faa1f0c39c8b2315ee3a045ea8af295bf04a456f860f1d3138e61ed8e389587392c4874d559aaa395a5a7c485090e)))) (q (q (q (ReplayFast.packedGroup 6 0x3b342ed8163066631d40e285cf0baa16cc1a48ddd03223bac2ed83490ba204040e28333122e35f471a8d0318560c041308e7b1a3a318a775ceeb11f6091c6ff8bc9163e34740578c389dd7255c48488cb17a6203c6728ed919ee293469a8c7b193217547758ca7192634a42ed8163066631d40ca8e530b9e021c0ec8a7b038a1d3c5e18cdb104a2f6c0c28e011dc6386c64d895918022e1c565890d180e23fc58e8b1912e2279c6d18a089787255c5e98ce51db231ec67b8a4d19322e7c6478d291196205c4168b2d194e336c5ed8e011dc6326c4ac8c01170e2b2c4868c0711fe2c7458c8971194625b45e18ca11d4238ba69fce890bb12f5640787c30ba21f5439c8af717aa3b6440b882d18a634fc6ce4e639cc6347c5ea4b31901e1ce476c8817104620b43ea8b309c2b203c39c8ed9102e20b45e98ce519ee38545978d811c5d2b562ed8c1102c631c42ec4c6998e21762590ce1516422cba766c74f1d9a31a43b28763179e108c73a4b3196622b545968d819a4a36025eac73917aa398a6cec80f0e723b6440b882d1b3a29a45358c17179536764078ed9102e20b43ea8af71cea36745074bcb97962992507cb131b02314a5eacce917aa36745358bca9b77203c3ea8c531b762c4a634cb3118d2283c68f8d38958b167c227859495e716145794c699db62cc2621c5db1886176c0b185d716ea1762504c5cf178639245048c69051a17946eb8ac4998b33145a44e8f9d9a2cb456a8e8f1c152cc6411882d0ba62cb45988ecc9db32f4c76c4c5d91f629e2637cc6f0bb5324608282df05ad31461978c5095030a540438eb698df31bc5408c910ab23ac2684c8ff160532460b18c710bb12c0e2ec8b9112ae2584581890917f232447138d0898df176414f85d702c617641a28c6e9a9b25e458e4c1f8ab6132460f4b519416336a540ca810b9e07740508b51038e2d325a8c5cf16a231cc098834f06a217641a28cb31a992d4654085cf03ba02845a84d4d8bb2173c0ee80a11a9a08146708c5d1dbd3bae5f88e309593113c7364c5d8286051462e4ee392ae3b8a684cd2917b63ba64ab85d912c22e447744ee39dc6342458e8c0715922b2a581cc93121a34a45278b0294c724345318e5c9607325c5ed8b029dd335ec5814ac995923b9e64d8d7b1722257a772c9591dc5326646585d517e2322a6bdcd7b19313b8e6bd8966949f24444904c93921e324a63fc90f12412c1e5838c7e962f2c5c63f4c81960e3202686cb17190130064cc8c00980f26646034a6d94da343259bcb370ba92c262ba8b0894a329445274d3997ae34e270dc1231c35282e5058ca697af2c8c5eb4ee1973e324258cc8bb16313b7e6028ad294cb2f546294a79917617544658bf114f12c6645f8b18966f143c2788b369cd339a45564b8b8afa2e2a5a7c9091926323c4878ba711f63b5a75dc5d9061e173c14a8cd717d12efe5df8ebb169d34963b284250ec5380e41185d317c239c47018c9d14d23492540c5db150217640b78a64946f116c2d98e829727116c5c94dc18eca1d8c74784251cbd2d3e5a78dc09bcf0ccc6f38a3695032fb42e94a658bb630446384ca79196175469a8ca6996b32d459d4e9f88b63a7a561cabf15852fa62ec829f17d1328e46088d1194527de1998e609bcf0ccc6f34ebd90763af441c49f993f227dc5714a6394c629945404edd94d629b454049ef93de27c45714ca797e2392a652cca5194d34965e78d62961317545d48b091a49283e74b8eda9a571f746954bc599aa2f1267dcba90aea33ea5e2cbc51565380e7388be11c06283a712cb5b1c41282e69a8d309daf22fc76b4a159cce3a5a66bc5cf14fe037c66b4a0f9796327276bce4f1dad3b567318ed4940f16b42cd85909b0f2ea41488d8698f31754103829518f1303e0ba8173181d332666485da985730ac5038a0f0b9e021c60c4c2b9856285450585cf010e306268eccbf08be0bec2c64c2b986230ac2e882ff0b66117c2d38590998717445568cc31a39388e3ea8b3d15aa388a698ce4b1a62389276dca7b16592dde5d48b769c43278c4078cf69d97284c7654c5f8a3e317a6cecbd51cc62f3c73a4ae395c63672708ce311c22388276ccb2319121f0a59ec7d516793b5e7258e251c2338444684daf9b5e2ab2508c5d1038a2842504c5cf010e2822580c5cf00a22c0276acc531a093b4e5ac8aae9a4f157c6934ed1809a08c2711ce671a3e2f5a742cba9051e15525b8ce4901b22dc2591cb231d0a388c6e88af6987f398c6294b4b969630fa767cca11aba398a766ce97165a395c590ca7b162134ae7428d2b16413b2e02a84709cf30d141038e7896eb176c1a28b749d9329347214ec7967631c2588c8231cc5294e1c8855f09f5321e15f8637057529ce2ed833314e52c865908e851c4637446634b3d9ae61f747118c890f86331a63dcc7b16793b165838a551902351c7624e2591d23892710c8e91c4137166e28c869c9f371446b4dc39b86321a597c843165d395e4218e5695cf2b9c40d4e0795ce207258bcae7162d3396672881a94ab339440e4b0799ca2c5a69ccd39160d2f5669c8bd497af34e440c4b2396462f5a5e9cb2317a52c865908bd69a1b29a46864ced9b1e33b2527ca4f14a928965a98a2496272c4c7034cc587b6331259cc5d3010e2ce2624c211189137ae1298dea9c37) (ReplayFast.packedGroup 6 0x31f45e383551c0931f663e8bd90a3637c46a78d670bb12d5e6c985651d2e0eec5ab85d1098e37a47148bce96af364c5e38b571bf614646fe85cf1c8e0d4c5438e6b1a6e37bc5d48d59069e0d440ec85d91a220a7c5808331162a094412d824f1d1a36ac6c78ced1ac206f402881c3143e2c6c06f8a9296033a5c6c98b571bf614645e38e6b0bb20a7c6fe85cf150e34dc6ac81d90aca0eec2968b01171e311c557833d157237b26f7c59d19cd391e6fe85cf1ab2332a6fdcb57178e364c6fd8e470b9d2d5e5e38b570bb237bc70a85d89bdf173c0ec8ea91cf2286c6764d678b9e3aa40ec8d5b1cf2365c6768d6716012d5e1a48df304ae09546e58d8f16ad2f1e5e383531bdd2f1e2e98e9717da17646c98bc70aca31a41aa854d0a3e31c25e3cd9318d20d54735892706a20d3c411873917a63a5c2e98bfb160e22ec4268c8512f22f1c1dd8dbd07b60f943a78bcf191a146463a8a87119a2ea452985d90f862c8c52a8e21149a370c6fa8bfd0b9e01540ee8ba3143e3aea5fec7d515ee388c6aa8bfd173a233445d88bf11a21ce45e98b2314aa3884526856511f6299c76b8e031a11323674b8d9318d20d5473583e5179e0f6c3a785cf124e174c4268979178e323474b8d9318d20d5473583e5179e0f6c2e78dbd16b9323652987c30bb232345a74e038e72380c73889f91cb132365ce88fa94a715941dd84c70722294c64685a51542113c53b8aa5154e3b4c2c88a6d1772335454a84370b622acc25084211c892d3e411873917a6174c5fd8b071176321476c8a551c4229346e18b9f0faa24244ab8af71c46355445f8ed7169e2c0c69488ff1dd22f745ed8cdb122e246471985431cb2370464e4c699d1217625e7c5d114ba0e442d28ed29c471ce476c8e231cce1d943b18bcf084639d25e3cae51b262f1c6e58c68978f13b42ce8bc707c2339a6c9c5d7173a17625c0c3af17013ae61f283e117653a5e74b85d7148613b42ce8eb906aa0d4c5e38e6b19cd3a5e5218eb91c9a3a943258b750bb1393665f8b750bb13ae674485d899b304041998cd91d723932521c5db02c6176c1998a431d2e176414f83451b262ba45ba82550bae35a428f85cf18d60d3c1a881dd1b463b1c0278d8715a6337c50f826519ad27be4f78bf31b31335e66b89fc94873a5c2ec8a43192217542ed816318d60ccc18782071d8e2ba40298b091bd532462ec8e97148631e42e74a438bb23a5c6358a430baa0c3c2ed8333053e058c74482071bca3b1c574834500a6147c6488c7d1d22359c6db8c231c2a2eec2e78d0f16ba2cd2521c5d9173a175a500cb5314012cd62e88a538b4a294a618c1c5024230c2723c3db1c8d28f648689ef1cb92d760e28b5c9d733ae407f8a3d190d35a62ed85751bd62ba25b0cb5316c1286e0578b0098fb0f9c6e64e979d2e176463e8e158bb60ccc0b1835507b636545744edd94163b747254e978bb231f462185cf1d2e174408081c50bb60ccc0b18355053e33d466c8e1516b607646a88d97143628746b38d69175206f40938d8f166a080c5218a411d52175c51f8a8b1d36307270ac5db02c63a5c2e885d91c2a049c0918ec79d8e176a70ac5d30e9e173c4118e151d2e398c39c8bd3101e339476c8cf71902320c6e28d0b18fa176c1aa892702c60ccc4bc85d9147222ec45f8e4f1c222e7463885d711f6365c70e8ed7109a3a046d488ff160528e651c85d09873117c22d8c389d2f173c68585d918fa310c5b1844f0b4a3a5c08081c50bb60ccc0b18355069e33d466c8ad70b222da46df8b1318fa176c1aa8e9702c6071467a8ad71a16169422785911b7e04041998cd90bb2285c2b2839116c6310c54385191752176c14f81630b9e081c5ce8c7117d214b41338a7f189a01344f88e19184618fc1228a74962739e41038c71052a2fa46cb825514fe359c6c7804d169a308c590c23f19dd3a5e50b8c7d1a162d8c2d2844f181625e42ec8c43101e1ce476c881717a6339467b8c810faa1f0457b8e971642320c72185db06aa0d441a785911b7e249c2ed829f02c623343a785cf0e72081c5ce8c7117d232ac47d8d9705b22e7c6b48e55109a2c4c5828d351a622f846844a178bb22e742eb4b6180a22d82685cc7d06a6176a5bdcb7b0a12133c6854de987c237a24f8c5cf13e2013450b8c1898fb31f42ec4e0b9c9634c44fc89ef1c162cb263ec5db053e058c63e4ebd974e3af42eb4ecf901e34047198ebd1d9d2ff67188e1117fa34ba76ec80f13f227bc76e8e0b1cb230fa5cacb95151a365c71c85d69cc7203c3a785d110461f5439c87c315ee398c2e78ed9102e20b42e98c5317aa33cc6928dba9d7b3af46e48d6e9887175462185db1a7e0d541a98e6b18ea2b54736845d0b3a339a56ac5db0baa2b5469f8355188615741a98b7d0e9e173c4bc89270e722f4c4078ce51db2213463d8cf7149a326446588170faa17645ce88fb173e3b34411882d166234047198d5d1d1e329c58188ff1632328c5b18e809663203c39c8ed91d9a174c2ea8c4315aa176c69f835306aa17645e98ce5109a31ec67b8a4d19322e7447d8b9f1212255c2ae8b7d0e9e173c4bc8927191e34a47748bdb19b6329c5988b630ba131d628c8e9a9d9b17546218ad50bb634fc1a9835512c21ce42ae8b7d12f2249c1a7835116c6203c76c8817109a17443ea87c315ee)) (q (ReplayFast.packedGroup 6 0x3ad263ccc790bb2176c14f8e0898f3176c2eb81630aba31e428c8a430bae31e428c85d70bb60d4c1aa8e6b1a6e2874673852d1a25290e5218b550bae290c1dd85db0bb20a7c6c985190aba3a1c2ea8e371616354c68b8c4d1d8e126c24e852f0a62354462b4b558ba2113c2e884c70bae0eec50e852d188e127c5aa4bd39cd634dc6734c798bae364c2ed855d06aa249c1a9897906a20d3c74385d918f2058c39c8bd31db2295464087d5119a17545b388fb121239e46e5895714860a7c1998bed109a28ec6058a29042218fc5a980f9190e0b6c16c82e11caa30f455e8af701f2175c52183bb0bb60ccc2ec829f1d0e175473c8d930aba081c14a83451c6e363c1828d531ada308c638804d0a3e379c73b8c4c95ef1f0457b8e671c1a29346418e43173e323c6948c711d623ba43a78ea317b528a66e58a430bb63a1c2ec8d9302c628ec263844f053e0ccc2eb83bb0aba0d441a28a290bb20a7c1998e610baa39e41038295068a175c71b89e71672363c18281011aa607d46b68e511da2147c6264a299452040c5aa4ea39d462d42514ce610baa081c14a8c8705ba0b6c16c8bb5010209b41408a29145a36b40c14a3b9476290a6e5c5d90bb63a1c2ea8e7906a6364c1038dcb197e32ca6e5c5db06a60d546e58aec99670ac46598b5316162a642e88dbf1589372e74385d91b26113c2ed83450bae39ac5448e8307ca372a576c5d90bb63a1c2ea8e791b2617440e28aed04222d4c6c780f51a0d2bb62eb85db06a60d54576845908ba2c3c75c4aed8bae364c2ed855d06a63a1c2ec85d5040e0a541a28aed077617046de8d171bbe311a576cd931d0e17542e88b0b038a176c1a8834f06a6058c5768e829bbf28fc6ef8e7d1da12bb62ea85d9040e0d146df8caf15da0c5470b8b3a9b97372c6574dbd8bb20d1428f8e83195f17642ea8207052a36fc5b28e511bbe18fc511804d195d39462ec8ddf1ca13a1e7438e890bb13a1e2ed835316c6175c7438dbd1a6617446e985db02c617641a28d9304a60d545f38b6d13da310c1588e689ba7176c2ae81630ba22b7c5218e6b1ba6364c2ed85d1038a058c56f85d9068a2d7465e89f502422e5c05780ad1b463a9c6e58cb3157633841028a2318ca3b026e9cc431cda2c346e9851b14b6141450e4ec1961a3082699ce871486176c69983531d8134ce2ed83e71b96058c7438a430bb22e0c51b4dbd8bae176c6de835518e936f67438a430ba2175c2ed85d91b7a34cc2eb4dbd9b7a058c5ae8b790a3227b46218123024e363c59d8083150a14fc61d4e878bb617445b385d71d0e2d142ed8e870bae0d5463a4b4597da2b7c1aa8e6b14762d1468ac5d70b82146c68a4a3b8bae364c2ed855d0ba207140b183bb0bb20d1471b829f066604041828d5303ea321c5e88ec718e2048c70d851f14760b246268d871ced3a1e74485d8968b16cc5868e82967339e45858a2496cf176c2ec8d930ba60d1c0ec816f16ce021c59c8a3317562d14599c0870baa2ccc14a8a2d1d0d2d162ec85db0bae174c5b38b4502de300c5de855d03b2021c5d58b39068e33ec28f8b5a99f70d542e9808702de07642a68a1d1b0e36e46c18cfb152e2cec0288a03188605e45a64bbd96ce174c5a281d90bb2021c5d585db02de0d1c5198b391b262ef459989ed18da05e40bb8aef1b4e2edc5ca8a1b16752cce2ea8d5b1cf20a545998b6116752d9e2e985db03b217642eb8b6706aa37f463a85d514362a7275ccdcd1d723a925b3c5d916ce174a6dec0b11b7a2e9257ec4c70aba2bf2559c35518e92d162e985db0bb230445ad4a9d8ba605740438c7117562cea4f7c4c713dd2bf62eb83bb15fa2a745a24bcd979a30f45594ed1840e39dc5998ed1156139a61038b0b1cd12bbe2e98c4302b22bba4f7c481071e2b3a662cce9198a175250dca1b0b9d2fbe5df8bef099e11da5cbcdbd07ce2e5a690c2ff053a34826c9cd9302c6176a6c9cd930bb531161ca8c4493f327e44f74e978a6a315a542c34501062a126c9cd930baa3a5c7458b8107ce289c74f83490b66116c7148dcf199138a61a98df29d3f0f9c2618e9f0ba52e061aa8e8b182237cc1a285d89d173a2c74b8b810bae2e742ec4b818ba2131c1c8855f17020eec7148bce9d172b946c985d51d162c8c63a85d7173a1762591cb23173a1762591c5d911f6364c46585d517e2213445d873917a62d8c3e18b2314aa32046428c8b173e175c4848e8b17121d3c2e7892712f23a5c55489571c460a7c39c8bd31b2617545b187c3164629547458b890b9e2c1c043834911f62d5c1a783511212249c4bc8e971552213464f810f199a38ac53c8a4d1c4a365c65a8d871b123032715c8cb0baa2fc445d8bd3164629546408c8519162e7c4ab8c931a523ba45ed8cdb1c56375a711c7d515ee388c7068a4d14f2324c5818d2911fe3ba458c8bdb19b6245c48c8d010a9239d46e08ea2960f364c2ea8e8b17121d3c2e789271d2e2aa447d88cb0baa2fc442688bb0ba62fec39c8bd310462c1c6428c8b173e175c484897912ae2d8c3e18b2314aa38845268a7919262c0c69488ff1dd22c645ed8d5519b637045eb4b579d121762745c3551d160d142ec4aa98bb22e742eb8aa90a3e31c26c9cd931d2e2d5c6b884c30aca2f1c2e8839113f617441c88a5d0b4a2d645574bc79b263a5c5ab8d71178e) (ReplayFast.packedGroup 6 0x32fc2e8834914e617642ea8eaf0b9e07640438cbf0b66325422d85590aaa15345d48d83097a36446698db114fe11c456e8a9115d635dc6a181ff09ca2cdc6678b6a98bf3a645f685d29d33176c74c816f18be365c63885d89b3f3a0c15a8b649d87173c0508ec30b9d317e62f8e991b3e0d2471685d70ab23a4468c8c671752173c6c881d901a603446f985cf010e07646ba8d19069205bc5b185b30ba2072c6658b4d0246049c68e8ded16760cf45f58d6504e2350c1118d41199e312a6f9c5d51d52303c2e88b271cf21762607c44f0b4a27fc607859098bf38b42eb8e99054a05bc1a4835318be15646f9825504ae35246c281d918ce173a74cc5db15ca22ec4268c6f0faa174c5fd8823162e32146cf8e2d11f6175c4938e99198a365c0b18c710bb13a662e887c118162d8c74c8b251d66175446689571c0e38845268dc31bea2af2662ccc515ca22ec4268c6f0faa174c5fd8823162e32146cf89091c5a175c2ac88fb124e373468c8c671972173c3a78957167a395c7108a4d1b8629e43178351069e338c4668df5157a1f0c66385d912c22e4473c8c7104aa363c76b81cb109a2b046748cff15b62ca45968e0b1a52341466d8bdb1af53b5e76b8bdb1c02324c6038acb1802325c6948b29173e245c48c8d011d2a392a76bcdf511f63b5c5968adb0fce30a46be8ac29daf23ec76b8d0511f6175c66d8c7f14c62a0a6bdcc7302020ccc0e58ee51af630045658c07192638044af8ae904aa2c9c6c781d319fe2e1c4868e5d15c627e45254abd9212113c2d289ff0bb225842c88345172236fc5b28a3505c22af461e8b29157e3832671ca790c5e38b42eb855918ce173c6e68e91198a072c6cf85030bb20a7c73c810118e209546c783ff19c629d470c4a799d121762662ccc51b2e058c63885d8998b38b447d8d9f121222ec4268c6f0faa174c5fd8823162e321446585d517e2322c57285b316c61f0c5928cc51c0e38845268a79173e072c2eb8559124e37347488c67197215cc3a78957198e34a47078351069e3a4c3ea8b17190a2fc46458b9f124e34a42d98b63158233a421f8adb165a341472e890d149e2f6c7728b8719fe117c61085990b422fba749ce9307fe0fe42ec89611722325c6008acb180e324c7008bdb19b62a0c5df8c449c1f3a242ec4d9f8bb6176471685d714be175428c884d0ab231bc6cf81cb1c1e2a1c68c8c67175215bc14f85cf1a4e0d1c6ea8d9b03b22fd46888c3514fe2ac45a68dbf0c7a2bac22f8add0b2216942cc85a1147e354c0f78baf164e2f940428e3f14263b2c54d84749a4f31bc71685d70a32373465c895711761f546938ed5190a156463385cf1c0e17645c8829f150e2ea468c896114be23342ea8bf911f6249c2e988231c422fec5268dc31a5a175c28c8a870ade15a46e6844f0b4a2ee42c885af159a29f454a8c26959b175c56685d319ba3a5a696c7c31a5a34845348ce9087e2b6c5968ed71a0a3b846948c9718022b2c6038c931c022f6c71385331cba14d46b18c551abd34863ea85d70f8634b428c8d271daa32147038e21149a370c2e98bfb104615646e68a8714be23342ea8bf911f6249c69085d715b633e45bf83bb07f22d0c1e08c4e9a432cb46908e3d1aa614b45d74d9f8bb238b42eb8a5f0baa146442685590ba22b94543844f0b4a0a7c6338ba90b2236fc6cf834715e1367e2ec8e2d0ba22e4445d8c6f0faa1f045928c0b1d663b546428e070bae34b47338a4d1b86113c2d285911b7e156428c8c670e9e173c5438ba91a320a7c4b08a5f119a17545fc88fb124e174c4118bfb178a2cb476b8d051dc23a644ab8d29192e30045658c07192638045ed8e271cba3a2451a8be91b3e2b8c1a78b8a9973175c2ac8cb91d4a16745798a7119cd309e1f283911da534864b08ed71a0a3b846948c9718022b2c6038c931c022f6c7138e5d146a2afa74bc5331d2d383e71685d714be175428c85591c1e3482578cdd515e12e2e6778d5e9d33113c2eb855919723a645c58c2695e3366c61a4c0f9b7e30d661a8b2a9a430d4c6908c0f15e1297e2b685590a321552716cb9d0bb134b66968cc69a4f349c59e4b7f99f22dfc7164cc58faa2cf47598cc50e9d2af61708c3d1579316e2ec85d318b630f452f82e1186d349e693874e978b2cf43ea85d10f82302c6638ada9d5b02846dc8ead0b9d383e0508db91c1e173a720c5c1098e10f47208bc49a1b2b9c6864ed59c0e343272bcd2b1c0d2c4650a8edb1622395a6ecc1631bb139d666d8c7f122e2464680890d0a9239d476a8e5c9437076450d4ee7992e2f6c7008c011926301c5654c49855209546244e0d9a52392c7064a25853e2892772cee51dce30045658c07192635345c8895f19f932de2698df1196d31e62ec8e890bb631e42ec824718e2058c2ed4e0d992e336c6008bdb1c1a2b2a63cc5db18f2173c2eb855d0c5e17647588c709c1b38046498c069a572cf46b98d2a9a9b25cc6a64c9392e23532600c979180138c67188c92973f2e7c6494c8f9c62323a733ce671c192dee2838b7a94a30d445284c319862174273fc16b1cfd307e2d18c1e94a3077c5284af5898e2bd47414be3889e167c2638be31d062bd667383e507122bd42378ace98f317642ed816318f20a7c5ba4a858bae345469b8c26944b175c28c8345144a2cec5428c630a7e))) (q (q (ReplayFast.packedGroup 6 0x37345ce4adf8b9e2b7c6f283e71b992dbe5b78d97170617625ccc07b17da17440e28b990676378c6758cc2973b175c5ce85d89ceb37dc2e74ebd8ab215525a5cc2913e637342a685d70ac22d2a6dccdb907de06d2726cae51c99336e47d85d719b63af473a4e4d9c9a16742ea8de518422ee422e8e6b176539b622f8e6c9c9b16742eb81631c9a2ee26b5cbed1ad6363a6f2cde50bb1346e2d38d1a9d9f071c2e88d8f182530c602081491861378e0af8de293d70ccc4f54d5792122e1c6ab8ecf19492d2e03d8247066e2d2a5f6c5db0bb237945f64dc786a6371c6398d4897db17645ce8bed1b662f0452c83ef14c232dc62f85d90ba22ae41828ee69783317c2ec8bc10ba2384c1828ee69783175c5e08bed98be176c6288bed0b9e29442ea8db3168e2e4c2d3845b1cda176414f808703b202842eb8d8307ce36ca6c1cad91752360c6af8de6968f173c5f685db0bb205bc1a98b4713da095c60a4bed8ba62fb46d94c5185160c0c1a78c509dcf3b9c2ed4db39b6637f25e0c3db178235fa6fecdfd0ba228cc2eb89ff0b82113c2cf8afc9bfb175c5198dfd1b1627fc57285cf0142072c2ed85d303b22d3422f8e6d0baa048c6cd4a8181422a02519ca330bb6362c2e985d713fe05bc57285d91b3e117422c8df69b3f176c2ac8eb11b3d28ce2ed8d8b0ba60d244ff816f15ca317c2e781d9010e28cc6128ea90ba217645d58ac916653aa62e981d90142072c7548b4d0baa117c73649ff8bb6362c2e98c5f13fe174470981cb060a279c6098bd11b1e01cc5d049ff93fe31d46fe85d698eb176c6c585d30692173c05089ff15ca175c63a8dd5150d31d663a85d493ff175c6c585d313fe31ba754c5d3069205bc0ec808714660a547548c251d6e095c52249ff87b6176c4ff8a731b992a060ec8a8098df176c6c585d302de175c572884d18be31bc2e7874f0142376c0ec8ec30baa16cc72b8bc503962d3422f8a31024e16346e78e6b1675395e0e38ae518de317c2ed8d8b1d8617542d988cb109a1f543a78e57167a351c5268d731d8a174c1a4816f0b9e28cc04381d91bb60284484895711f6175c69d8b4d06a20d3c22f8a310b1a373c7358b3b140628ac5c68da512c22b8c06a80d316e238cc5054bc5904a174c5e28eda96770eec2ae85db0ba60d242e7808702de076461280a1167637b475f833d1b0e3a9c28d83e508023a7454f8a95167d3b0e2e9834902de173c519808703b2376c05082951d862e1450d8b41055628c45178a491736321a50dc5cf0ba60d240b78a1b16763b0a6cfc5db068a0a7c6cf8ae89d5302840ec8ea9164d282e4938c8b14162e7a773c1631dcd362e6c585d118be0c1470985db1d1218bc2ec8ee797a23b1a744ce890bb12e7e5cf8cdb1dcd362e2ed8d8b0c5e28f42e785d918e20f6c6ca4d8b9d12176251eca3d1b162b945f14a87950e2ddc6074c2d81a630b2528c5db0bb20a7c0508c4914a227a46cd4a3d8bae362c0508c5f147a176c73c85d9053e0ccc7308a1d1566289410a8051052a2ec472d4a1d9bfa175a512c5db0bae0eec2ae8519144a2ae450e8a0d0a5a2e3a73cce890bb128362ae8e9d1419362e51e8ae5089e175c2ed8d8b0bb239e41038bfb1d52356c732834f063629446918a891d062ad46df8ca915592fee2ed8ae51b16176451e859f17f6213472f8b2d089e175c503862f18e2365c59c8d2315e92ce64118c6f18be175c2ec829f1892081c73c859f0b820284227874f178a2ce45938d150aba0eec5428df913de386c5378aa314ae125473982c718b63902528c5d914a20a540508a1b1b222ab46028d789cb7396c5da4d8b947a0a5405085d715ca176c6c581d90692021c75b85d91ab615646078eb11ba9362e2ed85d7147a2fec4268e5f165a281c1a783510c5e317c624829501422b94637844f1046176473c8345053e31c46cb85a50ab216447588b650e9e0b646c58bc5060a2c9c71b8e1903a633bc110821f15c22b1a503ce890bb1397e72f8ae50bb6281c58b85d8940f176c5038a3d1d52076472f80a115ca175c6378c0b109a1f544ab85d91cf2356c59387c1164a32247038ed515f229347338cc70e9e15747584a0795ca281c2ed85d9068a397c14f859f0bae17042278c5f0b2232b46574b178b3e175c2e08345089e317c14f8591195e32b66cb83bb1959281e2ed8a070c5e176451e8c6f0faa2fec4118b171cbe2b942eb884d12ae2be452689e31cae1d3c638855d1d612be646688fb0bae176c4938af91c8634d455e4a079d12176272fca3d15ca113c72f8a07183e17625becb3d0e9e15745be4c1f8bb618bc63785b30bae307c2278c711b2e15741dd8a1d16f616f46238aa3155615145e64e5f9d12176251ec5d515ca2d8a63fc90911f6249c5058d05173e31fc773cd291dcd31fe48488fb0bae336c63f8a3d1cbd29165228a20985b010c11c8c2c95fb175c28c8afc98bf317c2ec8d110ba239fc2ed829f146e3a6464a8e2d0bae15646cd8a7318cd366e2ed85d9068e0a7c0b785cf1baa076414a8087143636446cd8c0918ee37b406a8c35069e0cb45ff4d1198be176c2ec829f146e344474c8c9515ca116c71685d70b4a16446df8c331982173c0ec8b41010e2e12660c4c10ab20fbc6338cc11a8a146c6f84a378bb6317c74c8ae51c5a175c63785d5146e2e4c65d8b630b4e) (ReplayFast.packedGroup 5 0x3124199829f068a318c12b8c131d9e365c5b98b531a6e39ac07c89e5151227dc6a54b5f96c634f42e78c7914be38c4199829f068a318c5b98d971b6e31846288163040e2d7c0288ec701f2279453f8eb9190d34f6199829f068a318c5b9855d1d6131860b1835106823182628cc51066634f45d68e6f1b4131ae6358dae94bf058c52f8c1118e1297e14f8b730baa297c484834517e215644658e310666203c4938c79109a39345b781c702c62dd462c8c6312ae17443e189e7196223ec12a8eb11ad62c9445d87d516fa3ab42e7874f169a339467b8c7b03b2331c5268c8f10462c4450a8df51dba34a466d8d0517b639745c38ee496eb058c5ba4cb198f232c42e8810118622e6475e85590bb60ccc14f81631bb233c453f8e8d1aa613e47558c7907fe153275ecde50bb53aae6cb8c709733175c5cc8b7299e331e42d38cf11d5629fa5bac5d5053e2dd42eb8c711b2e3af42ba8c790b9e289c12a83e70baa371c5b14b738bb62dcc2e885a5177232fc2ec85d702c62dd263dcc7b1d922fc46454b738bb638c463c85d702c62dca5c3c90d170d3ab60548eac97332e6463c4dd997da37626d0cbed1b412eb65f68bac9d9333dc63d8ec897db2fb463c4eab8ba201047554a05940a2a62609cc7908be113c60949e793ce17425c3cb8717f2355a718cbed18f130c661885d0991f17545f888cb117624246fa8c8f1c622e9c62e4b6f98f2176c5b78b9d1bca35742ea8c0b0b3a2f4a605cbed181617440e2816319ea01dc0808b6f1bca35742ea8b9d13e617645ef8e7513e6176453f8dbf17d139d62c8845d08b239d405085d9053e0ccc60585d113e62fb40e2816319ea01dc53f8e8d1aa6258467c87e90fce2fdc60b8e4916e633a46ae85d5185227ac55f8b6f1bca2e742ac88bb119a37444078ae71a1a116c22e8459187221346fb8823190a1d3c60d8c8b1a56305c0e2816319ea2b5c4ab8de5101e116c22e8459187221345878823149a31346688b43165a31fa4f5c16317da302c2e881c513e633d44f58ecf060a01dc0f88e1f0bb1279e4f589e697a72ee42ec857f0afa32fc61489f317a639ac74e851f0a322c3456c8e831752081c1a28a2316c935765b78c0b0ba207146ae8d8d156e279c7368c129b1b35745b7816317da302c2e881c513e6363455d89eb1d9d279e2e889e71d9d36362d98d8d161a32fc7418cd89abb2e746f28e6b181617445f68b9d16de0ccc0808dd91aba27cc0e28de50ab23b0428d84e5169617645ef83ff09f13b062d98d8d161a3b0465f8a471bc12dbe5b781630bb52dbe5ce8c0b0ba22dbc2ed8adf0bb637941a98c0b0ba207140948db916de)) (q (ReplayFast.packedGroup 3 0x16446108c511b7e36d42e78a31140a058c7634dd9853e0d146248a5f040e17440808c79039e2dcc2ac833318c637642c88d971d623a146108dbf146a2cac2e7804d0082308c50c8c2e989338c4624833318f2113c22f845908ba17440e7810102c62c3c0bd4a118b4e28445f68bde961f2dcc5878dcd18f239ac1ff80b91a363b4a628cb731d62318a624cc79038e297c6248345040e0ccc5b98c79053e058c7048c6118c631446cb82571b6e3b3c6358c131a7a173c0508b5f1502013461680d30ba62bec5688483035628046208add15fe2a3c23b4b5f98f2297c6248333053e0d1463182571d9e2d7c7188c7914be) (ReplayFast.packedGroup 2 0x176c5728de50bb237642d28c4916e615641a28a5f040e38c41998c79053e38241a78c6118c616445b18d9718a234646df8b651d223a142e78cab05b22eec53f804d18462c8471d4dd998f217440e781011bb228442e88163024e048c7634dd998922dcc2ac834514be081c199829f1bb2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404084008002400000080002000000000000020008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404084008002400000080002000000000000020008000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404084008002400000080002000000000000020008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 101, 157, 175, 202, 205, 219, 230, 235, 242, 250] 0x404084008002400000080002000000000000020008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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

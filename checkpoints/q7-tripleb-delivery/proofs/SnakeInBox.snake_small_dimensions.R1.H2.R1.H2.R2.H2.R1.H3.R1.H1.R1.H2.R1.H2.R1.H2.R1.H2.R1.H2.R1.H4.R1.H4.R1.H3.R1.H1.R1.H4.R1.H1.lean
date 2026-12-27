import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca334628c3)) (.fork (leaf 0xc21742d81d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1722644b889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21dc33857) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1be36c678cb)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c234466891)) (.fork (leaf 0xd618c2582b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xde19c17827)) (.fork (leaf 0x1822844f89d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13623c45883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x121892)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d636c658c3)) (.fork (leaf 0xee1bc33863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2744d81d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe37c6789f)) (.fork (leaf 0x102a03) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbdd742e6)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2bc53827) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1a228448889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdbdb024a)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d234464889)) (.fork (leaf 0xfe17c2b81f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x720d419825) (leaf 0x7)) (.fork (leaf 0x1762744d88b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021e42c839) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb4d62234)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xee19c2b847)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3946686d)) (.fork (leaf 0x15e27c4888f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd45a1246)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be3446784f)) (.fork (leaf 0x1d21a433829) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xea1541a815)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x20220438841) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11f80e)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x10210418821) (leaf 0x17e2dc578a7)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x146685286))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe05b9370)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xc217c2b84f) (leaf 0x129822))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb0d5a2b2)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b43582d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227c48821) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2344580d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xd0d9a244)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x19222424809)) (.fork (leaf 0x17a2744a81d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e6394718c3)) (.fork (leaf 0x2022043f879) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11e80c)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e61ec39863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a626c49883) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12681c)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d636c668cb)) (.fork (leaf 0xd619c31823) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x72064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1ec3985b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb8d6a236)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x20238440861)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023c4778e9)) (.fork (leaf 0x12223c46889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1f23a472869)) (.fork (leaf 0x13224444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x120810)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1d439835) (leaf 0x114621440))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe35bf37c)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ba1742d81d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x760d419823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22644a889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xee1cc33857) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1be36c6b8d3)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ec3584b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1622b41882d)) (.fork (leaf 0x1c22844f899) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2444688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xced96242)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3346588d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x18620c21803)) (.fork (leaf 0x17a2844e81d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x128649276))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbfd782ee)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10de14426))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622a452889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e638c59873)) (.fork (leaf 0x13625449883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdcdb224a)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d633c668cb)) (.fork (leaf 0x10218428821) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x5b036)) (.fork (leaf 0x17627c4d893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb6d66234)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e636c69893)) (.fork (leaf 0xde1ac2782f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1de3ac678af)) (.fork (leaf 0x19e27c4788b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd5da4346)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xee15c1b817)) (.fork (leaf 0x1be27c4b81f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18622c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc758723e)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b23544c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17e2ec578ab)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe25bd24e)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a232462889)) (.fork (leaf 0xbe16c2781f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023fc778df)) (.fork (leaf 0x1b627c4e89b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e43b839) (leaf 0x138840))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb2d5e2ba)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc35867) (leaf 0x105603262))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x14227448821) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2744680d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd259d338)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21a433849) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xde13c1780f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e63ac71863)) (.fork (leaf 0x2022043e871) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc357f2fc)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e61cc31833) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x10ca17) (leaf 0x17e2ec4f89b)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2744a893) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdf5b736c)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61cc3585b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xbbd702de)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021c436869) (leaf 0x133836))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023c440871)) (.fork (leaf 0x15e2a4538a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x14224446889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xd9dac248)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61bc3584b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x14227c1081f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19226444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xcad8e240)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be36c698cb)) (.fork (leaf 0xfa1d42a835) (leaf 0x115623444))) (.fork (.fork (leaf 0x103145) (leaf 0x1da394668c5)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14585a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe45c1380)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 14 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa334648c5)) (.fork (leaf 0xba16c2a81d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1422644a889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1dc39857) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x14227c4e821) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d636c6584b)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x12620c09803)) (.fork (leaf 0x1422744a81d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021f43d875) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11d88a)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61d439863) (leaf 0x10d613424))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da3345688d)) (.fork (leaf 0x1722a453889) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3cc69873)) (.fork (leaf 0x340580a012223846010) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdc5b124a)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19e334658c3)) (.fork (leaf 0x1021842f821) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x4e01c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb5d64234)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e23bc758af)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd55a3246)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de33c6584f)) (.fork (leaf 0x104169) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xbe15c0f817)) (.fork (leaf 0x1be2844f897) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x12622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc658523e)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13583a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17a2ec568ab)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x144858))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe0dba372)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1151c7)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x13e2744d88b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb1d5c2b6)) (leaf 0x1de2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635469893)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x131832))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c22844f821) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xd1d9c244)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21a433829) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2744681d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e63ac718c3)) (.fork (leaf 0x2022043f841) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc2d7e23c)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61ec39833) (leaf 0x110619268))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x17a2ec4e89b)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdedb624c)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d63346588b)) (.fork (leaf 0xe619c31843) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x79072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13a844))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3646a895)) (.fork (leaf 0x1de1bc2782f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023c4768d1)) (.fork (leaf 0x16224447889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xd8daa248)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61bc35863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xf616c1d81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239454869)) (.fork (leaf 0x19224444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc9d8c240)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1ea1d439835) (leaf 0x114e22442))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe3dc037e)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 14 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca33462845)) (.fork (leaf 0xfa1742a81d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1b22844c889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xee1cc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1da3ac728e3)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x720dc1a833)) (.fork (leaf 0x1822844f891) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2744688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x122814)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da374688cd)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x13a2544681d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d6394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc0d7a2f2)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61dc39853) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d22c454889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16625c49883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdd5b324a)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b6334658c3)) (.fork (leaf 0xe61ac33863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x6604c)) (.fork (leaf 0x17627c4d88b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ba35469855)) (.fork (leaf 0xde19c2782f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca29451825) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x141852))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x124818)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d61b435863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e23a472869)) (.fork (leaf 0x18624c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc7d8830e)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1141d9)) (.fork (leaf 0xf21d439835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1722dc5a8b3)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe2dbe37a)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d232462889)) (.fork (leaf 0xbe15c2781f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x5)) (.fork (leaf 0x1762744d893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e43a859) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11a804)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xbe15c27847)) (.fork (leaf 0x16629451883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e2444788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x123816)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d21e434867) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xba1540e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2022043c841) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc4581300)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee35c4b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x17a2d4568a5)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdfdb836e)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1b633c6588b)) (.fork (leaf 0xe61ac31823) (leaf 0x12c828))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2744d895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be35c6789f)) (.fork (leaf 0xf61cc2d83b) (leaf 0x125643484))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbcd722e2)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c434831) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023f44087d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1a224446889) (leaf 0x142854))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12589a)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61ac3184b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4e899) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d638c6586b)) (.fork (leaf 0x11e23445883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcbd9031e)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be36c6585b)) (.fork (leaf 0xf21dc39857) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba36c668cb)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13225c4a889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1288a0)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1742d855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1161f7)) (.fork (leaf 0x1b22644b889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1dc39867) (leaf 0x11762744c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1de3ac678cb)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c234466851)) (.fork (leaf 0x1d61ac3184b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xee19c1b827)) (.fork (leaf 0x1c22844f89d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15623c45883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xcd593242)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d636c6588b)) (.fork (leaf 0xee1bc33827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x11620c05803)) (.fork (leaf 0x17a2844e895) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x116a2b)) (.fork (leaf 0x104a07) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11d80a)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10d613266))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622a453889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1a22c448889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdbdb035e)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(conC h 10 (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d236464889)) (.fork (leaf 0x10aa13) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x87)) (.fork (leaf 0x1b62744d88b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb5563234)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b635c69853)) (.fork (leaf 0xde1ac3382f) (leaf 0x107607262))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbe16c2784b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd4da2246)) (leaf 0x17a2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3446784f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4d897) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x20220430841) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11f88e)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1622bc568ab)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe0dba24c)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1131c7)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2744d893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee19c2b837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb155b2b4)) (leaf 0x1622bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822844f821) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19a2744888d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd159b244)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21a433849) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e6394718a3)) (.fork (leaf 0x2022043f861) (leaf 0x13c848))) (.fork (.fork (leaf 0xe214427811) (leaf 0x11e88c)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61ec39853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762bc568ab) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1a62cc49883) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12689c)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b63346588b)) (.fork (leaf 0x1c61ac33863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x73066)) (.fork (leaf 0x17627c4d81b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb956b236)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xde1ac33863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023c4778d1)) (.fork (leaf 0x14224447889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61b43584b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1d239464869)) (.fork (leaf 0x15224444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x120890)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ba36c6985b)) (.fork (leaf 0xea1cc2a835) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x17e2ec5b8b3)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca354668c5)) (.fork (leaf 0xc21742a81d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x760d419813) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1722844c889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4c821) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2744688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xcf597242)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba344668c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12d82a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x12222408809)) (.fork (leaf 0x1ba2844e81d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc05792f0)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61dc39863) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d22a452889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e634c59873)) (.fork (leaf 0x16625449883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdcdb2362)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19e3346588b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x5d03a)) (.fork (leaf 0x1b627c4d893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11b806)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e636c69853)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de3ac5786f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xd65a5348)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de37c6784f)) (.fork (leaf 0xf61b435863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x4207c0e81b)) (.fork (leaf 0x1be27c4781f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14624c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc758730c)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xf21d439855) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de3ac578ab)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13e2644b893) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b232462889)) (.fork (leaf 0xfe17c2b84f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2744d81b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e43a869) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb355f2bc)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3584f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x20230440841)) (.fork (leaf 0x15629451883) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd2d9e33a)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de344678c7)) (.fork (leaf 0xf21a433829) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7a0d40e815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea394628a5)) (.fork (leaf 0x2022043e841) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc3d802fe)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e61cc29833) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1be36c4f89b)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x145683504))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdfdb824c)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d636c678cb)) (.fork (leaf 0xe61ac31843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2402803004003004)) (.fork (leaf 0x1422744d895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf61cc3583b) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbc5712e0)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c434851) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023e440879)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee3d479873)) (.fork (leaf 0x16224446889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12581a)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x7a0d416825)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1922a444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcb58f240)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ea3946a8c5)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e27c4b817) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x128820)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1742d81d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1722644a889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0x11862926c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e234466851)) (.fork (leaf 0xf61ac2582b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1822844f899) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15a2444688b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xce595242)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19a32c6288d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x14620c11803)) (.fork (leaf 0x1422744681d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023846e8a1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbf57723a)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61d439853) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d22a453889) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e638c698b3)) (.fork (leaf 0x12e25449883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdc5b1360)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b633c668cb)) (.fork (leaf 0x1021842c821) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x5602c)) (.fork (leaf 0x1b62744d81b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x139842))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb6565234)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15e27c4788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd5da4246)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19e32c4784f)) (.fork (leaf 0x107169) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x13e25c0f817)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14622c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc6d8623e)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1358ba))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3ac568ab)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2744a815) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x12781e)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b232463889)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17627c4e89b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb255d2b8)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b635469853)) (.fork (leaf 0x10216d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422744c821) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x140850))) (.fork (.fork (leaf 0xba15422815) (leaf 0xd1d9c336)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d21c434867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x2022043e879) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc357f23c)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61cc31853) (leaf 0x110619430))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ba36c4e89b)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2644a893) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdf5b724c)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b633c658c3)) (.fork (leaf 0xe619c31823) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xba56d236)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba35462895)) (.fork (leaf 0x108a0f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2b452825) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023c4748d1)) (.fork (leaf 0x1a224447889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ec3786b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1422741081d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15226444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf21d42a835) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ba354668c5)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe45c124e)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b22e44c889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc33857) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc728e3)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ae35469893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1c22844f891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x122894)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x15222414809)) (.fork (leaf 0x1ba2f44e895) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d639471863)) (.fork (leaf 0x2022043f87d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc157b2f4)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61dc39833) (leaf 0x134838))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d22e454889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a625c49883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdd5b3364)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d6334658c3)) (.fork (leaf 0xd619c31843) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x6a054)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1aa34c62855)) (.fork (leaf 0x1de1bc3384f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf61cc2d853)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x114a27)) (.fork (leaf 0x15e27c4780f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x124898)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de33c4784f)) (.fork (leaf 0xf61b43584b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f23a4728a9)) (.fork (leaf 0x18628c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc8589310)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfa1d439855) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x17a2ec5a8b3)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b234464889)) (.fork (leaf 0x1be17c2b84f) (leaf 0x12a824))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x85)) (.fork (leaf 0x1b62744d893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021e434859) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb4561234)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1bc35867) (leaf 0x106605262))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xde19c27847)) (.fork (leaf 0x1c62cc51883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da394668ad)) (.fork (leaf 0x15e2444788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x123896)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d21a433849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x13a2540e815)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x20220438861) (leaf 0x12de54278))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc4d82302)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1da394568a5)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2744c895) (leaf 0x145e84506))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe05b924c)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d633c6588b)) (.fork (leaf 0xd219c31827) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13a26c4681d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbd5732e4)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x16228448889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233464851)) (.fork (leaf 0x1d61ec35863) (leaf 0x130830))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227c4e891) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13623445883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x121812)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21dc39837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3ac668cb)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe5dc4250)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x413c4408885148142868298893115628bc84fc08300f942764aa89572095426e513870f15821c3284cc35b07960bfc1e15097971a2e3c84ac5e7012628ba839c5fb015228a2836cc1120aa304a837cc2f186241f63608a2902da28ca83ccc1f14fa308283acc4b189a41c60ce86d9144d41fe61e905d187d423e5fe8bfb17a229dc5e9509382262f9a848d09117ee2f9c8429091211241ec5fb9093174e2edc5e4909120f6421c5fb909317f22f7c5f08bd117a62f145da908f174942165dd8a731779424e5f38b9d14ce2e7a848d091212641ec5dc9089175642145cd9081171641fc838907520f241f4837906d1da23b3c58d506da0da2ca2837d06f166d41f683e8b40a0f341e45a75075a0ea2d7a838d07116dd41fe83f8b7ca12741ec84490872102420c5e68bcf177a2edc5d38ba9173e2e5c5c28b77212641dc8398b5716b22d4c5a38fc31689424e5b3866716c5424683d9089210e2f8c5f28bd117a642345e48bb71752423e5ca8b8d14be2e3a846cbd317a22eec5378bbca117422c5a190511689422e8398b46a0f72eb482d8baea113421c8428b98a10f421c844907b20ee41cc5b48b6b16c62d5c5ac8b53168e3f045a25089a1062de2843d081170d4216842908320fe2dea842d0811711420e5b8905916e542065bf9053170141fe838907b16d941c683a907116b941d683c9075169941e683e9079167d41f683e907f1d9e3b3458c507fa0da2c9a83ed06f166941ee838907716b541c683a9071169541d683c9075167941e683c907b1d9a3b2c58b507ba0da2c9283cd06f166541de8389073169141c683a9071167541d683a90771d963b2458a5077a0da2c8a83ad06f166141ce8388b3920e641d47638ec5162141d68368b1ea0e741bc5965071a0e241cc7648ec7162541ce8368b20a0e32cbc837ca21165541b650e8b1ca0d7002455f800aa0d3002455e800aa0cf002455d800aa0cb002455c800aa0c70024558800aa0c3002454d800aa0bf00145288006a0bb00145278006a0b700145268006a0b300145258006a0af00045248002a0ab00045238002a0a700045228002a0a300045218002a09f288c50f8a3ca09b288450e8a3aa097287c5118a38a09328745108a36a08f28640055045942e002a821ca1500154106508800aa07f283c005503d941a002a81dca0b001540e6504800aa06f281c0055035940a002a819c9b7001540c64da800aa05f26cc005502d9362002a815c947001540a64a2800aa04f208c00350259042001a811c81f000d408640e8006a03f206c003501d9032001a80dc817000d40663fd8002a02f1fe400550158fee002a809c7f5001540463678006a01f1b34003500d8d96001a805c6c9000d40263638006a00f1b1400350058d86001a801c69f0005400634e80029fff1a6c0014ffd8c1e001a7fdc60d000d3fe630580069fef18240034ff58c0e001a7f9c605000d3fc630180069fdf18040034fed8bfe001a7f5c5fd000d3fa62e980029fcf17440014fe58b9e000a7f1c5cd00053f862e580029fbf17240014fdd8b8e000a7edc5c3000d3f662e080069faf16fc0034fd58b7a001a7e9c5bb000d3f462dc80069f9f16dc0034fcd8b6a001a7e5c5b3000d3f262d880069f8f160c0014fc58b02000a7e1c57f00053f062be80029f7f001c2bd80049f7b001c2bc80049f77001c2bb80049f73001c2ba80049f6f001c2b980049f6b001c2b880049f67000c2b780009f63000c2b680009f5f000c2b580009f5b000c2b480009f57000c2b380009f53000c2b280009f4f00242b1800a9f4b00242b0800a9f4700242af800a9f4300242ae800a9f3f00242ad800a9f3b00242ac800a9f3700242ab800a9f3300242aa800a9f2f00242a9800a9f2b00242a8800a9f2700242a7800a9f23152c0044f8f8a9200227c6c54500113e2e29080089f13147c0044f878a3a00227c2c51b00113e0e28c80089f0312f40044f7f897600227bec4b900113dee21480089ef3109c0044f77884a00227bac32500093dce19180049ee30c840024f6f863e00127b6c31d00093dae18d80049ed30c640024f67862e00127b2c31500093d8e18980049ec30bbc0004f5f85da00027aec2eb00013d6e17480009eb30b9c0004f5785ca00027aac2e100113d4e16f80089ea30b740044f4f85b600227a6c18700093d2e0c280049e93060c0024f47830200127a2c17f00093d0e0be80049e8305ec0024f3f82f2001279ec17700093cee0ba80049e73053c0004f37829a000279ac14b00013cce0a480009e63030c0024f2f81820012796c0bf00093cae05e80049e5302ec0024f2781720012792c0b700093c8e05a80049e4302cc0024f1f8162001278ec07b00013c6e03c80009e3301dc0004f1780ea000278ac07300013c4e03880009e2301b40024f0f80d60012786c06900093c2e03380049e1301940024f0780c60012782c06100093c0e02f80049e0301740024eff80b6001277ec03500013bee01980009df300c40004ef7805e000277ac02d00013bce01580009de300a40004eef804e0002776c02500013bae0028023000d3ba60028021000d3b9e002801f000d3b96002801d000d3b8e002801b000d3b860028019000d3b7e000801700053b76000801500053b6e000801300053b66000801100053b5e000800f00053b56000800d0005) (ReplayFast.packedGroup 6 0x4122918c7c90562289a917c65f144948b65308234a457289c0c88a2702b2079c0e3522984ba056411b522789ee0984119522582d20932911c20300f9410641c883f209540ae815901720822902910c0d101aa412290fc43d0876412290ec491092628fa90dc41f0689486643f8889209d485e517880b1226224c4f1920ea42b28bc4608afb11853fb63398fed0cdd484e5198f3f1e9a112a908c28d052e2a643db520f917a28ba906c95f1461482e12e8254a41309341298f3f240f097c8265205811a041a901c8e711d2413a900c993105e26028ffc23114b608d28feca2b059647ee0c69120a3f3113c5408448a3ef0c1c1eb83bca3eb28bc1d08a3113ce13cc4e951878a1a461a8f9c8a90c6e240a8a5c8a9229546b629d91ad0f8a28aa8eec7630ec24546416904aa3b300ec5138a2d1e163bcc77691d922a200e4512803b144e467477691d923ba28b47858ef3230611dc19f5151a2a2452451951f1914e20b4482519d94561f148ce51ef8c32243a8f6c61f115224128f5c79b0f2e29028f2c4a123c9473e51587e70eca1eca8ceca2b0da6185c3f487b0a3b328b401c91d91449478e4008a30a3970de41b7861923953bbe4178850a3bb3bb48ee8ef31e1628cc8a489a91dda3bcc78591dd1466452401d8a270b5a3bbc51487ed23c61cdc35e86d70e69478e77691dd1de63c2c51991490b5a28b401d8a2713323bbc51487ed0072289448e803d23c6467431e8937104e473c8f3519d8072289401d8a271dda3bcc01e8f0b23ba28cc8a48a2d133224748ce867d0c32197a8f4c6430cf5479e88b88529ddf3bb48ee8ef31e163bbc8a48a32a3bf321464d5167999e098c6684eef807200f47778a25145a2474778803b144e459c4cc91df0dae465a8f2c30f068d478e5128a2d123a477a8f0c8c5145d477e5168a25104e1864429865b0cfa445a8eeca2d0072289420f8413123a18648be517793ea45da8d8c91d2361476e1468a2aa3b3186420f8413123a45f28ebc6db23ab1aa435051d39fd63fcc33a51d19d02419474151678f8a1f6c8b391cd145546ce48e91b2a39f3fac7f9867aa39b2a4c14651619fe245828b9ca2b058645ca8e5c827121547266f283d11bcd471e3e28a2b0586459a8e2d04f100a23128e1c35d09c147061ae84e2a37f36ec6e651bd9c42418c71151bb9352262a8d5ce9d235546e621684dca36f2aac27251b58f1228a28d9c82722d946c63128827120d46be254833ea35b14ec51586170da64532833d0671d4d46ae8338ea4a353186432d51a7906221428d2c4e7152213728cfd19f0ce9468e5169021204a213a8d0ca2b051e2a3c8ab519f958e19da8cdca270f8a466a8ceca2d222e20a4429519b8dc2465a8ccc80d1461465e513870b20161c228cac4a10681464e30985d4a32313cc8c7c20509c5463627984e2a317189448451898e721cf45205187840a13a2833cea120ce3a8a8c2c91d0c3224ec8be515193321b5c8a851838a7e2474413916ca30316b48bc517f8ede1db4825517d9062241a8bdc66f15a619c28bcc7e90c2e19ba8bbc9fb148145d63b587692095453e29f8a2b0f8a1b4c8a75173945608648ab51718dae262a8b7ca290f122bd43c0516d8c3245ae49b8906a2d321cc43a8a40a2cf28ac3ed9122a2cb289c3848ae30e0d458e4f989f914814586813904ea26f28943e29136a2bf202c4f1895ea2bb28ac37087b4a2b70a3c515515995be4562885d10b145d456651686a9209620944008850a2af0a2c515515588962a842265153913e24c44865151935220a44c1514f8eca1ed28a6c7e90f61452e453904aa2930d0c54f833ea28f20c44c151458eca28d28a1d0670a45450635b8a30a27f28ac1658294a27b0a545155135944e1f143709134a277138451a51398ffe214289bca25123a189432c5135944e165c4cc8708a26702442f48a2ea26341543ae86a70d4144be0b58444a25b28d43ae912b93d2273a894ca2505420204085512794560a841068290a24b415435386dd0d41448e0ff8294a2430a5454a828ea23f0f3c1e5904ca23b1f343ea8a40a237274c51a5119944a0234150810aa22f21dc438904ea22b19745125113885a444628584dca21f24b44998a40a213237c884510d86f60df4824510ba03e2304884c8e3209d441e3308a24a20b04b4097904ca207143426e510189ba43fe1bb8375209143f651482571506094a80fca2f117a407c46050fb86ce0d8c82450f98106041a87bc36b06d2412287ac88b121143ce7618ed2a14b429469950f1a14a34c2877d0a51a5d43b68528d2ca1d74294695507fa0fe3122874d07f188d439e83f8c44a1cb41fc62150e3a0fe3102837d06f187543868378c38a1bf41bc61b50dda0de30d286dd06f186541b68368c1ca1b341b460d50d7a0da306286ad06d182d434e8368c14a1a3424460650cfa0f62eda866d07b1769432e83d8bb2a19341ec5d850c7a10e2e52840d081170943168408b82a107420c5bb5077a1062dd2845cb67211641dc5ac50c3a1162d52860ca23102142fe50e82f6a17b28840b750bb944202aa85cca2100a942de4828b01121142d644f8931120542ce31887b6a1630dc482450af894242b6187833aa1571cdc357870ea1531a343478a409e733ce482450a7a0a6177444a85d4a14b349c82b8d28a1471e343c787910f26)) (q (ReplayFast.packedGroup 6 0x139451a53ad89ba28d29d5c4e714694ea62228a32a74f1e1c51453a58f0628a29d1c78514514e863c08a28a73f1c44513539d873a28ba9cdd0570ff94e664b08a30a0d341a42a35397821628929cac65914494e4e32d8a24a7231ecc515538f8f5e28aa9c6d05b0c214e2e45f8a2ea17b41f485e50bba0e642ea9c4d05705e14e1e4608a2ea70b41642e2538390b228b29c0c85714594dfe82a8150a6fb0e6c517537b873e28ba9bcc3a1145d4dde1d28a2ea6eb418c2155373874628ba9b8d05300f94dbe0828a24a6db043c512536b820e28929b4c10914494d9e0868a24a6cb414401b5363a0be0c9a9b0c44714654d7e2278a32a6bb1134519535b889628ca9acd05d03114d5e83284bea6ab072451353538386289a9a8d05900dd4d3e0e28a26a69b071c513534ba0aa1a829a4c25114514d1e1298a28a68b093c5145343a0c20b8a9a0c25514514cfe4b18a30a67b2594518533b8e1a289a99cc70f144d4cde4278a2ca66b1c24513533392ce28c2998c85114594cbe8348a12a65b2154516532b93a628d2994d06b14354c9e4e68a34a64b1ed4515532392ba28c2990c9d514694c7e4e88a34a63b273c51a531b89be28d298cc29114554c5e1498a2aa24344845155315a0a61752989c7b114554c463d68a2aa61f41ac2a6530d88a6116451f530994521e3c8b7530b944e1b5c4cc870ca10b2bf442a529f9462267c91c920ca5e3010c516859b144d435e86b92f1180a301c5fe8bfb211e4a7c9788c0517f61a145fe529f944a04d45f38beb17ae4a7c840cbbb0c6a2ef2978d2f121022f9c842908117ce4c2c9789309253e2f645df90c92502425c86290772536430c5a88a5516a54c2e8408be725e228945e98bd726124a7a842cbd117ae421494f53099776033c5de530783fe0b1414b530594561ebc57487b2a6070704513530186560cc482452ff9466144c519816b21114bf607180df20914bee4818afd12114be663f873f1901457e8af8a30a5ef41ac29b854ca5eb261c57f897ea5374a6c5b25081a1022fba947d28f1d2d4bce9478e94a5e342045f85097a12e2e42940d28117414bbe0cb819f21614bb651480a705a24a22975ca2f1016249c45e52e990a628b2973ce791cf612bc51952e58956127451f52e3945e102451692e19016231296fd05306ce49f296ecccf0f2a334296dcde511ca379a96ccccf0f32334296bc91d23e22414419904aa5ab21141968904a5a71fa42d08732a5a31d140fd904f20be4132967cd0d2556342a966ccdd19be333c6688cc3152e32ea965cd9710f23662964d073014a4b1e3bf8a28a58b28940838a6b02094b0e3f487aca583415c1ad9272a57f18c43d652bd861e113a95dc16b08994ae6072853d052d4ade0b487e5145144468888a34a56b144c94452b39456066c14f8292a56312a40c8848ea55f163c42852ad8dba1b9482552ab8fd628ac16487f114514aa651582a323b54a9e10f821d20914a962fc866ea34b469451a52a38336476a950ca2722820ab40e0508b8d521ab451382ad007e0702868ca2d1fa23f6442750938b5a16bc1a0508d8dea1bdc825507b889228ca844c4ad2489421e8288584a1231bc4374904aa283056c8a08a26a19b28b4414899310b1433e44a8891209541b64c9894f249d41be1e683c9147d41fe6cb83571b3141e64838b0512054a7694e907920fe41bc86c8c2d20da433c8669091210e422483d8c0d17f6303c5dd908d21262ef45dd8bfd17f62e345c780ef0c762892849cb951752424c5de8bfd0cc62e7a849cbb7174a2ed45e58bdf21262fca866d0cd178a43448478bdaa19f434484790cf17be2fd48488c0ea0f341d462b529d98d631a494e8c5920f2316a94ed0d9185243848749083a0ea315286cd0d9210642045fa929d219e2f82841cc0b21022fbc5f38c0917fa29e45fd5081a53a2f745ed908d253f432c5e0529da19643345e350cba1964a7494f908121064a6c845529fa12e2e4a94ed28117454a6e5b185af16c14a6668c90611a354a5e6a9905f1aa94a566b088451ac54a4e70a841f1c2d4a465168a311ce62684738528f94623a4c91c8e90a18f3acc8348eb4a51b3aec8358ebca19f43345e590cf250242245d350cda19a4a3484b90c6a51b4a045d25097971a425c512808f171d41d6625907514561be4626528b9a8e28cc1888d44a51309345145287a296412c41b8902a50b333c1398cd0a50728d48ba914b13994a065ce9073173d49fe5fd8bfd0d321a5c827527d810a01f293dca2d106624742c68850a4f328d44e989d5114e45d293bca2d123a28b42cb882d10a149d651a89e50ea6274a939c30906560bc2938c139209949be4c38b03130149b62ef8776a4d718542c58584a4d3250c40a5267a0fa41cc3bd824ca4cb395c22b8e58a4c71cbc8028fdb209d4986517925f160e230a7f8cff11ff619c292fc8bb145d49760fe8a3ea00b1cac802872ea4af28a4289925724b728a49049259813e413292bca2902c6482a92aca35139a2c1c4e950b186da42c2929c257145149467988f2b0461493e4c08aeb1311493691c8a30a497138c51a52498c62491e3f4866ea48b0c3c22252439296253482552418e16289a91fc41d247b013c19d523b9462417c4b98462a0e341c43718a2aa473279c27a8a34a46f19cc7f692358cfe413a919c2010406) (q (ReplayFast.packedGroup 6 0x19d2a4fca2f10165132a4eca3126664cf440386b3209d408699e90212419526e400939aa9331efc37087b6a92f0364a3854958a1a145c99353e7842a4f9aa49c2a101b207fc14b53eba7d610b4518949193ca4c7284ad0951449494e514934114d2494aa35c4f328d64c72a47c6e1132a262a902ca25055a4812a46c03f01ae063c9b2548b861a4e22a44ca3509e6084c9255191a32228d2a43c7e71451521651282ad01024daaa41d2ab05864c42a40c1e703d6447aa3fc18d03264c42a3ec2a305724e42a3dc16526fd51e621b8435209151de0f381eb209951d63f087bb216551ce072841507fd51c616182a3031a0a5a8fcd1f9146551be052946d8102488aa35d239146151a651382ad02ae4c0aa33ca3513c6252498e54658c524c52a31c40f124e28baa30c333066a4122a2fcac3144a4bc4a29891326d651760468a2ea8b725444a9904aa8b32544407939aa8af210c481545582ae08baa29c91f145951464898a2ca89f37c46f991c91bb236f46e3544d945e244c907544b94561bac31c9310a89328949b68a5d26d1511e519851302d24ea2a22c089272d510e71d8e4aa12f38c47069096a88337a46fd543f9b86376aa1ecdc31ba950ee6ce8db2a87335cc6c352979ae6363294cd299252d4fb666a8ceaa7eb335467850eba53632fa873cca9197d43b66548cc4a1a7434c64d5075a0ea31da945cc5f18ed4fe683a8c70a7fb317c63853fba7f64ff46f553fba7ee4fec6eb53f7a7ee4fe46e253f7a59e4fdc6da52cfa52a4b3c6cf5295a52a4a2c6c45295a52a43b487390eb1a794a5694a8d74a1db4fcc87693f51a054fce9f893f319d94fc69f793f119ad4fbe94d93ef19814a6e94d93ed19554a6e869929b1939434e86d90d3190d436e83a90db18e5427e8298edb21ee427a83ad0e320ea3182a1bd05301a2020c10b807ca5a31d040f992d0a86b28ac37587e90c5a1eb28ebd05512a61db48eb5433935e204aa18c2d905ad50be21180aea85b12dc233528f896e0162863c54308c94a462a18056a197150424b50d9a1b2432a940d0d917d64a049488c02a1c7436487190c717d947468e8928ea7ff4ffc947542b9ca63992a14ce551cc5509e7298e62a84b38dc72354239c6e3912a10ce0520ed507e6f08df6a83b378c6fa541b9bc237d2a0ccdbb1b9d505e6c98da8a82b36546d454139b2a36aaa08d0d51afd429667b90a4a81f33e4852540d999a3382a05cccb19c150266668ce2a80f328c65a529da53a324aa02d29d1921432e5f590e2a1b343648658bc2a1b32efc5ec50f39d5643ca86bcea921e543867558eaea1d33aa47575403a80631ea841d40318f14a76a01929d18f943968728c62a807500c84190e921c2435c86c8c2aa80743946335401a1ca3192879cead21e5419e74f9066a51f3a3c94752f39d1a4bca8e8ce6f23a14ffe73691d0a18739ac86152939cd2430a83bce1320ed431670890c4a37b383c8de92931c3546f68de8e26a7fb374c9fdcdc127f336c49fbcd9b259f3614945d2951ae143566a190d4a1bb350486e50df9a7e437a94bcd3b21cd4a568759295252e34e49458d48a52f4a5c6ab5295a52a3592852cd09214943c668390f0a1df341487752999a0243b2875d3f521d64a6467f92cf1a1d4a6694c8d1ca7eb33a49f9ccd327e332f49f7cca727db326494dcc8321a731bc86dd07518b9438e6009280a0eb4a4483a90e321b6308c5ff90d2a0eb41d4627529197d2431e5df8bd4a1932d4c864528d96a24322879d0f3251a431c75c528da51a3b02879d0f32522431c75b5291a51a3afa8e8d1d11cfe4a4473b51d1a3a23a1a861d0c31cfa4a4473a50c3a3a23a1283bd0772526387a83bd1bd1c55431686292931c3943168de8e28a12f425c9498e18a12f46f471250d5a1aa425c9458d50a12f4a5c6af50d5a52a35b286ed0dd21aa4a2c6a750d5a52e357286ed2951ad5437e86f90dd2516353286ed2971ab5437e94a8d68a1cf439c86f928b1a95437e94b8d58a1cf4a546b350a5a14a439c9678d16a1cf4a6469250f1a1e2439c9678d14a1cf4a6469150efa1de439c9678d12a1cf4a6469050eda1da439c9678d10a1cf4a6468f50e5a1ca439c86b8c2721bd439683a8c52a5034a0487290dd21aa3092940d07518a143268649281212e431483b90c325354fae2198a32a7d3254c355875d269549ae9569041209616a49355209a41228a2880ca350a1244029f3d055034605940a853e59456066c95452e3880a4b8a9f1c405145e278c97153e1a0a6020403e53df94561fa495f53dd9466142495e53db895e261a939d05724e54f6682980c7014201f2916c25d02b248b491453d7a0a249aa9eaca3313560c3c22751d5a0aa47529e9d053014a01f2911d0532445482e514815f24154f46829808306be01f2835d06b1435464e8299192a15742ac51353cfa5560b529e6ca3506f2440a9e5ca2b0542448a8d1ca3513ca25444e75113a22628d2842d021145a409484291a2a7931d040f98bfd17f61a2c34292d1027a28929e3c3c115420f0a93ec0dd20a6028c1af820b24f94f1631b8757214d4f0e7958f1f077d4f067908f2f077d4efe1e28a65077d4ef64828adb12194eee51591db150a0a429dcca27038629ec0e253b78fe641ac4d6894114354ed651a84e7152a13829d9c7b114554ec682d80c4a75f) (ReplayFast.packedGroup 6 0x44f2b1ccd8b2c6f35bc6bb5621a0ce4bcc8d59620ac6b4e8457692c6ac6714f4988508f8fce1d8c84756318f2217b49d2562f81b20a8429e93baac5b1184519562b88260d641dd5629883e24dc19d5627895212d4418929d93262622b0fc7c5011a2892b12c80324195016ac694052c4a31b4b11961f25395896841929cac47560462c528d9c5a52bc717558d983e450461050c9945a4324ac68a250b324a32aafd55f145955767058e092b4a557451655a5ab4a2892b10ceb121e5587e8729402ac3b18ac2f99314ac3728ac06582cb2ac558667908f1f272d585e06581992ba958560cd96138942123ab08c62f2c1f169ca59560d944a0354151803f26d5582e97c8c5aac1328cc187960789424ea2b02ca2f0bc623a492f5603808e47649b25089a11228cab00cd831b1557fe4ba8973209d57f625884a3130557ee205840d147d57e60d381a9130157dea298405277957d631585f30cf154c651580cb2a6157ce51294b12acd4f0e9e193c126d957c683985f9077d57be82590912bd557b620f89350789539ea738a30abd718bc2d39086abd30c1c1e593beabcf2ff409a8bfaabcb28c451688072706409499155e3880a0ffaaf0ca310d66577e400920c9fbf3f7c7e1904aabbb036c06c8904abb70c3c20983c4abb318ac317904aabaf289c39d953f8dae54faaeac04f2b9d574e4a489d6aba30e641ca9396ab9f00fc9b24fcd9f9a3f5c338551baa3628b2ae6ca250816051c9cb55cb9f863f0433755c98cea3f2c33755c7946228b4827949d100e40949c155c593fa14541e25509944a19fc2c995092b872b249c95523945217b4a9155c18d021a0c5205509aa122892adfc67d0bda19e2adecacb23c148de82785a3246d56ee33e85ed0ce956e6516938127061664ad89302a32717cc8c955b7933245c2adaca2b034e56ce16591a0ab63268451855af944e267c35a9164a03b4ba480e9330aa9f412c84886b92a9d56b61859388ab57264c51855a994620bd490695a7932628b2ad2c92b145945ee2fc917aab4702649314ff18d121a1c5204feb9fd63fc2ad0ca2b0546066c8ad559f93c628baacec7370d7a1ccaacdd00f0e65555eaab9382ab330d348265597812e498aaa3ca2b0586551aacac737209d3fae7f98feb0ce1564e667879d19a156466e392819bb237b2847c5f3258d436686c908f2501563e978859726d54d0e09f9342ab1b4a3497890c8ab1735dc6c5558998fe1d246405587a72e4dac9e08f072099561672b89751cb1560e9cb8f0726d5560663f81ef190155fe6f283d91bcd553e84e954eaafb28cc83d8a9f26b955ee71e8e4caaf31e7c827553daa7a4ceaabbcc7f0e8a3202abacca5195955ce187850907894c269848a289feb333c3cf8cd0a40737949018de69ffb3ff47fa9386aae304fc8265007a746401c963556fa3c23fdc907556d9462252440589932a2d55ae18693a8a6131af498450ab854e0a8c5138999215555a619783292091559e104820b2091559604d93b0aac728ac151818d22b5558663f87411901557e69a91991a6d557670494631c15556e518894913261acc8af5559854a0a7451f554d8f1a5532934d2691405555e56293809fe33fc49c350cd945a202c8665133a26617949b5555597fa2fecaa9c13d02864132aa8d34b2095553e82586a3269555363c98a40aa9737746f84fdb9fb63f3c399526380fe4dc27dccfb91f6a3f3c931554994560b2caa3c1a722ad5236028948caa8b3f447e48670aa874cd47e99338aa834ab44c0553fa61654f656e9240aa773904a9cce4f1cbd54de9ff929320ce4bcc87491ab21ad54d6986904caa6354c45155329934e4ca2a99cfcf1fb219c2a98c2a323f954be3c8904eaa5b3ddc9cb552b859a28faa94c32f06524a9aa93c6d10daa412aa92ccad1985548e3c893a2aa4328b488b904f100e4332a8fc58f2095547649e85f90b5a19baa7aca25145a164c97494f51fb22b24917551b900e21f499655198bb24c52a8bd20d201a4ccaa8ac59525d23f6c92055138b12421aa88ca290d7a1e3c9d3550fa02240249d3550d8cf22b3c339550b945a264c8e2c80b1fab4cc47ea9382a21728bc88591090bc64712a84c5930cfe48baa83c67d0bde19d2a82ca35041a540e279931aaa0328bc40589f1241d53fe5168597133e4cc2a7ec5f5262953ee36b86f32552289aa7cc7c529b553de51785e3293d53d67ec8fd5272553ce512867d0bbe4452a78ca2f13e24baaa77d3ad0a1a28a2a76c84d10964ccaa75c0d301ae4122a74d04b297e421aa73c6b312ea4c8aa72c5090a2a4c9aa71d3a9077641f4a70d07322dd525e10c9496a9bf41cc051866ea9bb1efca6dc6d30f6d5366512804102864da2a6bd0351481535683981150cdd534e3b794b5296645faa68ca350a1a4692a67c147028a28faa66c6ef03364c42a65c9e3146a4934102924aa9934c445729390a98f17b433e867aa98b163484354c3a4620a7c9c854c1945209740af9252a97f1bac373904aa97b065c82454bba0e6029c33754b9882a03341ff54b785860a5aa5ac6df0db6412aa59c58f210d52c601f9204a95f256451a94ad887228caa55c949234a142451954a982ae529e0b3937ea90b28940699484a8df0dc4069946ea94b1bb44d4897ea94728a412f809f2691528651785dd13e2527a7f7cfef1ff2)))) (q (q (ReplayFast.packedGroup 6 0x2b849d2577daeb6412c4208902ad675acc3138bbd21b22f9cb3280cb17a2438ab59ca2517a618d45de96b2aef706540cc9048acf359e451257798d6a265490657779ee24132bbac22f1e5208d2bb9ca2919724b746618cd8ae3f28cc251935b15425c7abb8ca2517a65acaa9dd2932d4654eab7ac6272de95dbe85a8ad722a55db64898a2caed701040f581caaed3243456b8902a0d71fcc8355565a20a5592903c25d240d5d9e51280cb22315d961b2976389e613a27b4d3a91ed24d72bb0ca25080a289406b94b0aebf28c4358920caebb1cdc35e8730aeb72274450904aaeb322842fb9314a5b3333c66892d90f422902babca2b209645fc31b9310aeab04c4099930d22095d4e318974ea59b337c9668cb919853f6e974901d1fb6413aba8c9131126591c8f8904aa2af4c5c5369156ae9f227c49a92faae9b07fc913574b86822a7419f574981c24d92b22c8932c895d1e217948aae8b41249109364a10f16ac36a858b210d5d0eac98ff5209d5d0622e8a3eae7f224cb9ec91712095cee36a93d6a44b28a42899224ae730374b985737856a0a848a6d14d14555cd651382a326a55bfeb7f8902ae673c2c787936eae63028c9b8572f818e0324824572d86064d8ab95d6a31c815ca618793beae4f1f0c4ce932ea8bb244ca2e9718ae4b47c4482883322fd5c8e0469216ae4328cc25193a8ae3f28cc251935cae3b117c519571b8c7218dc825544d811a4254a2654a78346529ab8cd45312264de2b8bd14126455c561e08a9d077d46668cc8a2cae2720dcb555711945e4ddc52e937aadcb1f9c9634f35a8a62412b84d70914615c2e3e28157144d5c3e3e085e527295c16b82853b1456134426a970f2e0a14ec26884d52e163ccc79a96e514655c3e51381972e1e055c513570fa6fe28cc0b492b714521d943769310a12b023c84a570dabfe416482656ddadba28aab85c4d109925822b84d39915be4ccab83d05907ae4132b72d37f14565a7495b96e4ae0b14ec3188a2aae07059c9d45701a16a24c4b7fc83d250d5bf64a896f2adf728a49a08a6326915be60ab82ad045d5bde31296f5923a2412b79c82d29355bb61a98a3ea8af240ca2b96ecade328ac3ac87bf26095bbe0fa81f920dd5bb6420917eab6f20c4adb56eb9332262ab71d2ab0fca5b8ab74c9932b8d5b8eb718a28adcf28ac95582d12dcb59aca6455df9462412ca2d95deadc7029c94456e18da64ce2b6fd21b0c624bea89bca250b2e44dab6ec7e528955b6e513923102ae3c22b6cc15d032e4dfaa2ac50b0a2e4caa91cc9e524720234a2a5023a7063f5481156d7945a202c4c993832a16408e811904ea9fb18aca7e56d5945614fc06c95a0a20728d410c9102ada70d6406c84132bc55b4663f8c8103e607ec82656cf883a5b3605383baa46b19f491a56cba6063d0c9a956c98ce62b3433b56c7923a241ab62c22f1e8a08cab61c5ad0ce55b060988133147d5afe0aa815d26fd5af67ba904cad771fa4a6e56b990765aaab5bcf2d1e4e08b2a44c19926055ad651a96b5087a522490f56b5946a13cc9d793ab042243daa44d0f729115ace86c90e32bce2f9ab58ca3110024a7ab57ca2f26fa2aa49ce56ad89e64e72b55c9370c62240ab54d453083e0f8c486514d8c62453284bd05d209d508651993a926be3cf4a9a55bd945e56f49c555379456189498252e7a5ce54daaaed55d28414a36946955d212d46f6aae91bca8035634a005299aabe4a6286fd55f21bd4fc6ac690c927e233c286ed55f21b95046aaf9410a107563484150e5ab1a439283ad0c92b1a41d2a01d58d28054fde864955f2b1a4fdc6ea5295ab1a557c8649294a1d7563486490eaa7df563486493eea59f4324ac6955f259e36ca9fcd0c92b1a4fe29f9d58d21924fcab53d0c92b1a4fc467550d3ab1a432486950dbab1a432486d50e3ab1a432487150d9ab1a432486c529bab1a432494d8cc4a80f5014a0353ffa5ce4ffa8e8d2e723a1430e97390c2a5274b9c9495425a51a5092a11d28d28454316aae90c4a0ef55747039076ad4b4a3471956a3a51a38d2b50c929265d5a7e512812f00824db2b4ec16926fd4f2e51582c527955a6e31588a912055a6682490b12d2f0c341dd56958f8259f2a1aca2b286a1fa4376904b0c524c42784d3031e124d32b49c1a1034a4122961d2c314555a46515931714ea44f2b47c6150de2421ab46ca2f209659dc3ff920ead17185437894c4ad1306ac0d69048ad0f459c66e5685931a26445205683883e24d4b40c30f077559fe51382a303364c0ab3ec7e90dda1edab3dc311146559e69b38a53272d4e1e9c58af7270d59de44c889b209559d67b6904cace7289c9cf8adf248159c6667827119a14f6e9ed8a32acdf28d43b289fd264d59b6a7285132cd71d94514566994560a849dd518f946a14348c7566794560654954566597fa1a145fd5591945e36fc8e49590acc7450435a8236acc328ac3b28a2b239e1f9c57287acacbf1fa4399565d8a7e2422b2dca2b034e0b0c98b56599cae57fc72c565794560b140659318acab4324ac690db25f2477ab29c9170c462412b28c9492641593e51582a3033644f2b26c2ad26d5592e498890eac930234047920eac8f20ccb22c9131209590e512936914b64d9ab20c59d0b0e421ab1fc08704be08dab1ec7530eb228a410d963b8586) (q (ReplayFast.packedGroup 6 0x6112b03d607146563367d58faf0da21aa435f989eb197254c8ea58c9946605acb9058c784c2096c51f58ad908662b2c62c83112264ef2c61c99527b55bee514825d02c65bea9edc4a127b563061a28a57068162fe4c798bd934a262ac5dc75d0ebe412ac5ccd9724323662c5bc4ad316b014c19d58b38c464272c58c6bf269562be4189644a25f44bc51951539076454ac56c62f306d62aec0a8469130d44be256912eb15328d4c239326b14f28d44a4983aa80733f4c098cfaa84b5094a0198a518e9500ea018c8cb14b31fc6408a8b18d9628e6d78dad06c2225c51758a18c425312c4fd45b2aa1429e30f90a6b13b0a7c072819b260d626e92689e326f1626618183c51ee20d0ac4bc68b0d22413ac4ad24d09824caac49c20108625a72c48ca2b311f1bb4bc0588d811a0ab41178a8d0459622e51392f1055a4d52c44cf031dfe4d52c43ca2d265a517c9c15885a8d625245184f35880a3cd2c41d2ab052e46840ff9486b1030ffc203987f880228fac3ecf631ece4dcac3dcf751ede4dcac3cc91328a65c647b6939ca1f3289482494eb21f161de1809388b0eb28d44ec9650a25f28cc285912eb0e720cca895871833e5752c37ca3127322be499e586d8c5218b4825586b80a6106419d586983da07a451f58678bb64c52c32d04d240e022cc31cf271e563c7c9d8586193122b9c4bf558198b64a2c5138c891916560463693fcb0bf28ac06c82a3239b28ac8e6915aae7b433cb9e585d86ba5e2cb9e8a2eb0b728ac14f956723b5616631a914b1205615e848872aa96f07fca5b58558fce185c33a58538c2e1edac28cded1bde4b6c6e8943cb09f26a48b8584d94560a8491091dab097289c39b86b126716126046822eb08f0d844498a2eb08b2024ade53d79f5a4f5ac21ca2b054203648ed57c99fe65f22c20c42f08625f2ac1fc235307b298411b583b912660a2c1cca2b01ca56d2c1bc89f126a240a9ebd2ad27ad60d6513829f245560ce667826d19a14dde517937314c24ddac18c4f920d160be20f8935223e4f1ac16c841108645d2c15ca2b23b629c498b582993c6437aa04c7e7262152b65198509295a4222aa0c9952a815036a069409199e33446638cbb152e32e2c13c53b243e4eb2c12ca3113ca4832c11c36106b24beac10c9131126243ac0fc84313013fce9c98ff3272960761068296b0374114a6b5039a41a40e499f58199db23b7c858830908260eea86fca35263a2bd4990563b9456069cb1d56a397ce420486c4fd99fb23f3c33b5211a4224e3aaaed55d2d4541de83b96a2a84741dca1150efa1de437a841d08319195096a018c8ead475a8ca1250d5ad46390a8ded1bd1bd237fa86ed0dd2abe43546c05817a1ba35f2b52d0dd1af546f68de96a4a18b380c86257cb81ce5f2ac0ac4af1465604e1588a27056a1f6c51257d7a4865f5abe8cedd2fa15e4e7d89792b02328ac150956726315a5630b9694b01f14fc15080d9034e52daa55d4af29556036209841f2ff941ae4d3906aadcf0b2cb7356d982a65b62b08c6d52c215946b288a34ac6358c451455d581925752b26c58d144a163c2c8964d144d602e519830f095e4ea2c04cf5b1eae0e1c1e255ab945a0bd4ad59382a9f71bb4a7d58078c2e1f843408672a92f14f4a4b54ef8eb228d43ad874d29dd51664529458b00b1d5c2ee9464a953062ca5452bb9466142c95d5741944a101488c509f9daa427aad6c32b2b595a2e41a968aae77169cb9d54fd914253f2b7ec8a72df9499672b8e5924ca5d028abd1571455529e21894a6a70f4e1c517508fa11e28a2c01c4a7059a4bdaa64d4c914554a2ea00928ab0030d64209830f07855ffe1ad83c6affb245c30c8908a88b511451257fb86b2576abe1d7c3145158d6b1a8a28aff3210c420904aafef202c4c99330afeb210c84e57f393fa4c7abf8c42f08624122bf7c75926395fb6a5f87b6afd728d490f931aafd3278c51a57e7a0aa5ee2bf2c80b13e2231abf1c7e50eca53e2bf0c42d14655f7e4058a2cab5b10bcad657dd9c024312896ca3512ae44b2bedc5ad0e555f660289364a1eb039487a57d7a096424435f874f2f895f5651a88432fa7427499350f5819618d487a8a24afa351e4ad657cf945a26642cb9330af9b25244f19320af9703a482457c9a03a413abe3c0d902215f16355934aad17169cb45568f8b4e5a3abe1c2c521f95f067eb8fcb0e655efe1508232af7b4d9c536936eaef35de451857bb88320ffa87ac91721e95ee606e80e1209153fe40594feaf6f490c92757b5aaba508abd9c30f14655ec651587e510861bb4bd357af906228b2bd6d0db21a6477cac08c6c9e3f3c7c7918232a17f466485f57ab9bda5ea6b528dfd23795e9ebcf9310af4b25b472c576daeda4b52bd1cc7f03e23202795cf2b1e6208ca793cf271e5a08caacac73b2b295e863f387b6af3f1d8c3b0904aaf3b403c82755659dd23b9c77092072ac95e6e7748ee72aaa59945125799af16241448b9786af2f20ec49b8902af2b27b49975231945648c49898af3271d5e4e921880327355e466cb8aa71b315e3e1a88355147d5106a20928ca64b28ac36987e526495e2e44b978aaf1b41e4bc5c35d145d5e26420908caf0f0d74517515190664542928cf7124a24132bc2ca3526362ab49d75783926e19babc0ca2b26222b54992577fa746) (ReplayFast.packedGroup 6 0x3cbe1878f2f1ef2252451a93ad275e440427883a92d7e4b949ee930f1eea28fc8268f7f335153be7978f0f2eed66d6ccd99a31e5e3de407780d5050209f41448275050a18cc51886e1132a66d43f494ef334666d45188995295e493c4188a2ca9df53bc11b97bf334e3e1c4a48a35275a440427883ab2d7e3ccc9d4907b1eea55c497259b79ee2495acd5c41b261d669e4c08831145953bea779498b36b66d44188a2cb36b18cccd186e1094266c4518899504ea0a2413e828101aa03bcccd96631e5e03cc07a99b5083e24dc18799a7046e5efc92699ab061e25248808f332c0d66ae4c5933d27aa58b4b9999a8b36b18cc06c99b114622654140828920f2240c5179903275a2524370898b050209d4319980b31a608dcbdf8f33071a66d2cd4cf010679669ea7796bab36b4b04910599d922659149de978b275966862ca904ea9df1d34a7783af21f966ce514816b24a5666ecd199991462144c5148509146a1454ccd89491469666ea7288a7319a4a0cb088a2cb347668c28a85093332666ccd999a30a1228d42898a29075a0eccccc8aa10a1e140428a8a271ef203c407a828104ea0a1409f8f0d26a6487451898a71292645c37699a124de6672cd9d9a3144e03c4077828104ea0a1451799a1223e05649aa8f49046d668e51899a3295e66c4cd999b4b34728b431980d901a2032c07880f3050a09d4144827d0502035451899a3334e03d4077830f144e3cbc7bc99a91f1266b482697331e02050c78693532b6266ac25787e9336e107c49b8343108a2a94cd759b7a5f619cc45488a70b4e52fca2d93dab3573df43f499ab083e24dc19e59abab62050c97d8673335622a42d390930926516c422924eb36b28b4418924eb367264c51659b1886210bc91059af92924a72cd6cf4b1e8e4d52cd5c13f147e106c98759a9b35212849af59a9929220c44c9924eb34f0f2c1eb8a2f13c6224c51699a59016655acd1ca271e5e28d4a3c93ad275e44041d883a915525e2c1d583af249a668c5168a2f1462202c48991e12ade47dc8268f0d26a64d54ad88f332e2e5c3483d59a382ba054c9bf59a18a2a14242898a293342142451a89491461668693a8a30b33f4874b6551f581e603bc49b841f146a666c518999d129247d2cceca2f14623cbc1e5999d12926252ccec0f301de5b14b7c939d209a4884b998f011eb20d0accdca351126495498f8b0f1461666628485132cd628d2bc8d7911b05665e5198e990a2a3a6a966ccc92599665688b921909420cb418784130689664ea5f87e90f6d441e88a8ac3220d6646138826d2099663e64a998d192d5a1e5148cbb198e5a1acc6c20f14561d9c1038a28b317518c5165989b0264c4acc3d72b1c9d661641b883d2095660e88f937aa97b067ca5e5979a45a65e2cc0d43932ff4fb494c5437814a0d7ca1b597d8c4624744198906a10f188c41e9086b2f750f4a205979a40e41340458236b2ef0f0c53483c4b2eb0c2419d5973a1024be451396d12f365eb2cb8c759145603640c682a32c7965be156963eb2db2ff45fd86950d262902994c93926515dc68408be72cca436a871d08121c65dc2cb5ccaf1986638a8e0c50d238165a64899967a19e4ef2cb2d6a51b1d658e417883520954646286835d09e644ec55b9190b2c34124cafc0a50775657651889932665656e1c483c4b2b31d543ab904aa1c759948715957945e244c8f059558a7628aab08c8332c21654eb6094cf0ce565460d394b6b29f604c3d2982ab29b14f4c21594b946651e41879702b2931bd49a55947a2824832ca2ca2b053e28ac10692a2a913289c01f9488a12f0f5c4739096b28716aca625941944a04bcc8356cd8a265b32a62c623298964fe18785132d9d64f61e7809d278d64ee053992eb27318d448e8937121d64de8778cd919dd64d69278a2d132628c2c99c35b209164c6aec9796b25f0eec55483bca24728ac14f9122b25b264c5185923b2464c9aac8d5912f5164ae88f95e907820274826592983fe5a42c93c3d1118d43bea0190eea533500c94c50f1a80643c2a07d403281d4296a0190a4a52b500c94a52cfa8064b3ac92c0d930b1648e5789320b2432764ae0591fa0fa4d82c8ec619123a243ac8dd24d26416466289809f077d425e84b904cb22f56c4516591586b60bfc9c45913935242444c559119e7a3cec9a6590f81b22892c86ca33061e4f747a093a8b21701040fd9734b16724748f698b3120964262779068b20f28940209448b20b1afc9f4590386c2225c5175901883e57b47929776b1ff28ac37393dea3bb20cc8ee58fd9e2a3c6c1dd58fbac2228b2c7cd6c5223d3c961e28f25077563de2848515265563d614f94b6a25728d4449912ab1e728d444f9326b1e3185c3e087b6b1df3ecc7d785ad30ad5f164a697c4b1db084c1bb80a327c155d666e92cd25ba55d27fbcff7116622c481158eba49a2794117562dae3a58b482658e9a49611fc89d58e78b4e6282aa3ca2b2cb629b4aa358e598fe1d2c64058e3a2ce3362b86d62d2e195e76aa1979d267154763f6951cb1c322d44599322b1bf56c451658dd9226209c48658db9b2e366483f9598b1b35c943b6971aa73f4e7c5629338b1af1eec3e38a40a5234a4407658d5a0be413ac69c7592d755c36b8e970cb1a328ccb0384a1319f3d049af5565810e5592c22ca2f11be))) (q (ReplayFast.packedGroup 6 0x364cd8999d145e28c44c98f53129260dccda84a1061e262c8f9841f125e64bc83987e92cfa57acc5f980b2296511c83e8905145246d4963891b241147ce82a80d90c66240c8f988a72bdd3f66516999d145e264c4a4983709420c3c7ec8949306e128418789372c52486c77f98d1083e64bc88f990132060d74bf7931d249a4df478f99a89fb3240c8f99823114e63447ec8a2f145a264c4a49733223e4dccc4d91991ed651d4999932d209a403491c4fd99fb23bfcc8983409fb328bc516899312920c3c88f93732e2a626c8cc907328ea4ccc996900d210a3f649af904f20b658b27c3c1693015669e7a980d90c6660dccda84a133620c3c5188275050a03eca2993bd120e28b4c8188931152229c20f8937132657b47928a2f211a0f2c1c398d1209a4b0491090552296669c2398f87067a16bc78194b326a53e1e51683571e224ba42c79352b34f107c90d8f05215d48268099176a473416c90c59a99ed641327a9ca31129266d4cd891f505020a2413a82850c661454284851333325394c7b8f53312a62a45148f771152229cb80822f2d8a1f9c517908d228242cccd490552472452c51385a7296628b2cd4d70113ba27644a480d9019660dc250830f01a2488498092732c264664c6f933f131640b4cd48a2d123a4822cd4d9a928a60e1c483841f127224bcb1483c3148216bc83990170cf166a6c4d83b3223e4dbcb998eff068d482632a9330b36b28c41408289336218cc06c99b4a3af645c9a956b9a23e28bacdad6b5249e252451a97850a124eb4c818aab120a28bc4898a2c9ea71454284851324ea28a2b5ac993145966c651899b1145a20c4836570193c602345175925ac5a4d827bbca351126519ac64c51331913e2e3559824a47724dc41d8906a85b09a451f50658b5a26a439753f5a7ea43bac6ec93731b95bfe513804126dd6676c578a350a126672a8ed91713015fbe51a89e52fdd51d6c579373146246644a48993241947d606c80d501a20a04144863323ea28d42849479275a0d74517993114593d6e20f8935077947d651891f50dda25247ad899314593d6e4c088311459668ec81889326e54df692683a726fa640c45c8904af1b264c4a48980a3eb1bb4319828905020364cd891f5145a28a4289978d094266c406c8633019647d45168a290a260c3c3f499a3315e5d4c517944724424b047ad83bf31a23c8483992c105e63d6c82695ed028619d2bc6ca35220664c4bc35827946a14241ae9826a3eb66c406c80d501a20a04144863323ea28b43b28a312f1a5844a3a88a7319a452aa3ac0cb0c660364bc698d30eca51d43f487b70f8e668ccd88285315e54747908a31145e41cc18784a101e603bc068828104ea4bec49796ff2bda0d741ad92212d7e3d548bb960926be511c832873d20fa059c79990bb25a645bc11b80ad0f3a1e7c139942d247547d651a8509304e0d745178a2d326320c4cce523ba476413a7aad31f161e62a2b7fc5150a120ee4c4d931eaf1b5e3406587e90c661d94a8e8f21050a0a2406c99b1315e28c45179073061e1284cd180f5050209f413a8a272dfe3d54319828504ea036406580ef01e203cccd187e90eca5474c578a312dfe289c517975320e60c3c140990311524de4c4d84f309ee64c407a851531ee47d47c5945ab26357b41e2993129aa19d47bb841b0b4e0514c92945b243a4a84c584f55a5f63d5428a8509077247d27aac41f144e03c407780cb2bda4c3c1ad92212df251a40ab84f909ee12449aa94cf1eaa3c34a1086791ef616bc19e4f8b8b4e5352b7fd75320e61fa43b287b7061e6414b7f99032296169c337841f2bda142451a8aa10a2614541e1907327461dd4c7b894914615bfec578a2f061e4becb7f85091f155bfe4f2894926393e2e1ae95ecaa3b1d9418799a301e603bc06c86332a3a107c49a93c7077a640c266851529ca4c7c5878a30aa3b1d941879931120660dc83c990326f20efc518924d129263dac98c83114595e36cd880cb0fd2668c07980ef01b20354140827d051218cc49b85ad0cde5354bc68fab1f5e3ecc82a9101244245fc18699312a3a20ec7c559319452144c933928902d626a4395578d81961fa406c89370c6616b4337978d1f623f94c98578d8fd2036449b86330b5a5354cd180d501a20a0413e99852f1a5bfcc81970101b218cc06589370502034406a99852f1a5bfcc8199a301de03cc83c8a3126f21fa42d694d52a3a1d94b8a851512926252b80d70114524894289999b24413e2e49b96ab20f2640c9bc83bf14621454a2d9894b3370c341df578d946a1424bc69826b347668c370999b295e66c45188995130220c4516599b946218cc14282890502036406a999b1f16668c25096b51ea62654cda96b91076229c4549912b36b3e2c25099b533360c3c8eb94ef1e7e3d3422851d7850a3e2c144863301b2668c37084a104fa0a0406a999b2d6a475c18780d901a2211498090552d7e28b4a7798af145e447c780833d083e5844c9251d7861e0d1490d9195076a16bc7808a2d315e20c4a598a2f324a0f2c8eb86bf24113de67a6904c9e5f1f9c3a69498ad6b28d49d691012d6a0ea4bc583ab2d7e28bcbcb94ef2eda0d127c5cf5333461b845188995130220c45164f53b36a3d4c7c5999b01b20354140827d05120a1451889491e5e28d49d6978b2d71) (q (ReplayFast.packedGroup 6 0x264c51a90ff2956261ad2fc35920de4f1ad2dca2b34b2289c14f9a5b23b60834c538a30b4b728c4c538a3334b2696c5169a5f23e6278c51580d9144a249440589930a120834bb2836f337a56f4ab685db1fee658c422905529165f2a8f9ca350a1247cad2fc913106218d44825a5d86b241bc1e255d5ad46438caea8bd0b47b28ac1068437086a68f2d2dca2d146220c4a5798152539585e1979616a6b309b49ac5a59b4b2629c5185a59945a20c44898a2b0a7a4ef2d2bc831349a28c2d2accf321e1694e72b962d1cb14e463a687c12721425e1ec9096ad2f142482490ff2d2d64d641d89493269694679297779e225ddad27cc8928e969364c18b0d12fd692eabb9742b4932f445128c5b144e477c840956124fd65868589960b48f528cb165a45aace4dfac14ca35129260a2d21c4ed09d16906b8397aab44f0ddcd13569d82ae5a728e1c4f3238568fe9688c80b47b5f2c8ed595f86ee657ad14c5dd34515f4687f97d1209168ee6d09570b47318d4c575a37a0ba625ad1ad3fd23bd68ce1088213209168c67918f312e2968be48993bcb45b4bc49985a2b8c3e5cf2d14c7512c394f2e51580cb2795689e05183bab44b3fec46352ed945208040b292ecae631d94bc052fda5fa5cc2d11c23114f608cad10d1df195d687e8ef90e6b43b0d64d0dd11f24b14d267a09348a87737946f3957f212d6606cc0943aa12f23a484b5a19a1ce65fad0bcda12ae2371ad0acd97069a3662cdec9e33379684e405995cb423178447488c6b41f4b9c82f9742b41b31fc64096d120b666e2bb9ccaf2ee5682ecc68205041a28a4cd3ca2b311f1f94c47577399725dcc66199a6b4133764bd55259878a0f041819258b40f278c4eb5a0599de43bad01d1df195e330ab5ec3c51e4a5af2d00c309077567fe5e88a2517ce599487559fd946a62ec89559fb907664d2cfcca2703d63c2c9dc50b98b5e42e2cfbc30927113e2627e8f8907894fce9f99298b32f41cc8cf5539a84e5caca9c9996ab6728ac07295b2b3eb164c97453459452029c51498c705824d12cf9c80b13c655bacf8c4a1146567be72b98fb1cb15b8e95587e52dc628a454680a7268967b681391e0a35746ac82459eb8fca28a2cf4d71b1209679e06582a1260d67962cf9872b3c7244c418890eb3c31fa49618aef2625677e51899dd9016264c4f8920cb3b735bc94a59d9a87250eabcbc0d90c6a5e5acebc83113154c9651587652649675651586e10eb24e3ace9d4c124b55bae41496eaa4d7414493559d18ed24d2e35f934ab39f289c2cb8999232d552651580e52a91673615e8299262d497e405925eb0cf1d8cc3359cb8fca1edace4c47b08ee11d423c84692c2628cac2ec36f30b9671e82a97f8a46f31b491b4fd19fa24452ce2d98d0eca476c14f8a2ab3871ba435f97c4b3834a9c9d658678bee619a91bd3f9246d3f867f0904aac43430cb1055018bca5402b2dca2b03fe596ac4cc5af313166fe4c98829131548de8ef960b210156eeadd9236ae0f37946f3957f2e0e480a8c9c5db232566f6405920eb3770f6482659b98e821d14827589382ae624a973cccf332233429bfc15726fd47ce1b791a4aa0728d41b295029ffb416c827501fa03e3ff482753fba7f628aa8ecd1d923e54fee14d82bb262d472e49b91cab28720c43789942ae93013cba4558d8ea2464a864ca2b0536557e15e915aa51b5104c5191c91b7946ae87f9272a5e74bcc8d554038c325eb649a890aaffb222c49a97fcb2e7604c14f938eb31f663ccb95081b31e4204bd658a3b1464204cc79403251a557c864958d27f637eab2ad98f21025952ccbd99725cd50eec51943aa7e34204cc793f0a833628ca0c51bfb14646fa83ad08120e94fdec519081331e500c9fb50eba102663c87553efa102663c9f753f9a1024fe29f9d081331e4fcab53d081331e5a9a869d081331e434a86dd08121b5436684090d8a3bf663c8ef529bb31e420494d5407b31e501aa02d98f280a328c65b5067b32e419a8d5d997235555c6c518db6a473663c6505475b31e327acd4d8a31b714df615481e9269948263768993129220a48dd5041a0825e4aa80c9252a0147ce0229364b0af169cc2b552f8f1e54ba967c6250f6d4a56cc798a321024a54a1d9791259d5886ccb91d12c415bfe8b38cb8a90f0a041029487262163eeb16905b2bfd3e1e92697012d5d3f6683e9608b33b28bc518880b2002412c8678fe1293d40068009003241947d651a91a5042243facd8d9b1106228b27a9d14127322c34b8b59a799b632948735827ae0263aacdad14130dd66c6cd880d901aa034414082890c6666d4c138a2d1462669c84a808d242d609e51a98270a1228bcc988a2cb34f669c7a98a31129266d4cd891f501b20344140827d051209d41428633333a1ea43b28a291fb21284187944726013f66b0998df13163f64c578a2c9fb328bc7ec8f872442415c960917f233263ec93d96fe9fb328a492b8a2f1fb205a4c054fd9a4420d6c179948ab33b3d4c06c8633306e66d425099b1061e03441408289145a66745178fd92dee461448e91b3320622a445389072bda3c9484683cb31a241348f9905531ce452a8f9d221260249cc90d83572b553f665168f53336a66c451891f501b203440658281051209d4319936f25e23f6498086ed20aa4bc431982890502) (ReplayFast.packedGroup 6 0x42444189a66b3936c6ccf88509112622544488897145612bcce490911462264c1068987295e4eb2d8dd9f1112628d2d8cc7e50dda6c3ad7dc99d35f56c5eab3984cb62b604c8ad57838b5a5e0ad89d45b21bd5d0eba1905925cd43ce2f691b4a0cf419c8795b119062260ad87c7c1259d6c363189aa2b617143487f84e8b61355fca20551194521f943a69510b60f0814bb25a7da7ea69f49f85b058b5a3fb2c50c5ab31416c0eb3d88cf07896c06ab7902323c14bf619992fd28c164a651582c332515eee06697bab0bf28ac0cd985eb5ff605c6c75afd80824ee2d3fda7f31716bee4cd9176b2130adcc84551194521af43c79510a357487c8d55af9a0e664bad7bca2b03366532aa8d4bf2aa16b6e2789adab5eb2b448da5af3832e4dfad78d01b209d692665c8a29194a31b462d8bd121c64ff4d248a24ab27178447188c6b127065cc49518789e60d748c35a49b492439cac95aefa4324cda965cd791ade4b2ad76c6ab24196bae515819b328a29c4d525ae9a49a278cbc25a59841a4632cf8d9f134b1435e3a6952f0eed4c6e92689e3263543a687490d6aa6f28ac3ac87c12a6d657e286995ea31b0d748c65ae78bb6483a8fac50923ea4402a88d1b515a25442d72d00f26454ae65fe989717f55c3e51289250b1a5c3aa81d503156a4ae2d61cab52635564ecbf95932ce26b0c5fe8bfb24fe04dc82f92e69ef73dec51f5ae3a1b24ff2d70cda524716b7e515837b06fa5f2cd395ad386de6b4a886d10d22214ae61b2918cb4d769ac6e352a7a54e4ae2d6ec4f3011a08cad6dc4ed2d816b66cbf9296a99f2ff4a678bfab5af25343b086a50d766522d6ac74d31e16b4e28493acb5a338e4a215acf9ade4b2a9a4d4bf33c153c651494f1240e4d2482654f19eea0c0c1de5369a6da4da4a24909529e16b3631b971b297e6412d31cca5195a43b4d315acb9bbe37c2d64cc7f03ee3202965d297347655c49658d8328716b1e65293ef32fe5bfcb53588f8e9a623ad62c9350c622422c33c61d30cd50b66678cd1250a50b2d61cc5b144e65fcb538ff5347f68fc63f5ac1aef64482d5fce572e1a3962a0cc9fd2ba543762d0872eb2973b6c76b994aa90f18cccc69486b4573ea4d15594d94560834ca658cd9f661da4c66540fa81e4372852d0a521b95046a079410a1c34294a085067a0ce4382874d06721d166a6cd49418b57b66a46e55239b3523722841d08324715096a129238a1e333d48785475991651d2d5dc5151465535e34a868b0d221a4ca6b949cb20324d4c805299a53228d2a04d4091455472e48e91cab273209cc9c55efaff257baaa7d8bb2a9d6a16d428a2ead3b0804b4e5a87b50e28bacded9bd145d4afe95f8a2aa387470c51a59e1b3c228aacf9d9f3145d4df69be8a26b19363245195ab9944a01040a1936c9eab3d5451a5191a32228d28e0d1c11469642ec858a26b1cf1bacc73589d8a7e6272c69c63131a54f5e7d493d6af632104bd85773879e144c1ac8413013e0c3c1e357939f5a5e4ac1dd83b1469603e0ff980ea7234e445155a29912a68a2ce1c74f338556362ec958caa03540451753298fe64ca2ca7d98d329d3d4e7a98a30a20f441c51254c590665312c76c0c731d964561799914b157645cc555155a2aa28cab6cc4312db14306b3d90c0b37766ecbb9529989e643dc9da53eda7da4a629ecc08127b169ee5fe8bfb34f65552b72ca290bf25b929c4c2fd27116adec0982a3271d63d60c698f4ad4f5a9c94c5ab581164ec2d59c7e535631d343db5aafa5123c8c9a0596b99b24fd2cddd9bb32d543be8a0822ea7e34fc4877570fae1e2892d56ca311326202c9065aab92266aa649a8908b25328ac14f9928b54f187c311904ab54b28ac14f820d262d6a8e49a99e2b543477c87653eda1d6459c9f65a9f922620c448651ef906224d48f75a9d926a576448450c5a5e24c0a940d28121896a6ed309a4cb5334d34529934eab035604a3a55719b4655c2d30c9930dea1bdccb19a60a723185c3f39390a0831bdc820908cb52f18dcbfc5a6b9aee69aace5c6ed339566eed3e8cd8a3ef47dccdd5a51b4a20f12d4ac9970fae5a82d49c30720996a464a4915eb51f493490758ef8fda63bad46c435086e5decd365a8b9062252494e5a3797fa2fecd1b9554b44f1074d135a8990862104beb5a87900a239ccab5a2b9f5e68aad42c5e311d24e1ad41c279262150263a6986d281160162f99804b50316949c24fcb9fae3f2c3965a7fa0ba636ad3ed2dd19754e569ca9298b4f7417cc4b5a79a6aa45049065a77a0e646d2d3ad27f33b569cebbd91dab1c7638c5145a719076693295fc7e7257d69be86a8e4eaa630a6c14b5395b43e4fb2cc7cf73209969265e88c5b3492477c82f998e9fa33f449ca56a3ad46438ca988bd0b4db28ac91092a8b4d7362cd1d5a59b4b228b4c0a883134cd69663768a31145a6964c0a894910624a72891c2c522456966d2c8a33145a6054d358a35144e28ac14f8a290a261bccd36836f0a7a68f48d25a6d922620c49de5a6b9062699ad34c5db2485699ed268a30b4cb559c14b5a63aee6459c66c5a57b02a252437692f4b4b328b4d2c98150dda695ad30d24313113fde41a979eb4b7244c4188904b4b328b4513981514566964d2d86f3033206547fb8a30b1df1afcc774ff793263fdc4a489869fef))))) (q (q (q (ReplayFast.packedGroup 6 0x5bb2e03c10102064d4a931c09524c570168a086b52699700e3ac904b28b61aacaa85c019e024dbac5ac41d31696ffe51594bf27bd6ff651282ad00824b12dfdcf412d796fe64139820b7576eac51a5b9f91266e7c51a5bf783b2075c19d56cf8a1a5b3adfaca2d1016469e5168993234d428e51a850928f24ed2d0ada1510f6428adf9c43b24e56fc65128089081604ec9b75967aff2659a8fdca2b054647eadf7d4af30c22bacde68a30afb35a4cbec5bed90625b1c4838a2501125c62abaccad2d0e3324aba56c790625b1ad60ca2b05466b02df5cee71dc2027488f83c0b5531864d54595b86fe656adf4d04b2bb252cadf3c3cf013a04b49d85be58b5e16b48575be38a260f1ab66d0b12d996f862099bdf861e3c92d09da1314616f7642299bbaf1a28b294dd0e3280231d4d278caf253666ec8ef5bdb82c26a647a39360b7b310c421794eab7af28cc186842f31916f56289946f31265a62c8fd30d323d6f4e18696ccb7a328d4449931caf771014bdd5bcf8eae4c52de6c99513016f2e83980a724916f264929592b0ab5704c2a5bc7944e07ac0209a78a22b249c2029b00a72757049c95a25944a1784d129114b4fb4fbcd3e56a799765a9ad4cda99144d6f1619e8aa506856ab6a579aaca94328bc44a94a0ab4b1024ad25bc3946a452c98e4f2f8e9a3cbca3f8a26b78302149b856d1ada24be45135bbf8eca4c9added90306b24ef2dddd98d0eb24aa28f7c91d113e47baddcd84707965c42ddbd11f2e216ed6515820b2cd15bfecc69668a7e33c44ba55a63946a14eca82565794560a840ff9656af2b2454bca51dfa1c6500463a9a4f27fa477cd318ca527de4fc4b7f93f4b767663410694c8b7635a24cf35793b2c65e4c8255ad1a1866b4472e5baf8b2a59cadaad83334f56856aa6887d21456ac63189ab0a0ff41fc516832d108a18c4b228a35342a10b45195a15a0fe0cc4516832d108a18c4b228a352eda225444894b50952685497f853b145228c495f880b133e1d84daa5bad945a267cbef5bab8a1644eadd4c41d215d6e8651a89e337416e9e8a8991ca56b28a40b592b4b6cb220cdb25ba58fd253e2920c59724816e8ea16834925096e86a2d931cb73f225c4499b50ab330d5cacc5b9d922645449de52a785964a9adcdc4170a0e4bda7b2c33f1eca0ceadccd67b10d20ceadcbc99f14596ac63f39ab0b72b18c47975b938fce1d94c295b91a2fe4c72a6fd4df27a16e3e8df941ab71b45444825b23ae2e08dada3d207069e631ab76d87120914a166678cd1250a4b9c134834f2dd96d4e8089af52a1d41fe83f9b53146a224cda38a2cb6a741fcda9842d1465691e4459b6ca0ff28c4516899f1226202c95784a9082641fca579a4720fe10b45195a47946a60ec4f188932e124c74990998d22fe6aecd2396fd009a6c8a83fca3120fe28d444992ff305228a283fc36f082628c4516899f1226202c2548a3327ba6434187850920fe5af40269b60a0ff222cd865b758f8e6dd299cc7bf0d6a4ce2a95c2bd2a55685651a8a33367e47d2a8ad51514594b2ed1d92cb342a41fc973997eb71748649745b89911627ac47099a4b70f2ff43498bfaaebf28b440589e32fbe408c2c7945b2ebd47168e28a2ca9ff28b449294ff14595b96514979f2dc93fe67fc8678b5df0c14826579daf3a4cf2d23ca2914660c3c0b59a4726c1618e90398632099465e516919735dd6e1633b8ad90ce16c4e51a89e33625614e3e29852b70701341a98346a2bf28c44cf86a912a6457abf9ca350eca5fcadbccf6f36f16e06910936ab3134aaccc45b7f946226544a4920cb6eb248cdba5b7d82824132dbdc45d08ae28fad48d14135216dde318893536ed6de67b19360b6ef4544c105b7593be4cba957ca2d10664ababe6d7cd14696dce7a3822cae0b5c149805b71acf64e6adb7c937330a41e2db6c9350c624beadb5d1512045555eaab8a2cb6d309bc135904cb6cf0844a54590d94661424c865b61b6c228b2db2c88714816d8e0b081e4b6c30cec1a3882710f24e0abd2d7a51cad6d7e10993e0b6bb021c9b65b5baff2243adaccf631ed60d02c31c08730c56c8eb3d9b2306755906b20904ab6af28cc2849608a31f463c5145b55945a2c1444a90cf22a24abaca5c937083e12a4ca55b53945a18c4da984a9083e24dcca55b53906241e2ca5ca33329642bada8c2050a1a44eada7c50533556d362d780530cdd6d2e1149252b693604c3e2936ab29728cc028804d126e1424187994b321a486c87f9900b68f18c4d2d5b459ec63dac90d5b43a5164be4d275b418fce4a92d9fca330a12652ad9ecf631ed60cf2d9dcf631ed66302d9cc41307fd6cde3e08625271d6cd666c90f0b6671e74c6a9990a1af3edc35990d6b66328942c9867f27255c3e51286212e1d6cbe34281109fcf3f9c7e19242b65b3cac8265b2b9b4a66a2cffcbd1144a2f9ccff9665251b65fc96e9ac6a7ef4fdc9465b29b58e43ac96e997eb3e367c45195b278a76224c51a57dfafbe4cc2d92c90126216c8e516882710ba4e0ad33c669258d67c6cf884af09421bb4d33883114596a26d449a4cb6433fd4d8fd671347d6c76516880b124a28b44c989852662163492159c9b1b6416cc5c5b1ba7fa438cb458bd2b3e367c45165a3d945614f414f9a3cb3e367c4d8d8a2b095e224444a99c90a76) (ReplayFast.packedGroup 6 0x6992e60d3012561706ee0d9378b74328d44499ba0b97f4934261932ab97b107418798b6b97728b448997deb97328c435a899520415d069c595bd212a4daac87d90f2e8145ce95587ed268146ee41d91baad2728acb499172b96f28bc1ac9c3cb96b28ac1509567227972ce8e48decb963276488d5caf86b2578ae56c539065a5eeae55c08d045e609c2799320b9531b7ca595ab5813e6ad2e53ca2b2cae2a1c9e55ca5946a252493a5a0793fa681ad61ca353586492ad03c88d1292681ae51c0f701f64e72e50db9f14514cd651394b52669607614f981cb93f144ccb057bb86ca5eeadfcc93737f1727651a842d0a7247cae4dc2d100a60792e4ccfb31f5e4504c4f8a30b92f63fc8a55c43945a710c9c15c95a29628d298ac5d70bd64c52840ca33061e511ae14c32d385148de8719236ac7f07fc150963eacab59548408a26b9270c3ce3e56b99dce3b84c2388932d725c52e48c7653395723e7de8fbb25713fd68b38ff51451723630c8935233d722e2168a32a9d3412c2d394e8a537604c3e091daa107420c63f942521ca316c62c8a89190156e65198515140156c651695b10929477e512861b01d567d6cfa8a2c9e5f1f9c7975be9a2a26fa2c27c829309d69f6d3e91deaaaf555cadc5c679f56719ad83c42d360d434e869929aafb33b64bec5bb991266ee2a8ad515144d435e7df90d6a3eb47d451a5adf955e6b7ad51c88b3545506644f9418b9131d64b4a5c538f8a714ae1edc3d145d70aee158a30b7bb0cb4dee5b53a0126d4add2c61737496d46da88a34b66f6cdc51558a18dd66282c84c40d3211540ea818a34b4b3696451a518da31a28d2d69dad314696c663a69b18b5ab1f9cd6a588fb11e28aacd2d9a5145d46de51a91b72759721e51a932b16164c72bbfd77f14514c4e9898a2ab90b275451a5263818e498adf3c08937cd56061bb821f01a2568ae0ac8a938296bd65149af5274d6fce1ba9bf2b6eb268cdba5b89b71228badccc41f37315236197948cb6671e7cd9953d984064f62c38c33130e16a564f09a94b0cf223cc335b43b6865602e41ca2b04324feae40cee51dc25b42e3fceeb1dce5b42e3ec513077954664549518b8f74bc49b55c79a49a2794b8096f8b8ef28bc1e593771ec60f0ae36c32d38d971d6c739c709e73447ccbb5c6d945a21141f983f938da28ac79c9c6f146171ce3329106b8e3452cc8e5c6f9292707a79cd10320da28c277ecf611dfa3ce2e36c3f907e671b4a6886ed108a5e345185c6d908a41b45184f05868a3c1419d5c6b906228b2e34c9492fdd719e8ba934ab59f6b3c5165bbfb77e28d2e32c831145964864ee9920b46b27ac4f68a40b8c7718c5175237a46e68d2dc8db9114693f861a18a590689400e8018fe0b8c713cc1029c61945e02349ce93792d8a3db4c315c5fb0261f1498c56eb93525baae2ed1410d5608d2e2dc6b90d4a5542e2ccf0b26a9715e4a48a30ac43396c7449620b8ab28cc9af8a8326b5617e515853f30bd60c62499830b84b28c44a49c24a337289c4cc85972335714ec09965ab8a31dcc3b89106b60f3d9c2859b06b89f4664ca352478b4e18b49235c4d8eb227949955c4b8eca28ac29f819b33895cc6b988a2ab89306d40d9936ab88f14ac8345445825a5112e22d87b30fa4d6ac3bc2f330ed710e561932ca7272894b509392b3eb413c90c99f4b883407491a5b0d91166c32e13dc27146570fe318893720f14c4e9898aef262170f60459c3b879e4de2bf9d7f3146970e6cc687650eb248a45145c37932628b2b9cc0832e7170d633781350cf570ce20f841325f570c60269733378959be51a889f2fe75fcc587966eb85f516c51a5c2d93c66f42e15c6b513ca4cf2e14c413215d709e182912eb447022cd115c25a49a13cc9955c2383fe0a7c9165c219dbe3b6487f850d07755e0620f921b14b20d0ab35d2ab05960b44515966b2f01707e4c9924eb83b066c3778a2ab46b31b45138c5925f268d2c67d8cf2751426e3708a26b0930a84279820d3091403610684f32d89403e807900d213570563b5961caa13289448e95089ecf14e47b38a2f0a7670545138a2b0c621b4c9ef876d0ede5d445164f678a7628ac3189c15144e3d9c29d87e914553d9ea6489c91ecd5c16c8a9048ae331284185833aae2728cc18798d0b09f42744cc984eaebf28bc51689131462278c4cf99a533e65d7a89bd095011a44dab78cdef2f513d9e7b3853b145614e4b7897132d5620f4e0a8a270a7628ac318917f0fd25322b78ca2d0a721324269853b145618c47b392fb36da704c20f9c15144e598451484c309aa149429786d32de246b4b08914d27be28948bf98132c3e5c94d6e882d28a65c6412d920723c641bcb99939b093659ecc9797052435706eac1911e9ecf14ec45388a913966ffadcbd199241a6e5c5185c15b82a28b2d9ddb3b2e223dc47b398c0b8330d24c635c0b9e226f12e0bc08d2df25bb2e0ac8310a727054e0b853b145618c426a84c3381614e429d8a2b382a5bdc51282ad011a5b14d6e84d325f6241479a841f28ba61e4798904d2e660104b55936f1e026f141878a32b82f28bc48993bcb82b14ec45388a913966ffae09c3cb060657b2e08d8ed2dd96bf6d7e904cb81f29044b893dcb81b0ab4c245c0b8a7628ac3ac86ed27bd70268379718ae0b0294b8256eda602)) (q (ReplayFast.packedGroup 6 0x10d4be596c71459747e51999b1144a747c0729d26ba3f747c3768a3333622894d0394af14620a0413e86330fd274844d494a50b5a46049378839107e601c3399073132226348bf86833a4a6aecc7b93b732417496e92917714524ad493397daba4318cc5189d0d340e28cccd89d1f3a421fa43768a25295e0c3c2099bdd3a4659f48bc9d0d146666c45129d1f0c6609f41408a31340e52bce9080e901ce748cb3e87cb0dda6f74209830f302a4f6c2209a4d131a48941fb910d077627ec4fa9854a2f30cec2d78a2d22f219cc97a891d20e6190c4d389a539be66f4c909847308a0eeae94ca35086e10d4be596c71459749e31996c7145974969db9921265561568399854ba471dbc3b69d191459748651296c71459747e51999b1340e18ccc208a252d8e28b2d91c76d29d15a863e596a0ba1f48d4e8757598eca4caada9d24d2e024e72b5cc09f2d71744608c811d325d4ebe83c89171086433c484510d91fe2104421910cb58b3c14d0e508f9462278cd0954bb883628fac33c99333ad681e3769d0d14620a24140827d0c6628cccd88a25061e681c2099ad312926f74c338a2f35d26114e359257a7aa602cc0a89a91e820d147828f732d7a541492b522588261fa4514922529766f9497a8a2ca44b4894b4c58678dda28c414082893a1a6b4cdee89490826619c18799b1144a18cce359cdf92921fa4c0a89a9134e269419d85af0cde19cc8399921325e6116ccc98f6b40f5b1c51657638a125d8ac33d9b1144a18cc07296c7145946e68dc8a34ae2f4504b8b8b0f267d466e8a098eab9fb1ee4e7e550586b20dbc1b99829145d734644a9192a21b45fc9935111906657aaa2bc5db22a174365199d0d33622892e39c04d03d607927a2cf451e924d32e87c7c13a1d6b5e8129c42ba1b28cce869ad7145271cc14482810c66515c1fb911123de28b2a2bc9352ffa28bce8d889f28ad71ae144828538d60fec4bf898b2efb645cb095d0d850a71ccdd28a2735ae28a4b4e828905027434074977d22197436e868a2cb5af71cc14482810c666b5ce688a2f2a0a466c06580e1144a619c5188a2f340e41548808a32b16f0c2cc5b519b85020a245189c7323367344c228a25336228cac22ca2f11166114e6f5505b9a2466ce398a3105120a0406c80e52a0a2894e6f9845945e6ba4c22550594667344517828938e60a044469ad2b9a328cccd88a2539a25df68f78a2cb9a328cc51a8289050271cc28491b6ba03201ce215cdfa46a737aa88c24135b96b5ed6b8a2f0ec21d8cbfc951101b27402a88c88b0c6624d44815ad7b8e60a241408765146a13ccbc25867922e619cbfc93f4a33728cc1408289146271cc8cd9ad7145217e43f39511144a18cce688281051271cc8cd9511144a28a42fc87e72ffa5df4803876535a573465179cd1200e1d943b18a352a065414bfc9798aefb54445128281051271cc8cd97fd145227f4d695ad7b5ae28a2a88d19b145271cc14482810c6609d406c80cb126a737cda08a2914626b5c51487e7126a28c42d395110d7a5d6cbbe908f358a3ec43b19cd1275e27dc4ff9d1136a65d64d7a8a2f249a40ac84a879d116e2634d91519b9466466ccd88a24ba3b050c9b7519ba33674345165d1b946a142c8db5d11af3e672a8cdca2d01d228cce398289050a0a048cd91ef2d3a44368868a34a7130bcc9c4551da95e11b4a8e5d0d90627432e39c63338e6744451280d92e9e28b2e8cd96338dd7446e888a2ca65f26443e5892113ba4cbae8bc9a5131a261ae8acd8331b6505ae89c83b294974468f79c7394660a2451a8437156a10d4be59221144a5ff4d2c8a2ea7eb241c5848904a1d743ac8b393f4b98b731451a5a1d88266872c4adabb31293d867b08efb20916f3e51287c111521764de79c7325f544e64929138ba1f177c8835d0d923a18cce848b09120d742e8a596f6ba1320c4b7a5d07827a02249b75aa9913e6aa28b5c82722d54ebed5d89fd275d7406319888b3a0174162c697f6a29362248a48f1138b1740e1849780ba03289448b893538d6243ae7fc7572ff173f63f090b2b87f20ece1f56c1933e4c8abaad75508aa116cb605cfb8fd218c4bc15cf98662584ab74d6e9146173de1878a32b87728bc0449c3ab9eb4134a3b80412e6973ce418978caad755ac5195cf1aa4e4d2ae77d11f334573b61f49453277973ae2899698b9d314ec51586312991739eaec9151120d60c62069830b9cb28cc250842d27b95e9e3f297a6b5d728ac29d9aeaa37314248dc5ce3880a563ae70dcbd14653dfeab39842b75b163cdd655af944e165cad7553d9f524544e545b9b858e1294dcd59a1944e6684a9e52719e1e3dcc9388f7eb9bf17e449a87e70c6219d27fed5891ffa5b42b17c20d2c5d5e863b297a0b9bb229c454914b255a607ae6dc533369d67f6420884333f93dee4c0969b21394b967cc8f9725ca6d3a7bfcf7f1ef541a61529068a91f490ca475cc592927312a9eca270dae5654a9e5cd9860e5e761e583beb973289c51886b5132a72e4956979cb23b24dc413991cb9af222cd4f5cd5a5561f948ad5cc7b98e28d2e69d45b2fdd7346d5d89fd236d660eb629982b99f02348065ccd8c7218dca2d9acd114e5fbae65c35d2639732619a91d8b98f516ce62c9e5390d730e84e8a34a5ef108497b5381a5d22be49c05a65853e) (q (ReplayFast.packedGroup 6 0x56d4cfccc6d25f274ca7afd57534a93bbe4c988011ddd69ce14f9a72ae7f222c4518a2f09e6492e9258ab72275567e15f9530ba23126424f8a3eb37724dcb4d5c6b923a47b298ac8a9262965263b099489ec33d8451958659dc23ba4c3254dda2fe6e92781ceff1e064d4a91bd23721cd5cf637b973cb2b36564a6e5291879628bada7c4b3369d4cbea579abb09967212bf1c7bd0f962902d2bd24d13ca278c517920730ca3cec11a5d13870a0e0c1174f61b40e3d8414482813a263bec51884a134ae28b27b0c9371ec25f8c997828905027434e898efb33620c3c5189a07083e1bb494882890502744c77d83fb38d54a469488845065666ea948c9491dbe3b6476e8a250c663c1419d92913a2204645179a011126567cb9f52919db23b7494857e3a65e744ccd88a2514620a141409a07051218cc7b08efb12920c3c20f98cf27524bfc0ef8a292c520cf4bf18f5f229267e4c80532fba2666c45128a31050a0a0413a9a0705123d842898a290a1e1404ccc8efb1eaa1424d5d9057061e107c4a4932f1eee6efcc228a2f11f222a447789d9211a28b4e798993226a0cacb09927313160d1424995ab208e6d94830978e9df73b7c76c8a35086a4402e89d9b1144a0a0414486331ec2744c51a8509275a61744188a2cba270a241428a311ec2744c77d88453a1a66c4512830f340e107c140827504fa18cc4a486ed265e5a144a4914929521bb442286332e7e28bc18790552d7e5a7451487e5262e5f8cce58a272e164dfc83e96db12926aecb368f55258e452c83993c7223e3c24c8b8473303d5b6eb6d911f078a611ce848a2cad0b4124c7e892f12726114ccc89d92cfa1ef4b4298bd14814526422991708e6493aa54c6ed37b9744e7b09d0d336228941878a31340e107c142828104ea09f414486333a265f2c4a486ed0fd27224b5f969d14524c5cbf195052f42289cb8594a926fe41f4bed914924ae6aecc4a8443258e0d148399251278d495e376830f24ae6f8495b98992099744e5189d13302a1284d458a2cba273d84cd88a251462681c14282890c661bb44a4932f3a26611428999992cda276451499cb0f7a3bd447c961331be262c4d389a5125e290277adcf31459744e1879a07083e0a241428f6114622524e898f051ec2743418793a9340e107cc7e99b11de95a76b4e90813186289ae35dd0d0dda28c44a4830f340e107c140827d11f671acb369256a56f41f495b872aafcf5f9c8a55d138dda744cbbe91ba9deb58a477a811f03be4a4685c929123bd752e782904cba935af49af59d78dd2675a7c5cf8b146166e67df8fbb3371505644f9847327d59e620f96a92ed259e2db3c43736cd4d660f3815926b1659ed14891732cd504ea0994152f22363aea3d5692f7574d6e9a820d331a74dab72c6bf2dc95fb648e862523e247b4bf65d4580a612a419d5d43a332469c5185d41945e0bccddb5a01a09243fcd005c21883a029c1849c20a7fb438c9fe50d78f8217944f890d6ba7f31b4e995c9bb02a3da4a3b9c9aba7b28bc04483dd08164dcae9ddc5d145d5d568829755060e47e2e9cc12d013a04aae9bc6ed27bd6ede7758ee5376e28bac71d8e3340974d61068a2a9ec73d8c7b683c4ba6731d4d27579d9ec65e72e98d4af130210b45195d2f945e41bcb885d2d8c322f4a9ebc84327ad716e7d58faf1f661db4e2d591b811a08ccd6e991aba5771b4a5c54db8fca536aba0ca2f23c22464ba0537181064dc2e6fc51314653d56d5d9847099a3d52c2ad4ad1301443644b836f277946a61838a32a28728fc8a19b7b14655c8e84a9722a46b289491a91a8a44b0aec1638a3ea2f346cc5e95317b31a1d9498b5d238a7e4c42933c1fd0e7e289a9c3d38714596486837911f055604fcc83507b861a41ead9fca33095a6cfae92c9a91076260ace7ca2d1062289c5168999339d69c64d49a70a76f331c66e58ebb9ca6344789cf052d79717651a850906ba4ed28cdc96b12de2902920c999248163a65158a33146a13cc106850906ba470cc748a31295e28b489bc831383d5f264c98a2cb43348dcd0c5515946a0864e8d52a58fda4a92ce7ca25145a24742cb99cf2a2a5f2289aca27226a44dc8cd4f61a95e28cc7b0981515661bb497a8a2cab3f28d4422884110860cecdc89d112b3d3d86d0389373a1a28ccd03841f14620c3c7b09a07125e24e45199d0d061e52bccd88a25083e28c4140827538ba24bc49c94af083e18ccd5d99990a12446c51a89d913ba59b447c88a7115252fccc987bd1482745ce2c8f1331d64504e3393b714597176c7e9c590dda745ce2e9d249ec328a428998fd38b23d8451a86ed39e628b2e2ed4af3362289451886330eca4cbce4887bd22ee29044ec9c5d22354edec73914aba4b28d47b0c43728f23d8477a833ab8b310c4bf893011dea42baab6c9e32ad97176a579a07083e7434284842d086e1bb418798fd28f23d8477a9629302a4bd45165717ae2e28c2bedc9a92fb53e1e4f18f86b07b4504c1e9c5cb11365dc1e7911f31126f14bbb9c58b00f10441e49976a3031f743db54a5b12a4de2e90d84706ba3d52e93d453145a24248f888a939cd3ff6c728ffc9e730d6479c53f3994a459c9f95d1f908a20ece5e5d298b5e21141878413095a219c19d5a07946666c45129a070c6674a451999b1144a681c3199d1f086e) (ReplayFast.packedGroup 6 0x25249275b23b37a28b2adac94914616ffe3e2983933f15a3e0c6913eb07328ac29f9838b16f1064c5b516da2da252451858e79066639a8b6d16d226a6d0c8718bd10caa190432890d917ce5a3cdff95b536465a348ce8a2d145620ccb4e917f29fa5194839949530314676da190e317a2194489a916d2d1e43645f386410caa6ffcada919d2a6e6c8cb468a271456439451688332d3a45fcc389053382a519491990490bd6055ca4a996f25da68fce9f568d905a28b2d91d537233a289c51586410caa6ffc32b86513026243c20f8937127219a4497893530e251bca329b2320ae48ccb7694bd02ae28b4b468359245a478cdb89888ad1b28b47d68fb30caa195c3289813145e5a3489c87ff13b6555c81897e2a8cb1dbca3255b5b68643645f3853f2b6a62745135bffb08e22a444988a711fe28bc2029d2b0a7e6c8e5159b2337fd5a3e8b69b4321b22f9cb47941514655a3e8b691353686438c5e886410cae43645f390e52d1e107c47e893538da74dcc30961707ea64fc5195617ac2e029c06698132cae4c1ca3787a5032a28cca4a9698b0c3289cc3099f8ba6f24d40538937083e28ace9b86ed331a1d94519897f061e71f4c0a962931823c1409399b6ad1f6d0c8718bd10c82195c4878831145945b6da190e317a219543288a29382a45b484e88432d1d45b68b6914f3686438c5e886511452705489a86550c82195c86c8be721ca604c8a496e718ea693c63f8c81202a66e44188a2cb373243c49c8669125e19b4cdc87472aee493c81f9177148258d438a871312fd58d651492c72c6a45bccc6903b0f424c84d6e901eadcf28a463696e7108a5ecab73c7ed18da033432086572dce67ec06686412c3652343b286ed312251fc519966b397a0ca4d3256e7944e1f14c3096e7065e0ca4c0851499452604c44f98471126229c47f8a2f082a4524e409c7f223e28a43f6986b2bde6fac8ba86bf14662a84b425149b49e31d4636986b33f657bc848924f22ea452437f934aa2db453cda190e317a219445149c15226a195486c8be721ca0fd41fc83ef0fda61ac84e916d2296227c44988ff38961ba43b486bf33f628bc636897f146631d4c0a9cf7327a693cc6097772d0945b68a79b4321c62f443288a29382a1954c35909d226a0fe41fa90d917ce190432b90e522da20c4516516d921e493c49b903f22da438c5e886570c82243c49a892f127243645f38c7f190240543a39177148261d49a884c937d561d6c3a8a30a2db693c63a8c6d397a28cabbbcc7f38fe5ddac35c6f1108657aabd9c83b397a28cac30c90f30c224dcc0a97b330d5712e45395ef12ae67ece7053d7a7ae243a8a7db4321c62f4451490d917ce44d406687ed229e289ce25916d065a1064e0883592bc570463288a31242e28b28b6c53f334d453e8a795b4a26b44d4da190d917ce45b420e9c11146a438c5e886550c82195c32890e53026660cc5a8303315644d4c5a8303368643645f3841d382228d48718bd10c82195c9488905106228b2c55ca29315670543f68c6d18ea693c63f8c810e8e4054bfa99031126229c51795ef07961da435f9684afeb5fd481e97d4a523640c449929132ed62d6cc18a2722da704451a91353686438c5e886550c82195c32890d917ce4394c0998b521b22f9c20e8a3521c62f4432086570ca231fc64096d10e8e405404e96db24c228d2b6dca29382a5b6c81e937f2fe95b6e51a9c1526fe5f52c5ada4f18ea31b4c5598b5282a28cac5ac905106228b2c55ca29382a45244829d1f1465452651487ed144e1074c818893114e28bcaf790910ed21afc4ab947f39ee4d2cb42914129024d348a498ab31695fd651a89052fea437a9bfd317061e28cabeaca3512122414497982d22ee5f5298bd90311260f0c1e78a2ea4c37204b689a0d240e5594df383d9146228bc4049260ad3b28ac8bf9bfead9f0c24b675983b68643645f3916d3822438c5e886410cae4394c0987c51456032c97c9a4f18ea31b4cc195b5150e44fc104820b260272f45195983946a1b5c5199d1f330647b648391ed27af260433593d7213945b6da190e317a2195c41d916ca953066c8e65c11b686704451790e317a2195432b9bf514615a161e193bf228f41cca63dabb258d67c618484a92d9f0cac19d5983933228b29a8d0d917ce10748718bd10c824d4497c8a2738fe31fc51799831dd268fc18193bf2eee3db4b6783bb145267c409187ed067a16b449b94c6b30743645f393512da2027420e83bb061e28cacaadd3714554d462848a32b82344d4da190d917ce4394e0887d30f82289cb518c6d18ea693c1ae9beb0a1228cae08db4321c62f4432a865738226fd45185bebb8fe720488f93bf153a0c0cdf596d0b82328b441884f33686438c5e8808d06ba195432b90d917ce704441884f33686438c5e8808d06ba195432b90d917ce4394c09820d26a26d0c8718bd130924504106883109e602341ae86550cae4394c0987c532aa2664998919933067204d278c7518da1b5cb51930b0e3a451a9a8ca271462469c4c9919925d24e74b889983020203fce409a4f18ea31b4a40804906ae4d42e08ca2b0f8a5bdc5139a0b2df25a2ce9b8a311fd2469c4c997b7233228ccad69c10a26b6d0c8718bd10c8224d4b638a2cb2ab1f14caa95b5b686438c5e890d917ce43943e28a2b0196)))) (q (q (ReplayFast.packedGroup 6 0x1cccc0a907d1466142421a93a8acaf28a4b2b93cb394e06540cc962f033206545148619146650549eb90532ef60c2cad98831145956ce20e95b3121e24d4b6653d7945228cca0a861927ae20c4516562f946a58bc87f9c2127b25deac16d86b213a60b49275c8da29659727bdd86b1ef569ce51a8a2b041a63b4d398efb14655a8ec0a8730ac5f14f430c89352d8e28b2bdcdb4318b6316437e8c81349e1f14515966530265ee449a962f146a5a8ca009c8d3686316462d87c52c5e5ee4515818d32525ff4d545c8d945217e4e4691fd21ea6aa6c748a2eb91b2f9ce4690750c922f42b17d7b92c5e6aa448e8a2caf7345b4da18c5b18b21bf46409a4f0f8a28ac38287010df61c0cb3298132c5e5ee45f390d9280241d45e886510cae428cb3298133686316462d87030df61c143e2916d2c5e5ee45f386fd1902693c86c940120ea2f4432b8a2b031a46b4b3298133686316462d87030df61c0438287d30f8a45b4b1797b917ce1bf46409a4f21b2500483a8bd10c92195c3288a2b238e45b4b3298133686316462d87030df61c0438287c52c5e5ee45f386fd1902693c86c940120ea2f4432486510c323f8420f95b520ae7054b6485a738ce412aadadbd714513f861958309095228acb678fe11e0a16bc0f081df2b6a14dc296925303fe28a4e0a905714626334af75253a4a628b4e0a905738ce6fa2adac1e120ae28ac0c691572cb656d4cc68a2926967054af751c7a38e7054bf38a2b031a593c8f6861904f65cec0ab94a714655ceebec8a31319a28c413d87ed2e76278c51793d120e619e42d3904b23e228b2b9dd73b145947b68ed984d01f24154b7c924d23d9593e515964f2442055ca538a32a38f12a43e28a2b031a604c51482c3238e07fce2980fd244214dc296815727ce0594235847d03965dac0eb92532e9546b651a820d235a476c06880d5243e40c4bc250a3b0d6428cb46998d03fe28a4e0a8f7aad1b6d0c62d8c590df61c14519830f095a59945f386fd1902693c86c940120ea2f4432486190fb21f445188a332d1a252442289873a2e269c39387290ce619e449788f92c5241cc52081e1256a27d44ec982d13ad428e51a9b3f145628d4106818d214628d40ee9855106228b2851d13d145628d406a90ff01a228cc81890a29ef742744c0934b2ff15f9e105820934034884becd049260200fcbec51ed945a5cee88895deb8cf255ce3352539452494c9039d1f86967062bdcca2b031a014c165841d2f7218645159d1f108a5cec070833123fa28b451a891d23d95cee422973b0c3228acd0091ad065628d45169567123a5a3cbf392d4ba3f72f451957b9b056456cd528209146a5ee4cf8861930d628cce8f8f7b130247b451688ef3165680620e8a2b146628b448e95b3146a47f42849b3f02360374d0055b38c3247b2b17d16d3686316c3e28c592c5e56cc1fc9ce0ac5f6d0c62c8c5b0f8a28ac0c69929145245b420986190dfa3204d2787050df61c0cb328be721b2500483a8bd10ca21924b1780d9291a28d4e0a95630a7e0fe4519986b095a427485689810b5e23f4b645563aac6616c0f081e3065265d2856c413215956ce515818d2b6545b6da18c5b0f8a316438286fb0dfa45b4da18c5b210e24dc30c9135146a5994b6a8bd118b21bf46409a4f21c6500483a8be724de1c1437d9d2537fe41943279c1524d64a1a832c619210e42dc935914aa2db67e4a0090d921c62f9c5e8916d0fda41928b6ca29394e26a441d8982a4d76334518526f98b61f1451582cb18b2063451491c703fe046c95a8a32adab316c3e28c590b5a1c1437d86510cae192432089372daa5b245149d2530be46cc51656d5945606349e58a290596705491d96d524de25549355135b686316c62c86fd1902693c3e287050df6599489a9b4318b61f1462c86fb0dfa604c32b86410b5a26a491d8a2b041a036429e962f26324aac397513597a2438ca00907517ce6bace925b43a1ca6d0c8718bd1226a45b451a9465144e43645f380cd0caa195cc0992ed0f8228acca6853d041a06548939adf024a4f845189d4737ea28ba976d13522da28d41b79135368643645f392ed302643948718bd10cae190432a916d146a51945139495019a74fc29885270dda682c96191390caa195c82993d914521d84516968b20963bbc5185139a27200fca46832f2baa31b463a9a4f18fe3204d6481af24ce28b4d6d90e317a202345179b0d26a16b6e1179adb09da61fa89cd81321ca6d0c8718bd10cae190432a913522da28d4a328a27292a74fc97686ed258644e4b859a0b3a6d6b6e1179adb02215fdebfb8a2cba6f28d48189c0d145e6fd4518503189e628c4dfa8a2ea27328d48249057144e6d0c86c8be721c62f44066986b07d25e7c5149c2122726a8c5165139945e718cc44c08d36e304bc8f1c041022174fe8b68a353a7e44d4da190d917ce43948718bd122da28d4a328a270c823b5476b948d3a8e31b45168a2f18ea6a8c9a89a4eba7f682c89a9b4321b22f9c8718bd122da74fcc768a34ba7f28d4519947935a54bb6da190e317a244d48b68a3506de28d4106853d0caa195c51892ed09e66fd451752edb58628caa4aca3521c62f44515994d2d4631b463a9a4f146231fc0d7984937ea28baa32c7c533f253f6b178a2aa4d742744ab926aa33b559c9f0568d932a) (q (ReplayFast.packedGroup 6 0x588c86c586188263b941818f38ba6f24bc488890ea7af0c0c9eb5929831a64a2b85c42f0616581ac3fca3309427152db0c99336c14d469809cbcb3d751dc1e983d530d1525651a850906ba470ca4a99eb37656b6e9f699d8b75b6eb451655d5a2a24e5ad13c509061e689ab40c5092d013bbe51a8509238544e67b08296ba7f0c3c20e923ca6734ce45135c19b8320d4c9035b47b4aa5ee2e0cdc19368d48f6980923d2091545651a853b2a2952562858205394d56be3e995aeba8f4ff4d0f594d9016244c9c152ed9972687aa32ca290fca4b1a943ca2d0b2e247497451cf945618c48e7526b945232ec8b3906599866cd2dffc893353d4d163769310a1b34364d279475314a6b8aa74d73b18ea51d4cfc8c5b35c54b969459a2125f2316a7afd4071ebd5ba6b748a2cb24364845125075ae7641d291ccda724716af66d39abcb353369ccd454139b4a6af2c0bd8171b215a96b529412a1e3336c8785a0599b66812841d083196143ae8418cb2a80b420ca025425a84a32c2876d42528095956b2a90eca1cf5954873528bacaa32ba871d0e3251550068719400a1b343649455d27880a749ae7ac18d39e9434e86990eab99b733451a58f18eaa63c2c29c6db30a560b6c168a34ae7f5cfc51a594f8a7a653ab84d70930dd675e4ab99d6b79f18a4de74f939f264b92e4ccfab39315e9ebd38a2ab0db61b4a745a7da1a669f27ccc6d30fbe1eec3db528da51a28aab98c6ed2e61497e92f8a2ea48b49145195317913e4c5a917c32d245d3ca61968f28af8728a405397c2b087610c5155291913e4a42b47d68f14554ade0b392b6b07b1aacc1e58659dce619298ac62b262974ae1ac9d2ab85b70b451a56b9913e5ae2e26dc4d14696d4e4f19b52a88b511451252f7859e4bdab93c9ef2e4d60c61599830aa7b3eaca9e573986be5ce2965d2cb14593e967d28fa71f3e3e649a25c69b8d228d2cead9d514555ef6bde8a24b247648c51a526f8b5e4aac0938672a327226c8c956d5a55641cc0928678ab87570c512524ba49628d2e2dc95338b573260719cc8b14320acc5059dd8d6a677289ad9632f6d65d6bad9b6caac71a14be3564b904e592ae70c91122f962ce8a5991ca56b20c4e855d17906224748a593bc9ebf50347af54a9854652a27afcf5f21495a3636b978593325dae4188980a7cf1bb4d385c53945232ec8b3940aae774364a0051ed945232ec8b393b6ac9f28a465c92dd276d659e37b9966a4a70c24b145c67aff2262aadad8fd38b13f86c499ceaa38f144c51951adba224552946c6e72585690e27e9a42a7df4fbc94650a397fa1a545fd5397923a18949fa59d58f7e67529cfd39f144d662e512998b272d5cc63f29730ad4f023427982112df14a3694696a6b81b703415691e382b2413488291e2b0a30234b7c530f894e4c3aa1fd43f30a174ae2029d2aa1eb4aac16194c8a79b224c9e651fd9236241a92fc9f124bd6aa64058a2cb7f318c4dfc52458a124912ce0d9c1146972ce6df8a2f287e72cabfec7ab2e4970862d387e92a1946063a687b923013fce51285971fe56846867891734215b3663f8c8139021d14cf75ab584be0f3cd5a5b01aa2e6c02ad9d2f128d14f5e1a58344af175e2cb17d8471469729e2799439a4963d9c21684e8b76314ecdd85571b47655c4bc89438a75f4ebc1028a28a75f083489093aead477204c729a0ea75f66341068a2b2f124afac78c6e731e14f2e8cc8f8aa25f28cc185912ea2433ec47d48faf14561bb4b8d97a6a3271dac8c95aeb86ce0df4bf48a2eb5832794d61570994621aa4b8488012095723604c83beb88f13e41578403388d5c66216853b214173c61569228b6af41f4bf0d7e136ad614e3b687e930a542861069762b08714fcc214f7b94665fc4b045227811a489ac16c9fd22ea4c9a917c53f2da5570eae1922ea7c328ac374876d25854cd65138fad1f52267c2c79334b29f1064072836507fd42b6c0a85af10de42b2d39c6331ec24c42cf4c95712aa25f4cf4516d814a08ac12c51a9a23e41348d483c4ad671e741318a28aec70d74bb15657885a2602bdcd4131ade5a92794c845383e28b2798cf311e524dcada1db4318b2316c37d87050f8a28acbdc99f9280243648718be717a2195cb2b9b4318b65ee4cfc940121c62f4432b865121b22f9c3e28a2b2d6618648b68c590e0a1c0437d86fd0e061fb4d399c15329e4f840cd982d1ef54f86515820b1dba3b549549cb5024e04949f090a107ea2424482866b108a1cbcc0a8a33061e58a2ca7ca2b0e0a1c0437d86fd0e06653cbbd905730d645d4af7909d39e1653eca7971930e228cc3f697f1391a1fb482b832b358216bcdd45ac18e661afcaf75c8da092559c82a9af320fa1ccc2d3866b39195c66c168f7ab29f28acc0992a9329e456c104812702523dec98096ed2e3228cad39db4318b65ee4cfc940121c62f4486c8be70f8a28acb598c59146a69ccda18c5b0f8a1f4c62c97b933f2500486c8be70fda438c5e8865714565acc30c916d0df61bf4c09853d31da6b04da18c5b18b21f14bdc99f9280243645f39aeb0fda1bec37e8127224219ac39787331466605483e8509061e58a49d4884537dd4486da18c5b0f8a28ac29e86192d8e28b2d60c41d3582448418481b1309228bc9e585af0cd6241c9d788450d7e5a8c19d53cb8e5e) (ReplayFast.packedGroup 6 0x14cc7b08a2928266b5451889f12f2a68a451386310fce1d34519996728fa51fc284830f095a20c448989931016696c83c910d345a2244d768939125e57b49e1908d33d64604c0f9355295e3d4c9ee896d381d601651494130e9a4afca0486f5219e6012a09ca290e9a69e451a853d32a96e0e18784ad32426e0c88f51d7b45227c4bd8904b2486200c8eb92f1386e72eacb3db1914496b563f39ad53516659aa27d44f28263772c08cdd1283e506c6ee91c91b7a605aa09d41330226af2a04cfab1f5a1bdca045d6393266532eb0d7a538222902d30c6ed13526932c81c0df320568de7df8fc5346d41065168993105228bc37b86f5219e5284ca6904110b66982eafd94d10be41e2eaec09f079e5c52eadc36f06e6519ad3cca31129228b44189c1eb9975e2ce655d5399864a2cea99a20a3af475cd3c50418dea4102e7ec75939f973864979ce0bab33344b598cce9f8b3bac77498daa78b3ed47db98b89f7f3ef47df98b8baaf3b8477198dab00b1bd4c029b9d14593f26ea68a3538d2229c4548fc89f8f28d451794a11126591cdd05a83946a71a44a488a711524234516872930cd3f2639185a738054d46b378a35146628b4187841d13ca1d64e3498a71292229c4548a2f31ee4234c979cf3014661c49a881671ef55b8651a875939896536ca68a2cb1ab6354b68597b945e36fc8e4997aba9b753451389950f7e1ad4b70572792365c9a7e7cfcf1f924cdad1bda3721cd55a65199a272ad13fc672b8e592f4a59644b88ff0ba9b7534d418205145160761ae911f2e2943ce3c890f2b50775343188f2f0fce663439092bf350669ccc0e5539afba3a2ca9c5d519466689cd9f9350ba0f741c51257958f862644bca5d53b8fe69eaa38d9b128e175365169d4d1465755627f84e8ba9b7534eaa8a290a16754c4c99d511f8e20c4eab8faf32d17546ea99d551452142c51791b7226d754eeaa9d53085a461c5145d53baa628baeaadd553aa2755c2f993c49f8f20c47e38fc52c8e2604a579cb2baaf20c43949a9abaab7544ea9dd4d0c6266e4d2d5d51945e1424ea88a2f06ba1424e535d51a36e44dae94c6313865526631b9498b1573f3cc5555ffabfe52728dbd4af129246daea6dd4d3a5271bc2d792093851753ec7d986eba9b264cd6994af3a520dbc8dc87291311477e8a58904b3c7433ccf151bb880a53ac1969b38b5436a84bd45571aae2371ab0bcc752c2d743e7de9d0eaefb5534d7a58c3831a064c98958df84327434a38526d8eb228d2dd7ccbb375e28a2a97d52f24d93bd6e868296adc3289c38d96e0b5171d5437a9b0eb1330cb4958526da4da413ab25c6252c9549464c9924313014e5e4189396a8332794a0c5169b5fe48e2c0bcd77302d6ebed109baea08b6884d505065995a4192df5d05d31b555a65199cbd367e55a2c0bd81737d5408e7fd9022b5db28c44f88895219e490cd765891883e16bc4369890ae8328d4284842d2755587e20f96c6b12b28d4e26931f1152516a8c8c20523213bc66738f6119c9496ea2984051219482ed5d920b24b551664129458ac97227cb255261b02a128493053c9a9d231b45f38a2517a259949fc93c8a5a71cec9695395945232ec8b393949def47743b09968a47358e491c5baf99865ea68b39936a87f50fcbd455d78b2a575a885c88b2215565628184fb147d3be68388ef9035a4532c25ca27133e612caca9baf209d3be60d68a2b033e289c77c8ef71de24144c4a8a31146a45fc45389512c3e28bc4f19c853026200cba090370f461f1451287bb0f8e28b4b91899f105a6084b7e9b49310e5aa4822967b22d26d94de25895835a41c49ef561f8f461f14512961f369228b4a2984052e496d76512812d36b94b6e96d8dd11bb16786515863133c15ab604696aca68f4aac3f29346a4af447c1ac83c6b9a7734c51a58bd944a4db4cc592f12fbd74fe2509d3eba131bd44c05917908a107c1f68902a6ff0cf4de2981524c31bb44bf564fac9e3294aba56c1ad8228c2b6dc3bd155a0f0abeac6192e9d40f684a865333155d56baa8a32ba7749344f889e53a75743ee878a24a3cf28b47f991e6b207028c96f564b923a592abfac99f2bbd4a5e6bc9296b1573f249965cb3912e224c9d6543fa87e72cac5aca3326c22ad49ad593386be64cacc1c4fb09da50e281dc845065a241adb9cf4d36e570768739a1f2f3668fad60d24d35815246a488a34a63328ac89e8a87263151664009458a0e341c4e0e8a26a79368846408c7f17ce4f2481d5c119cae25c472c5bdf8a126f7ac5cd8b9145961d61969cbcaeef6cacc0899a8b74b185c3f49ba5299a289ae25d0e333f2316ac9dc30f0a261074c9d5685a5f26b8cd0f5a2384be688aa74cc6d29d13ff67fe9a1eb7d76b8491c9811af22362ad32c631306d59ae0cd829f052d6f06052835f37816b9e517889b35cd62461819bc4ac3706b4b0157b38c3224744835403923a500a80fda5532c940eed10960b251558d620f8413121940fe23f984cb373224cbc591b8b20b1b9cc825015944a101490258b79dbe3b74ab498b6adcf21944319382a8eb16645165a83b31a4aacd4150e3a1c6693ca3a98a527f9738e0469ce2a293447c9bc514fb54264dcd0299b7a2ce4bb2b4cd3792b0659d2b47d0e52e76500462c8be717a20ab4b47530797ce59949fc5617b49e))) (q (ReplayFast.packedGroup 6 0x28ccd26971b2bfa1c9c39289a5134e4fd4c61931312262444a2982a33a1a28bcbbe92bb384e05ac28582c3043271ccd57944539355df6514874d2ef951f699a8a2d300a51f4318975336da28d444e88a131be4d22a3ed335145a6014514966f0e9a1f9449a86310bf251f4db69a47113a22845179ab31fe21f0429d9d0d3a9a70d4a2499c325e257bad57c9350e526d04d578f7926815266041987ab1bf14ecc6f548f837606e49b7539f8c621f9ca645335945a289c3df86b5266a20c4370939f0e3a1c5ca47875729314ce63768a27132a4ce438e8717130e69344a5894d10866a5ccac5b418c626d02c02d80528fe28cc2168a3531a628b4c02947f146610b451a8759295e44ac51799e1144e5d04cd8842f08625204944974133c26014a3f8a33085a28d43ac94af225628bccd8842f0862289cbec98f5034e28c44f298f727d6611c3f38fc9061e5b5431890f922365e843d3830f13ea27ec45388a9308e0a8c14b8f172d060eec20e96c90cde1de49f4915139ce62fc81557a1b00a51fc519842d146a1d649f588a7115218c484697a0a90328a4a1b97d8adab020c51382a3336218c425181a704f20b3415e93d129be5b54af69ab92b9a0f34a40911f243a6f6ac7ad80508fe51fa87cd47f295e6014519842d146a28c4944875927d6229c454912b145e67845139741054610bc21888ff080a6414c36914b25e2414487c5ccd807e66b2944d80528fe28cc2168a350eb24fac45388a90c621f04cc95741944a1f04c02863128fe28cc2168a350eb24fac45488a733256acea5f9ab2a8ff51fcc699740a8ff51fccf09805146a28cc2849289372a5d02944ca290586440c0b598c904320edc9445741ae827334cf08a33144e51fccd898f4b99b7334c3a8a31241228b2c3ad9e114665d04cd89ccd300a289cbd78a2d0eb218c451898752c8a28bcea88f553506059cb045d51945228b4ba098753aa251fcc0297af33c218c4e669645145e1f9c5198759146274ec7e4935114660c3cc0299e11462264c51487e7399a1d64e9d8631129271a4c7b88a9114e58248fc908d20fa4fa48799bc330e657fa9a8ca33061e264c51484a30a124914e72990d20fa43cc9a889492bfd4d4682c96bd303a107c83995c8baa360145138a313aa24d42c3ad80533c228c451487e72e8273343ac8a330c6261d4917832d082628bc4a4950539fe70b2ba0d2ff14526c645125501945e224ca805ccd946a28cc513947f33c27334ba0821928e15d065168a352e826374a3f8a33146a6014e9a91b8b1bb6374bc35741b3c228cce6699b1146a289cc029b3f2e820ddc1ba97d8ae8328a43f38a33146a6014e729b3f3aa26784e6699b1144e0a8ca3f97af146218c4ba091b91f0a09e410f9b4f39824c04bec84930922652cdf996bb1f92654cae88a2f34f273fae66ca252d7751fc51a8a3333c228c42848a2d34b25aec8d2547f945a4bfcc028a3133c214ec514947f0f7e28d43ac9ccd29b551fea3f980533c214fc29d8a350eb228c451386311f8e28a451989e5051214b429b97c5108a20ccc4a9abb2c1241f40b39a83380622a4e94958d3705700e51a8833105a700ad41c35b06be5f62be2ca29300a67843f38a33061e18c4518853b146a27943ac894938d2264cc7b88a9114e58248fc908d20fa5f14d4190f33786544caff547fb3c260143188a33146214ec51a89e50eb214fc187947f1066264cc4a9abb1f765424de791f928b657faa3fd80533c214fc29d8a35144a1f043ac97ed1451756eead8a2eb517289431286e1339d74e620e80533a715fb63f297ecb0ab1bdc37a9bc2b8a75014e294ff1a97e4b0a854d453080a45aabd2d7a5382242a47f85d49a09a0c1cea45b83861e4fac98f9abb2b8a6344dc158dd86de225cc6e4ffd9ffa65fad0ace571cb256142309a7ab1ab4c0478258e5945a28c4a508a2f101627c4489899324866bb4d805cff861e10b428490af077616bc839994b0cdd64262499908b7df1d343f3947ca61f144498756bbaf165402c02d805372a28a497f86312d766fbc3aa9cfeab135624c7298d4b00b601497f8a31295e44dc51659e18dda6782e87c92f1222241a7ddca250c2e3eece87544f9ba2513abcad137145969e620f841320f14e464a59200b00b60149c88a2f34f228d4519850934b228a43a69954a72328c4d3c8a3514664e44bca8a29345218c428487e70e9a28b441889131326202cd2d9079221a4e0c44889392d0668548469073236a41f4c2a5391b00a28c4d3c8a35145228cc9c89a8b3a9a27c4bca9a29144e18c43f3874d28fa1424187841306de0eec839947f1ec228b441889131326202cd4d9a2d27065b9c81795690cde19e449c88fb342a4da49d191b529ae41f4a56547f946669e451a836f0a12576c2098a293452289c31887e70e9a4e44a3e947f14620c3c25692bf28125ec437a924323ae07ac0f3948134a25af4820937f039e4d82d45ca3113e268a428487e70e9a6a2cd879ad5122e435cbfc86f7211a0dbcaed950b2486200cd0896e8a72360145149a79146a28cc2848a2527225e24d2c8a2eaf131f9c3a68a25361e1bdc3e08631146268a44f889170bca435cbc4924329e63f44b7458059462601451799670506504acb3ca290e9a6552a09da79146a28b44188a330a1241b48e15805945a69e451a98050a52) (q (ReplayFast.packedGroup 6 0x607ec0f9429146a28c44f28a270d6a6dfcc5a901911524ab451989951292408499e933914561d4cc7b900f25560b0c18784ad211262c49af907d2c6625d4879904eb03f4bfc514500fa67228ac5138a310d6a50a451a89e5132a252499e902136fe62d480c88a9255a1d4c1508a3331ee403c44f8893145e611c8cc981f061e12b484498b126be633c0b39bc339ba117c82895ad24424124aec913d01063c5cac396833a4d68a6517808d044e5abac5ad429146a28c44f28a270d6a25244ca94910ebe1d74bfc86d722e21c74516933b0b1e577a8fdc75f2a816f1eb459d16a0d727e483553d3aabe28aab18d07d2c61557e14e955eb03f4ce451581a9034e289ca148a3514621ad44f28949132a6f34c0f884131764bfcde198b114516a8eaec9aa2b4b35764c1b5429a85220c45165429945a50a4a579a59267228ac9e98a27054606344898a3133be27c44c9880b238a4504d099bc72b8e68b4c7d905b26aa51dc5158a33086e10d4183922123f6074c0e698b4a85350a44188a2ca8534ce451594290a7a6964d148893318a28b2d14ca330a12696497f84ad27ba0c3c5149a29145a696451889f1267228aca14853d0a5214cc9e98a270546063479789131016264c88693bd345a6bb49da88911f5618bce739a792bda3c941c9960533d65c347a99354b67f264cd765429a85220c45165429945a4ce4d2c9429112653f4c625429a8520d74c729051367e43faa14ca330a124692a0ed41d2f565ed471e942b1c9a3984a145249ba824132bc1c7ed2f056966d2c88311459470e0469c1ab4b328b499c8a2b34b2470c518853b20d9470e5169a5923864ce4515853b38de28c28e1d3391456696454a8a330a12470c5175a5994664ce451593d3144e0634d2c924909b210dc21a9a6ca49328cc5179763267208345155a59a67228ac5178a330a126962addc9370c3256eacd5c4b3335574e61659d38a7a74f4cd9f9249316e28cc99c8a2b05864bfc89784d1244245b4b4953d3b67e4924c5b8a33267228ac9e9843509a24884b3453d3945249249e9994f129228c2ca7d249329e4ce45159a290a7628cc284908920fa1d4c4f491252ff267729e9d24927a6252451853d3a7a628cc2849089329e492444998b7267228acafe81a722ae076ce1498c5145957f6ca78a29345228cc284908920fa49243a991252ff227a4ceeca312ef2200caa053d3a67228acca79249112662dcbcb9668a2db05ac284837722da4f4a924d94f24924bfccee8a2ca493653c9248a2d1062244c8865249a67228a4ca79a29316e28cc2848a2b249252bc9d6853d146252bc5198509132a25344a597f9255a5764afe9b6f20f2107c49a830f321a4f7479296bd009a0cf4acc994ca49328c4ca786b533be28b2ca7ca33329e52bc2168a31132a1b5c4c08831145966ae16699aaa54f28bc83795fb26e5653e518994f254e4bfc514875314661424844907d095a4f7499c8a2b3a7628bc1ae98b72492069c29d9439132a455c27792ab059a0af487989490d6a4834e9e9c2aa4934a9c4ca8949249d74f68cc9d3cb29f20c4516513f819644fa953d8b7145e3bbc5195aab91166aaac5bd339041a28aa7e4d2212c35588eb1190e2a527399c94959dda95e67745185633aff25902797c53d126a735ae9edd3d2e196fbe30c96c6a91b0bcc826552f8fc61fbc52056259462252cb125543abb24bead1bda3732fd5906aec9640a01f289c3e9900f2a8654baa9ddaff1aee60446c597b53476509ca27953aaf772f4c8734f2987b60f7c51f5339a67228c2db1d47736c64132b11d6233a65525ee0c9066a8534ffca1453979bb24f14d0b5075a1b2588c83a5539a836552cbda9538a85350a4874553ba7fe5f74a9d90e8a8534a4ce0c553baa767062b70ce3d2dc146f66f691bca887510c72e50d5a1aa3942b95d72b28515b86b958e50b49f377c6f9541f9bba507aa05cddd1be543b6876940aa80b5014a05540da1da50327c9d4052819501ea03940ca3a33a248e852f39d124bca9ffce8b27fd618674591d0b8333a2c9795d49ba9228cae0ddc1b145d57feaff8a30b24b6aecc925a459dae69127f8cff1145573d6e7a8a26a61f0b4c98754198ea65062879d0f31451546630f9518add71b5cb7556adad5a28bae8fdd1f38313bae7759860b1e31fa4c78573f913e5cfa7cacf951f2564262929908b3c367845155191a32228d2b0dc3312c3564a6c948a2aae175c2c5195bc184066f02b98d731145559569459654b88f124ce2353158ebe4c52a9ec6392a794a2e871928aa483490451355a3ab46412283ad075349d571ea8b95c6a67360145169b0d26714cd68df941ca6734ce499a98052dc24e5c3a68a29292e67829cbd397295e3ca4bdd8631300a24d499c9335291a28ccb7087e737de3cbc37699552c663f2495298b7254d3ca697f8a28a72f4ce499a98052dc24e5c3189805126a4cd451784052dc21f9c2fc86ed1e526554b19994f1f9249229cbca29292e6782bddd7bb27cd44be5198435225d74f6e9e9b7aa6735eec99c547dab4a6eb2bddd7bb300a28cc21696e0af774bfcbdd5b41a0c24872bddd335300a5eec29c96e0af776014bdd9b0d14595eee5149805266a28bcbdd89351f926d02bddc32d2f7659ba99ad805145a5c9c99a947d226e264c41896e1272e1bb4a57894b129a) (ReplayFast.packedGroup 6 0x28c28b2ca2d10622894d4599450c3645945199799237145965129a8b328a186c5158a2d315e28bcb8c8a32ba4f316c9458ca53641541e49a9506b5176a2ce939165145a28945138597146228ac29d891d37ea28bc5198831146241b47775d27946228b45138a250b2e749c517892537e9749e519916509e60d74d615589ace256228b2da8b22c9528e77094a2a46b48d451351659462289c512945714624594d67ca272d1a28b28b2ca2b2e3228caa6ed61129b948d691a86b122c9515e5168a2f22be515ab46c9492d19515e5168a2f242e515ca7f59d39ece20c4e3754a394523ba4a518a7f33a56b6651491671976329486d90e735b26b3ace6d9cd145562ae51482c303fe53029e5c76d0dea4e3a939c8a932396806187980d06894ea68cc9c42b5eb28a4825979f0d7e6bd2c14ca2d106226649435b1f853e06349aa53b1811609bc1f093b0b517289451387c53515453e6528c5921c632b4513965521b6453aa9dc0512acd453ec9b9671194a453cc9b95899fea5622d3fc6ed22995c1e3b292beb6b71864c575acf994a68ecd678fc52da24e52cffcbe71b0667fcdad557f9ba235bc5168d832a7237946f3957f2e0e23a4d3f99372a7550b66ec9d57342d5e8e65290d9195a436cb2a914f326e5e8ca16529186064a42aded425281947de2d78732aebb3c9c82650ad8c4a696ad3ad8130f8a4d32c16d24f106a60b2c19cfab1f52188c96b51a18da641c48d05b5b994a2f4451299d936b63efc82e983334e96fae6bb8d831b164b2a93fc92d1266189488797e30fbe4ecadadcca533b23f14eab98db25ce6d6a920c6d70fa21ce49205239b5c248e47e29d5725ce64daea3cc6d3a8d43c65e890f114494b2e6528bd1144a68ec9658fbf246e49fcbcd9beab6b75e6c94a53e1913e24d4caa93e10ede6d6a983cbd1260e2892aced59d215a5d728f3c6ed131e2694d885707a3925c1c5175a4998b6289c65c8a293492479ab1bd6372eed5c1eeac98332e0d43c65f39665246d66ded9a99b721e1751e5138c5925f2751aa7cc62529f171f65148513014e1054b7d9c7d325e47dcade51e7a3ce6c7ab1ec94922b1448e8918a2ab1735584c5c5971a1be28a2d8fcc6d363d589671f9ad09f7b2f445128fbd343d71d649b882738e9588672f9620b8e32be4aab5ad19c9250ac7268e6123a2419cd6892f29f7b55848739c1d1f7a49fad8fd9ff363e65fac77cca52d9a5964d0f91e79fea65fa86ace3f21a9582e0d596892f966f02d50d595394d50a64d48949107645c64ca9170b6436c84a149aa12c1659528acc9950dae261a843ca25144e421c5168597133e209c48e91650d62456430f91e6b28724dc41389a9328663bce385d0b8922697a883c67d220d6286c509d0aa54728ac14f92a2a8535ea4d9051f99aee3744c08944f23925c646ec97b52fba47e2d90ccb9198628a4c9b9b21229d712ea009c4aa34728d445391a2b03f607ca148a35146258947bb9971267228ac151818d2c7a68e451651f9b30e5eace025625a67228acb128a2f286e607c51992ff02d6144c8fc970b305147e65168a31285228d44a48831383d701672f8e3d1c9a5882ccdd0493266666ab12d42914525894c538a30ac4b28b45179625079e50a451a8a290ea628c4e628a3312922794c7b9ccb061e723499c8a2b303e70148fc842f305147e699c9429303e28bcb128a31145628cc51a894914521d4ce62949113ca63dce6583cf2e520c3ce529c051062264c45395ed2be272344fa905b095a47e49d495ff02ce68049399199279665747ea98ab2bb225b4488891b2a5e19bac14c4313401701651a8949226d58965169429146a28c44a48a290ea6524499c8a2b303e28cc5179cc513ca63dce6588a7394a0c3c4c99625380a0f2ce6c95c5083e60a4217847f086268049108f1727c960a67728a2f146612b4a148a35267228ac8fc93a91ee63dbc0b398292b5a5764d009d2729317016b129339145628cc5189429146a2524514875329222794c7b9c051062264c45388a9061e413482c87ed21225f5c4c596110e4a73d4879846d2bfe47e2b12ca31285228d44a49136b80b50a451a8a290ea628c44a489e5146663dce52830f095a4ce4515981f0546063477181e702c2633cc929c37267a28b4e02846d226d60a651889e51f161aac8cc986f2c5a4d8ad84d60d32655886b959620ade35bc471e8e4d1cc2474483392f32186396ca219b0934a545e68bc90e2b167650cc5959fda2f24ff280cd1792801607ec0f94af28524064cfe9339145628c480c9429146a289c449982914520b0c4f2981f295e4c744ca86b52c4a57e4aa05019945a20c4a148a351462279451386b536fe2004519901902d64ce451582c3145e607ca578995267a12b4afc9541390e52449959455308e0c3ceae9925009a079483696eb1e22120c8ca5541a95e66343af915708fe550280cca2d106228cca148a3514622794c0f94af14521d4c187927513f627d4d5d8a270d6a6dfc86f9019145e46644ca933d095a4ce451595f9205a289c518981f295e4ce45159429146a279435a9b7f21be406491791faa05b22a48fd92ad08fe10c42179867054266ac910902d22b64eec9e992ab224a28bc22b845d2bf668a2892d36120fa449487995d93972738488e51fb946a47ecde686e5146a2794de686dd3785)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x553ca7990910d564cac3e798bf303661bac59c9a933ae62cad9fca3133a647065148a25145a28d44a4968b344b28d43a989e533866f0abf2c83122fa7416dde95ecadd328d488d9ccb2b896cc68c28f12abc328c44f289932d165784aa7510794660c3c2569360a5374a6c8838a24a9e728b4518899329e66cc4b74904f32c61aac810538d94521d4c2ef867d0bda1e44a91938d07a25712883c5df220d6b5e5188a2d293a413c4039ad6ab8f3f54ae3570f89d613eca1c5d09929a742289aca2d123a28c451798e50b1a6fd2940cdd123924a02aa4cbd1195a4f24aa49c4ab3a7674c5128a2d226a5c3c4498a313a0a27a449285e52fca202c3e08625344a4702b87ca2d226a674ce82970f144a6cfc5198a25145a674c8019d0514620dbcb4a853922256cfe518880b367e42b2e82dd05226a674cd7689e91126289451689250bca28c440597e5379247065188a2d2ab620c4b6b5d05a26a6bb480199d3145a28c44498a25301a24942f299bd06ba5f941e89977061e28cad76ca2b144a44d45169aed0a7614f44189a2b145a20c451889933a0a493ad76d0030a1a28945169135124a674c2f28831146227c440589932a1649ecc729aed236e0d748e08393301a5f94cef9a132a2e6c0c81191610d565e4c30c9c51214d400e89a900311262894c0699d3145228b449285e514660c3c516875313d2224c51899bd2fca574c1ae83d12b89400e518913533a6400cd458a25145a202c4c99a5b24f66bb2801ca292006674c5128a2d0c361894515853b328a56bad45ca29200614e41b791b91465400e51299d3226a400c5168993101649ecd458a2d33a620c4c4798f0b5176bb4d2d5003945a202c418899324f6187cbdb588f944a14f4c475135a26a400c5128a2d351628bc30c963131a94c56512891d262a19f48a895c30d5621244239824b1ab0d7430c891d146610b48c298d4ac63247441893f4b79f1d6451287c1123a47c4de79992b1ab1434eae8a332fc21284187816302d27524caf916b31a9400e5188a2d10626a2c516900333a644d44f28949132658c2801ca2d1062289489a9a8b200628ac30c853b2f3246e4519563194521d4c512891d0c3254249de89c52fc258c490050039452674cd8c8a24aa634894a988a3eb51728c4d459135144a674c8019c8914566e6c516832d145e0d9429c95af03364fecdcf9d55300e0c3c5195d55baaa28cadcfca2523de28b2eaac42d2c2a755490e5003b51628bc1b291350a72444c5195d5589d67552d45da8b226a674c51487530fda6d5c8798a2d144a1864a849002b39f1b5cce75003946225244f28993240357fce7255afab5e289ad45d135145e0d9429c91b9146544d65188a2d145e5f5c89b58f1a0da6b4c5195d1ba8f2746ab4ac9932d2a63c4b45875722694596515979f1fe1674e5128a2d33a628bc518880b13264594d458a2b0a7a14ec418927b34565edad45ca25145a674c51789251462202c4c9916535164804856883137ea49ec3128891112a433ca7f94753a0a4234e848ab70a76122c238900314526e7c9269947333a65cc9815003a11a5e9a900d1650a7a14e455799d3145a28c451286170dda5a2c9619201145244dc5168a2f124a202ca578949129674148019b511fd26a3a900d20112965e9ace9ca2d14624594beb913733a62adc7778a32b0bb1bdc41a8980afaf52bc4a48eef14653fde90c9d01ba0267d2900ca2b0dda707ccd392011fed6b968e49acaa2cb2894518916514666b94beb8a2d06de7274a559136afaf28bc4a48a2d124a264c41897d6b5cb28c48b28a332a066b944a48a2d1062707ad72ca33085a5d8a805d00b35c965460e88f64b40f681cca85579ad6655e28b2ca2d146228948b28a330c4a264c418985d0a1252acbb591b9231a74244c0973d145d5dae28486251062617448e98af23e271ac517908d394e5daa8b2ca2b35164594a4c8a2d14620a7c0ca9adf033652ac4189c1ea2cb4594a4c9a8b146668f48f95d05945a24944a5894d2096658ce825899a43a62628b2ca311292526451689933516289448e88312fae28cc51597192ec65dac3799a3cafaf28b4517880b1126278cd805499944a6a2c516949914665f5c6de8bd128023294ade8d6f19ce4384a128a31106228bca7f8c5b21c655d4d2a96a5237e264c40591651cce37e42848e3923ea2f9cbb896650c326aace939655302e72cca579aa52b0a545c9269ac323963924abf5aa5944a28c4d458a2d123a526451997d71456339c5e89401194a50944188a2f29fe316c871957534aa35bc6de91f517ce5994bb89d27302e35dc30c9aab1ba238e477d95bd21c25a948df950b22ca399c6fc92032a965f74d52977b0de6414cd8e8e49135254e4cc38d8333de50746c5942cb54b37e46738bd128023294a128a25146228b44189a8b123a526451997d7145e53fc62d90e32aea69546b78dbd23ea2f9cb3297713a4e605c30c9aab1ba2542c901954b2fba35dc71c95bd21c25a948df91651cce6a949558e492a72661c72b8e592cb267bca0e897320b6755c6ec8dc735b268ecadd9600b96728b44c98a2f101649ec418891d35d272ccd809a69293d47d65199499145628b45189a8b22ca20c414f982b0332065483691f4afaf13cc1ae9ac2a7932894b328be717a232b483a93c8a9334594516883138de) (ReplayFast.packedGroup 6 0x47a651498cd3a2d70a680e841d35ce289c5169611144a18645189277123a28acce98a3501ca0cb4e14901d35ce47e451899d3146a515cc9d8a32b85328a4c6687ed1466412c250830f37ca17cce0a9c29144a186449b91e9210d70a6e1498c1024e717c8d08ff2a03b28c4d738a27145a674c51a968d35ce289c5169611144a28c493b99d3146a4074d738a3133a628d4a2b99cf1465407651498cd1466412ce0a9d171fba1fb45128619145a2474513899f0b2e0cb42099be52bea19bc32188fd203a48d2a2bca2528ae289ace7d9cf144a28c4d738a2733a628d4a2b91f908260c3c250832d144a674c51a8a3135ce289ca148f0537ca144c30c8a2d123a267c2cb8eeb2c560d64d0d920720e641740b191730cf27194e2059cf861e674c51a8a2d144a46cc30c91f935ce20c4ce7934f2b6a604c24291daa4ef28b44cf880124ed47e6ce98a35145a47bc5125549961e4c7a8cbc9d936c93fce5168a27133e28942cb8ff3232e201cc2552e1945e278c9705ae7b3a628d45168a2535ce5524bea5ae7b3a628d4d7391f9144a28b451997c333a66b9c8fc9549146228945158a35145a464c517927d298d5f0e2508a2b053e066cc1585370a5a247451497c322465054c9d9d1f0c3664e496a9a01145d531e519993b123a18648f887ed23661074418968b2d8e745cdde91750cd2415435f993d298e570a8fcca2533a628d4aa48a2d236647e4d738a2924ea6fac51a8a2d144a6d6c517527594660c3c51a8a2d254656d451a9b5b145d56d65198513236620c48c295b5269d47e68fc8a25145a674c93a8a312a92464c5178bd117ce59946529c73389632b46738c6d260e6c8451a91b335ce28ac71c977737d632e28fcd27535ce4acc5128a2d33a628c4aa49193145e2f445f39665194a71cce258cad19ce31b49839b21145628cc1878e392eee32e42898247230a64badf5c83108fe4d3abbbce491bf2374451791c91ade2f44a008ca5284a712caba9a551b7e605caa597dd330e28cc51a8a2d144a46cc6c199652b7a4384b528d772eee604483b966518da28c4df58dc72b2247e471e8e571cb25b34ac29ad112e61184b8e99c92d165d0cc519d17319a316a8c9c619146a224cb239193362571ce512954933a628d45169b5b145e20c448e93bd308e4614d7384a91456066c5199c7314660c3c512954933a628d45168831123a18648f89185236671ac5189ae71456066c14f992908e21224b45909137ee745c8ba9690b25328cc5168a25123a5524ce98a350c3247c48c291b3106271ac5159ae703360a7c51892b303aa0784b459091215e745c8ba84732d2171ce51498ab058605ac2899c7334355a4635f98cd39324d32e02da6f1c727012aa4cce71ade2f44a009275194a56f4870942535ce28ac29f9549259a6954b528a25053e066cc15966517ce5d241fd83f101ce03a430d96911462674c51a8a2d132647bcc948c6d31664c1c6c19b2132ca58dcc088a25145a28d451889933166360c6b78d771b1631b48f78dd110622f9c955891d194a28cc724996109420c3cdf28a29197238e41a295bf314e43c49658a2f1b7e513c6e391c928463764940998733ea58847268e3d237a50f4d248a2d30521b5cace9218b493316cd2499ff31726762cface571cb256144b999f4b25328b4d7399d3146a28948f78a31132620c4ba483fb07ee0fc41f599291452629c5198a2f388e12a4515829f03365a4416682bd2e92186c955830f30823e8c1e493a934be47941a293750b5e24dca6a5ae7945a28c4ce98a35106271ba9d4ca2f07920d449d49376acef278c40596770bb66b9cc9397faac270c3c782582d932628d44a49c6f105e60b2c20ca2b0a7e0cb40cd97493082584c2488493053e5a441878413339a0b34c4c850134b96586519830f0826624c289996139d6090cb855749945614fc95159cfb39e289aa84dae1302e3f147df9a0d375d49d65128a2d33a628d48f79274b67f28d48f78a24a4eb28c4ce98a35129249d4ce99501367d54665198513061e18649a7883322a2452cc5d951938666be29a7ca330a260c3cc6884a1123a4ef4bd99bbd2d72107cb419d49014a53d47825501945628b451891370a7e2894ad7819b230620c45198a35145a2894bd9891d14625404dde9c6b226e27942899683014a1284187841f29ea58a47829a1b02c663449b08f7b08d611847a38f4b20a23bb4b84934ea4eb674c51a8a311292674c51a8a2b367e28c45148a330ea6279498e927513ea27eca845475945a24749749c4328ea16348cc914b2b5a415482493012e91570e20e8a3309420c3ce9f9301085e3c14ae0d8d13a9154265168a31226e14fc45489e514521d4cc7b8a252a02732c48e86190fda0c3ca84899d13365704ae1858d1092452ce8789070d7e5534a709682aa1328b451286192a12247451889e5271a4c548a8949d0d563e2c8108847209e570c4b595c10fae4e4a9c6ca290fda186451889e50ea663dc516950139962474483841f2d064e34839930935ad6cfe5128a2b367e1864d4a54f58a260cc498081691ef56a565128a2d146256bcce98a352a0224744f28831352a264c4a4913729ea5a2cc59954f1466144c18784a108260cb4d62819b1466674c51a8a3113ca28b4512905d02c65b64d6b970b2f964a6aaa7d6c723e271ace709d173176)) (q (ReplayFast.packedGroup 6 0x64ecb988a28a98f531cc1c9981145a28c4adf98b3145e674ccc68a2503fe0a041048283151e09fc1058a2939aa28ccadf93012d42107448e830f094274fcc60899306b656b4c9e86ed259e20c44a495ab0f7a570c4c59845134e465aa63d839146248245165839945a28c4adf99d31456082ccc098b3145e07fcc1c8a29298e2892c1cca2d146256fcce98a2b0412082c0ff8a8f330262cc517998d307228cc51695bf26020d64515853f28e6107418784a13a7e64f4782842f2e8e61dcc048395070e0e5c8269abb07866dcc839977f332208b479d9154b07328b451895bf316660e4ce98a2b03fe28a4ca18a24ab7f252489b58b3944a28bccc08a3133a66634caa81ff0412082c9808619145a2474cc68993106273dcc599bbd2b7e128451955bfab7e104c8c255bf94521fb41a28f05067616bcadf8ff720ba1af488f83c3228e0f12865d0cb02e165ee6e8997ab30328c4ce98a253302592c5149a0b2cdd592e516883133a628c4cc08205144a28b451a998d113e5524312891d11ae243a7fbcff714596b9e35f91d4b30328c4ce9998d145608340ff8a35145227f444f93c4aa9328d4aa49326a78b28d44a49326b3df67bcd2993c52ce26602ce9d9d3146a6b9c5168a31129244dac7cc38b071263e2d73ca31144a6b9c31299d3146a28b4b259bcf144a6b9cce98a35145a592cb2294152e626b9cce98a25145a592cb2294152cde28cc18784a10c4a28d48f7841d0eca49dc3f294c3299a24748f8927d25aa2894d7399d3146a28b4b258faf1f524ad296ad4bf25aa611cc9e98a1298a41544a9934b247a4c04c1e842f27123c14909904ca5ab28cc18784a1083a247485b983325aa4b5ca2d8f05247e415435f946b29ca5fc4c999c992eea5702a62d847061e28b448e9151209653142d79ba9378a4c04b6c81572b32555c57c9474b143611c31287650fca530ca668a2d123a209c8d898a110c21afca3a9c9938e15916312891d146a28bc90b96452e4a176c4a99150a82b28a48f7941531b2592cce98a3535ce2894516891d113e462c46b954931e55056c9d8a32b1b32894d738625145a674c51a91ef14522474b2591f131b25054519564bb5ce674c51a964b0eca6b3cd7399d32c9659bc8f79903065a289451a876524ee18943f294cd146612841879d0b35ce674c51a92091459742edd4923f2fe25cc4e23841501ca14fcacf966b091e0b3c0909d0ab59f3ddc517564ba4ee47bc514989d144a28b4ce98a3535ce592cd678a32ac97592c9778a32ac9728b451a891d145e224c97092170bb6278c312964b145e189451692170bb61db48a89821123a224c970880b2d426e2446496fd22fe52fc93d899b24fd592edd0931f1066232cc105acfa3de6b3c5129ae7145a674c51a91ef24ee592c9778a32a3df289451699d3146a6b9cb508625123a639c8f7876539a247c4e8b945b332652fc3de8a3510627384c3398bf134e45dce588a40ba2f28d451698e71f5e745ae68d9d3146a28b45129ae731ce47bc93b876539a228bc31287e929860cb4e4495f528b6104c1ac9ba5123a28cc250830f37ca3c141a295bf332a3ecc41688a710026e9ca72990120ba0564cb05995944a6b9cce991ef146a28b4c7384130c4a1fa4519830f065a6f94adf9c8909420d14afa891d2096716c4c9999510627402cb0d9952aad57d6209832d146a1fa43129c1514666f94afa8643392172269048a2cb9a328d44499cd13625537628984a1061e3c14d0d51ef945a2894d7398e717ce49dc31299d3146a24746b78bd1280228a465d91ef29ba2894ce99ae7146a7224cb054ddb79e47c48d98ca529ba45fc6c19167284a56f49e48c5b276e330c93597711f7a5044b52996532d658dce3a8a2d33a628d4d738a250c4a6f3c8b3996b1ade60446bb91b31b0665943f4927731ce24748f8917f298648b451a91b31b06362cc73891d0c4a47c48bf8df91ba228cc250830f304638e4c6d97b53476513cbee969d146a3ebce8b569dad3a6e847b0959137827014a7a91851e0a694ae3aca2f242e176cdd05961b3a628d4cb088a735ce3ec45168a251f666e9c49c9c7512a25bf48f7891d203628a45128a2d33a66b9c93b91ef32c228d47d99c7514665bf4b3d88a71f626e9c20f9c6d09423c142899a1d384648b4c099a7ea03728bc97089e320367214860903724d256e2cb0ca25145a674cd739277145247bc3f498e70c4a28d48bf9ba5298665845128a2d33a66b9c93b8a2923de28d431287e931ce45fca619c6d123a49ccb3b8a32b2c35a74dd08a2f245a14fce368f61052e6f0451999610a26580cd0e567788263ebc28984a1061e59dc7828a2f245a3ce28f7d1ef146949de5128a2d33a628d4d738a2724ee5372b92ca3511265c94e165abfb57e3ed4c7756a193ba2674b5052ef945264fcc9d9893061e611c97790b1145e73244f1880b38f970167249c04b59f28a4053832d082a0c3c25085131e0a5a36b7d9256b5cf674c51a8a2d14626b9c513968d35ce289c5159acf0a7e674c51a8a31145a2894b089c2923f2674c51a8a3135ce515cd679beb145570a651498cd3a2d608e289809f079e64647adcf5b30456fae5168a25230614fcdf58a34b59f6b9c51899d3146a6b3cd738a27145a58445128a3133a628d4e1491e935ce674c51a901d23f228c4a2b993b1465) (q (ReplayFast.packedGroup 6 0x604c1ae8a293a1e55348da90732be260741c483912b056b36518951914521d343768a2d10625c9cd668a2d132628cc187835d0a1210b4e9d9b95277e2524a715b95946610b4e9d8a29303e6d5c29d850906ba28b44c995190e9a1f943769b1910626e54d5897db144e604cc849be90c6228cc21684a1321a14ece7297e10a120d741878f61043a087c13c8f37217a3e54b0a8f1302e6124420f942f3242241c1df94532c3242eadf4d1b737d16b3651a9ca523462524d6698bf230273848bb55199462546420e8a2d106228a44c999c32bfe56fc3a9894913ca73dce658a33094263dc97b992f078a028c1e683c929c6468cde191d120a2644ce6292bd31a25af4789804b0912123479b9bc530560d4caac55ff946628d41ae9519145a20c428493bf20da13cc9da54e39466128420e8a2939ca10b4c8696bd20b21fb4a7187912bfd4efe51a850906ba0c3c9df9a27083a032c250853b085a4eac9d6838d043a46acb0d990d325554665168a290fda28cc518899333865464adf875312922794e6598f737d2468cde191d12bb24244af790512c225a2ccf292f12cfe43caa8cca33146228b44188a3506ba1424a8c8a332e3228d2a8cd06d09e64ed2b3fca2703360a8c23f846d085e10c4bf8967f26a64884d36808338923c5ca29968322f943ce95e90f32bfd6fa651487ed085a6d5c8798fcb885a0c3cc0f9ce531a257fc82c85a12d7a607420f90730ce23f2c4bd97c0aa47555422994ce9fb3584441899bb309d7316a5797f131ee7314b9c50f3a1e63f64a915527b19a549cdf45c1d98da6b8c91b9c8f3839754eea9956134055406b4491dab60b24dcd825537861e601a8e0ca3509e60834d615305945a264c41889f126096f3e4a98f8aa60b28b4489880b2b8d4af651984a12579693e51694a122bd442e489910ab6d728b451794a1334a244c4059b6aa5b7128418798c0a807500ce2555d7abae289ad04cdd123926822b03c241047e581aa01d40317a55d7e6368a2718b24be4cfe9a1ea2bf28b4517889322be4544baf5acbb5964b6cd275b21a1b25492bd6c6352f594b3651a89e52e9e18bc3159cc70eba577ae46c3cf3919407eb27901ea54f0234e9784f7254d3f66d5d8fd8b45f224cd175d5397ce4364ea94ffd946a279435a9611133e452c7fe95deaa63209ccdd9c83ac22412adb7d5d936dd44e614f819b22724aca7d0c157307d510e515829f033660aa861d68923994bce04f9c92a3a328d47d4875f37853ff63af94909f7f3f147df94971ff9507ea0f942b23a24bcc83350e9a856507c8e890e925e74bcc8618e3928855a8ec9b96a325d93e7e7cf8fa71f42720c7b09530ac474ab4c4f5af9883e6be27c9d5851f2569068418f92a1d743ac7c95585a80243aab0bd61721d54bb682297a9af524bb4d0254979f8a755c9735861997628a48b390ecaae3509cbee998727fe506ce0c9066a52f4a5cab85805a8f26b4a869c9f11461736e2559cdab75f436c65d8a2920ea6ebc8698ce7300a31b2e6dc2c739b5453e7b098e8a0e341c40d39706b5cf5e7cd73572baf6a5f74b9552e5994a4b948a752939bb24a4cd278ee31dce5f74d29972bb30e5cacc30941b292d4a4e6ec9a4f2fba661ca1593ff20ce7064a0d92932b0a6904abd5707ae0e28aad22cedf032a6912a00d4012c46712ab0bd4e92e76585a8e8ce6123a14a4e7309292a187398486158619cbe6182a0dce5f2525507e71f8e4ca7ff399c9ff51bfa37e507ad95db2b283566a6cd4941aa5174a2c9665a21b4424b329c7d81305424e3ae3ddc7b144947de95581e123ed4b969729b20a7c34f845155d1bba3628d2a7ad4f514656c7ed8f8a26b4ff69fc515539fa73e28aa9e5d3cb145549069208a26a0d724fc83552e5a0ea4b9292bc53d20f16a4ed499256b4333294bcd9671343165264a686bf3291594ed1596532f6d6b9ed73904ab3a714ec8dc5a8993524244d44525d98fe3204d64925cb67f28d44ec89f326415dbe4c6976eadc7058cb71576f934a719a952c5a725496616cc2976ea0eb41d4e255c9f861e104ce4f54c78ed6516aa8ed51d27716bce218816704126bcad9bdb37298e6cfc51287c133a666343129304b66f6cfc51299d3298e6c640ff8a28b67f674c51581ff1456674c1069b3eb61f6434ea45b3fb67e28a4c538a30b67f6cfc3768a25298e674ccc687e9361d6cfece98a2b041a28d45189b3f2b7e28b2d9fca25298e6cfcce98a2b331a1bb4d9b5b3fb3a60834d9f5cc59e2e64ba79bc3311e6e4c02d9fdb3f146628d4e629bcf145a28948d994c7146228bcce9998d238254dca8091a32a3154de8e0830f146a73145168a25236628c451794c733a666348d1951933a628d4a638a25398a54dc5499bcf0c3228b451895af0336279448e8a2f331a524445495e129e656d4d8a5519a95e254ca8c5bcf944a1864a639bcf14594706a6391c114613fde6e891c92a956cfed9f8a2cb98b28c45178a33398a0c3c209835909422894516891d146a531c4f2832d33a666344c988311292468cc7b931d077622a448088fb20e64704c89993b29ba0d148cf905d0cfa3fda79bcf371ef57316a6399d3331a7312a63d9d3298e28d41068a25040a28a4cc699a6b4176aecaa454c7944a28c4ce9998d298e682c7bb54c79466531c5129981145a28c4adf98b3145e) (ReplayFast.packedGroup 6 0x71b4b695103aef228d41b782191462440cd6086b5355a28bcb699437065e746aaebca2d14525de4e3696d32bad54fe51389992a7d575e5138a2f13d2575ad82c5ad360a23dc7f5540b807e5fc288cd89722313edede186e933a14e5e9cb8fb7281569664aa895712fa6962c3fca332afa61fcd77c16335dd540684a864d38f55ce6b9c9500afeb209cd1754a19462584435a8a2f13d25284bfa5685944e3164b4250dd8e7643729a1c2a336f663ec15d825b03ea4d0a885c83132d1575e4cc95d72215657ec0a8a33061e1424caf9479301642041249696aae337e4a0b9169237e552cab8510ba21628ba7f6d6590bda3fb433c89392f4955c6bda9570a81737446de8a2f2a96502ca16943aaea73924abd5779945a5de451797531462528440595bf283220cc8a8945b12ee3e2aa0cd7792ea628b4d178a2eaea754545169779145e244c51a9753106228c4a0c9bad31ca44d4a5089f110166a6c9f3899320da6534bc5888b144e18e45199815054669e4cd8990d27ba14241879bdf078a5664a7396bd2c0a0cf4b6b8f0124be4254c5e5753945a20c4bbc8a2f145a545451a8a31294214ecba9978b1122222ca5f98e51326414431c8a332fc27394e98994d20f269e42508509061e3d044308f1306566702ba9d77928315456bbc8a2f2a2a28d44499418aa2b54545169779145e244c51894a110165d4c44995bf349e14ec51394a90c6a5774ba88977379d5d4ebbc8a2f145a28c440589f11c725454ba9850d0432374467389131ade37e4c0f8c6d37ea545410c9779145e14ec51999b928316fd689b883128326eb4c72913513266fd4a858a331c9252bcbc58fe718b61bc45e993cd24ae74944c19c4b2b0a3e4c9fe85330a52107c6c1981530164f548709bdf327e0c3cc868f8929ce74545f383bb2bda5af4a919a2104925814e409baf34aa5964b955515aef228bca8a8a3511265062a8ad779145e54544499418aa2b28b4a8a88311ade339cc0f8c6d14524b7465c940521c25d4c6e89779145e244c6fc9cc72f16224444a9091146238e4dd698e5226a27c4405906d13266fd4a859a4d3512316c5e98a331c923f0cc0a8d83389656149fe8509061e69e4c86935f2c9e3c941e296bd29ce6954e8a960539025964d0199372e5736f4c0b9397237e5caae63d77928314e5e6de98172b1636f4517954b28164e5c9015515aef228bca8a8893283154565198509085a14eca8a978b23495456bbc9418aea75de4517888b2831693ed278a30a83328c45168a2f122620c4d2d98e51f866fd2dd6ca2d106228bc4898a31375a6392bbcd779145a5064ba99514abbf18d4ba75419aef228b4a0c95bf14615066a8a9779145a5064aef974f0c6a52a4bbc9515145a3d9cba7862b0c5e227c5189cc728b662ecc9188db2de5577ea8a8a2d2bbe289c51886b5133e4b32aefd7792a2a28b4ba7862b144e584451889e50d6a267ca2d95df0eba1b448ea907d2fc1506651497792a2a50645185543926a550a954c931104e244c445890caef35de45168a31226e52bc5198a3509e67172bbcca332e3228d2945d8fb08c55c5612582492e296886d10928b38fe5de2b55c93722966164b5592a8aa334bece19921b3a973dccea55515945a5454a8c95bf14615de6ab09a7aaa335464a8a8a2d106228d410c8a312fae707aa8ad519146654545168831286e53d4518899312922794bbc82a30336736ce1598d1135224dccdd99bf33ae644c37895df2dfa468c400985922822174ddd932d08e24312c68ca2d2a3250dc519951529ea5de4e6d98d1146227944a488311466144c376863139fa5c9c3ac97ef389a619cc5f9d0f3996269c520903530de65743559199229656b482896871ef5634667384a1061e144c6c198d101aa3decbf8816302d24af4ce99933366163466c18a2d2a325de451984a1061e50dca7a88310a26339ca54847f31a2511cce9891d230a6ef4a6e568782d24122ce9d5191c7239246fc981f18da28ccc9d8be7145a70ac62d9ae32ef2674cb0b94e92d0e6954a8a8831345e36fc6b799652a123fdcbee998723923744e2994112d4a6e3cbda943729ea736c5188cbb17a6666cea998db31c6562cd0b8dd92f567014b1296cd342a6b6ccbd5c2b946650dca7a977939b6545451889e51292264c250830f0a261b5ce158ffd20aa44c43ae907d39964d84b858f7b3aba3f24b165cdb833608641ae842d0a76736cb8795372c2a12447cf921caef328cca8a8a3113ca25244c984a1061e144ca1b8a270dae5844e15977923322004c5d9ccb3aba56b4e52971914657296de1932b20aa4754910904920fa586cc9259d3b3a628b4e5295bf14617296a8c99d3145a20c451a821914625f5ce0f599b8a265ae4afb8513286e027c04483cf2c1a666ace9d51914665454ce98a2d1062144ca1b993b1462264c3f6894913ca732ce529b571f9650e43c885ed0dda5c9c3189cfd0f1662fce879176a87328cc250830f0a2650dc10c842d2fc214eca1c9447048a09248ab9715035a0e348d55ca58fda28c4ce18a330a2672948d19a2523a21df4af790512b963dec1249682aa2b28d42169514b3a766343a98a3506ba674aa8cd519145a6b3451891e714660c3c7b08a290e9a1f943769b191062670cb93978d349a4e448368a3538ba60544d3971b0a12643492299cb20fa)))) (q (q (ReplayFast.packedGroup 6 0x4d5479e93609e3327f45199abb325e3c64ae24f499e9208b28b5c63122d54ae651789133601466eac394f994660c1cc3d935ea15342a4516592b8a5a60c2baad755366d5c0e51984a308625c0aac4ca3309466cdc06880d524425fc4b815177923624448bb563b83fe58eadb7cbe7194a4bb4c9b93f936ab7564daa5a81bab23fd4d0791170b2a1cecd405783af0617ccdb75b35994a6cd4ac499b6ad7f0cccba35b01946228b44059b009eff0d64202808d0a7e0364150927d082a52e4a308335066610c40d582091efe5afc14b992b25566dc4ac194f9144d428e516899328ce22b4bef585592926152df0d0e32a4a680c6529be127f943b6876940d25ba3294a125345a68a28aae8ec0413a396e1edc390a332da466c4b492b8b7c34ce46365ca795ea6552992d2ab0fca4c628e1dccf238566beafb9582a35b6cdc1568a3302b26dcc1168f3f04ca46b2dfcc20d1ece5c64b349bf9145d4e7e519939f302a12845168831335e28c29cfdb3738da4e7c51382ad146627f418789c535764c944229ca737c2107c55199172c6a5aa4bb48635145a244c517808d06ba13ccc3c9586b7c36aec519830f366e71b49cf9325394e2714df08a2d366e289c0208845055a3bf4a3c991d0c6a0fecb7a936f2e663c0419e8827126e240ac8edb3700820ab4a3c991cb7c34e7c5139be113fa26ec4e19abb1de646a45164ef3a09a6cdce3682ad14660c3c9af9d4908be136c263986f14593bf6b918a30a8f32114a2983e727796476088936b1e1e3c04c8e833cb94f6cdc51382ad1466633c0ac9ca7098a13648ff94791dfa3d247799354b0df28c4c37972321dd4c969cf9be1146627f418789c3138a6aec992915933f628b4dff8a333576270c5168831061e633c216992d249d6ffe82691a926be752422f835d211e28ba8d4dbe1209a28cc4fe830f13762714d5d84d72b8a28c48d483d7334967ee5198a27061e3c145169b372f2e083451899fb24123d9c9f25159a73e289cd9b89c5083e104c8ac8041145a20c4e19918537fe5aa431a9205145d45662099b3738da4c94519939f144e0c3c4e29abb22b26a34516841f10626ffcb548a2f011a0d742799148b51b0834d9b82ad1466633ce5384d1351945664e29d2914594c9657a9954b94f084cd9b8081319e1314b62539f95ea4e7c4e18a31394e4c94c0a9158a64b4c9426b9be1138a270c4dd835d146628c44ca830f35764d7c9998a2cb94f4c94df089c5138626ec1ae8a31132a73945169333945e244c9998a30a64b6aec51989c313761b5c9929be1138a729cbc29ce51462265451689132667202ccf99332af0b1b5c4e197851459729e1069ca72f0a28b2992c20d145e729cbc28a2ca6675c34999580d945e1014b565be1946627f418789c5366e6aece36808737c26034d9b981305424c92df0ca27055a6f841ba84db06ee131ccd496f91e4e3cac78f90492db600fc9b6863534616f86043830f1e4a6f849e09a310c6a5ebcb3c5a31b86628b2c06db3738da021c51989fd061e271457a9abb301a6cdce369abb0c6a68c41ba84db1e36131c26b97752cc248847998a31301658f406a8f7ab46318d4d9b9c6d010e28cc4fe830f1376271457a9abb34623c94df0841f322e242448193af2cc26b7411b958101aa28bc8a09b7f233222dcbe8961d338d6036c0684db098e66a47938f2b1e3e662cb6d8a2d106258d2c06da3127824e7c10697bf301a4f0ccc592f120616036cd49a311e4a6b74c068a2eb3530d742638a2f1e563c7cc0696daa6735de499c8a2ab53f5e2cd4f5791a2d25e44d705639ac7266a2b42cc6d2d0971b6bbc99e0a72f3fdcac58dd1272d615e7d49856aef35de45169c6d0a7a28d429f883138de28c2b69cd6f252d71b6bbc9c6d06de5b4a81ed10520795b4e5199c6d2da628bc899888b0a125de4209830f078a28b447988ff146227c4a559604a26744cc8698a290e9a28ccb698a2f31ca1bb4e3695d72ef228c44f899c3145a607ca7b899308260c3c2849b6b07761e3c35e9a76a1a744ccb698a2f0dda71b4bbc821921a623fc9e69d312b4e28c2869ca332da628bce36821921a65de4518949f145a53dc98256d3aef271b4516883122661bb451889933a6228ccb69952937ba6b4ab69d6d32ef163963f49133b8da0834bbc8a2d146220c4aeb80d927ca28cce0f949fa95e2524d69581f9462264c40589f105465de406c981f1116244c418949f345a44cc88a9cbb31ca1acc35e8fc12b364c8ae36dc6d106228b2b02ca2f1462264c40596052b8d71b6e368a29295228bcc538a30a95328d4bbc8a2d245e71bc5185c6d946a71b45178893295271a451854a9aef2575c06c94a9146a28b4adf8a30b8db71b4bbc59bf929266faaebca272bae1cdc516953f225a42ac51a8a33236e6eb2896ca27145244b45169103146542ae36b90ab2ef20364aad9ce3145d44b6aeb912d2ab628b2896ca292ef271b451755d7944e28ccaeb8a2d225a46dcdd68a26a36f1424bbc836f245e5b4ca94832f1462670c35a95bf236e6b0cc0296b120a6720a896d5d7225a629c518512d946a28b4bbc8a2f245e56fc51855d79466289cbbc8a290a2628b44cc91032bae71b451789e9225a224c1b795daa25b289c5198a29145a440cbbc9c6d2259576eaed9a85350e6682896ca2f144e224c89694a0b8db) (q (ReplayFast.packedGroup 6 0x38e404691c90542596c65c9abb335637e41878d831ba2392485791952c5210448c28bd32abe415c217970b25826454b8992bd20fa4664aaa90752aea5494d2a97a3145a20c4b4d8a31255a632cb2095d92096739c97d858f28a626e4996973331f653b2bd1d7b932ca289c62d9b8f247260c4bd190e72f6a3fdcdd1997f24ca5f74b6990612192661cd0486352af673848fe9d612c41557e51990af08220c3c8ca9cbd17ce5cecd9b9779194a5094a068ce71ade43840d38a31094228b44c988311b7e38e404691c90542596c65c99ab2e06360c6e88e4924426134aaf95672fce586c62c90d92aea6954bdc9b8f2f6a49947ce8f9b09f2103483496af08da4664dac90bf2e264af4c4382f91112431c9455a37945e629c5184f4db66e0a8451997131e9a082cbf85265994a4364a92973b284a55d4d2a996524723fdcbee998737464994c9b96212b1655ecd049297346e685acd5d9ab1f1e600add1dba306964a12bc0c41f2f0258a40288f0532666402a8ac30f17ce1074dd48123325d5ce60659738b35b28c451989fd061e2bd4d5d99ad06620caca8a91a330763cdc78e95671e2e5b741dd863131fe452cc8b583b95ea60eccaa51a39e8a4e7cd9b8af52ef2468ca4899052dba22a4825583bb35a6aecc1d84832c1160eed9b82a114665454cd88f45394e4e7cc1d8a2f011a61543f299ad145a0cac198884515ea41f4b59907d366e0a8451989fd33623d14e53939f307628bc04687e51f5a12841878af535761074c9d927d25ee64bcb4497f13a7e41ccb8992bd1e6645bcc13822f046e09a4e6596e909f2656caf4906f2b0e3e047be9a750eca5fb2b59d1cf0c62437c45388a9297e5acc20f903b2f66518ca2f9583222261b4c4f9055307a4c0411f93d129be41cc2d09b3322dd5acee538f45273e437c453863115ea22a4cc994bf145a743c4fe983b145e732c83e9b37054228cccd8808d0fca0c3cd5d992f2dd241cc12483cb22de404cd7d96b322823cecaa8911f2c22639c2d38a27357219e2b59d07d011a28b4117823732b63cfc3cf96b32b0e247432a8fdaaa2b6aeccd69b371456729ca8a9c8d06560cc45168f45273e60ec42291cf1e8a4e7ccd690df09126cdc5158a2d376a41540d5914b2c2211ccad9986aa39f559c1508a2f011a49344dc98272d8a4ef4afb8f33123a64cc9109c1ab76b0cac51583312ace1234c265c8d865628ac1989567366e3decb048edb08fa1204c265855b57666b4c2a9c8d376a473ccd69abb14660c3c2419720b76b0cac519830f2b125c0c9809b3709126ed2e46c4832579473e83e9ca7357627f4519830f1e8a4e7cc1d8a2f335a5c0c9808631366e02348e7832b0662559c7a6958920e264cce468a2d108a10fcd849abb14660c3c7a2939f335a5c0c9808a2d31fa437c453905315ea52d4c65961122956c26513992b36125ecce0995ed39ea0f241e6846f1efa54ac14b5b09b66e28bc513992b011a0cac19895671e9a28cc18795892e0664cc2509b0928a640ec20f9c132bda600ce7a8f7d32413d36d9b9339146605848838f471e9a08dac2ad39f31fa2bd451598552e0d473e8e79b36b1fb3d14e53939f307628bcd9b9339011a27f4cd68331357628cc187970332664c045168845249a26e4b5483cb31fa28b41958331322e74a41da8635233a28aac7ed3bd123a473c046992f31fa3c5cb6295f72b0d473ec0982a1239d66b6adf8a2ca1475de4caa5ca7b94e2bd4caa5ca794623d149cf9b3715ea729c89b8a2cb94f48bc517889313c64c728aed813055a45745134f45929228c2bcbc91d331566d651587e52689419686c9064ab8b4b64cb556a9937228ccc4d96a92b894d3602081eb363d3e167c2924d366e0a845198a3f36f63df49a699b5145964d6ad28405360228ba7d6ca311f5a64d2eadc3593ab53eb67d68a27285228c27d6ca31273e3eb4bcb8359366e1014046883b1e8a4e7c57a9ca725e270dc02090a3223e4ddc9bc9199310a23ccd165ca794666cdc4fe9ca7033666b4d79979735762bd47bf8937202a023415084052f8e1a14c4186192d853eb6c538a2eaf2f28b49cf98a7145e6cdccd69af31076729c0cd91b32f2e3ecc7d69057114e5aacafb95f2af2f20ec49b969b13262524c895769aed2496c9b55af3b5e6729cd9b80d92442415c41d9797126e5a6c4e08a31145a264cc895af3b35a729c0cd9b37273e28cc57a843135e6691483e8a311352082482a894938f25ad47ec99b122ae6f0c95598569fb320eca7d898ab0af3eb4c2b59ada73e66b451798a7146166b6e538a2d366e2bd49cf8f45335a3f62c28d779041261427ecc53f08e2066cbbc8fd92fea4154104946930a228c4978924d129261acde157f58a7e20ec49b969b2fea46cc4d4808d054273b44539091337e28c2ad1d5672b456c26ac194f9209973b6c429ced3612706acd6db3710765e5c45388a9138228c44c999129e8b28c4a148f44a2ab11b423491549e8b6cdce53977902b2066c1509abb1e8a5224c1f99aca9136cdc0ac819b054228cca4499111e7a11b42349355319e00fc77e5489b66e082c0ac819b054228cca44819b366e0a8423684692ad64d74e669566a91352249a697f12ace3d2c83d4efd861a559a7a2cf451e7e3d34236846926b966b6517939f314e28c2a05ca27366e28ccc67940b335a) (ReplayFast.packedGroup 6 0x27f47d6830f357674a4c979ca71dc63b9cbf296c5041607fc85d80ad14624a3c89b90b9215d729e5189ca727f24bd431892fb1f5a74a47a2939f15ea4c7482c9b37054266b4519830f357644dc2508f05068a447cc808f1932663dec1048f33304d663e7a29059335a28cc4fe8fad061e6aec20e927d2f2a64bc518809d145a44dc25097f1331e630297aca3125ea20c451652f594666cdc4fe8f45394e4fe445388a9297e28b497a968321261f9457a90b30c62611c04699b1054227ec4fa9abb120e743cbd9945f33164444c369ae72696716c5139141299a5ca480b989720566beca8d572994661284d9b82a1061e5ca488f940b041649f4ccb93d0ae530c3cb9495f1233d5a0e51693f90fca229c45494bf15ea42ccd5d89fd14663eb418798472d0666b420f8f4511f2498419d81230c6216bcb649017382a424caf6911f319e41741a288ef125e6cdcbbc808d20b266c415092f52fe2082c51898f935f644a4e3d868b37154bd6e798a30a12766b47a28a331f5a5e5451693f9114e22a4a5f8f451466424cc0a84a125e9424e9fc86310fca6cdc0468a3313fa66c415099ad1f5a0c3cd5d8f052126729c9fc8a33366e66c415091853921424eba590931dfe3c04b649af926d95e560258a3137525e52bf2db372ef20a845199b7302c2441ae48cf0b1e1e5122d7cdca70c6224748f89c158c626cdc57a86450c927054cc9505994626cdc82c808d20a228cc9fc99b1394e0a84cd68f451f5a0c3c9cf89fb13ea2bd4d5d8a2d106249843f3863139c26be4516863139c220c437090b3317e635ad7cca2735f2066c01f86ed392262fcbf1960d289257dca2989b9229645f4bf28fb72116486ca77846d2e2541669cf8a2f314e28c29fcd3f9145a6be6adf8a30ad935b24d7c8678a7f3729c516883127f228c4d9b9059011a6fbcb818a331f5a128415099ad061e54543f69ca7106228c45198fad094266b47a289fd061e6aec82b842f2e164b041ad9713257a41f48cc8f13223e107c20e96a92be25a6ccae909131f616847e695452a665f049c25515aa2a03540d6923f22b647348ed9ccb137257dc9de8f87123a662c9b58f511dda42bcdac841b217e4f3ca1882fab99706b4d9b80d520a228cc2509ca7054266b47a289fd061e4e7c57a9abb39966b1cde18fb7144e522435f8fff21167264c18803f2b9e447c8fb846d26aa7414b7481f72786106c2089420aa2b3eb46c18ce7366e5de4652970318da420cd5d89fd146666b482c951529d255d4d2a8d6f32ca729c516883127f238e46fc8f5f2f7237448e4939f1462629c6df9b8f2f6a6fbc2508f45061e392457a956725ca5c4cb0492bd223e473ce829ccb2dd22f4cb8a841b1972549491c8ff72fba6b1c51398312856533acc7d713331e4af2d63cf45273e2bd4c66961137854b96d9b8a3308621214c2653f9945a27f47d699ad146612841878f05083e3b8cd9b8ee52aaa755ce408e39394e37e4bbc8ca519ce5c0c636908335764164a8a94e91ebe55d4d2a97b91ba247249cf8a31314e36fcdc797b5011a0a846c18e49106246145e993f925ca45a47fb97dd330e6b1ce539b37319a5844c2c914b335d6b1e62d9ac72da66824a0f997b1ade676282cd39f145e629c5185bef9f5a6aec4fe847f257a5824b89852d0a6e6cdcbbc8ca52e0631b48418a330942729c67382a1335a37e47a2830f1b064e7c6e88e4915ea28c471c98a7145e36fc8e4951529d255d47af9a552f726e3cbda8a2d1ade6594df78d832ef23294841957534aa65946fc8dbf1ba228bc8e48f5f2f726e3cbda830f20b23b847729c813aae3c14aaa9ae108223fdcbee9185330e2f4c9fc90452f52562cd0b9a09283e55eccbd962133b23964d5f93ef19724d0c62c5befa23e533cdf78ee903fe5ae4d2b931cb7df32e4a9292391fee5f74a158bd33a0b24744189d0537dd50aecc3942b2ef259c4a748ca52a4a64dcac5979b1ba248dcb7897792f3631b49fc92e5011a0a8494b9a173432365c65c974d24e26ad2b78cdd934125bc4abd943d33de5882a67cdf9061e360cc6d9a53209a6b842298f7308b23fdca6783452fba661c8c2962117a655ec9fc9a0925ca69aab81ca3135763eb4519830f394e66b42509703346e11fcb899cbd145e5e04d9b9779011a4af429699ab05423d149cf8af5145a20c4df789932d6e28b45189abb13fa3eb4519830f394e66b42509703346e11fcb899cbd145e5e0495e852d33563d1457a98471372229c78984112336562431a92c122fa4664cae896d36f641848bb519b945a20c4b4d9bef14626cdcbbc8a2f011a11fcb04907d257a5c4c238852d3356069c51984a105420c3c8cd9453120e739c3178f4d23324b04b1182bd04ee0734dbd986f2e123e12b11c1a705424c64e5a97e72116588c5134f4d946228b44c9995d241a3f548a086a91e1263eab5bd31d28d6240c486925b0c6a662c7c3958323323dbc826813b02725adcdbd9716b97b4e7cc538a30b46f4e7cd1b9ca7273e28c4c539b37011a27f45198fad335a6aec1879703034e12841508f4513f627d457a8a2d106272f4026805132663d34bc0911f2be25aa4d8b842f2e164b0495e81db2332456ccae863512da7384da691fd2a5d72f65199cbd17ce5cecd9b9779194a5094a068ce71ade43840d38a31094228b44c988311b7e))) (q (ReplayFast.packedGroup 6 0x3c8491290fcaa0f551cba75493b256066c046829f0a7e0364c21989d292618c495592252a0e24d42f795cd233d5eb64a49137145960b6adf8a2cb2fb4c6c5188a2932fa49344a490deb2fb28a4518931b1e8a55243b4876b2fe6453c97c8a27190231fccbe8a2f366e023497c8a27053e5de41198a3126365fccd648c8118fe499c795826f145a4de4c16840528c657ec29b91512f5a4a8acbed6d125a217c4cbe92f9144e31fc14f9b372ef228bc046822f035e55dc5149c8104666cccb7c8c8124ce71fcc95911f366e5de41198a29146628bc9bc971108160bcc910913d264a12847c8916f20fa6de2cbedd191459550e97c8a270336610caa18a2ca29f66340ff9c452a914c6e5188a2f2f1628cc98d889f146a14ec8e0531ba63628bcbc59b372ef228cc97c8a273592320463f9267309206d444f8b09114222748e090910a5228b4acf914f366e5de4b538a3310624944836905132fa4a64902840b2b294c6e44f8a34a00b3db4b565127926e576483c54c793b228d2e22d39f1451698e44f8a34abcb28d4aa49c8713ba458a812d383204a579499f94af137a698aa52ca2f3a425292b8fca35145e0234b8f9c451ede5e2cc998a311f0e552482894c721bd72b651784f306ba4de2c75c913104e2432b4ccf452d316fe63b28f45263d44fe150913ead3345d498f54bb882252eac87ca3526424c74cc694a3b5764e7ca515d45883a75127cbd63b145147ae51486bd23d64e827dfcca51f7d6df649a85a10bf219eadf8c40b37e26df49b74fa79f4e3e5c95351c3a43a6a62b72da05326e6d548734ed59daa3b74d8b55478c6a18c48ed5a078542681caa35675a6f2560c7959674aac70a8406c956326d5583e41a960eb2c7658ca8f4fb394523eccb72551faa3e61b2acfca2d06de567c29e8a31295644dad48c89325c13efed0b8fbf2da5733e5168a33399e6a44d9b5ccf945e0834acf8a312fae44dc516559fb66e5de410682a101b2567ce6791c31459733e517836509e61014d6e808d399e643cc068f2d2d31470e1b78a331462470cd9b80d90a7a6fe4519956d39396fe6dfc98eb1126727451958eb865a727488493e336716fe6dfc8a33094210b4196850908260c3cc755bf994626fe48e1853d395a449c1b7820d200a4c6c51990a12372224cd828a2d12265482d82c937360940162168a32b7f36fe42d69127200a6cdc29e820d01b253ea802c9a920096fe629e9b3701b228b41b7820d14666fe48dc51c3b66e567c8e18a3135526bdca7e863106de449c06c9cad0a7a0cb4d9c8a2d2b4a264c8e28fcf21a223f433951c386de6cdcbbc82a101b228bc279840523856bded7b9b3701b214f410694fab5ef16848939af7144e1cec86e8733146641f4216850930156bde2d0912735ee1ccc83e97e0b5ef6cdcd7b950b395a16848938fd70c6219caa85c53d11e228cc21690a1145e28b42d091271462264ca85880b12f23ee43978fd3266d449ed9b80d90a7a449aacfca31366e036429e959f06ca0cb420995e2ab3f0dbcacf8a2f366e14f448b820d26366aa451994ff0c9a469aa7fca2f241e224c8dc559f885a28ca893d2ab0fd2449aabcc2632af228a2a81d6cf209172b6e569b36aadb55b45185a919462264cbbc820d0a7a6124d489502b95b28b4e56836f146214f4a558831383d72b61b7820d0a7a72b4acf91b9146572b6e568a2eab3f28b441888931462278c5169c8b1016567c4cf836f041a0a8407294ff289a518c2008405080e51f488a993525c64bacbef96492ade417435889c31392516cc709b5d317a5c3451990531fba40248088131220a660c9d29d1137615136516880b133e5132dd8dbb106027152acfca33144e0cb4216853d041a0394b3582cf0336567c1b784153486620424c8491091d5136a26958f39756cd68229b34a57328b441892b8b6bb4bc43269b5c9f233d3c7c18f91147d60d651a939f377d5d66bac8a34a2b728d4454876f264d41962d3953ca3db28a48b38cbb194a5ceca1291ed20c9403631a8631263150a65149429144e624c5195429a85228d2bacd39f2eb13cee44998c4b31f28d43b2939f1126552288cd15d145644641508a2d331e3ceccc7915d145644649178a2d2ef24144150808d201a4e7c104820b2ace4274980915b059a0af4254961103c2289cc1a925309261244e049ce6a2b744648ae8a2b0542456cb08847130693cee9dd961108e260d279fcf3f1e7660facc7ca2d22ba28acbbc82a1011a40349cf998f331a42749c78f4336e61fb4b088a2702b24d64c4593a70e3e4442cc7d15d14565de4150911920a203442548a3302c20c3cbf8971f24263d1cc1f509db31a493488d5119946256fc516517b8bf219c48bd9118a2435b74890909ca2bb4574e369b36a2bb45744a48a30a2bb1d943f286ed22ba663c0469b36b31f1bb49cf8765384a663cb629b7327f23d24ddf9b3739ee28cc8aa84a126b612142178a312116559cb83515db02645749678a24a11741448a5908b33a14fe679f8f3b0459663ecc789491461663e376998f106228b2cc7c981386e28c27a4c4d9099e55f29c7c16114654ce699c9b36a1370ab484d938e9e873d0c7a4515d854245729cfcf4515ea65527a2cf4515ea4e7ccc78a2f385a28c2cc7ca2d331e3d1457a93f9366e5de497a946b011a416415099ad1466) (q (ReplayFast.packedGroup 6 0x28c440592a923c267ccd1f904f2c7e409c8a0894927316316c168a2d1226224c9cf8a2903fe4be4513819b2ef20a7cab09577318a442451999ed2272679c8e692ab146224d440592e1118e489c31896d123a63ba4d1f58c5990231fcc168a2d12264e7c51481ff2ef26aec97c8a27053e6b24933957738fe7204c62852d0a6e6fc45189227223e4974a5d925907060e04e89986322820c0c1a489493a9e4d8ac62d82d145a224c9cf8a2925f2289c0cd829f239a74a4c62982d145a4e7c5148a311016244c4499abb25f2289cabb9c7f390268748f099f3212e68fc04f9c9314654aa691395fab3db55dcc1695612212224ccf6982d0a7e4aa429684a1112628a40ff92f9144e066cbbc829f190231fc0468a31244e202c77a96d11dd20d2418292d1068a564ca9659edb34a28c2df8d82d11265de4ab08a2d25f2289cabb9bf1347e413cb1f8a3122822524cf65bf1b3e628c2cf6ca31101267b49cc5b53b1363db4da956d1ada24be4513992b03365de463f8a292c7e3bd40da813b37e1453e106914f146960b697c8a27145e71fce408a33366e023488f982d395a28d4bd68a2d14626834bc58359229e25244189c793266583448e93bcb8f328d4c499c7932e16836d9b97ad145a4be45138a2f03367204e3f911f305a5de414f9577190231fcd0696d125a24a8497c8a27145e28ccd9b931b305a5eb4c959c8138fe447c046937909ee6834b688a31395a28d4c4d9ac9190231fc93392f1129261ac8aa9abb0a2649e45145155860e52ec1e252a1945e6cdc04693731ede28cc1839199395a28d4518989b1292264c9069947254211b48aa846920fa7154a7c8a29357652943f685ed331a4e84d99983eb233516c93c5a0db66e60b45168a2f011a7204e3f911f26e646645189cad146a626c97c8a271dd26834c8c92f1210964665199b37263660b4bd68a2d145e7204e3f911f011a4de427b92f9144e64ac0cd9cad146a5de414f8c8118fe499cc8c932520aa08240ab946901b260fc7969bc7291d646697c8a2714666cdc98d982d2f5a28b4517808d390271fc88f937323324de427b8a31395a28d4c4d992b2ef20a7cd648c8118fe499c9929221061a64645148f451292264cb2894bb213a651c98b8f23307d4216518894913264214cae5325b90271fc88f9ac902223c84a5d93c6af5b28b45179b37011a7204e3f911f305a72b451a95bf146160b65188a2f145a60b45179b37390271fc98d911f2ef228ccb8c8a352f5a5e2c45488a7264a28bc519931b2e3228d497c8a27366e1014a298a2d08161034e409c7f223e6b246408c7f24ce55dc79596d120be55e4e7c85372bf6631c9538f8314525e747b18f4520e6107cbbf876939cd4c96992830f32f94c965179719146a28b497c8a2708161034e409c7f223e023414f9ac9190231fc93395fb254e13dc2809199228608b44c99716af5b28bcd9b8a2d106257dac16d82d226e28d410697d6b9f30c1c5179719146a066c205840d32fa57ecc6392a709ee3e0c514979d05e661447a2907324426714bbf597d8a1e106c1e24f2b84de3c8cafd841b278d4c6e5179b37011a5de451992f9144e0a7cd648c8118fe499cabb931b1e5665f4e7c97ad080a1034205837f145a577c518914f305a08cc0cd84a1264a6cdc046829f2ef208ccc32826f145257ecbf9853725454c96b6892d120be0c14abc9325244e3bd2992c19b229e28cc14f8a292fe64c942f8913d254645bc7c88537323d5eb65188a2d145e4c6c795997d2f5a4be4513819b39f2453cd9b808d2ef20a7c6408c7f0e861d1c4a49b3f21be252497c8a27366e64ac0cd9cf9229e0234bbc8a33053e320463f87430e8e720491398931dea418caf2883126ca541c23f84772bbe558c0da9cab307e65e4d5d91631ed2246c11c97fd2279437e5148f452fe6437cc549cab308627743b58769036a577c88791512ed1558e49a9768a6cb066c046829f0a7e0364c21836721f60a5c3d59461007e4d94ab1893524dd5eb6cbe95bf145973e6d9b977914664be45138c7f2d4e612487b81b7035e28c4e7c95bf145965f67958a2f06ba28d2e7cc53b085a73e2795db372ef228cc97c8a27053e28bcd648c8118fe499c5188f2b146228bcd9b808d2ef228cc97c8a27053e6b246408c7f24ce65f410684f32f5a64acd50840b2d595eb6adf8a2cb2fb28c498d8a2f366e5de497c8a27053e320463f9267229e65f491397ad14624c6c7a295490ed61da4e8c8a3126363d14aa487692fe66cdc8a7977925f2289c14f8a2f32fa720449a9c6112a2550ae30d0df3236493411e9c61201a4acca29965cba33746451657adaf5a3ba4d11825f2c7e13e40da81af21fa6fc4c1657adb66e4c6c518914f2ef24be4513829f145e65f49139ac9190231fc93392d12f5a066ca498f292bf628b429b95069e5328b46408c7f24ce4be45138a2f366e4c6c518914f32fa5de414f922725a25eb4a498a33312664ac0cd96d1011a6b24a8385371e524dcc1799b3724420234bbc829f36da5f5489e960d38924124c1f823b24453cae51a91c1041a13cc29d85291e56102c5169595106241b489d4f2b945e13cc04696adad5a4de47b68f2b2da16fc604692f9144e0a7ce3f8ef508166fc4be397d514593bd697c8a27053e320463f926724ba489429b8ef5256543f6d9b8a330276) (ReplayFast.packedGroup 6 0x28bce3184053111725e088868526d5512e3f4944b392d48a611b922902ae447c79c90491eae4dda915c2ad032248acd7e5c63945e1014e315b2f81ae00fc156808d365e5d82cd2d9a514596f5eacf86311455595ea579656a85328d44a49834a4630a849185849912628a4d8f9339145e61245189429286e6f5c514930f2672224c51782a103fe60fc12e808d045e13e412d9227034e6124d8f984723864ce45148a2f0542603c5168a31309250a48d99453319645acb1d51c3a23e470c514980f145a28c44a99429145e0234150929f2332632ccd1963b28a645aa8e1d1c31f46102cc628a2f26720a8451481ff1462254cc249429307e02341179199145a4a7c513934d1f2e481c17992209f2f28a4a1b980f058607fc0d3808d05423e5cb1d94b7397e482c49b82f3236268aadebd14b20a26f5c82451c3a386289a987c1ff0a6e4c3c20f9a06a36728c4a148a29301e28bc04682a1319646ccac158cbb7ae488294fc6a9253d3e5e3b4876d1f2d3d4e5189b1f386e20ec4a488a71152644ad8fc89f363d4d369a68a26b63f28b4d8f8f53319662ac4498a2f366e0a84046998d271e07fcc1384a9034e22a44539339346a49341168f4304da28c49098f4525564e9c3919526a42707942d79526b46b6c7cc6598ab1e8a224c5179b37331a4ce4c249a3526556c7ec6598ab112628bc99c9b37054261244548a311e8a0234117924d3232609cb088a2cb04f632cc558893145e3d147a981a71152229c99c9b37309202341509847144e28c4e119827366e0a84c559339144e079cd8f803f1e8a0234cc6820b2fce0c24e12822d242628cac13c22f304e64647d59c25138e4462909c4a92fe2484ac65d339112628bcd9b808d0542632ce228893366e3d4c4549847278e224c5178a27269a447cc9584a9034e0234c2382090416088cbf3930126f20c24ea0937b08166da41338f232a764c5a9e3d3c7294e28ca9e3ca2f366e0a8499c808d045e13dc513934d223e069c9e3904d2d6a0af412d81e926fa09a489c8a29363e11bc2358f45007e4e248249221253a4dc4e5a90730eca4e8ab5adb37144e4d348268303145e0a8499c808d045e13dc5189827223e64ac25481a730925ad4cbb83c3078a28a48399abb323269b4195991505e64f5ca578fa7254e5d647c88537256569b6d9b9221357628a40d38a2f144e64ac1509339011a08bc27b96b5269a41341818a31304e12a4c249051253a69b4bac8765295e4b1c519907d0a1e4d6cb8f840b261969b6d9b9221034e289ce5a9a6d095211c424499513531632e11b822d331a07fc5148f4538494f1ed9b8a273256069c1338f232d6a4f1c51956b5944e1044a9dc41b238761a48e1537b945e023488f904d26f67504a9d9b58a50f3b84b999599250d711699c8893145e6cdcc24808d054268d4e2296b53196210cd9b8a31386e0a844498a2f011a22a47a99a35114e4ab4c23909d0952069c04682a1267207fc1619437335608bc80684f93a3e52ccba59301090651ea84ed09d1452414451881a72672612415084890656559cc139759309a529c519509da13a28b42c79cef2b32210c9568a2d1f5659042c78a2f1dc20f3c7918f3128a6739cc178a329e63416c5168a311e62626c8cc9517210a413a84ed2ad09525d2c31794b2b88b08dc11681ff388a4272e77d82925d24cb4a2991992e6673baa59c8430b5e52cc51658cbb66e28c4e1b93390542224c51788a91ea668d445392ad095261248a590550d52632c92684f91fbe6dfc99e8a29233207fcb1f9437307e4c04cd59d1f2e96013488f904d2c5a5cb2c65ca31366e28bc04682a1267208bccc681ff31961afc51459ab8a2266aad1ac94914613d4e7a9894914613d4e7a9883114593d4e9279c3714615ad64498a2f366e48bc47f8a3112925ad44c088a71152424294ed2ab0fce72d27efcf4522ea4caad8dcc6d363563169538a2eb05b6cdc518982d146a6314adf8a2cb05b6314c16959f145a20c45189c1f129a3f7cc168a2d1226631451889931062202c9c1906d38de320463f87430e8e55dce409815134e4a74519880b2b3e14249ee98fb1ea64934d1a93b520526a7a94ed29d1b065584e3f8a2d339235bcc529779194a6904841982d318a567c51888311326594c5e994012aea5044a0b8e491466707c4a6894b12265fdc8369c6f2d9a37e4abb9203390261246de91091ba21424dc78e392f6a509c9ff90673832506ccc397dd2a966b84cb29a5519ce5c6c4829a79112e6f7cea44fdfb49a1bc4cb45109a212222c9fa8fdf242968aeb069048aca7493c519894d129652bce3f9c812ca668acd5388971116424483c9a4d083e0c3c28496bd27a94a76c1698c51462567c5168913135220ec94e9a71219a253437890cf10c263aac62d82d318a083451a8893229e28c2c62d8c52b3e14ecd9392f9144e066cc16829f2a8e696c51658c5946260b4c6297cd364f60b4d9388932f1646e451958c5b05a631451a820d0a7668e444b91b9146568e6c168a2d318a28d4acf891310624ef2c62d82d318a278c51858c5945a60b4c628845065a68bac62d39f145228b4c168913318a60b451680d934716316c62982d112607fc51692f9144e5de414f9ac9190231fc93395612aee68fc0ff977925f2289c14f9ac9190231fc933853725526fc2d1fd139058e))))) (q (q (q (ReplayFast.packedGroup 6 0x59b4b158a2f1326278cd805c9f946a52bcc1a8a29146210bc2189073393e5fc491985f528da4b7cd758a2f27b24c72946c76d25196d7e5189b5f36726b4c3b28a29312628cad69db39087a6d7ccc6853935a628cad9cdb5f366e6ce406980d707ee53acbb28fe320ae52fc29c998d2b3e487c77d84f3145e5d947f1907309821db4c0c9b7714593bee77d8a32a43f487cd8597eb2e0e28a2d9cdb370a725d94196836f082672bcd9c8a2f25c65a042fc9889231d5a061b784132eca41ccb408a32a5c76cdc29c836f08260cb4d9c976520e6741c92692e311aa5a0451953d98eda6ddab01c19f2c056d7eacf9954abc7578c5179b5f27b26cdcaf18a2f2eca6c34209907328de3f8451953d99452663c5185b5fabc628bcbb29073065a6cdcdaf921f27b20cb41f19b38a7b30ffc9ec85f914526224a6853d9aeca41ccb408a32abc70cb4d9b84132bc5718ee319c9d1465718ee3193d91462663c51489e32d19718ee3187650fca567c3769bd726214f66d9b832d145e10149ec853906ca52e29ecca2f06b2741c9ec8765273e6efcd9b8a2f080a0cb4a5c853f22414f6620a8a2914624f64d9b80cd055a28bc202808d36e2741cbb29b5311ba559498f53d9945e0cb4d9b80cd2bc614d41568405011a6dc451493d9313a741cbb2907338ee6d4c9039c472aca6f9ca5e931d238e41344a8895314660f04b8d816337aa5b8c1e683c91f4a00fca64999eba0f6cdcbc59d07019a3f94d9288930eca272c5178a29080a023420a82ad36e25592d92dc9d14653f96d9b9d07019a5d947f2832d364a6cdce83978b065a224c5178405297214fca255b25946a567c29c8415395e28bc44894bf364a1f94e315d07b66e741ce8e8893289648bc5175d1db93a28cae83db372eca41cc7f29d07393a28cae83c7e911fe240447d978b1126229c44f876d145e45fcc368405011a169c97882ad387219cc32390153a0e74741f89c7720995d96bb28a35301a4d143b69cfb11f6491c8a55cfb94626cdcbb28a35268a1d641569cfb38724254a338159331a1d94514825d23fe49349c3905d145e1dbcc0687e90c626aa4d9188f511e2491cae4867522fe516c7fd9af1273573eea338a2f366e5d9451a9345055a1d94514876f0eda6034e7d8631365e104cacb905f145a28c4181891322a2485c97099f33a6e0f5ccbb83e507ee5404be6986d206e5bf447588ed28664302acbd765146a4d143b28a2928ce28bcd978a2d1226565c209809f14624b841ec9c931465565e826832d301a73ec2098a332c271284b095b2faeca28d49a2876f0eda6ddc5165467aeca28d49a2876f0eda519cd979b7714596cbebb28a35268a6cdc3ac876514526634156922d301a73ec196841306b253745195467a68a6cdcbb28a350eb21d94514998d055a48b4c069cfb065a519c9a29b372eca28d45188759011a1d94514998d055a48b4202876f0eda6034e7d87e90c620cb449a92470cde19d48bf945b0b5e6cbc82b8a33094271e487d904929d6565c5169ba72dfa7474b3d904d232a3dc4dac9376a8cf104c1ac94dd14654d16bb28a35366e4d14449987d28954d16bb29b37268a48bc5189467145d4d1631887e9268961f69178a2eb01b5d9451a832d366e033420a980d30fa28a43f28765273e4c7c4499d22b0fb5d94c06968cadc7144cb715565945e023415680a7146a70e488f9565209a61f4df18a32ad1b6cdca379c471466624cb765c47b66e0ab451a832d388e5a344499ceb37a242540469451355228c2a28d451241d73ae1b68edf1db251bc0538415019a28d498e931f146652bcd5d939f39d60c34a459be32df6234c8cc8f6d071e4e2c81e91e0ad1b711c1b69b3728de627415680a7082a033451a8a2f080a0234db8968d145e3b6482b889f1152240484c94bf240e48a4e6f934726255a36b469c39223e5594a469372ad1b029c20a8a35238e4c7c519939f061a5a32de8c89320ae6cdc15680cd065a1db43b79c3922fe5c6ca5f9bd1055a029c20a80cd080a6dc488f9565209a645417f932f2ffd6f46de8969f31ce28b2de8c893366e1054de8889306da28b451882ff12264544cf292e13042425c4669976b7a34134518956507b26692e23c36d366e0ab40538415019a28d41968a8d388e66341b68edf1db251bc51a889337a24c7ca578a33357673ac186948b078e234c8cc838f32ae28b2e23ca2f080a711c0469be736e2471cd49889f37a628cad49d98d014e105451a931d263e28cca57939f061a6a4cbff8163319e0f341e48fa53a216036d9b9765146a6034e5b8a30b6a76cdc51a8a31396f493406689e52e02278c51782ad080a0d64c469cb736a6478ac06c415366e0334bb28a35065a28a43f28765273e28c4aa4998f3a47229c4548901145e52fce919caeaecb5d94dab980d2226727451951138eca4e7ca3254cbb31a5192c06c36f366e71b429c82050a1a603451694cb222628cabb2ca2d366e71b451482050a1a6034a658a29040a0dbc29c9113146560361b78539145e6034bb296a71eba46eaa65c50d14620dbc29c94cb3552244c4499c8b230e6a44ab796d6b8c70cb429c9b37145a0dbca5c945338da28a4e319d2b040a28c4a379871243e53449e693e333e65b5ac44db37145a1014a29888b146267cc4f192e32daf28c451688312ada5b5ae31c0cd055a) (ReplayFast.packedGroup 6 0x6ee4a2e9d42adbf62bc5178831366e1bb4904899914660ab418784a12dbe28cc250815922ba3d2c51456dfadbe514c79a917d23e24a3488d999328965844a8f87030e02730c974934b2b3228a490d943729e95b7ec578a2f366e0234156899910624824b6f8489090612341958331240a120c51984a1250e0ce419b911f209a28c4d9e8f732afa668cb3692bca40b48149468fe322361bb49618f612ace6d249085205a41228cc250830f315e28bc04682ad133220c437696f73a5248149b7833d336216bc7809a7f2e0e4b0ca698a310e0228a4ccc9bd5100258b499f56dfa41228cc250830f315e28bc04682ad2dbe26644188f05250e107cba596c738015b7e88f904d146255f4b6f834d1ed63dccc1499a326ee4814e94966d06be71649af56dfa41228cc18798af145e20c437696df2e96486c7f185af2d8e534c9618f612409446eda1951e9e970c3c28981632e264d842428f4b03954826516920914614c7651894c7263a446c94690352e11554eaa9864b26dd49b693690a2a4c7084c93180c7010a13cc8029c0cad475494b514f6792263d9a943cee3250d59d6b3a939cae730a84b9c519d81a23b748ce4fa184125de47d04ed59db63b545155b8d923a6e32bc0c9372f01671621699c52929648ec919cab146964c6c988f3aa8035004db75b7d8fda6df2915d22b144d64669cf99191469568e91095a2b83b7074ea35283a73e4a0aa58d4b114493ece7d58fb2b62f6c5c51555df81b2577c51a560f8dae583aa25ca2b289628d2e12c4f3384968bed178a34ba430d74e908a34b10b13ccc428a34acdb1424b368a34a95752acabe54ebaf1653aa89fd13f1455580e1989602ad7f0db4b5f51c1b38a4702bdfd7792f7d428e8519b36b42b6854d9b59e1aef26782cead77933aa28d2e11d779384571b6e369b36b99f733c51550eda1da6182a75d199115e4ddada3c11717cd5a3e5159779194a5094841968f18d96cd66529b349ebf55d47af9b469f430a7c7d0506b94565a24c215779aef26cdaa51d4a314693d4e7a98a34a7c3224c51a5849b09228d2d8fdb1f146945768ae8a34b7f36fe451a556daada28d2e31dc6314695a66b4c8a349e773cec51a5c25b84a28d29cfd39f14696966d2c8a34aae36714ab85bc7b78e28d2838d07114694a4ece29292ab7f56fc51a5985b30a28d2948d29114694f2e9e58a34ae0f5c1c51a51dfa3be28d28c8d9c523215166a2c8a349ddf67147775a65b4ca28d295ad2b514694c5e98b8a34b0a7614c51a59e9b3d228d2925d9c524955c8eb918a34ae2f5c5c51a4f879f0e28d2c74d9c531d17176ce29c5cb9e773cc51a508fa11e28d2b5cd6b914697276ce29c9ca37367148dc59d1b3a228d2e1cdc39146971bee378a34b7736ee451a584fb09e28d2dd5d9c537556dd6dba8a34b7276e4c51a5701ae0228d2cd1d9a3146948269048a34b137626c51a58adb15a28d2c57d8af1469627ec4f8a34a2a7454c51a58cdb19a28d2c1bd83714696166c2c8a34b043608451a574fae9e28d2a69d4d314694696ce291a4a76b67149da51f1a3e228d28bad17514694406ce29100b7ab255451a4fe3914e28d285ad0b514694a364548a34a1f726fc51a57658ed228d2e83c9c714695d8e3b58a34b60f1dbc51a5aef912628d2abec949146945364ee8a34a277671489d5b438eda28d2e25dc4b17a66d0c8a652b9946228b44c992b8ac5b28ccb16957d35de4d7ace2d9c5146256fc5165b2dad8a6cb27b3d453123a706a7f7ca290bda3fbc9d15005a00a4de284fc7650c6266d2b97d8712e5e5bb4d19909eb38b67145158f6714521d94caa59c5b38a5c6451959c5b38a28bab3ad6c52ce93d9e5198f67085a0814d839763145d718e515876522bf1f949885b07b60e3cec51653dfb8da6cdad83db5f144e567c51586e1360e4f7c3b7915eb38b567c79d8a2ca2ff45fc51a50c394560a848615d2d944e4be462c90e533f231b49769d2d27f93efeac58fbeb7f728cce7297e12c2614241879bfab0bf1054e5757d3afa628d2dafdb5f14566cdcacf8a3530be224c515922f145d617edaf8a2b366e066cacf8a3530be28a49cf853f01b267149e28a30b6bf28b4daf8a3538c61fa43189d072eca41ccd9b90fb01b2035c1f8928d14661bb4caa9a7f2e0e3f8c5149bd531264f8483594eb38ae415c518976f367e5d5c8159c20a1f728cc5189b5f146a5d9487d9b5f146a6cdcb9182ad38c61fa43189d072eca41cc1968ef9007e573cb0185af393e1014e4b950d0ce6600420f830f223e64bce1c9a0ab93f0cb4e4f9b5f1326580c8289b37146a741cbb29073145e485cd54891313c6663c7ee99a51452734ca2d9ba10a264c84dc89947331a2344416996f2c6a53c4c3f50fba1f628bc90b998f1fba28a4dbb8fab0eda6e82dbbdb5f146a18c4bb29073366e4544dbb9821083e6f5287ddb5f146a6cdcb91976520e6101487d998d1fc61d943b692df14524544c49904920ae59348bf50fbb66e6d7c51a86313a0e5d94839954935764e7c514989321f651b4af190490a7e415cc0c85f51fe15936b26986cb93f6cdc1569b5f146a718c3f486313a0e5d94839832d295e28c4b919c9f1df200fcae7962b146228d43188665392e514c20293e3337a243c51789931fba22d44599151200270b2b15c5af2a1a19cc47888fd061e)) (q (ReplayFast.packedGroup 6 0x4cb4e2194530b1e5cccbde93673026426c9e59b0722fe7254c2c9cc337324e6ac64d2091dce724c82696df144e5c1c514907f145e0234b57945322fa107cc64848325fd6326b098a32b9275c1c51492092dbe289c83f8a2f011a12a4e498483060663228efd2af23bd5c1e90496df144e3b9c83f8a2f011a12a4370939f228a48c48ae970720e270947b09b930b5e01348268303145a20c4e549c9320aa120c244835f04160a5cddb81db1ede4d6adc9d2092dbe289c77386e12e0e3d8483f8a2f273e4514e129b9322ba48c42548a2d10622664e4896df144e41fc5178a2d0dc24e7c8a29c2524620234cea832b0dc25c1c1989567045e45048a2939f2c1e41548299cc32fa667447f19282b9235d2cacc9c91310e41348cc8f65377270cae49ca2f1062724cb179bb930f26d148be5c93945e4bec79a9b452d5d4156980905514627254a144ee7945a5b7c513899910623b9c770907f145e023437083cf392628a49cf914524627094b5c962f28ba5c44df6919926625f3c97897071ec24db45198f21305d5ae6e498a29285228c2e49d6df144e41fc51783cf1062027cd329c932d72144c5195c93ba52724c51956dfadbe4ce45169b37106262bc1568a2f011a5bdc9468fe32c5e4234cda998d3686451487d9d07387228a451892272c4e264ce7998310322423402081eb32c6547497f5831a23e60c494896b90a2628ca948d62f315e28bc99c904d223e4a4420f8411083645f4c34945330f653accd199471ed660fc12d98c7243a4d5acdad6f7336a3d84a2559b5a4125b7c51698af2dee66d45179b37146255f47f1928d211a73cce1d9627290658bcde08f8d146255f4c5795cf249a08a41129759336628caae7c157260205640c88a2f055a411cae796cf24913e36d8f944ab06328bc04698311f1a10349bc504780a20134924d249209170eeb5c8513146566d6b7b8fe3251a4234b178a2d315e28bc4189b372dbe28a49cf9c25146255f44c99cf330ce5d64a63914d336a416ce1d83cf28a66fb4b88904723324e0c7ea902f205229043ee87b72622404c7a993a722825c5c8049025209d66d6b6f96f71fc64a348468a2d366e62bc5178a29146273cc0c8957d30ce4824b13915d273e58bc15699b52282055cc4f96df366e28b4c578a2f2dee28a451892092afa589c7f1928d211a73cccda939f384a5d648a694c730ce264cd31962f011a20c4ddc8303079661e48cc917d27063f54b8b841f208e40cc8149b3d0786290402990730fba401c514905f1ed6413c2f68fef274662447fc589fa09a0134392989f20a2427c7b096cf1dba3c548ce509fa13e28d2b67d30120925d2cb67961f39213c5678a929d259166d69049b1f33695bdeb6f9b37145a62bc51796f7311a4ce4156998d228a28a4518825f2afa528cc8d588db11a4ce45179885366e0ab4c3281ff32a96236514942914615bde51692fb083e62bc5179b3710623cd4b7b96df011a0ab4904988d145a20c4d32588db11a4514e1c8a29146255f4b138a3333320c3c0b5992f26c20294a8c94f52b7d62365179339011a0ab4c4296af23326234a148a30b11b28a4c468a31228255f4aa4962713264cfc519830f02d66494e1895beadbf28b4b6f86ed39e628c2b6fd6df145a62bc5179d43145a62bc51796df366e3b84773911f2c5e20c482d86ed24120ab4d3996b90a2628cad39ca29273e4514e3187e5384a69ccc288a3337da5c44250830f083e466498b90730132401c9808a31068a264c90c5d43a5f6750c20f8ee71dc228cc49a911f25e5750e51494291461486690c9886adbf28b4ba786ed366e28b441898af145e5b7c9788a53008200fcea1998d38da6d0c8a28a29245a28cc2899893326657acd0d9c953865750ed9b86ed1466750c51492c3384650dcc49904d29ea5fc4b8256df945a62bc5179b370dda4824b6f846d092211c42398469092628c4abe8a33061e6adc9048a33061e62bc5179b3736864514ccc8a292e264d7c156808d32765464b179c950fd253742d3841f22fa19ccde5945339b2554ad5bdab731526cdc3769ab7241228cc18798af145e144ce2a97132a3249b43f492c32c5e69cc0ff966b2a6e489c91258a994524e7ce31915d2eb262a47b0924d2e023d9c8be841f24363c1488f904d1ed65c42b6fca2d315e28bc8e48dbf366e37446368df92412360cb6f8c5b2c2e6634e369b43228a32945148cbb38a628c471c808d22ce420ce7893b731b628cc724993b17ce35bcde394e923da5044cb28bd32a4a5ee4d709b2b383a3fdcbda996b2fba562ccc39a1734127014a0f96cd342a65ec9f999d8ac2f28b4b6f98af2c2e28ccd9b9209145e1bb4250993b14524e7ce31915d033628c493e9c2528d255f4e90930136765e548265617b66e1bb4d5b8a2d2dbe316cc578a2f239236fc4188dd118da37e49048d8317ce49b4e8787e9258659f4a74961735c63294a669a73305a5cd4518957521d64114cdb96cb1c7255f4a0797b931b6619cc5f8e49371e269cbda8d6f32ca6b847fb97dd330e5714e089a532fc63c34c8355c5ac425714519830f2afa6cdc046982d0dda459ca1b81ff380a6824d0b958b32d6687c65d939f306a581c8458a34ac0f7094bf896072f7d5716abd8a2919726824bac9a1f342e4534ae2958aba874e7c8ae911f209a709451894293a42) (q (ReplayFast.packedGroup 6 0x6c44b2b981532197426d9b9c6f26ee28b4489880b132674249578a27055a28cc41886f72cae3ea4d4d9cbb1f82617493d90512f6e4bc4eb19c4b361a4434a55996914661424c0a9b672b32757c42f91a507de14c41fe85272c865214b4b9d492eaa41cca6c9b84ab3328cc2849599061e69e419e804d361d7426bdb8a2d13264ddc4189d0938de678c867841f34b624d41b79a60af6f28b441889930c7218dcbdb5c6f8c625b7ae25ca31389628b289dc22d152208dae9cc0cb3a71712e9bb89931466712c89d891310627424e3791371296490cb8d9647120e4fd4bc5841f37bd712e519899326ee712cabe97e930ba6114e37882f22fe0c3c2099d5b390e3c92e25d37706de28cc2099b0d37bd6786c0b9334b2d365a49bb863112266c348869a7933c2698451859e1b2d218c49bb9b0d34f2244c8868dd118b64394cf08ca5284a1bb4e25957518da4e44d209b371bf270fc89d8d8324a24144b459b1b0b4e4444cf28bd325e228c471c8993101644dc8369a4d295628cc724981539421424def957327ba4914c86924d09e275247ba907d31b67204aaa965f208a402ccdb9203281e5ee4dc797b52ae264fccaf8be7197669f49f98d6f22d24a5c949557198b6439465294252aea31b4d209c81208a66dca078e39146237e49bb8cb92ae2289c0fd9b37055a0a1cc8593551efa055cad890cb217955c667292ed22d255c494998ef2da56986376913720da6984d2694ab146660541fc8509061e4f74c868f12b2d34ddc515959f1062244c9de8891112a4244cb48fab24a165a69bb8a2b2b3e20c448993bd11222254848888b2f1631b462d90e5305a74cc67399e127223294cb491272bb26c6cd3c92ed1ebe28c2928d25114613d7e872982d3a663294a128f5f1ba2360caba9a5522d246fcacf88311bf24ddc8369a4d14663924c0a9bdf321a38e4c6d97b52526685c6b7958aa7234ddc6de93910dd21bc43769ccf221628b29c8cdbd145a289c5189b3709e64e44a578fab1f5220d4b45906d383e28cc7d7986d25e2728480a94872fad3ebee2e8a2aa95f28c49bb94af1f5e50d4e67910aa95f28c44c988312f6d72869bb89130a127282a1acfaf272213cc314913b2b3e0d94a1a97a7331a28a4a579136a2bf457c51551a587d20f948d25ca1a6ee4ef4e509377221a4ed495f5d63945a20c4eb19376a2774ddc31b889534b54afe9bb910d257e663489d5af5b5ea28a2a88c20511165cfca888a2eb6536ca49f68a28b75736fc51791c926695a8e62c8a2721c64ff4b515339a67208bcd8f914ea6ef4ddc5179bab145608345188a2d2fae44dadd5d377145e28b4dd5820d14625f5c89b5bab945e28b49bb863106ba13cc518913737561bb43f29311331a5f5add5ca29040a52bea579baaa2bf1bb48af5af58fca6bd2931ca2f2d4e43dc9319048b7576eac5195377946256fc5165c4f945e056488f989b389e4ddaa58d453123a52c2e25cc6d389660b4e99596bb26e65ac672982d343d5b7eb6f8a2d2b7e28c2b6fca2d2dbe6d7c5139b3710622664518957d24126bbcc10956d211e6dd4be697e910164454e9b90352afa289c3709867134e20c4c5f9b372e465b7cc6b981b231269fc3ef92412ce671ec9d95209a4125b7cd9b9b5f144e1b84518998f14525c8cbb95c7b854271ead3fc0d934fd5dced9b8a2f080a28cc250832d0826144cbb983592c266f64a7c971320996f66dec847f395d663ecc7987d38c54a1e0269287235d643e88f904d3136643ab6fd6df144e3e645e99853378e28b27ccd6df144e3e64c299bc714593e667cc9b43360e5c1cbfc9a64ae0f28b4b838f9936866c1cbfc96df144e73cc9048f77145228c4abe9171134e1b84bb78e391466144c1878dd1197628946c19c9333aa4be462c90e533f23294a12957518da4ff4d9a9aff281a503cbdc8df9315e28bc6df91c9223664ecbc896392a963f8c40091f117ce5ed4bee9c3312365cdcc9780a5013e53d4b099a53380a6824b6993f3272a723ccb68ce51de2531c3d2945f309628b48428a349f335b7c51386e11f3228c4abe967d0f8e28b441898672c1e4c74e8798bf134e29027bbd1451eee5b7c51386e138c645149cf9cf3384a6bbc92a99e911726fe2e12ca312dbe289c512808d273e4514e12915d0dc2718c7b092312afa2654a1498cd3a425d648ad97f9392a706ce33945323be28b44ad953d0b1e1c649854f77945e3ddc5185c93945a5b7c513970725f2316487299f933aa3294e499b43228a28a465d91672a4a65acea39a1f17a66c6c95a5c93946255f4b6f8a272b6e269c3708831317e59f4b079d0f263a635ae79ca312dbe289c3709cf314595c1e51697072dbe289c3709cf314615c1ed9b96df144e41fc51786e12e0e28a4e4998851dce28cac42d88502d628cac42ca27310a28a487a92c303fe6d2cc244ee7b6864824b6f8a271dce5c1ce498a2d315628a42549999061e05ac97f9107090654648329c94b15741fc5178a312afa28a404686e104ba62accc4998d36866c1ca6092ab2766604cb3196b132c5662637092c2b92728b4b8396df144e675483f8a2f011a1b84e4998ab331266349615989b1565b14cc494c0b9273b9ce4996df144e5c1c514907f145e0234254904d009a63248cc8f0f09064bfa787d6df144e266441892092e9656647878f0b2706) (ReplayFast.packedGroup 6 0x447c0ab91412dbe069c76a962f14524e7cb3496ff2b421fb4112971123325c5c7ea9025345a543c82793b920b60744a3b82f32e894c06d9b9aef2dbe6aac9bb8a2702ae069c76a9300a26f44dc9f08a2ea26f6aac915db3735de48bc9bb4ee1b66e3b84772922aa1ab4354b125b55b66e65fcdaa9b28b5575b7c5155753aea658829c0d38114595b7e31896deb3df67bcb10541fb2f6507ae6bd57b2c4174865179d21146163a6c669c94aebb5b14bae4f5b861e144c1e79d5d013e3d6a8f8d19123e1713e8c89c4eadbf4644b6f5717a3225c5ac87d191321d4ce68c89338b09f4644c2753e1a3224f82d8fd191363d64668c89918abbf4644aef5699a3225a6279dd1911e755f4e8c897d2a73f46449cf5a59a3226962de3d191378d43a68c890e8a83f4644a0f5531a32254c451a5a2fa32268baadfd1912b7d66168c89984aa934644aa45625a32258929e2d191278960ce8c89833146958868c89620a8b34644a2c5723a3225c8aacfd1912e2d3e1e8c88f86b2474644c9159d1a3226742d89d19136255c068c89700b1374644c4d58ada32262b28a9d19122a563368c898ccb14f4644c535837a32260daba7d1912e9d58be8c8962eaca34644b28531fa3224c7ae17d191385d72568c89c94a2eb46448ba4fe3a3223f8ae61d191398542d68c890b4b4c74644d31528da3224a32bb2d1912ec945168c89144aec74644bb15aefa3226bbaabed1912af945368c8914cafd34644bf4532ba3224caa993d191264d717601f9b36b6fb19fcdbe5191945a46445159c5d2b3e63a4d9b9cd7035a4ddc418888b12264ef2e6bca2b1db23b5c106959f309a14ec49a9cd726ed63a6d9b91911456717451898e9145e6aac29d913712962534d515aabb1d26aacacf8a2f122671744458a312202252c4a69a9ca20344dc5185aab946610b4c748a2f232228ac150820d3556476c0d59100b5577174acf8635355563a6c749191b8ba4644acf9a47145e71bc29d8a2d36da5e2c8e08a32a323567ce2e8a2d23224a949769a47145e6cdc9ef96a7055a71bc87b9add04265bb4d238a2f27be4bb4d9b808d055a43dc89d9141232228c4ca4905725da567c9ef9b37348e28bc15690f723226b74cc696dd38ba28b4a88975b2e364bec7778a32a1ef567ce2e8a2d23224bb4d238a2f2a2243dc450863725f63bbc51950f7b48e28bc9769b372b3e4f7cb539c6f38ba28b48c892a530e243dca8882ad297e18cc312863932826bd45179b3727be5a9ce37905731da5bb2d7adaf520965e7ccc886bf2e5e10ec1959388ae5f4f7cb539c6f30e243dc279972f346641cc9259abb28c952fe976959f38de6cdce2e8a2d23224a94c389a47145e4f7ca5f959f38ba28b48c892a525da691ca889b371f5620ccaea93f528c64b12a5fd4bf20ae22744168f3524c552fea5f97a6a54b24d43189b6d254a22744509164a58b4f7c51796a7011a13cc1569c5d258a6ff401f90f724c64de48029057365a6644cc696dd35e95446d9b959f27be0ab45169c6f2a226db28c8da47145e71bc8c88a28b48f567ce2e9a4714593bbee37842d38ba3bbc46c88d736ae532a976ca2d25da289c51487e52b3e71bce2e863136da5844cba9bb32e7e6aec7d952edab3e28b4e379c5d348e4644517596b994a5494cb592ed199e3344e40957736657176acf9c5d1456083487f99690a7628cc21685092e3228bcc988a2cb2d343fcacf937732d22254d2d8a2cb2d365a49bb90ff2486210cd3c8a3314621bc4d389a4d302a46e4def8a2d3ac641b4c869598b2d3490c4218a3126ee28b4405891313264abccb451b9ab3e4ddcbc59a5b1459490e5189243226e28b287fd0ff146228b489b894b129a576287fdc5d1456083431a9b37054214ec8ed81ab035a43fc8dc8a32b8bb18c45169c5d145e28ccacf9c6f122641fc8af907f38ba28bcacf891338de28cc2169ce939ca6cdcce28a27055a0c3ce1f9b570a121f943b091dd34f22414bc590cf112266e4def95732d7a1bac7ba80412fc2121c237922b26a63c0cdb09c0aa2bf457c29d8831337224128afd15f387d5f86ce28a2714661424acf9c6f085a73a41879ce538ba28bcbf084a1387e6d5c3f28f1320f26fecdb09783256e46aa83fdc3f331a08348af5c5db8de28cc2169c3f09e63bbce2e998d0c62457adb0dbfb20f21caace2c631146228b44cf86d31466567ce3784a1061e70fc3f29bb3338a28bc4058913255e6d8483f976d112266e429d97a6a0ff567ce378a33085a70fc5168a31338a28bc4059ce520fe1f94dd986d336ae3bdc96999b935d263ecdce86a92d815db64899c6f2eda42dce948f04b6c3567c44a9a5aa457289ca3b922aa35728b42549b37146263b4029841d30e24c04b7691ab06124664db05c3f8c6270fc516507990ca21ac83c5bfb90ce21b483c5c3fb87e28a4519959f38de464451782053372696ae1fd59f38de28a48c88a2f1062696c2449079112e107ce1f9bfab9d328cc28497129def1fa4b08959f38de3bdce745acbb5966b9451752ddae765094aba93b736aa41d2b51cc5921c6289c9fe96a325ba64dc97c9a02ad473294b5158cfa6be633cea5dd4b0689567eacf8a2b393a71bae84cff533b57276e4e8a32b49732e45148c6d2c9e4edcd259d329f7f32949768fbeb8df28c43769c6f3a1228b44c988311466)))) (q (q (ReplayFast.packedGroup 6 0x510486a4edbb66e3b6c76f820920d55a8eb6f8ce735565de46528cb9145264dcb519d2d341e6df45e95b1f945a6c7cd559779194a31b484196df19ce6ca4d2a9c952ae96ca6d948a29363e63a462d8c6d0fda44dc9fe8bd30c324fc4516891d1fc64e7cd8d9bc722fa45d435f9a66b6536cdc9f8913734c66ca420e8d831c726bbc51794971fee37e4bee8dd11b7e4724b6f8ce735565de46529b1f18da6904852962f31d235bcb529b8f20ee28b4065982d18b64394e99937714624a347f18cb91452687ccb59c5d2b160cac78192e72c2628cad94ca2d14624a347f196f8a7e344dcd318df935de28bc9f89a09251a6aacbbc98e9146228a4d94924d32326c7c516982d18da316c8729d3319725b7c6738be735c665ac6529a1f1b7e5b4cdaa968b17a54fc689b928d35de28bcd55977931d228c45149b29249a64649f88e390c6a6c7c5169a63292e3fdc6fc97dd1ba236fc8e48c6d19723294c168c5b2a626e3c83b8be72dbe339c7f18a332dc24244b4599e51c9258945e9957b32f65884d0a9d092cb16ca6d9b9aab2c5e6bbcc7493f1145e4ddc513985124426ca4d9b913734c658bcd7793f1355663a45138a2f30a24884ea097791bf23f8c9469b1f292e3fdcbee9377146232e4c168ca518b631b45f39ae3343e4394e998a292dbe339ccb58dd11b7e4724a989b8f20ee28b471c8d6f25ce3b8caaa9d571eb26cdcb179aef355628bcc28922126ee64acbbc808d01f6728c02093791eba0f241e691ad223d3d6631a939f1eb255f4848883130ce4ca4c5f96f939c228ccc0a8e491b06584c9dc99872b16107c8c29a1723fa2f4cd0492d927ee43a2d94d5ad14654b9e97396f91b054fc65168a31251a3f8cb7c9b37355644dcd8f98e9145228b4d778a2f34c6525c7fb8df92fba37446df91c918da32e4bbc8ca5305a316c8729d332a626e3c83b96df19ce2f9cd71996b343e4ddc518962f1b0635bcac58f0327e25554e2e832b1c724b9ceab9a17341228ccb7096132c4a4614cbd8bd336526762b7cd57d212226a4c335c5db66e360cac58f0327e228bc9bb8a273256066cbbc8a31011a5b7c1509c5d1dae0824b7c81571f42599ce5a8e3909ee3d3c29b92e700823c249aa8491243a3c34b778f112bf652ec9ba5c5d9b064ddc513819b14625b7ce2e8e3925ce580c51984a12772616a9f8ca311dc638e49734f03945e36fcb6f8ce71dca3f14d0b9a09146238e498053b9b66e289c0cd82a1091211c49dc8f0327e14b9e6df8a2f2dbe339c973997f252e68249805c5db66e717402095a3209963a65148a2d31d228c2a98d6df19ce5de46529a41214a5ee2c74d61131d1525e89b9aef1b7e35bcc0b8a2d363e31b4d5597792dbe339c7f18ca5197228a4e4a952532d664dca4b9ae132ca360ccfe8c5b14626334a985c95b63e31b4d55982d145274cc8728c5b2c227254c668a30b63f6c7c5188a2932266334e4a5913b63e58445165b1f945a32e4d559779194a44dcd778a2f26ee289cd8f815732266cdc62d8a2722f243645f384a924fa61c420e80532a05644ea9296df19ce644cd02991318b66c7c51381592cd252acd9b9aab226e6bbc9bb81a72dbe339cbbc8ca5197245e4a929937199e7564110913f17ce460cd3d97baa9576cdcc8994ab35565de45139b1f02ae0564b349aef145e4ddc5188c5b034e0234b6f8ce72c5e32941508cb913261224238847f1dc2713ce9c8303322a7514bf3922117ce4c6486c81d52a4a701cb885d39b66e5b7c6739aab2ef2329465c904d25ce74e4c9b8be73641644ed9b94ab1ade6aacbbc8a27363e05648a08c5b226e6bbc6df8a2f34c65b7c673928d1fc637e4652982d197228a4c898d832b164edcd049a17252e3f14a4b98db32fe5554e9c9a1f17ce436c5e9909133a26f1a9dbdb373556289cd8f81591c7235bcc898d83226e37e4b6f8ce71972316c87290ed21c26bbc9bb81a7276e6954b528dbf145e698c8e499e12f6a605c9cb97dd2cd211c47708a33146252acdb195552dc245049468fe314524244ce88e492c4a6f1cabd997b328267ba980d6e11c925894abd99ef32f56d8eb708ee934a65884724957aa76f6cdcd559779194a4394a128cb92aea4edc86c8ccf17ce088489f5913904e52ac518928d1fc6264cc895941b66e6bbc9bb84a318b6289cd5581a7145e5de465282a119722f4c8738be701960b2c0299d3932826d8aa55d57d14616c7e518957d35566c7c516882714624a347f18993322559a6d558a31251a3f8cb348a2d2c5e28c4a559300acd36c7c51688272afa264cc89571197a65b92980db3726026aacd7793772dbe28bc513992b1462069c046962f14524e7c41889932e221244b349b37144e44dcd779377037a11a45179aab1462264c0ab808d251a3f8cb1782a10c6a48849299b373556289c0ac913735de4ddc2368a2f02ae488431a84691462264c8a0962f28a6102c85489071272740c18499f72f024664ad495ab1466143c2809039229a6d04db25253b89e494c48e936f2e663c04c89974aa4a7241c0269252acd359a4b7f95a121920894110932b059a74bc83791992e2e626c20595fb228614045195711b66e44dcd778a2f2dbe6aac9bb81a71daa28c4513808d2c5e3b84e2794532e2218d491d8907083e4ac4e2c8a32ae236cdcd558a2702b26bbc51793771dc2) (q (ReplayFast.packedGroup 6 0x3e1c7b79c2f293659ec806847f03ba4d6abe9ca310c5e28a4d8f939f2a9245d44168a2cb31b18bc3159b1f14524e7ccc697d2b14f28a4c539376b45f4514d1788333625648ed9b9aab011a6c7c1508a29273e28c4e179923037e055cdc053c5b63e28a49cf93c5366e28b48a2927d1e7628bc6b78dbf2dbe339cd559779194a2f9cb9d942529d2593cd2a982d197254946369b1f10624ef448e8bd32802605cb0695df1fee54c4dd58df92fba41dc04696992bee5abc8cc8e491332584436b891b122228a49cf932905426634bb19175045e730c82b9141317e4b64c27922130a228c471c959f20723164b429987370e6d54ced9a09283d613ed9b8a29228a28b493e9b1f10624ef4488939f2652246cb0686d72c225d8ce6198bf25b2613c6c19aab05425de479d8a2f011a5a64cc6822f1ade36fcb6f8ce7194a2f9cb9d942529d2593cd2a982d19725494636891d17a65004c0b95df1fee54c4dd58df92fba41dcafb91c91ba25e5c9b595832eba06fc7e297aaa78b4f1451855dfb66e266436b914524fa6c7c41893bd1236244448e8f3b145e5a64afb9aab2ef202349bb8a29273e4ca43f682a12bbe17e449a9a5928be5e5c9b59583264e56dcc5f998d23d608bcbae9141037e417c99d871922f55836d9b9aab228a31b465c9779194a49f45f394e92a4a5b7c673973b284a593cd2a9531145a3cec6b78dbf305a6c7c41893bd123a2f4ca009817375628bcb4c95f7011a37e41508a29273e289c62d8a3130a25834e0e9b55278a453cd658e392fba508cb3a914524fa6c7c41893bd12363cec5178a290fda37e4c5686f10c5e169ca899a091c923fb4d375675a2ea415c91099332ce969bed379cd6b6ab6cdc93e8be735565de4c168cb928026d5494b5145945245149bb98a714614516d9b9aab228a066c513922f255e28c28a2db37355648bc5179145263e5fa45185145b66e28a4cc6914530854c7ed8f8a29273e4c7a957ca2d145e244c4cf880b255e6c4a93edb3724fa6c7cd55977905423ec4517808d2d325b148a78a30ad336c7c514939f249a59445184fb19452629c518527da4fa28a4c538a30b6275fa4d8f9aab14526c4c7d89698a4fb4ddc93e848914626cdc9bb8a2f3556032cb9c927d1dca0a840469105145a5e5cd8f853f14525d94bb19151120a4bc4a24933110025be4d9b9377145e6aac06596df24fa5ce4cc68ee5054202348828a2d2f2e6c7c29f8a292eca5d8c8a8890525e214dc2969319057e4e04dd4804b024228cc82692db27625e3aa24ca2d132628c29c0d151270228c2978db3725e218fca245ba9a6ee6ea45195739b63e28a49cf9549146149f6d9b9aab26ee28bcb6f927d06b65ce4cc68a29273e748293ed377363e28a49cf927d23b65524518527d883a49f4d9b8a2f3556032c9bb82a1011a3b948828a2d2f2e28c482b96df35566c7c514939f229e5524a2197652ec645d451391510b1e267c99891992e8e28ca93edb37145e6aac065927d1dbe51849bb96df054202347729105145a5e5cb449b1723b241345199d3f22a664f28eddb372dbe6aac06582a1331a12348ed5461b66e4ddc517946130bd3b7ed9b9377145e5b7c76f82092e713b965189b3726ee28bcd5580cb2dbe339c7e2905f1dca35bc5169779011a36fcd8f8ca5054228a49cf914f2a924c64b4797652ec60b2c8a88edb1bf2501cbee9403366e6aac1658c6d14526c7c9cf95492eca5d8c8a896df0196453cb478ce71ade5de40468ca5305a32e480c9a4b3a666954a9295e73ab2316ccfe996b302e3fdc85a94592bb1500e6c1830328066b84cb29a552aea53a4da397972779500ed9b841d1b066aac06596df05426c7c8a79319059631b4514939f2a925d94bb19151059e339cbbc8ca519723fdcd659403342e5494ac599372d4664acdd181273789501ed9b93773556032cb6f9b1f229e5a3c1509319059628b4514939f2a925d94bb191511db6501c6fc955d34a628b4c609377145e6cdcd8f9aab229e5de4b6f944314524e7c93e848908fe5944c8a924d382d579ed9b9aab05965b7c67395e7363e5de46528cb9326e605c7fb9acb1262661494b925b17a65d9ccbf9b47246d501ed9b8a2f35565b7c6738d6f2ef23294a0390e118da47247e2905f1dd23b94516808d1b7e60b465c8a293a2a4064d259d3334aa5494b5299e132d664dccfe9d5918b57456d559779194a501c8709b1f1b067454dc793351ba26b84a01901eb1836cdcd559b1f229e3b6c6fc9377145e032cb6f82a126320b2c6368a29273e5524bb2976322a2339c7728d6f2ef202346df95e7194a60b465c8a2718b26304eac90e5341250fc498998524b62f4cbb39b4725296306d9b9377145e6aac06596df05426c7c8a793193182476cb9c848d090a645276ddb3726ee28bc06596df011a101429f8359082a3b6c97e83fea1cb6cdc65c9aab2ef232945138c5921ca67e4a9299371ade4a5ccbf922f2ebd7566d9b9aab01960a845149d591fea683cd4091170b2a04d4bcb9380b4a73ba47728e3934a65b84ba958c1b66e6aac9bb852d363e453c51782a12ef228a49cf8a33060a1284244847f2afa6304c8d8f7306920d2c7c8935eaf576cdcb6f8ce7355660b462c8cb937c264dcac59a171bb25eacbbc8ca521ca5094871964f34aa6594d70954b2fba751ccbf99d9287a) (ReplayFast.packedGroup 5 0x46141199cd92b5a0e54ac35051945a6cdc8a28a330a2656fc94690512dbe28ac1509aef26ee07fc98c9a631db228c4e179437218614b416382bb1fc658bc848847f30ce4f54187961b3aba601cb899534ab7f28c48a295bf0a2628caba3c35b05e65d1aadfd5bf245e493aadfd5bf145948be8a29b372dbe28aca1b81ff054248bc98c82391ef65824b858ed7035a40fa927d145366e5b7c51581ff146655f4c53977905420234119924f245e4934c1f91412bee4664e1b920cabef6cdc8a298a72dbe28ac0ff97790542023411995f7249e5d24be4983f22824934c8d933d206a4ef48b89145366e5b7c515943703fe4f948c89c78a7cb4f94516847f29624b028b8ca2722e2410cac78a2ca45f4514d9b8a332dbe28aca1b863501aa5fc4917558fb66e289cb6f8a2b0542563c488891b23124c2a960d2c12091493ebe4924eae936cdc8a28a2b2ef207fc150808d04664934c1f914101b25d24c21960b144e6e5cb5f522fb66e451451996df145650dcc53922f29ea12841879713257a60dc481841f126e64bc04f9d4ab14f20c45165145a28a629c5185145945a28c48a2998d1e7628bacc6db37331a6c7c514939f2a925d94bb191511e6a3e1cb4c9b3726724514d5597792e460a84d8f914f2d8a4f14cc692fb126e28a49cf95492eca5d8c8a893bd0952107cc199a2f08e212244c9957d368a555493e9c3d06b664cc910961b2eba662ae1edb3735560a84bbc9b1f229e5b14cc68f35278a70f4c87928739e94ce6d9b9aab278a4514d8f998d25f624dcbbc972305424ce48a0914f2d8a4664d1796df14524e7caa497652ec645449de891b1e6a24e420f81a71daa4eec06a89932afa5c5c81c9b8724fa6134c9999f1387a411a7c3cf872ca149f6d9b927d17ce60cc5e99075228a37e471c9a2f2dca32e4b9d90ed35565de465292dd2dbe339cd2a940f363e663497d89372f726eacbda8a29273e5524bb2976322a23cd49e28d832e9e3fdcbee8dbf083e5c8c150982d30a2289c62c8d6f21ce436c7df9a0914660c3ce189300adcb5b945e99833a28a2474cc69b1f14524e7caa4983323e245d2b72db37228a5b7c6739aab2ef2329465c927d17ce4b74d2a96e51b066f848b48f3b1b7d6f86d9b998d228a6c7cd558a29273e6f8462c8c5b2c2263348a7954936265d8c8ba8a2f22a26e3482b8f3532455b968a2998d363e24dc97d5be1b66e5b7c673927d17ce6aacbbc8ca5305a32e4df096e4b31b6cdc9e28a31314e45143178a29363e5b7c31a9aab054266349dd939f2a9245d45168a33094618acc8c97e9145e5de430c97012fa64ef4cc5924d15b65da4783975d2bee))) (q (ReplayFast.packedGroup 2 0x4124483974728a64134b9991951dfe3c02bbcdb37228a5de40ff82a104ba3cfcc1f8f4708a13c0678097bca0a328c4d9b91452b7e3f8c946909120a228cc51696df145650dcd7793772fe2144c0ff82a12632698cb179779011a55f4b7c899330ce4f6c9ea980b245653d4b89830f21023c4c11c82432092) (q (ReplayFast.packedGroup 1 0x28ac82880d52b7e6bbc9bb9437054228c4abe8fe3251a424406c863534c60234c5396f9132628cca7a93db0a265fc41878f5b319e5de4840841f230a) (ReplayFast.packedGroup 0 0x6cdc5179aef14625fa4abe92b8b66f28b4d9b91452dbe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400084008000000000080008000000000000010008090000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400084008000000000080008000000000000010008090000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400084008000000000080008000000000000010008090000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 76, 79, 87, 100, 159, 175, 219, 230, 235, 250] 0x400084008000000000080008000000000000010008090000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)

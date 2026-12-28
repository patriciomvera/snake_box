import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xd85a9248)) (leaf 0x2f43e83f07c0f61a82d03a)) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x13de74282)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x10a60d264)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x188f0a2ac)) (leaf 0x7e0ec1782b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xf05d9256)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x15eeb6294)) (leaf 0x1ea3cc72875))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x122e3e272)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d21a433849) (leaf 0xb956b236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xe3dc024e)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xaa12422843) (leaf 0x14ce92522)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x114621440)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1be36c4f89b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xfedf625e)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x16fed829e)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x132e5e27c)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x120890))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 11 4 (by decide))⟩,(low h 61 [62, 63, 53, 45, 29, 125] (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 40 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 25 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 18 3 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 32 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 14 6 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 44 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 28 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 22 4 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 37 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x12689c)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x145e84506)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1348b8)) (leaf 0x16e2d459893)) (.fork (leaf 0xf21642a849) (leaf 0xee1cc2b853)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xf85e925a)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1656c3584)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x12a64d276)) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x11e88c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1298a2)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1488e0)) (leaf 0x1d632c5586b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x11ae2e26e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe619c31843) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x103e00260)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x153876)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x137e6827e)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1cc2b837) (leaf 0xd159b244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 42 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 20 5 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 34 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 30 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 23 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 38 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xdbdb035e)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x14267d4f8)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x10ce12422)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x2b7)) (leaf 0xba15426845)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xf45e1258)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x161ebc576)) (leaf 0x1ee39c5b877))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x126645274)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21b43584d) (leaf 0x11d80a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xe65c5388)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x150e9a28c)) (leaf 0x1f23a472869))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x11762726c)) (leaf 0x1822e45a899)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ba36c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1308b0)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xb615429813) (leaf 0x176ee62a2)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x134e624c2)) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d42a835) (leaf 0xcd593242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 12 4 (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 41 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 26 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(start h 3 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 19 4 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 50 6 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 33 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 15 4 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 45 7 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 29 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 37 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xe0dba24c)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x10413f) (leaf 0x14968b288)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x111e1c268)) (leaf 0x1762dc59833)) (.fork (leaf 0xc21742d81d) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xfbdf025c)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x14e86c)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x13d84a)) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61d439833) (leaf 0x11f88e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xecdd2254)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xd216424809) (leaf 0x15aeae292)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x11ee36270)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x106e06262)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x15587a)) (leaf 0x13e26c0f81b))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x13ae6e280)) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1ec3983b) (leaf 0xd4da2246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 13 7 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 43 6 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 27 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 21 5 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 17 3 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 48 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 31 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 24 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 39 5 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x12581a)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1428d4)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x133836)) (leaf 0x17a2c4568ab)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x18c7112ae)) (leaf 0xea1cc1a833)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xf25dd256)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x160eba296)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x124e42274)) (leaf 0x1c634c61883)) (.fork (leaf 0x1d61ec3686b) (leaf 0xbc5712e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x128820)) (leaf 0x11018f)) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1468dc)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x115623444)) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2b81f) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xffdf825e)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x172ede2a0)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x133e604be)) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1d439855) (leaf 0xcb58f240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 12 0 (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [25, 26, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 18 7 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 50 4 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 33 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 28 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 22 6 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 37 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xdfdb824c)) (leaf 0x13623445883)) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1448d8)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x110e1a268)) (leaf 0x1762d459833)) (.fork (leaf 0x1b61ec2d853) (leaf 0xf61cc35863)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x12e8ac)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1686c929a)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x12c651278)) (leaf 0x1d636c658c3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xc3d802fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xeadce252)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xb212422809) (leaf 0x157ea8290)) (leaf 0x1da3ac728ad))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x138840)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe61ac31823) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x105603262)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x154878)) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x140850)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021e42c839) (leaf 0xd2d9e33a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 13 5 (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 27 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 52 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 35 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 16 6 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 47 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 24 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xdcdb2362)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x144e82286)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x10de14426)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2bf)) (leaf 0xda1ac2684b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x12d82a)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x14c8e8)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x128649276)) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xc05792f0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xe75c738c)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xce15c23843) (leaf 0x15369f28e)) (leaf 0x1de3ac6586b))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x118e2a26c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x10218428821) (leaf 0x1da3ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x102dfe260)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x152874)) (leaf 0xbe13c0f80f))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x136e6627e)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xcf597242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 12 6 (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 42 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 26 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(start h 7 (by decide))⟩,(cycle h [37, 38, 53, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 51 1 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 34 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 15 6 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 46 5 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 29 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 23 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 38 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xe2dbe24e)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xc611421803) (leaf 0x14be9028a)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x11361f26a)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21742a84d) (leaf 0x14227c4e89b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xfcdf23e2)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x16ced229c)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x13065927a)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xc758730c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xee5d53a8)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x15deb4294)) (leaf 0x1de3ac7386f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1398c2)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x10960b264)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x185703604)) (leaf 0x15a29416825))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x13be70280)) (leaf 0x1b634c6585b)) (.fork (leaf 0xf61cc3585b) (leaf 0xd65a5348))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 14 4 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 44 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 28 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 21 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 53 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 36 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 17 6 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 49 5 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 25 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 39 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xd95ab248)) (leaf 0x104a07)) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x13ee76282)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x10ae0e264)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1578fe)) (leaf 0x720dc1a833)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xf15db256)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x14b866)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x13a844)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xf61bc3686b) (leaf 0xba56d236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xe45c124e)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x14d693524)) (leaf 0x1e63ac718a3))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x114e22442)) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d84f) (leaf 0x17a2ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xff5f725e)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x150870)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x13365f4bc)) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21d439855) (leaf 0xca58d240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 11 6 (by decide))⟩,(conC h 1 (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 40 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 25 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 18 5 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 14 7 (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 44 7 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 28 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 22 5 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 37 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xdf5b724c)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x146685508)) (leaf 0x1fe37c6789f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x110619268)) (leaf 0x1762d459893)) (.fork (leaf 0xf617c2d81b) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xf95eb25a)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x165ec4586)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x13c8c8)) (leaf 0x1b633c6588b)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc357f23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xe9dcc252)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xd212423809) (leaf 0x156ea6290)) (leaf 0x1fa3b4758e5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11be3026e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1c61cc33863) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x131832)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17def42a6)) (leaf 0x7e0dc0f817))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x13866927e)) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0xd1d9c336))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 13 4 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 42 7 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 27 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 20 7 (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 16 4 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 47 5 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 30 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 38 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xdc5b1360)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x142e7e4fa)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x10d613424)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x2bb)) (leaf 0xde19c27847)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xf55e3258)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1626bd578)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x13b846)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac2682d) (leaf 0xbf57723a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xe6dc638a)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1478de)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x117e2826c)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1be36c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1025fd260)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe615429813) (leaf 0x1776e72a2)) (leaf 0xda1341680d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x13f8ce)) (leaf 0x1ae35469893)) (.fork (leaf 0xf21dc39867) (leaf 0xce595242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 12 5 (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 41 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 26 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(start h 5 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 19 6 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 50 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 15 5 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 29 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(inc h 23 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x12781e)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0x9611421803) (leaf 0x149e8c516)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x13583a)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xba16c2a81d) (leaf 0x17e2dc4f897)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xfc5f13e0)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x16bed029c)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x12f65727a)) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61cc31833) (leaf 0xc6d8623e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xeddd4254)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x14a864)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x11fe38270)) (leaf 0x17a2d45689d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1328b4)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x184f022aa)) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x13b66f280)) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1ec3985b) (leaf 0xd5da4246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 43 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 21 6 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 53 5 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 36 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 17 5 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 31 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 39 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xdb5af24a)) (leaf 0x1021fc3d83f)) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x141e7c284)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x10c611266)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2b3)) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x12c8a8)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1616bb574)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x125643484)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61ec3582b) (leaf 0xbd5732e4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xe5dc4250)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xce12423843) (leaf 0x14fe9828c)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1368bc)) (leaf 0x1722dc4c839)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1de39c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1005f93f0)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x173ee02a0)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1346614c0)) (leaf 0x1a233c66851)) (.fork (leaf 0xea1cc2a835) (leaf 0x121812))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 12 3 (by decide))⟩,(up h 63 [64, 61, 31] (by decide))⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 41 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 26 3 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(start h 1 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 50 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 33 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 15 3 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 45 5 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 22 7 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 37 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xe05b924c)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x148e8a288)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x11161b268)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xfb5ef25c)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1696cb29a)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x12d653278)) (leaf 0x1d636c6584b)) (.fork (leaf 0xf61dc3a873) (leaf 0xc4d82302))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x12a824)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xb214424809) (leaf 0x159eac292)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11de34270)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce19c23827) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x105e04406)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1816fb2a8)) (leaf 0x4207c0e81b))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x13a66d280)) (leaf 0x1ae34c63857)) (.fork (leaf 0xfa1ec3986b) (leaf 0x123896))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 13 6 (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 43 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 27 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 21 4 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 35 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 48 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 31 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 24 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 39 4 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xdd5b3364)) (leaf 0x13224444809)) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x145683504)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x10e615428)) (leaf 0x1622b448831)) (.fork (leaf 0xf21642b849) (leaf 0xb215c2a853)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xf75e725a)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x164ec2582)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12964b276)) (leaf 0x1b63346588b)) (.fork (leaf 0xde1ac3384f) (leaf 0xc157b2f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0xe7dc838e)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1546a128e)) (leaf 0x1d638c6586b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1378be)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe61ac33863) (leaf 0x1de3ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1035ff260)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x17a6ed2a4)) (leaf 0x7a0d40e815))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x13766727e)) (leaf 0x1b635469853)) (.fork (leaf 0xee1cc33857) (leaf 0x122894))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 12 7 (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 42 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 26 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 20 3 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 51 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 34 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(prev h 15 7 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 46 7 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 23 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 38 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xe35bf24e)) (leaf 0x10f18d)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14c691520)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x113e2043e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ba36c4e89b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x12f8ae)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xe214427811) (leaf 0x14f8ee)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13165b27a)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xc8589310))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x12b826)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xd613425843) (leaf 0x15e6b5294)) (leaf 0x1fe3bc738cf))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x121e3c272)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21a433829) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x109e0c264)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1568fc)) (leaf 0xde19c17827))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x141852)) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc2d83b) (leaf 0x124898))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 14 5 (by decide))⟩,(bitC h 5 1 1 (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 44 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 28 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 54 1 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 36 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 49 6 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 32 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 25 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xd8daa248)) (leaf 0x10317b)) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13e675282)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x10a60d418)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x15787e)) (leaf 0x1622b41882d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xf0dda256)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x15eeb656a)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x12363f272)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1d21a433829) (leaf 0xb9d6c236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xe3dc037e)) (leaf 0x13e23c4580f)) (.fork (.fork (leaf 0xaa13422843) (leaf 0x14d69328a)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x114e2226a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xfa1742681d) (leaf 0x1ee39c5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xfedf63ea)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1706d929e)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13365f27c)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xc9d8c240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 60 0 1 (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 40 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 25 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 18 4 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 49 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 32 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 14 6 (by decide))⟩,(up h 71 [69, 79, 7] (by decide))⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 44 7 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 28 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 22 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 37 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xdedb624c)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x146685286)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x10fe18268)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xf61cc2d853)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xf8dea25a)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x165ec4298)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x13c848)) (leaf 0x1d636c678cb)) (.fork (leaf 0xde19c2782f) (leaf 0xc2d7e23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xe95cb252)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xb212423809) (leaf 0x1566a5290)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11b62f26e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe619c31823) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x103e003fe)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1538f6)) (leaf 0xea1541a815))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x137e684ce)) (leaf 0x1b635c69893)) (.fork (leaf 0xee19c2b837) (leaf 0xd1d9c244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 13 3 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 42 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 27 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 20 6 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 16 3 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 47 4 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 30 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 23 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 38 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xdc5b124a)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0x820f41681d) (leaf 0x142e7e284)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x10d613266)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x2b9)) (leaf 0xbe15c27847)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xf4de2258)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1626bd296)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x126e46274)) (leaf 0x1ce33c63847)) (.fork (leaf 0xfa1b43584d) (leaf 0x11d88a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xe6dc6250)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0xce15c24847) (leaf 0x14785e)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x11762744c)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ba36c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x101dfc260)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xe615429843) (leaf 0x176ee65ca)) (leaf 0x13a2340e80d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13f84e)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xcdd94242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 12 5 (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 41 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 26 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(start h 4 (by decide))⟩,(cycle h [35, 39, 43, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 19 5 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 50 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 33 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 15 5 (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 29 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 23 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xe0dba372)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x8e11421803) (leaf 0x149e8c288)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x111e1c436)) (leaf 0x1e62dc59893)) (.fork (leaf 0xba16c2a84d) (leaf 0x1be33c4f88f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xfbdf03de)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x14e8ec)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x13d8ca)) (leaf 0x19e32c4784f)) (.fork (leaf 0xf61dc39833) (leaf 0xc658523e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xed5d3254)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x15b6af292)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x11f637270)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x107607262)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1558fa)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x13ae6e4da)) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1ec3986b) (leaf 0xd55a3246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 13 7 (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 43 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 27 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 21 5 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 17 4 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 48 7 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 31 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 24 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 39 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x12589a)) (leaf 0x1021fc3d86f)) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x14167b284)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1338b6)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x18ff1862e)) (leaf 0xf61cc1d833)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x12c828)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1616bb296)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x125643274)) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0xbcd722e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1288a0)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xae12423843) (leaf 0x14f69728c)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x13683c)) (leaf 0x1722dc54839)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1be35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xffdf83ee)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xae15429813) (leaf 0x1736df2a0)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x13466127c)) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1d439835) (leaf 0xcbd9031e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 63 [64, 61, 55] (by decide))⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 41 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 33 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 45 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 22 6 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 37 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xdfdb836e)) (leaf 0x15623445883)) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x148689288)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x110e1a432)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xfadee25c)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x168eca29a)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x12ce52278)) (leaf 0x1d636c6588b)) (.fork (leaf 0x1021c434851) (leaf 0xc4581300))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xeb5cf252)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xd212422809) (leaf 0x149862)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1388c0)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xde19c31847) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x105e04262)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1548f8)) (leaf 0xee15c1b817))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1408d0)) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x123816))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 13 5 (by decide))⟩,(up h 69 [70, 65, 85] (by decide))⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 43 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 27 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 21 3 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 35 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 16 7 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 24 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xdd5b324a)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x145683286)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x10e615266)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x63e)) (leaf 0x1a233c2884f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x12d8aa)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x164ec2298)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x128e4a276)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1da1b42682d) (leaf 0xc0d7a2f2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0xe7dc8250)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xce15c27847) (leaf 0x153ea028e)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x13783e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ea3cc728e3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x102dfe3fa)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1528f4)) (leaf 0xde13c1780f))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x136e664ca)) (leaf 0x1b635469893)) (.fork (leaf 0xfe1dc39857) (leaf 0x122814))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 12 7 (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 42 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 26 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(finish h)⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 51 5 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 34 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 15 7 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 46 6 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(prev h 23 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 38 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xe2dbe37a)) (leaf 0x3183305609011a2284200c)) (.fork (.fork (leaf 0xa611c21803) (leaf 0x14c69128a)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x113e2026a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21742681d) (leaf 0x17a2ec4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x12f82e)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xc214427811) (leaf 0x14f86e)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x130e5a27a)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xc7d8830e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xeedd63aa)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xb613425843) (leaf 0x15deb4566)) (leaf 0x1fe3bc758cf))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x12163b272)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x10960b414)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x15687c)) (leaf 0x7e0dc17827))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x13be704de)) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61cc3583b) (leaf 0x124818))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 14 4 (by decide))⟩,(low h 70 [69, 72, 66, 86, 102, 6] (by decide))⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 44 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 28 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 54 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 36 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 17 7 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 49 5 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 32 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 25 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 39 7 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xd9dac248)) (leaf 0x1021f43d86d)) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13f677282)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x10ae0e41a)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x18bf102ae)) (leaf 0x7a0ec1a833)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xf1ddc256)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x14b8e6)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13a8c4)) (leaf 0x1a632c61883)) (.fork (leaf 0xf61b43582b) (leaf 0xbbd702de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xe45c1380)) (leaf 0x31c3385709011e2284300e)) (.fork (.fork (leaf 0x18a15426845) (leaf 0x14685c)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x11562326a)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0x17a2ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xff5f73ec)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xae15429843) (leaf 0x1508f0)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x133e6027c)) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d439835) (leaf 0xcad8e240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 11 7 (by decide))⟩,(up h 62 [61, 64, 54] (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 40 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 25 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [25, 26, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 18 6 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 14 7 (by decide))⟩,(low h 71 [72, 69, 67, 87, 103, 7] (by decide))⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 28 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 22 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 37 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0xdf5b736c)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x144858)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x110619430)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xee1cc33863)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x12e82c)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x14d86a)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x12be50278)) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc357f2fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xea5cd252)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xa212422809) (leaf 0x1576a7290)) (leaf 0x1da3ac728cd))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x11c63126e)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe61ac31843) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1318b2)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x17e6f52a6)) (leaf 0xbe15c0f817))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1386694d0)) (leaf 0x1e636c69893)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 13 4 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 27 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 35 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 16 5 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 47 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 30 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 38 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xdcdb224a)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1438d6)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x10de14266)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x2bd)) (leaf 0xa213c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xf5de4258)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x14c868)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x13b8c6)) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b42682d) (leaf 0xbfd782ee))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xe75c7250)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x152e9e28e)) (leaf 0x1de3ac7186b))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x11862926c)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1be17c2781f) (leaf 0x1d239c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1025fd3f8)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1776e75cc)) (leaf 0x7e0bc0f80f))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x13666527e)) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21dc39857) (leaf 0xced96242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 12 6 (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 26 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(start h 6 (by decide))⟩,(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 19 7 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 15 6 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 46 4 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(inc h 29 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(prev h 23 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 38 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xe25bd24e)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xa611421803) (leaf 0x14585a)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1358ba)) (leaf 0x1e62ec59893)) (.fork (leaf 0xba16c2681d) (leaf 0x1ee35c5b897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xfcdf225c)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x16c6d129c)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x12fe5827a)) (leaf 0x1de33c4784f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xc758723e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xee5d5254)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x15d6b3294)) (leaf 0x1de3ac738cf))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x139842)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x108e0a264)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1857032aa)) (leaf 0x7a0d416825))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x13b66f4dc)) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1ec3983b) (leaf 0xd5da4346))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 14 3 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 21 7 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 53 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 36 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 17 6 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 49 4 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 25 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 39 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xdbdb024a)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x14267d284)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x10ce12266)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x2b5)) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xf3de0258)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xda1742684b) (leaf 0x161ebc296)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x125e44274)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbdd742e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xe65c5250)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0xae13c24847) (leaf 0x15069928c)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x116e2626c)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0x1a233c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x130830)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1518f2)) (leaf 0x7a0b40e80d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x134e6227c)) (leaf 0x1a233c64851)) (.fork (leaf 0x1ea1d439835) (leaf 0x121892))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 12 4 (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 41 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 26 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(start h 2 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 19 3 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 33 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 15 4 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 45 6 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 29 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 37 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xe05b9370)) (leaf 0x19623c45883)) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x148e8a512)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x11161b434)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xfb5ef3dc)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1696cb594)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x12de54278)) (leaf 0x1ba3446688d)) (.fork (leaf 0xee1d439863) (leaf 0x11f80e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x12a8a4)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xd214424809) (leaf 0x15a6ad292)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11e635270)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x106605262)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x181efc2a8)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x13a66d4d8)) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1ec3985b) (leaf 0xd45a1246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 13 6 (by decide))⟩,(up h 69 [71, 65, 101] (by decide))⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(prev h 43 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 27 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(prev h 21 4 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 35 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 48 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 31 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 24 5 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 39 4 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x12681c)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x145e84286)) (leaf 0x1be36c4f85f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x134838)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xc21642a849) (leaf 0xea1cc2a853)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xf7de825a)) (leaf 0x1ba2f44e89b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1656c3298)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x129e4c276)) (leaf 0x1b633c658c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x11e80c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x129822)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x148860)) (leaf 0x1d638c5586b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x11a62d26e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619c31843) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1035ff3fc)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17aeee2a4)) (leaf 0xba1540e815))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1376674cc)) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xd0d9a244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 42 6 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 20 4 (by decide))⟩,(up h 78 [77, 94, 110] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 51 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 34 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 30 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 23 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 38 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xe35bf37c)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0x9a12422843) (leaf 0x14ce9228a)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11462126a)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xba1542681d) (leaf 0x17e2ec4f89b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xfe5f525e)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x16f6d729e)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13e8cc)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x120810))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x12b8a6)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x15e6b5568)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x12263d272)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21a433829) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x109e0c416)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1887092ac)) (leaf 0x620bc1682b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1418d2)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd7da8248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 14 5 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 44 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 28 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 22 3 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 49 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 32 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 25 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x331e24084b8998b059c3524cc388f6330630d85fe997f1aa42bb819103f932f62e385c90d7930a661486ae99771aa42bb8c9a997316442dc4cb78d5616ec3a785b8996b07fc3544cb383f61aa2658c5e517a932be15586aa995b2fc41f54cab89de1ab2654c6a9044e0812653c2050d51328e351857109fa328a652c3bb0d61328e35184370cd61452650c27904e62f4a64fc6a5021e0e7c6124c858506321264ec10f06dd326e0c282049933081438581fe992f0c541888bd6992b05843524c938a9e3232648c5bd0e9a1702647c63f0c822f52646c5cb0b8a2f62645c4bb0d4132261ef83b6990f0b841718bd2990b09f45e94c838d4e0f7c04181c89903037406f8bd698ff0f841db4c7d876e31ee16f82dd17a531e62df86aa98ef1a8419f8c7580d6031a639c6a1067e01dc0634c7185aa0b4c5e94c358ba630d2637c34f06ae174c3004c6d85620adc5eb4c6b96162c6a613cc27130531a6613898098cf309c4bf4c65984e25f2631cc2712f53026604889698c3302444a4c5f9812224a62ecc091121316e604888e97f32fe44444c5997f2221a62bcbf9110931565fc888298a72fe44404bf797ee21aa628cbf710d1313e5fb8866989b2fdc4324c4b97ee218a624cc1b10b5311e6028804988b30144014c43980a2002620cc050ffd30fe60887e29817302c3e94c3d98161f42606cc0d0f89300660687c2982b1ed460a8c010f4d30ee60a87a298731a7c2234c378d3610ea61ac6170bf530ce16d8bd298631aac1ce8c2f84b60a8a616cbdd08b6176c22a4c2b932a265c614c59304ba1aaa613c97717c225e2612c15d0d49308e33b86a500921aaa610c6430c8a2f5260fc7db00f21f725fec46b01161a9a5fbc85f17be21825fcc87d10fe301e352811102261a9c27a86ae980721b437c886e97ff226444d8bfb82821a92604c88b17ce223260cc84b1092207c3798820983b034c41a4c1b9836211441a8c0f1836304c6028845183a1fd44028817183630146088845183a211c416882f103e2084409880318321fca607c8090de2202a60ec8350fd61ba43f64c1b98363074602880718261fe460787e918161f646048bfb17fe300c6038bf917ee2c6458b876897ef2fdc3bb4bf997f21e12603cc070f1d300e601879c97ff2ffc3d64bfb97f61ef2604cc090f9530766028c131822302c606881b103a202c40287f50fee1fb43f287d30f8a30746008bfd0f4a1e9c3d08795176a1e4a60ec7b509861ec260dcc05182630444188833103e208460b8817100a1fdc60cc7e30fb61b843ee4c179042207c40486ef1015305660a879117b61e4a60acbfd0f2930163fd8be50ff9304e6088c0f0fcd30466088c13180a30045fe87b70f721ec43d287a70f421e545d98792982730343e34c1198161f52607cc0f181a30243e44c0f98161f5a606c7bf17c61f02605c7cd17ba1f3a604cbfb180a1eea5fdcbff17f61eaa5ffcc0317fe1e6a601cc0718061e32603cc0718122c5c58a876698132fdc3ba4c0797f21e0a602cbfb18021ea25fdcbff17f61e625ffcc0317fe1e2a601cc03180a2c545898764980b2fdc3b94c0397f21e02600cbfb17fa1e5a5fdcbff17f61e225ffcbff18022c4c588876298032fdc3b84bff97f21dfa5fecbfb0f0e2ff45ff8b0f161a1d7a5ffcbf70ed92ff65fc877a97f72fec5fe8b11161e1d825fecbf70edd2fee3be8bf98d3a1de25fbc6990ed52fd6004873100152fce004872f00152fc6004872d00152fbe004872b00152fb6004872500152fae004870f00152fa600286cd000d2f9e00286cb000d2f9600286c9000d2f8e00286c7000d2f8600086c500052f7e00086c300052f7600086c100052f6e00086bf00052f6634f869b0d712f5e34e86990d6d2f5634d869f0d692f4e34c869d0d652f462c48002979f161c0014bcd89d6000a5e5c471000d2f262378006978f11b40034bc588a6000a5e1c451000d2f062278006977f11340034bbd8896001a5ddc42f00052ee62168002976f10ac0014bb58852000a5d9c42700052ec6003842500092ebe003842300092eb6003842100092eae003841f00092ea6003841d00092e9e001841b00012e96001841900012e8e001841700012e86001841500012e7e001841300012e76001841100012e6e20680089733102c0044b97880e00225cac3e900112e4e1d5800897230d640044b8f84e200125c6c26f00092e2e1368004971309ac0024b8784d200125c2c26700092e0e13280049703098c0024b7f84c200125bec23b00012dee11c800096f308dc0004b77846a00025bac23300012dce093800496e304940024b6f824600125b6c12100092dae08f800496d304740024b67823600125b2c11900092d8e08b800496c304540024b5f81f200025aec09f00092d6e04e800496b3026c0024b57813200125aac09700092d4e04a800496a3024c0024b4f812200125a6c08f00092d2e04680049693018c0004b4780c200025a2c05f00012d0e02e80009683016c0004b3f80ae001259ec05500092cee0298004967301440024b37809e001259ac04d00092cce0028023000d2cc60028021000d2cbe002801f000d2cb6002801d000d2cae002801b000d2ca60028019000d2c9e000801700052c96000801500052c8e000801300052c86000801100052c7e000800f00052c76000800d0005) (ReplayFast.packedGroup 6 0x180a67ac6a919ea1c041004e1f8d46053437b814e9c3b1ac41df87230775386e35883c10e160eea70ccbe50141385e1df86b09c2b0edc3584e1387821ac2708c36f0d5d383e29e86a69c1b14ec3534e0b8c921aba704cbe90b29381e2dc86aa97e72fcc2044e0581961a82701c4b90d4138062af86a89bff156c3544dfd97ca11ca6fdcbe10479324664886aa9bf3170c3554df78b821aaa6fac5bd0d5537ce5ef80fa97db2fb41ad4df197ba01926f7c0c50d4137b606786a09bd7031c3504de981921a826f3c0cd0d4137965ed80249bc7058c3524de186e21aba6efc3790d5d37761bb86ae9bb70dd43574be797ce04a26ecc15f0d49375e0a986a29bab05343514dd397c601626e8c1490d45373e0a886a29b9b07343534dcb839e1a9a6e4c1cb0d4d371e0e886a69b8b0a943554dc38a261a8a6e0c5170d4536fe28a86a29b7b2fcc34a4dbb855a1aaa6dcc2a30d552fd65fa86969b6f15843544db58cfe1ac26d9c3b90d6136c610086a89b5b2f7422a4daf8ac61aa2607c55d0d5135b62ac86a89b2b2fd42074c4f989e365442988551096212460c8d6d1b2a214c42484e1109535b635080e5106a20e44128d6d1817202424b880a9b2b36546058835181e302c41a8daf1b2a36b46b68827101a31046aa8c1f187a30046b48c3b0f3e1b4c3d04daf981620d46ca86a1104220946d68d6c981f207c4128c0f1ad936b640480ab101536ae0c28223040d36a60a586a29b4f0a1c1468bd29b4b1abc1f186af021e34e26d1c6a10ad6117c6454da18d4a04ec0858c249b3f17ec3a886009b3b0b1464b82f69b3717cc2fa86bc9b331aac15182a7049e2cf45eb4d699ad21eca605cc0b107934d669a8ade9b2f34d456e4d95981620fa60fcc1f0fbd35566aa87ee967f00cc59f82989b271a9c044822b1ab9364655d86791579363e4f482b913d536365ee82d11aa5362e48f85491241362614b8b850531361e4ae8c0512b53616496892f123e2484489870d1215360e4f485cd13d5360629c86a69aff1a8406386ed018935f624985589af7096c1bc4d79821e0dda6bbc29f0da20a6a6bac6a707c602046ae4d73817e0ff41034d7182ca1a92644cc890d6135be35080cf0da2032a60ac3e31ab9312635481370412080a60ec3a102620e3a60bc4f90a022f52602c5830d5208942c286a6982706940d18bd2982311a42674cdd99ba1ac260dc2a90d553116281850517a9311e1b986ae9a730e8c69c4bf797b610c2655c10319561a8a5fcc5db0bae2f52604c313061e1aea601c5ff0ea617ea6b5cd6b180630245fc8c5110f62fdc6238c45183630446098c0510b6212442e8809182e30744058809109621243ed87dd018612743504c1d8fc61fdc60e880b109612fc3f64c1d900a1fcc4018819105a30744204c45988a204c6248c191051311e6248c19188e20b44218c1b10b9300e5ff88a49ad722e445b8d6b114e300c4544d6b98a221dc62c8c61181b2ffc4514c5198a2303460588431ad6311c4174c0d90b2302c41e883510ae212c37a8848981735ac4158829182e35b6621880e9ad7310c62288149887310c6b58d6d181630346b48c149adb307c3f04d6b9aaa1fc26b4cd690f5e11143d84d698d561a943d8804b0f5d2fae4b48beb12d5359e4d18be9134935964d885ad1365358e5298cdf14a935866b086ad156219c45594d618d462ac41cd8ab29a6b1ab456d8d3515b130fe57d8bf315f9357e5818bf51609311e6228819188e355460987f4988b31146af8c1f187d357e6aa87f297ff22645ff86a90a0e226a615c99718561abc12f89949abb07243534d5b99622f542cf85fa9ab3041c0b581649aaf1a940b7803d192935563f58bfd0fd9354e036806496c71a940ae8b6302c135465ec8be517ad353e12a82870479353623b84330861352e6a48551197935262a985551919351e16182bf17ad350635383e31a8235163538d191a8702045eb4d418d4e042468d4c3385ae30ca69fc1d30d4d34f61de86b09a770c0c5c083089a73096c1b74d378c6618d45ea4bfb97f613fc3544d358d020f3c3584d3389a62f1c698c4df17b134be6408031019134b62b982170d4534ae35181311a531a8c080816b02a1349e0ec8101038d34966408bd700620342691c5a10b4e2f52690c0ad01622f4a68fc6ab19be0ab25e3c4d3178e133a68ecc6d0531346e0ec81d09a3307240e78b651a2f076c5eb4d1580ea031a689ca970c962a62688c1c10dba071264cc6a9044e04b464c4d0f86f21bf41b94cd187c23342658c5e7196134362cc8bd49a172b841f38ae29a1312042f385fc9a0f1aa42be852f0abd34162b8855a9a071bec0b14d018c7618e45ea4cff854e1aaa67ec8d511d533ee48f81df124133e630d860499ef1ccc26c4cf583fa1aa2679c6a5198a1bf464a4cf187460aa25f7cac517de2b1a677ca27062e28a265dc5710d52088465d4cbf8ae232fa676c2c9077533ae16483bc99d3281c5094ce794be2fb45304ce195ca3382672c71f077d338e29f86a697e32fc45774ce197e22bb266fc62706aa1aaa66ec3c10e120eda659c6a903fe1c1c6594cdb88ea115266cc3cd03120ef266bc3cd0779335634386bc99a7121c3004cd183120f0a5f8cae917e22baa666c61308f6187c6664ccf8c26330a666c59b0bfd332e24f84a909a93326267873909a1)) (q (ReplayFast.packedGroup 6 0x3bbe35385431ddd3c8e64080da9e43212c4248f1f81da3c760798bd69e37151c35e4f19943e28c278bc0671be13c564c28247130d3c4e33486ac9e23011c75a4f0f9cde29c47858a7d151e2a7a786cabb074a2af2785ce771ad22fc47208c6119c2313a784c6a9041a3262783c54517b13c1647e89129e07115c6d64f018d62064477fc3cd1b653bf62328dac9df71a9c1f1810f1b253b0e76186a69df338541f086a69def02bc0598bd29deb0e5401a82969de7373437d8dca9de302bc0598e9c9ddf13c47074eed8cf62fd2775c19d1d7d3ba63518d891d2e3752773c0f701ea1aea772c6b107c23362771cd6d0e8a3802770cd2d0412380276fc6a703b2041469f4edd97fa02242674edb8442081a76cc4fb09ee2f5276bc43517ed3b560148d149da7191c3588ed186ca18f43574ecf8c6218a466e83dd0d5d37ce07f810d1be53b3635080af1d553b2e35381db010237325e4cbc9179613526fccbd9191a163c6fc4ec98c5a18bc5ea4ec78ad23b1627e85649b5f04fc09886a30ad22fec6d74ec388c21514760cce30e86383275fc0b51d293af60ba817b192d3aee351816f0066387a69fc6a71b8e1bac69f4d038d4a340c64a4d158d42085468a4eb9843e08b435d4eb7848637ea75ac029016604bc6f24eb384b237ea66cccd90d613ac66ff8565033a3abe2be86a69d5b06840cf8bd29d571a8410a80691bd53aa660282211ad93a9e2bd85671c013a960b5816f192d3a8e09681331ad93a86106821d1c013a7e0858df29d3b0d8c1b08bd29d37374437f8da89d33375c74bc16b02de2f5a74ac221041a04b41034d0f9a1e1aba749c02b02863792748c48b1b593a3e30786090c1a1a841ca803505313a366778a309d171a846f686df1bd13a2635080ed00e23812743ca7715193a1653b8a88983f29b45258c1e9d0728ac51c4e819416287273fca0b143139f64f68a009acb35944ec4e7b938627626b3c9c313bd2fae5f58d669cf3249449d4e43924a250271bce35121d38fe47c890e98cb23e448a4c4b989623aa5ffcbff118d318e45688c698bf2ffc4604e3d915a23026c3cc2b1b0e27ba615cd651856276a6b2cd651c7a317c631898c9acb35944e24e3d9c7a319471f89529c7b38ec71e893c9c7738e471d89269c7338d471c89109c6b38d471b88fa9c6b312c71a88ec9897314c62588d698a72ffc62988c297ff316c5ff88ae9a5f2cb459586a1015234ba69acb1f163a2f6c0228ca1004930fe5ee80ad00d6066c0324d518586173c2e882bf1aa135863498448988710141184c5198a2310a6aacc51107235546b0885098b7314462d8c3f1075358e6b18d3497df2fbc7214e779ac6390a73aca95154939ce5498aa49ce32a545514e6f95262a8a736ca73150539ae5398a809cd3290c6004e67944a28d2732ca231469398e5128a329cc3288c5194e5f940e285272ec9e513f1396e4f389f89cb327944fd4e5793ce27ea72acc4d139d309e4a38c269ca725246134e51923a24c2727c91b1261393648e89329c9723cc4824d6b9ad6238a724cd6b11c1310e41c8c5a98a33144621881098a320344134c6b95e631aa627caf118d531665798af698c32bc457b4e479c8e232a606ce47119135ae7238d6b1199317662e88b09c8f391c6068c6118b2313c62888789c8f317445a4e4598ba22ca635caf518d52fc65738bf09a6b2b5c69a4e4395aa34d26cbcad31b2d39065688d9697df2abc5f74d63955a2fba6b4caab1ad130ee5548c3a980329446004c3d949e30f2673ca4d19ce358c52c4ce799ce29926c3c9d7185735944e04c4d9326313262ac99118a9315e4c78c569acf262c62f4d6598c635946b38989185626626b3cd67134d35966b289b4984f25646134c6992ae31a2633c95518cd2fae4a88c6498c738fc6318beb129e361c4af4beb97d625b271fc9391c7b248c71dc90d1c7323dc71bc8e91c6b234c625c8bf18a72ffc4554c5b909e35525ffcd6117fe316c6298871109a312a5ffcbff1139358641b8c3f901a208a620c7a11881357e3cf8c4098d731ac6af8c3f1601357e6af8b0898d731ac6b08c3f15fd35866af8b0697df2fbc5618d6115712fbe5f78acc9ad335a45608d61156d35a65f78aca987730ec55f8d61156930ee5f78ac8980330046b18a5c9803339c5344c3d987a358c52d4c3d99ce299a60fcc1f1ac6295a60fcce714c531366268c1f1856268260fcd67135d31366b289bc98ab31546268c2b133d31366b389ac98ab35944dd4c5798ae3154615899c98ab359c4d54c579aca26e262fcc5f18ae30ac4cd4c579ace26a262fcd65136d309e6138c5f1b0e259a62fcbeb12e931a66348c5f1b0e259262fcbeb12e5319e6338c5f1b0e258a62fcbeb12e131966328c5f1b0e258262fcbeb12dd317662e8c5f189e21d462b4c5d97fe22826aacd5518ba315462688729aab2ffc44f4c419882355460f8c3d180230ec6b44e33887200dc3504d1d828a051c5b78d1c9a9b305c6918bd50882353268ccd190d4d31f635883dd18f938c65ee806900c935ee35783dd1af5353e5f08d4e9c5f2f74051808300c938b65ed8d4c9a371a9c0828d1a9c572f7c09c810d01f5336e5ee8cda9c5330141174c9b8d52082c64d4d53816e2f7404282cb031e354a713cb5716960c1a712cb4d16b60c1a711c30b0dce0c1a710c5fd0e82) (q (ReplayFast.packedGroup 6 0x3de46708e411f2e35a26dec6831b7934b63548d2d207b303c3a48dfea077168c8144c1f93d21c6c4f54e839d06307a81cc5a9188934362ce8d0c9c2f1ac46d987211c2d40de30d84cea06b186c30686049b9f1a8c6eb86d51b9d40ce3548d6d0e7636da818d02117aa16a42fd4fbf9f7e12244058c51106a3e74053881f18b53efe3508821092e202c7df502f8902115c290901e9bcf379c3504b8b97162f5a816c6a71212362c48989289f271a8c21b8f92a0571a844108fbe9ab3356435250298c061cf42fd4c79990231e268bc1d91a2d409e3508035042a37ba812ce111706377276ac6a1066a1a840598ed4a0471ac41ef81891c3940862ef85e317a9407e2f184671b593d46169824304e63d4280ec493203936164978d851212244a80ec5e10c32367a80dc6ab18361c4c67f501988662fda7a3cf471e5e2f6280bc60d0bf9405649b81f91269404e351820d1ba9404614d87110531403e1c383851929403605180a517a52cfe6c48b3f17ad402e7db8a7ca013096c71150078ada19b46de500580ea3fe2801c24517ad400638882f09fff1abc1cf8e109ffb0e0432586ae9ff7126c24c8bd49ff30d0430482f09fd31aa424d8fe89fef18c43564ff59852388a7f9c3090e260c1a7f8c2f50dbe0bba7f4cba1173a3fa43544d818afa36027f7c3410bf93fb62b5845f1c0536a635183951b513fae7b68be317ad3fa62b48ed91bfd3f7e7ef86a49b5300d46d44fe7821a38427f2c6a71b8e1b946e64de38d4a378c36b8d709fc703fc10a81be9deb0cfc77a4f9f8d5230141158f9f1dc53f860188bd69c1319347044fdf807a3f761158c249fb715a42b78dd49fb3274c35589f113e6360c4df8e7a9dfb123477e4fd79bd62d4c6f44c7f8d62067463f4fd586a602241814d3189ba34c27e9cda916d237527e8c4d30e6a135a7e7c5971f9b184c2ff4b6b837e2dac0e14fcb81c2038c35d4fc9858e096475b4fc7971e2f5a7e2c6a309da19a46df4e8d8b463a327e1c04b088a1aaa7e0cc8f0d613efe6288c5b1eca20d271dc2950e320a7262ec3cd05d93a3630d8c41892617ea785c6a5020e05ac6f14d918d5a36445488e751f2e3c2a7bdcd911ef631044fb8a0513e23a32786cf0d117a1a9435188a91e6e317446288d89ac736446b14e699ef639a260fcc411ef6307a61dcd911875339e7bd8ce69c8b3c347224beb9e2a2faa62bcf1518ad3df67868f7d1c76250262acf1518a9395678a8e54981b3c346064fbd9e1a31725ffcf7d1e1a2ffa723cf0d1c8d30ae7868f151efa30aa6b2cf7d1e1a3c546b24e379e1a3df471b4e399e1a3df471c4d879efa3c3478a8d871401317e7be8f0d18bd3eee7be8f0d1c7624ea625cf0d1efa312a629cf0d1efa314a62dcf0d1efa316a628cf0d1efa314271acf0d1efa38d448a4e4b9c92392a73bcd911ced2fbe6c88bee9ad336446b44e6d988239b2735cc411cd530f67bd8c3c98033dec5228c009f7331045374fb7988229c27dac47f09062f527d9c6a90446326a7d8c139027a2f4a7d7c6a1066e2cea7d6c10f1b8d3eae67d892c9c0b337c30d86190d56096c1814c2984be30a26f3cde70d9e38127d4cb8717ad35464f48d5113d53e9e32f8dfe9f4b247c0f789209f470adc018829c9f4309ec1408bd29f3f14bc3534f9d909613844244f9b941233bc6aa4f998d4e0f8c0878dc89a0f1aa429786a91a0e15f43a285589f2f2a7c5508d13150e2a2a7cac6a308663e4e2ba8dbe9f232a5c7b68a989f1f1aa411180a71b613e367be8f0d117a312a7c5c2151bd53e2615982b50d753e1e30b86049f0b31b41288dba9f071a846f486dd1bcd34563508035067e34527c0c10f1ae135ae5f88e4119c23de267ac0b504160ff467a4f778c960e0c3574f7f99be186c6dc4e499e1a39247bf88bb1abe3ddc6b54f7f981a35aa6afcf37114d31067698a6a9e1b21b4655886e9b2336443578f0d0d493df67be8c411c66357a7bec6a31abe00e46204f7b94920d045234f7995f231aa7bbcc5d1c8d3dd624684631b5932d635480a7044e32d27b9c6a1016208340148dea9ee31abc12d839d1c213dbe09a8f5c9a7334e43574f6d8caa194c5ec4e25874a0e7c3314f098d52029c7844cf18d56096c6784e279c4e38946f64f6b97fa11a41834f6999be18641854f6784a60c447114f65909603944244f63866a0cba7b0c25b06960c2a7afc48d09222f527aec0291bc92ed65da8bb3099d2efe26a8bbf099d34ce5ec843f1a653d6e26e846109a93d66013803b1bc93d5e1cf838e9eab199c3564cdb88c6336a659c6a9027e089c6594f538d4a011c35283a3021e04f46124f5184ae37ea7a7c02d1bc93c5e03d8f169e9b139427186bc9e9738446ee825316e22f5a746ca031422287c7464f49919e06044684f47923e152c4904f45917a38f26aaca0d1833286c5164c5198a230646aa4f4380e23a5a7a0c037086e37aa79fc9f11e7b271c4ee4f3b919e146c4684f39952e195454c4b3b9c0a2cec6f54f37919e05cc4684f3597b62f4a623c6af188e1c546ee4f3394f22a2a798c8f511f93cbe48f854d12413cb60778bd69e5709647084f29874a1a92793c19903362f4a792c18d031e2f4a63cc07d1c3137d63558df50e9631e265ac6a9041a04b465a4f0f807a3762746ce671d1a39a451f8e6b187a3c3a78dc5411e35) (ReplayFast.packedGroup 6 0x174c30c906c9a17342c78a90bd1b213de66858f789e533ca46858f7aa1ff43fc6058f8c9cfb3ca473e4f7d981643fc7be4e5f9e52397a674cf2919d12ffe6058bfe9acb302c87f8d649c6f302c87f8e369c73302c87f8e3898bf302c62f4fbb981643fc7dd4c4b981643fc6254c539816314a628cc0b18a133f687f8cfc9c6b43fc6058e349c9743fc7254e49a1fe3924479890697e3342c5f84ce19a163382890cf291405447e87f88f0997b43fc4774c939e5228126b5c5a31ad533de67b84d49a97352c6498cbc9e0f150c783511d8c1a121c2fe511b805a34d288cc02d1bc935ae30684871f0d361e2438564985743fc7948c0b185639f483d8d8697df342c5f78d6aa22f33ec4844f6d83ea06247578d6c97cb3ff45f28f6ca22b1ac466e819518f5444e49588f51c7d3ffe1f18ffea223186c2d185fe9c87390c84e510f99be1864182510d97ae31b411f829ca2172dcc5eb51098afa147c7634b8b96b62cf45c54d9586a23652883cb7116da375a83dc9d3183e2752685cd0b20f61abc570869115c5342e68586a6a0f72b841f28ae29b0b24646c24ebd9d7a41ec604510583de07ac5eb510387fa37fa880c1330d4943fe47290fd11cd3eae353890b122e3eaa87ec1930d5214c40c586a6a1f7402c54750f98b3e16945ea4e799cf22faa719ce3300721a8a61fc087059630fa87bce7f1d0543d664b82c905ed43ce1118137041a029c1fd8206a1e3088435450e7890e439a6c9c3e11b2540ae35583a104ee36e262dcc0b18b640aa85fc8ff122642fa675c3e119d543be3048e2197f23882876cfb913c133661f082c9079a32943948cd8a1d7148c2928bd4a1d331b40f38f8898b73e7462d50e78ae2303a872c3fb0d513f2e7e58ee709a53f9e3578e9d04b63f9a715ce9d1c55438e12d83e31fa9351e4f48d4713d5438684e8929127d437e5b78bd698cf0b2463350dda09629e286dcf9b2095319e64b8f67061201fc5eb509da13a319a5f5d09d17d531a684e8c689ca742747294c27a13a309a615d09d1855359684e8d649b0f42746c350d9864e0ca4181503588f640d286bc47b0c26181286ac24b1bf5379605e80431bc93d0e17a82f1048a3d0a869c3c507924232868c6af04b635ec5b38e1097e70f245f950cf8d4200bc74550cd99be3da48648b8a968b2d145a38d5c96932d145a48302a197186460150c986162d4418150c786660b1419750c588f215ac2b24f77832e0b7c0428e309e6324b46c28d8b1e613ff67fe8f7717ad430e467851d11a143064f485d113d542fe67d8928a17b29d453c4feb9eee3faa85dc3cb17e5382e35787571c1542e630485970c0542de5f48bd89fd73ff47f550b580de0342859c6a70446372c5b28d5ca1632d9c6ef503f80de40fa7ffc6af021e3ffa857c1dd03ae1aea856d0770cee3272855c6ab1b761b6460d50a98d560e8c0248db8a14f1a8410586a101ba4142852c4991889428e85186ae986b168c61a50a387463272850c39b0d5a19a4351509f8c621ac284ec94d20ea252a723ce47117a2312794c9ff059a27f283bd0771e521aac33b86ae985b1204616509b89ce13a45ec509980ea08540df870503793fbe19a8feea12f11a45df4b8196fe2e041794b89971e2e241794ff98c120d047fc8b8705d931d63508bd31dee31d284ac24d1bf5424e35185691f89327635783df193935fe350833f006a35fa848c48b091e2f52847c6ab00920d3c6dc508d82e205b435d508b88b236b2844cbd71a2e01cc843cb5316ae414c70c50859152318c35188d911b63cdc45d8e3ca02f2fe480b4edb830a3b6a841c57d08f21352762c57d08f23b12840c4790ac941fe6118c249c5b2e84716507d8886110467f507b82ee05fc64b4c4d8bc218642fd4e2d982e38b2736c91f03d62482726c2f30dc60bd269cc57d1ad93b4635783dd1da234e2728ce511c9a247c490891712161c344844c57841606441034fb7906a302c6284c0198023eda735cc011cd5319e6338c56981b303446e4e479c8e237a7dbcfb71cd93c567db8a7e99cf339c5158a3c98ab315478a8c4d13a141e662a89cc9f7331544e54ce799ce3ee261eca41187941de1d486a4a0eb085c351821b0aee1a827a5cf4b0d5d37e66fc86aa9d6314a427e85691d6141ce5d28d3698f32cc463c4db18d52082c7928db09d9f3b4c76750718696337c8364f9f844e3e7a5bccb7916ea0b9c1854eeb87fa3baa77cc5270d6214a428f8ef89d4f3a9c3544e918a4a116c7484df3825637ca749c2831d2541be31486ac9af31abc1ef8d789ebb010c7ae4f5186c23d427e4c27d06be3f2277ec5e31df93dbe0588f6e9dc73b8c3544c639c8a318a836c60d08f6180282ec52120b941ae2d585a917a936d63448db4a0d302dc6f8506786ba1aba832ca3f1879418e0238de4a0c31ac42d58c20a0bf1a8c2198fc4a0bb116c80f505b869e0cba82cc0b701762f4a734ce691cd5415e4df89c69ebb02940978f5c9f873f0c35250558c1a1802829cb4b169e070a828c6a100de35ba827c5ab0b524102826ca2d20973ee451d8ce6a09315c481e50478c9e2a62822c8cf03062342779cef30d4d2d5e5ab8b5d03852d4e5a98b590385410e27e85710aca4106296852b17a940fe5988b2f1652345c63c4f9796622cbc7908f9d0d413de63568a7514f22a4473a8e7717e2)))) (q (q (ReplayFast.packedGroup 6 0x6e40d58ca4a3cb316c8ab8820a2eb0f1c8ba519d8d4e1a3c8ce51e389c203428b4c47922d12ed662286351a6e15f45da51e1988a45ea8efc035066e37a2760cec10d4d47765ab8bd69d871aac2cb86a70a3e3b0a8edc9f51925476673c8d8b2351474e8d48e3723a5475e6c189bea3ab316c6618820a3a7362c73c4f0782d6373a5f4cbe91e0d31ae5a08deaa2e31aac4ea8d8f22e12fc65f88c6aa3a3166c33151cf8ad6361a8e6cc132309324623184ce9bf331a47294ec38c3615f47618df899f3124c67c4df98d5632346fc843f1921472e0c89185814e46128e4c2c91e01416e054905aa38f41e44f051c5805e387a61eca2f187938be0d08e2ea3871cdc67151c1893234da668c3cd059233428dfc19119ad313e7e98bd698c331846274f298d5627546c78f2899af0b2466b51b787ba445463e502da05a450284dc84b213621225dac4690c422ed489c4eff9dfe1c9c8db51bd8e4e36ca5c8cb910d754616106812d230946ee6288e3ca37327d488f51ad85b246b2644cc87191146de1678cd6a36b316c85e8820a36700d419b8deaa363304c6b951af879a01d40e150c58a3e43128d6c3dd1c2942e630b90b8a2db23d447e8c6522d946ae5108a30a35323d471c8e79222e3eea8d3c1a119053bb63468eeca0470f3481151a58c32124c30051a387aa0f1c70e50e9a1d207947c44c838d4e08ac641508b88fe422a8d0ca9f1fd72a5c7f58a989cbf3d4463b8bd298ab3c547bc4f43867e3d0a7f3cb23163e3f9a7b6c49521fa3db2715c1a3164638aa762c5711d892e8e5ce8ba29ca7394c62a4c27984e315272ace531ca931666138e5497e32fc462c4c6197e23182649cc931cbd467e6498a10a23f324c5074c0d981a447a723ce47223d31a64a28c68997b236c65e4d9d866a3672866c619219934e669c86a8a307460c3545033a0661aa28c0d1810d5144ce27e91329afb35f43544ced99da1ac28b4d1690d51364e6c986a6a1e706748794fff9ffe1aba66cccd90d6133ae67586b09c5b2e747165073974241ca63ccb2f18f1455e8ab86a8a2ab176c8aa4f7b88ae3dea69ac0a51a693dde0518f7698733f0c61c517fa2fe444a85fd0bf2225446e09a911aa1330f3484c519d89e636028cdc0691c5d45f6425884922fa3c828ccc0b50afa38026c0c6a708d236026fdc2491bf544661409118a32f067c0d08fa097d704bc0958bd29f773eec5f55119825e44628cac51f0ac9464e6ae8b4f1b8d42764948e42a2ff45fc85f4f7d9efa42728c8c19d044635ca7f6cfed0d41463e1f08edea31b31ec1864bb997722f5281dc6172075462e67e8c649f1b183423d8f8ca31318a43564e0b8be217bc7054c19983230f28c3d18722c53c367868cbca10b421465e512193e644828c3c5051a6d455e23c857d22d144de1fe9136996b1264835517fa2fe24a2685cfa11e9d355651889dd20ca27c46008d551a1544ee12d913a9f6f3edc62d8cb5103d3326711830b1ed6337c664515386a6454a5d1cba322ad446e05d911aa30b089c10351838a3e34e2881c56b1f6a440a69cd0911a71460624391689d23118c748517f9b16242a8becbe9213535568908d5520952d0e5a18deaa2f7168c8b14d7d8afa35f28bccf15151d44de1a58275226d39f64df86ab13aa363c73e4d9193d227ac8608d90a2ef10fc7e8517587ae32928b9cfb718b63c2440f4fd991521a8c8aec6a5117a3cdc8ae4c1fa242307c7ec517193ba457a8b7c495016a35b28b6d11319f624a2605c6b107ba302a8b5c94318d13ff654b8ffd153145a628f856b1c01459e6229033a08215f4819516591b232f28b1c7590cc53ace7d08eb2a2c318c4358515385be454a676c3cd19d9455622d9154a2bf27c4890515d9c7a33f26cec0751b39456e0ca819717a53c5e0578f16a2b304046eb51578902405a8aac5211ee93ece35480a71f65454e0428302a2a314b466d4ce183821bdc0e14d9799fa23fa69dcef31a76345a71fccfd1c7d350e64b8d429a6311846984c3b9876365c670514f939227728a6c9f1224228328a5c6a3041204b46e7514987321aea8a3c6ab049e0ac46574f29942e245c798894318d23ee448989291cb6278449f89f5213a324c4e38e5f13ba3ca2889c8ff222544f68058acf2279451684e88ff127e444e484902d1226444a8a1ca1b2099350e1858309049e350a8a0c93f21393f1e18590c91f8d44fe40f86a1106a3e7471b513d951e2a7c6b48beea27743246364f3f9e7e44825f2ca9717ca2a62898c4930c3644c2749c043014a3a4a89cd09117aa352e2208bf69e5b03a47964d499a92352a6b0cd610879353e6a78bd29a6b00ac69a513785b20cdc05a832ea26b185c2d18602a17708641a190ba9b57029c1058daaa26743f40c88d6ca26318242cd8604a25f11947484e7d9cf639f2896c6a909fa149c6ff4d458c4211a426a4edf9dbe3512895c07f01ce0c6c70c5129a24e2f52762c52f1d89449e5ed8d4ca11714b484551258d5213f46ff4d33a1fa06746ff4f3f93aa1aac4df8d8f1e7d422e233908a97eb188c5fa4d6b8ba635aa7adcf5b1a65336e22c8cda9a632ebc5d68d3109b21ccc7ad5123923e44144904f8da0d618643024c0b85b2337277fc6b1059e3bfa81ac5a3206935966b28e7c9ef7148466d4d918b9e2f626a7cc7b1a9d39067208ce0a17b) (q (ReplayFast.packedGroup 6 0x2d4468c4d3f80e634fc67050038682325c80082f500e6400a8e2d1c517ad489e3528e9717ae041c6f14b6d9f86381a656ce8d0a061414658522196aa34fa6f3c0711bcd3ae662290c0a19b01ac6f34c7998f207840f186ba9f17121c24b8f8b0d4134ee10881c496cf2d9c7e350f5848a43d2911d2230d61487683a85690ad635fc3514fd587c23f5271dc7171b893b2635883dd1d3a386a8c6c6a1067e3f5a773cb5b169a0c22710d06b1c4142be5e98ca120c73ec48315001a0020bba69fcb5d200234fa618ce450d4a22f44628c30a3d323f47d589191e613f362cd8fcc9a7f2d745aa82ee9d3f05e43524d4fa0ea43f40f88dfe9daf2f547af8ed6a273348c89c51618696432612d90c8a2ff01ec5e94e3598b63914462916511fe38d48bf8f7c9fff1abc12c835f1ffd385e54f8bef9ad22fba82dc33520b548463528d71204a3a5a7ddc90b1f75442628f91091d461a8a6f8cb1d18e201b46f84f49919e23443528f492421368664b8ff0a01f05bc0208d029f471ac41fd8f009f1f1aa410581851f1d445e3508075042a35fa6dec60b1b793df662d8e45118a459471e8cfd22da23d471c8f7d222e390a8c7d0fd03223b8a912c4932329480e13b9202a4470f7c65250d79a1a435a60ac6a7021e305285cc5d3217146c611391b097db043c35351958afa4652668c49322113abe0238bd2a0db011c157504f8afa14bc8405203a406427c3564b858d4208548d95203a4061a845c2904f20d942ee04391faa4330ac490c504f8c521ab25c2ced317093f9e6748e60970b480c35086ad0c5213f424385711b4a2e14353857d0c1a3f9c2b2904f0bfd2e163578da5170a3b1435352038d5a480c85d8eaf0d4e06241f0849319a20fe41f9872917da186c60185a50b66165c9119225180a463c911872907e60fe485d8041056e3e8c6bb83410676403c300817b0bba17648ba86baa31f463c1588d77070e368402480470542385c5fe808722c2353c5ef810b1d3e3fdc5fc8d3f23d218040ee90af05f20d047734e17808e093c35383e10312357470b810b063246326d0c2b10d4e36941d08da10c5e3b245fc8bdd0c02353c1a08e3a97db334439483f307f23abc353849307c2062490183a123e62fb4602918f0562093c80d8d1f1b76011c60183471c2e021c17e8d4f0276042c74f8d3f1fee47a25f6c3a123e6334439483fb07e60fe475786a709260f840c492031dc62fb430c921d008e34ec09d810b1d3e3b2c07e8c6d219a2f5a90eccdf074247cc35383e1031242ec80d8f7f228e0ad4159921d231e3bcc75c808124420bec1e38c6d240232b42938b6d1a212fb61d091f30d4e124c1f081892176300c5f68fc31dba3bcc8fe8d17049e36ec1a390af0b36488a5f6c3a123e61a9c1f081892176406c15a82b3056248748c78ef31d720f1c91092010a6e14d48354ee79dce2fb2912c6a71dba3bcc0ee91fd215e3f2c1a3833b1f462fb418c8d169c2f1a9c0c490bb1de642bc2cd9222a19b093c68f4cd19da63342910c2ff05fa40aa668ceaf19a21a9a69dccdf0d4e0f840c48d4f18f6021c69d4eaf9d5e1ca491090cd1fcd4886249857d1d5e0fec77183f921d214ac8358c029d5f3abc1ae90cd0d5d3abe2498eaf0d5a48847f3862b079a385a910c57d24420fe41fd8493180643a4771852b20d5488e1c882b51aed488624992210d5a0b6476752218cba300a85dc3ed2175487e19b8c8720b547f615882b723f938ee0158e3aa1d315f48744bf58d162fd290ecd17057642ba90dce9702d13abe0c88eaea1d314b47714dc18ad213b46e051fda3fa43a290cc24f1b753e567ca8bd4a10f345c8438bd6a2c3135c39f84d0a407480c8b086aca10315c4840521780820af4157521584561a9a6dac6b10a5e36d2909d1f117a6011c64f521182f22f5a907c04119fd483607580f117ad482e0bb81750d7548265b681bca40f2f5c6368041055d48161158c9ea0bb126482e4d9f8c32124c6cf4daf8926147c2be8daea3e3050c8f84b7196ce2dc46f151fd83da07a45eb4f638d4e08ac8fd4df3832a37ca618cf451abe4592868c6af07ba4342823d047152d47d60cb8e30a4070b9490186a108f247d461883fb1d5e3d8c66c86a69ec7480c3508c3108f20fec2b8857d09fa303a836c3f90e520fec23c85711fce369483686a70bae176c2be8ed9181d30c68fa8c310d5e18a43564c3186ba0f7466e4b8586ba302a5bfcb7f170a306a843c06f210d480e9018b7b06d230c477b828905b20fe41a58f62a40730c41fc91f5240606448fe520389263abc8fe4c319da609dc6188fe70c521ab2618c4930cba300a7b8c6af07ba3dc27f3c61b19be0e843578fe7186148060c483e1194936561ed8d94a3ff3f0c02484cea3fb0bac1728db2a3f71a9c1ef810f1ab93eb635383df1f5947e62b490eb1bfd433631486ac9d5f43f40c48eaf1dc5463e8c786a69fcf1abc02380410c360f7412d8fe721a2347c63d90cc983b0e5460e50bb872642ea7a2cc631e8a32f2608c57d1821315e1fd80a718ad47de35783dd1fcd42ae5bf8b85215547d631886aca3e7010415b901aa3e304ec5e94c57827e089c62b51ef892644428f6cdff0e7e36da860c56b090e37fa72cc9d30d56397472c89e913d643044f085cf1f723d1c8f5c92918d13ace7598bd2a3d3069c0d88ca4a3cf) (ReplayFast.packedGroup 6 0x384296ccc5b1c794b5e35190fd220235f296ac6a908f24b1425b9110a5a7043c95052d1a1fa1c2c7004b1f963e2c9c8ad52cf81ba01fc06d4fdd8d4a043c7ee519da33a4082966cb33165a3682965ce2717ad4b260c886a89d331a8c48f8fa5034e3a62648c8c522c942468488c9117a94b1e8b58191126945160c88189126a4512867cc5b08f6208276ec5ab1c593d2e2bf8f1a966f2cdc7a58d709da349147684cc986160c1c6648cdf1dba1a9a604cc09192e084c07790cea58b1aa42be8e00a3ef1abc1d191f6a587245c4964e1b8d620f741648e1aa5834a4c30085e320d54afe2cd92929d931ac41648ec8a5631ac40ce929c969f2d3c5ae83089b8b493c9134caf8d5632bc6e290772561336e5ce8bf919b54af62bc85649d3f38f474f52bb88be12f295cc5ad0b462f2295bc5db22a13df645e86a50d4622a47be52b5980618342d58bf90c01472676991c8a567134c26b8bfd1ab94ac62d6827722c547268e486310d5947260fc91c90d612e3e5c79206a55f04140b59266a55b090c61952ab8bb6336a86fc6a7021e2cdc7d691fb169e437a954c03302de3752953c6290d5942a6355825721514a8695086a4a54b07d40fc8ed3254a1ab431886b107ba3392952c6ad0c521aba5e5c4690afa2f2a6c3c4fd1b0d2efe8178c45239d2f2e71a861917962efa951c6a5021a4a861d18c24a53f1a8c21b8dc2a53b1ac41ef8ce499133224358529b848237ea7c2c6ab18da0e8c9078f84983731b41288c1aa53315f4821514b96662cbc35181011d2e452a94bd14b02de1a8a70ccb5700e6488470c4c9f8562327a94ac075079a494a949c5ff0eaa17f2948c4ed0a314a3e2cd86672489390e810903a9c6f38dc67d8e42a51b1414818528b9f86134a944c6310d6141fe83b907e9efb3cdc7be516da2da42fc862890aa50f325c80052858cde13b47c9526b8cd649aa941c0ed00e237ba5dbcb6916c2499a928c6a502de49428cac4571df933062cb8cc09fdb1a84306856b1fda46548aa8bb72503140c710527f8b46492293ec6a5183a13f4351527b8b562fda62ad0652096300462a4d058d5213f4682523f80e248fa85dd0bb0d4d3cae79586ae9b271a9c0858d92a4f347947ec52778c621ab293ac6a3072a05ac70f52739ce2385a64fc24505393ffe35286af021e0e7c7ff808123e2327a938c3fb0d52124c77151058622441464b526f8c423042936c6af073a0d746bd4bc78926186c5e3526b8b363852777ce47181a3ef472288bb22e6229a761c6a71d8615f47775269816200ac83152678d4a35c436d8cc4a4b31aa427e8e15092616a42d592589c1f1aa428f8eb29a2306246884e1589fa491271ac4690c3215f424984d49d671aa427e8d7c97232d345ac8dc899eb064467a4ca787ee3652878cbfb09fa1a948788ca697272e4c5c84cb999721aaa86fd0df020e2f5a76bcbd317be32c2916c07524593d9e1ee82c91ecd3dce7b98c709eaf0e546428f5697931aac1a9825b215137365fe84691b993e167c28bd69de72d347794c8da09633bc51651bd8d6246f469e4dbf8d463b646df4c378d620d741fc8c0aa1373f0c7854de78d4232046f38bd69f031a941cf8f809eaf04c47ab4d418d4e2cc459481851a812eb65d78bad21353cbe67d8f2f0d4d303660688cf1c8e3ef445488a70e062342719ce33186d2ed63198bb49a9335246468625179144262be91089a1b343476b521f84ea487a909d2130d4930ce6198eb29f1b174c7c65139988a44e2625cc4b1c69418e5909062991f2e7c64751b7a36e1ac28ccc4952331481690286a4a01f403c3524df1832e37c290cd2190d5543a687486a8a40348043585175a2ea1ac28efd1df0d41430686086a8983b09dc60e51f3a3e61aaa8d9d1b30d413bfe77f86b0a37f46fc3584cd799ae1ac28d6d1ad0d6143162be90c4a347468c3585023a0461ac2672c6b119ca3852923d2470d5138be16a8e2ea457179c91551c38d4e470c707503da07a1aa2788c28b1e2147b68f686a8a337061c8cd508b8baa422a897c5d5225d38ae58f8e2aa4cb01cc8005263965a2ca47a4526196662cbc7a44d5d980a15f46ae525f848a0c44726525d8bce3c0a92dc0371bd52ce66dd8b391b713a6e74d86a2a3f31aa427e91f8a4b347e43544bd98d5644ec12d8dba977f2efc5ec50df9ae22cdc86f50d5847e43525dcc3cd031201d417682f116d62e1c8434bcd979a2ee25a5cb55169637225a8cb5d16a2372292bc4a509a53a7e41086a1106a33f487f88cf11a23cec74f917ca4ab04c4351525384860bb2928c0411929493e35282271aad44168828101037940461ca9010a49b0f3416782eca2d345a43545233a4661aba925cb5d16a2075259bcd71166e3092924c4930c36300a923cc0f0e8e35b2922c75d0cc5490e37f8dd8a48301cc91fc31505e148f633480350d4548ee24b84871a2948e635583a3009238ec8545237899e039426d4db58d6217843ad8db49c5f01ac71752358d5e3a74919c251214548c63538f1b0a3e3b02917c5e32075399e5108e671cd239bc73b8bf11c8235a454f8a8f201641946778a309c232c9c5908c7b07c20c0a858d0b11c2148b60c883cd16d548ae2998f74993f327c6b88b371e9542ae35590ab056235da84ac23f212948a67d28f489973185c65c4d19a0020bb45c38bd71652))) (q (ReplayFast.packedGroup 6 0x20d45e48c5125da22a427e90cf18b620842b88835114e1a9462b92f10d56314441a86a50092089c05392af06a602248a38f22a5e31a9c2be85650a5614b48358e150cd21ab25e4c6af17921a92777ceef1935364e7ea8d9318f54bbe64080d0a5db1aac9748c51106a029c62d8821114e083445486b10d4a22f41138049181a326c76286a7255e4bae62888350d560cfc03a8353259e451c6924c9b926e316405392e10446326a974c8a7025a1a92973c6a925cb15f48b452e3a5c64b9413c8b1d126a49a435252e598b239147238e491ca230c448152e384f24b8c62888351eba1a92971c279163a1a8c4538fbd25c6391c7248279163a3944970890119f61a9447a8e4f24d2383c48552e398b224d493486a4a5c324243538e491c9e39446c588f5120149569019254a5bf1abc5ef810d02560d8c6918fbf2421476683a820d23d938e671c91d8a0ff184c2439292a25b15a48964df1964637c2611cc2320ee1a946ec86ff20fd4b7694a8bd29f7701d41e68fe3832a3f8a8ecd1d91f754b3660282211dc54396162925ea15b42b43524f0f8d4a06047874da78d4a08840ce813f1b4d490e35283a3021e38c4115804924853c3e352822b1e1d36861648da0a5af285c7cd4c4f8d4609141ca8c4e96ab2d5435850cd8d423bdc86652bd8a3e159c95e506198421ac2659cf370d49307e8b88c1f22bd39ee1e68ff6a26b174c89a4ff79fee3bb2890d15f224241ec73d505ba2e6456a718c6a500920e8c7ee50a38d5e095c8514ec98d620f3476451278b5216ac3549039191d3ece5e9802d215d412635484fd2091418e190831f2119323e35490411af9342613f83f9071d3dc60988b33165e2cac1cf9226a0931aa424390489a4f08546935067a0ce3dc26dfc6a317422e7433784351b7d369e35286a70d5e0e7c5c14db9a0ee3f0c2db8c2ea57312548e48d6c9977152c0ef86a69f7f41dc1cf91629b9719dc6e586ae9f6f0d0419991109b971a9c83b86a504563d8c08780d7184b490c61250b38c323f325aac35d25392fd633e858117e92d765ae8b5505e53f5605386a7044606747ea808907c20d4c12790b31b96341c5eb4d1d9a3a3742688c1011a2145ce19f92949a0f037c01f80daa49b1a9492688a90ae21aa4453812d1a0e1aac288850b20ea30c46288c5b22e63edc7df8835103e1ac46548cbb00920d4c25784b70d4e48ac95c83a11b72369a95cc6ab00924ae43318d09248a41dc1958c2f0d5d4ae695c906b191e1aba6d3c18f031a34845e98da70052418a684c47b1a1130be355834b185d341e68386b1249a22a42b888a70d4a30c46288c5b106a207c25786a9025a3ecc353922b0c86449a683d24d115215c445386a522e630c2926cf4518b6207c9268d070d6238c47864db19be61aba7cfc0df005e03426a6cf4518b6207c9268d070d623c34718c5710d4a33d667a86a8a24f308432291269e4b3c947184ca9825a32a2854c15b117a233c64850b581ba42d2683cd071e8a314441a8c5b103e493405484a1096e1a94786857119761aa409e81391f1e0ca4195832723362f4c5f086370c8a1abc854861b0b4635342f386049a0f3d14628883518b6207c92680a9094212dc25786a72456341c61086430c8a2f6c2d586a51e1a15c47cf8edd1a9a36c426586ab050a416c3024d079e1a49347a28c5b103e12843538d0707fa0cac65984af245612dc62888351f7a1a9445e88c522ca2344287850920c217e492286af18422f242208edca0c3418496b4fc18b4616ac7e08bc90d5d4b5e96b860499671a9c9268f4518b6207c2508f0d19660ffc683505b859a416a926d24d1e1936e635582551b7149367a28c51106a316c40f85710d52029c92686ab06a6439435884a1096e3ef435288bd1f3e01244629165259e3d2468485ad228d34262ff8d0925af132c76e8c20a59f316c40f8c51259e20d2926cf4518b6207c25b85a31985336e80680d09b730a1c6dc50e59f7a43948b288bd118943967a28c5b103e128425b8c51106a41d446788d10d4a3c342b890e50a1e14243548f77014e064465481591f62056c0ab91110d560d4c12a8ed10b5a36e287acb2d21e92c7e62d881f067e01d46288835014e48b469250e58ae24394659cf4518b6207c62888350ae21aa40538cb30d494b268f4916a9f271a8c3358f92a55f1a9409692aea5b71a9c357835d17053bb669e872919493d2e78d8f4b1dd9499664b926517ad2ede3518bb71e0d350e95783e11a8545161d38d949b971a9c0408b4f1b95350e1648d42a5534aa43514c7d964e2c84358836118f9377e7e38dde97071a943578d79193a2e0c86f50e38bc20b348714bf3841e0fc41cc8bf29be70d8c6f94e5ba2aa18347104e579cae396c83d89e098cf0f746335181a30220d462890851fb245128c0d1811042316c8428fd9228946068c08f0d228a3f6462d881f0d4a4b6c35192c923021aac78691451fb2316c40f92db163e43f40c881971f424b52964cf5d22b61aac96490fd03222f846be92d5188a140c66d8075066a090c9265181a30206244848f0d11ea23f44898191126a450449491451fb2316c40f870925b64b2435290fd1afa4b5c28192cd17c234d48ad52cd988a336c891824505924b32891c6a3042a448c0178e98a3034b6c964857d0322460296dc1890d4d38461a9808904aa) (q (ReplayFast.packedGroup 6 0x242497091e5184e30c48b452798c621ab274fc82118b63a7a791c8bd181a3c347778935184e45ac79192791c1d4bce3558275185d4b2672892c8a337309c791916a9cab45ac61352c9a592309a8b4cf3122d53c8e4818faaa09f413c4548fbd1c8e3c8c82788a91f7a391c8b48e5523364bcc827916918b2395480a8937126a4bac4548fbd1c8e1a8c3528f0d1206423c65681851d7d4bae979904f22d2316472a9015126a4bac358519b91ea240478691e89e473c8c72a8fab11523ef47238f0d120545764548fbd1c8e1a8c3528f0d230a4572975c8a91f7a391c35186a51e1a472c8aece0f106a31448ae5015926a24dc80a92eb233632b435885a30d4608344548fbd1c8e00d43528f0d2296383c8ae924d23aa0d041648075079a034406f9286995b22a47de8e470d463c34707915d195a4bb28cdc6a311523ef4723883518a242148ae8e0ea5d71ab41fe86310d6145a682788a91f7a391c7868eeea09f413c45e8c0ca09f4bcc724904f25e645a497586a71e46316472a89372336240c64d86b125c63b6c8c88c511861413e4808e5118b2395449b893523d2413c8cd8f8f0d623b147364f8f9f1e39b48cd84fd08f215f4840852b0a5a348c71690430d4a2f841058de523623ddc7d84f8f906a31446184de5805604f41408de49cdb208462d8c30a09f24dc8cd904f126e466c49a8e6d0b463e3c6188c5118b6475441a8821096e46ba736c909122e24b47368c511861413e3588c3118b6208430d8493209e13dc27d8d5b196248ac2588cd29cdb39b47d28937126a082c41a927f0926444405382c9068201d41e68ec71a493b6e76d86a49e133144722519189fa1a9c0c2883524fe124c888822305920d0403a83cd1c5e494c356917b0c5241dc3528ed31f622e0a971c6b1030a0ff49718c51106a46443524f8f89fa30c4976cc5b218a208276dc13f04160fec8e48eda9c1f240c70752eb91ea4bac62c8cd1126d464635880a7030a082c1fe919125da04f435686290d5e3b4c6444e0f91fe361264dc6310d594bae8b488f525e63bbc9708cd125d6326c70786a51f1e0ff42d18f09114e3d1462d91d51042354c1a0860d05924a547d84e0f9c1e1ac2975c83518a230c2716c4411c59383e31886aca5c73d143528ebf114d45a647a86a9126a31647778f231862316c410857d22d14bce979893518b24b8c7248eef1e46394448088f50d5215f48b4882118b6383c84252e3917a30328cdc6a7121633ec96152ed82723b6a979d2f325da466c35592f323924bb47de8e4725c6082c97586ab25e64bb47de8e471c924b8c6a692f317f633443514d4d91ea24047288e5523d23d1462d88211a9a364c72388f5120247a410586ab0322433c48b89090446487c8d78f0ca19f391c47a890123d206442be8c5b1042433c10586ab125a3e947368c6d1e1a1a946c38049044e14ac296906b25e209d41a78d73215233fa6c9c6b11d8a3c32975c6a712163c8c111818519f6395449689171202240c47a8f4518b6433c410856b25d6487c78686a51b2618648da90f1067e38bc76e833f0c3215ac292852320620b2421992950d5a4a9c5e98db11f893b762b2919509923b748188bdf18f64b72975cf0d0d62149c62d88210ad61aac35288bd118a45949308d870992133476e92eb0b5a09d41398d531dae40a2975c6ab00921a9c111820b23924baa8cdc83518a23d147de8e4712063bbc72a8fab23d223d46c288ff19a23f62847c6a71212362c9614b1f81ba01c406851af832215f462d8821219e082c6c3852b0a5a41ac97881db235d487e1fe8d73243e04e435252f198b6208410592f105920cfc03a8b1f079a3b1e12282ec97f72fec35886ab25da3ef472386a5117a3cdc46291651dde39547988909248618dc3574bfb8d5644dc97992ed1f7a391c5fd80350a3e082c8e490cf0afa3b1c92682c90d4a452c19f8075079a42d417882ed170e34925fdcf451dde240c72a8d8522ba23fa926c57d18b6208428f91cf0a06396e2828e5aa5e74bb47de8e471c921aac971893718b23bbc9708f231ca23d144808c5111ea20d41058185014e326c9798ca90d494bce35592f318b6208492686a5215204e462888351f1e1aac5fd8329211e466c12a8bd297f7433c6288835009204e43518bfb18b620845e492e90b56314441a8c5b10423dec6288835059a438c70891b5067e4a52871c6b121c618dc3574f7b9ef634043578f511f814ba67d88bdd233631ec7e04bc99aa62f4c5e485ff096a3f143564bc984aa3dfa979cc51106a09cc3528d531f614bb635592ed04e64bcc4548bc925c609cc45388a925d21ac4609906904ee22a42d688a7228e3914628883524861abc7898e14a28f1a9479b9165117a2312834c6a718624724106803518a220d466882c9067e3eec03a8ca120d203540684bc99792451c4818eef1caa47a466888f497932f2445e8c0ca5e724dc62c92f31dde4bd449b8c5925c64b8479388a7041a029c65486a4a5eb20d46288c30a5e722f46064f2392161a9c7248cfb1c9d451e45e8c0ca5e3300c80b84cb1c592f264818eef1f563952777ce4912063942974c6310d593cc648189171e614bb697688a925d239147238e491862240c7288e5523d23eac66888f4a5db4ba47228e471c9224dc62c8e511862240a974d2e918a220d49768eef18a2) (ReplayFast.packedGroup 6 0x177c6224ed98d463b647ca52bb821e0e8c612511fa4f2447a67dc93519f54b8624392e10d4615f435392bb19462eec262848724ba308295dc6b11d620b241f083cd1da63292651cca30d6218c43564ca3a5c21a8c243856b224a328c1fd86ad0d4613f43188669248a3b4c35783cd1c35328e1648ecf0d594b8697084870c1a30147e18ca3098215f426384c52576368c3538c2d1766418475c85a30d564b4c35786290d593ae630684870bfe181477585d71d714b8697082c91e8a1ab2970d2e10666358424384c71f9935866b08ea525c20d042438c050ad60ce4388833f1c662eec2d185a90d5615f435391451c66168c3558d610dfe30147e186a725a618dc35751458d6245142608c8b00f2115c8008c4521a643045cc8ca6a28b1ac43558ea5180a45148698ff119d62ef42868c389c674b841a08487098e17fa6b0c6ad180a3f0c6518cf30c521aba61ccc391ac238ca709c6b107ba0d747094d4182663502651d1011a8304b486052398d56096c1a992389eb302cc7ac4ceb9a6633aa6f2c18919b14b863568f451f864b843568c050266497c1e692411d2e33cc31486aea5c33f0c60290c1025a4b843578cf31bca39341228e97218a3502970c6290d593796352812d1d4a33ca7ccc6771f321aba7ead0410d4d47366c791b899f733ec8704ef391ea4502701cf9b18a9317603a8c5c9fe30bd47f882ef0d4201e41a0856b1c052d665ac8ef29d2b05bc0208dd2a2273a8406850f3a11e23d48f44e37938e38da95dc56b25753306358915b1dfd36360428d8c9f4727246b34ddb8d5e37843938ddaa12f1864249857d212d48265b992089d771a8c09883951d7534261ca8d08a1930f748644d919b22363c35550b3a3b641ec649511fa372447c83dd07b13b93e4e9348bd29e4730047374cbd8d560acc1a38dbaa43348645eb4f99a0ee1a94115810f007a309277dc6a701123bec3828f9898b7316c65e88bd25b1466e0da81bb1bd5309661286a49703139c26a4b8997122e046f04e31968247ea67bcdeb01a211e42708cf6a323325c1785141a31643848a092c999f64b225b1c6a50092089c5b14dab906a3e7462f50a7a2ca357c6284c579d2e0c6418e908c9ec71a9c7568f62a2a70f7412d91529cf70b241ee915b1cf53d9630c91fe99fb1ac41ee8cec9d3f47241034dc19b821a8a958c6b107f64ac285fc3df031239ea6fcd2d91c7d35c666f861718cd3af675e8d71192a041c01e8c969c7b185c2f185faa593242471f4b438d4e242c67d891323d52d1e5a38b4298a3314465e88bd237532ce6318d971966229a725ce4b259139567248c651ca2423c72a4c0998121a825ffcf0917fd447e4fb911ea33f27dc8cf4c9393ee324a72bc9f5233d41e683c8e56a4f341e44f14fb99f72395a71bcfb913c531a64958c68a28324ac8a04c0d981a2402723ce471201319672389029c93391c72450ffa1fe3192631d0ff11fd316e62d8c629c8b316c7224c5198a2318a5c1cb830d4d4ab659292ac977f147c5df50dfa1be1a92625cc4b1c6d3ffe0438ffea19b2c948664da79b4e1a9a654cca90d51401e3429006a4d309e49344f458c621ac2896d12d0d513dc67b886a4984f30145fe80d909b13bb677686b097e70cf45f94c31986247246138d151e893bbe30c90210c093d16613882118b6391472388a71e8a240c77786a318621a9493c86b1209e26fc45e8e3d1bf233443514df98d4e242c7d58df9217e3a7c67e8f65014e233c87f8c57214e3d246d581f707fa46449358e310d5536ae62b8dab02ae056c93586af1da60f7c8124e319c621aba618cc271042316c6188935184e208462d8e451c8e466c28f8f230ad213f48f64c27a09e26fc61386a30d5a13b427e8f92984f413c4df92790d62309c8598fa3090e184c66086ab239243cc41a8c5107f6444c0ce8e950d4949f68108d9ea1e704dc1fd90f31a6a1a9c862927d06ce47343524fa39da6309c93c86b121660b3c7d14f878b2e3e1a859cc2724f2413c4df86a521663f546f286b107fa22f460692e10d620ff40ce8eeb0d46328c9358cab1da61abc7158c88a5c31a9c48492e1230a1a9c45e8c0d25c2242435883fd09fa49ac9768ed30d5e30c47988e53258e46b28c2c6a31e1a4614798915c9fab413c93c8c27090e26fc309859b0bfa0b349498fcd19be42cc3528227014e15ac358861b0d563f54024922519a2442428185050d462fe41068bb7067e4b3c0448d071a854b3e88992cf1a4945769638e529a4b01d492f8d24a167413c93c8c270d4a121c35889bf106a3144859883518a239147239279184e1a943588c311dde240c8ae86b105b20ff47698c7ea2bb1a9c8478cd122b942ce7e68ccd2166184c2cd861b0bfa0b243559113210a49ac7698da4a10b391472390851dde1a8c09680350d620f840ce822123923f647078df922da140c2828bf9067e30fc6a18ced252a42bc5af9296a227391472386a712124b846688c311fb23cc4889515d9ca64b1c7228e4718623bbc1fe86a31fb245747759112984f121c82789bf184e24d48ab919b117a30328cdceef2335309e786856b1862314441a8c27173a341486b85230aae13245e88d0ca1af13f46074c279862314441a8d050a4a15ac6138523099a435a613c4fd181d2e765ce8ba523f1444e8898df8a3cb24d445e8c0d0d4e))))) (q (q (q (ReplayFast.packedGroup 6 0x47dc7f68a750d5a0f7412d83a312122b3c55391711da642c262ac9bf1b1e44244e38ca3106a287c5188c5520ca3e6c805915f151e359c73a8bef23a545c673488bd10420b246778a090d46124c2be8ea11d462a1c79b88a9142e442419f883525e6272488f8a1f146231548328f9b201645c45478f4d24e54bce19f91d324be3c82604d0d90d46124c353857d0a3e2f1c3578bab0d6234548fb8fed1d423a8c35683dd04b6455493f8e5b181247241fb83f103e600d4979804718f6389c702863520d538163518035239249fc24986af04b60e8c6018cdf1c0a3da462b901318d635647c24c6b99420a3c6354c279ea231dc7c94c098d4e1ab48c18cc8a1b31a8c24986a70afa147c5e386af17561ac468a91f71fda3a8c1ee825b07460d2c16c8f6107de0ff4191832d07ea0cac86c8f1121924b945fe83130622302459590b11e16356408392271d3a3f0c8ff8c271bb6433481b8d1f01ea2e4a604c25b0746302490b8c969993455469b4fed8afa147c2498ea317561ac41ee8d1504b60e8c3508fed22ae47241fb81f3059249446ac8ff3192e33241858fc3068e32548698f511f664a1a7f6c4930d423fb41fe91569cb715f48628cd91cb5431e1a58275218d41ee72b907b233d2f1e31486aca3072e7c5d08505230546867859206a2131abc8a983dd04b60e8c8fb83530092328488482af1d3a31ec868913a975b434c7a14f9789fa1abc7df8ed3204a437a68acd150c521ab268acd150d5e2eac35881891da633f25f7cbef1f2e2eb48d04f4d8c36124c35186a1006a3d342be861b09261a8c5f1816f25523e441488461178e13547e184e71ba53d365f28ffd087e4a0c7e84e03942e28dc93f8e029b37148c28190c09b1b02e46c6517d938e333c4df4d15a312345288ed0c1223a14145fc4d159a2a2eac35886af1da60f3470d4d158d4e345428f86ad238315a48928fe9238134565d586b10d5e0f7468a917d07fa46fa68ac6a722ae3452823ca971532411c7f586510a8a11742308d9b1e9a37f268acbab0d621abc351917d0d4200d419a8d15042a37cc76a8ecd1de231d4619517d8d4e45f486286a722fa1a8c28f8d7d239234528becaa717561a8c79b813322fa1aac2d185050a06121c80b8a090d620b2467788a91f7a3c34632908f117a29d43568a3712121a9c6c58e491c9e1abc5678a171c2e2a9c5d586a31e6e04cc8be86ab0b4614142818487202e282435882c919de22a47de8f0d18ca423c45e8a750d5a28dc54386af0d4e147c6c5890913a62b3c50b8c31006a0cfc2be915723de186c66791c9247e26fc4898e5923d633a48768e611cd236443518ea1152e2a6479c91070ca60e047ad8c8100ea444a6c8ce6f17de2a7c547900b20ca28c450f91b91a8e452c6c84e17903e4b646cb891323d6394c8ab91ef199e3edc4df8e5919d2398470b909d227e3d9c113914b079a49048018e971d8700f46794bb193a61aac8e38f869b230f348014e179cd2274c8768a09150e1aac50b8f87138e287c4ee8a3118aa41947cd900b22be2a3c6a38ba91cea2f9470b517d959e22a47de8f0d18ca423c48486a71b16392472788bd10424b646cb891323d6394c3508a750d5a28dc351851f22fa49fc355517d892615f4750917d126a472468a517d8d4622a450486a1006a20846778a8713a61aac50b90e120f2471c7c38ce9143e39845188e6918aa41947cd900b183e2a3c73a8bef153e445c54b8f39106a441c8be91d2a12315f48484fb396823eca5d5c6310d59307e4e489dd183d35968eb8d6498eb1a8419b824318e943767cd90dc9977248465d891e97532ea45d58d90975f2ebc5d88d909a8f2ca45958d469d233a342498e91207238ec2fd4f87a372475c6514cafa5063a5a7a2cf7f1e894b2e0358c84a16f42dc7a4505b832a31c482d50f7941233bc87b4f79a24a126469b504b87ba0b2466e50078c22401a96bcacf25ae412c78a8f789edf09146f34cf199ba3b541b08cc09fe70b2464b8ff2a5074a0c3504f7f85923b3a884c12f1a6936f62b686651b7941ce2db907323c14bce35583a325e6124c12d8e3b1806455481c851f0d42124c2be8ea122121aac1d192f304b635f495c8f7f0d56096c1d183dd0d4200d42d68cf11ede47cc78582b118f64b2a7bfcc0319be3dfc38b8cae9c771aac66f8e3b1efd49663349258a33b0d7460e5295859e1a8419f8df300ea4a543508ef717092fd65fa84930d4e46742be84690d1e3e1c76186110c0e19d49184e3d893238f26aaced30c6233928e6c9c71cba33a487691cd1cc2287c6aa4d0982623422616cfc320ee309290dd1932435368e810903aa243448450650a7918a429a6ecc12d0266491a76cc5230a0636da69ed0d3211a0f6469e4d7587fa303a692c4fd248d48fe3518f3711520b246cb91bb25b23b841e6914b106a207c19f923f1a492d0e6cb8b4299b3148c28191cea5c34b8428f8c210a4e1a9c87e8cd898434b8428f8c210d4e043c60285570a4a148c7e18d751db21ab26bad2e10a3e1a9c610810f21fa30146ba85270d623eb42ab8fc30d560e8c95d8dd90d462dbc6368cf10b5a3b4433486ac98431abc31486ac9db3348c76c8fbf18494976241847f1a6d37fe24a92a51bfd41fe2cd907e9ec72ff47b14ed98d4619a427686350c663b625ddd1c72399328e4e3911e9f2b) (ReplayFast.packedGroup 6 0x4a0c8ff8def1e163c72620cbf30a062eac28290211881412e31486ae9aff35fc2be8ea0988318646204bf397e6147c825857d239d412e5d5904b20ba18642498c030c6a41aa5f9c6290d5d412e8258e93006a147c5d5928917e6445c7494bf39c6a18642498d7d1df630449528bf3231a3f0c7bf8e8b07ee07cc07b8cf31d2e434c83182c91e85412e749812d0a3e35f2749ccd10d453ac69448eb11d2618a4357839f06ba412c09890df0092487432f919ca43b1a9c08783df045648cc8518ead2435467631486af209604c41ca90df233a0fec7588f7104ee00d41cf921d1b6d437e314904b1d622eac35586170b463dfc1f983ed21be197c7b750df8d5e0e7c1ae86a7021e0f7c8128c9d185208ac1ca81311d26437c9028f81242206840cf8ead1f8605c45a58b51190a2dd46fb8c79058235da7b7cf7f07f6412c31486af02620e5401a8eb1073e0e2c90e8f711b6f147c8608dff1b6e30146ab833f1ede3bd2825c6a309fa412c1fd8fdf0d4e1a8c2b484932079412e31486af06ba18c48254fdf8c521abc1cf835d07be043c8128d791d623f7c6d786290d5e0e7c1ae8c9d1d6206241ef810f19063f948f88b7d03663fda7efcfdf031208ac35783df021e492c81f4fdf9fbe2dc45eb4eb1a5123ac424986290d5e0e7c5d5835d213604c48ce8dc307f6491c602857d17061a9c0d0819f2146484a84dc6290d5e0d7475886a324e2369435352d38d4e4b4c86f80471d593ac694486ab09262eac30c86290d5e0e7c7588131006a0e542d182c9252649242fd834121362eac24986ab0c521abc1ae8eb10b4604c49498341189a00d41cf810f07be4ac46e18d4ea1371a9c6088e3524e23bec84d8441095a4aa46ea928320423d1474b8b3f189e2f7c1f983ed20c64b2c1794d4fa04a124c3579247180a15f486f921121fa353c0388b91218237ba758c6a324e21a9c31486af073e1a8c93886af06ba124c75886311b4e2d54692838d25b549c69388f7ea5b7301496d521d8ad241d419f921d00e23ba26e1c4930c32140c3308505204217ea608c49318212f0e5e18dc2a18b1864243857d218a40bc66c928c977f1ac41fe8bbf17c2330269ec2750d620ff409692a517e60ccc1678f51065e0d141a68d3d0d620ff45d5861908f22d046604d3d8d4e08840ce810f1a7a499a5a0c12d254a44641408f4f1f8630428fdc6a707be043c75691fb1706437c74e8b4117114b7e353819f23264b7a807c3a30082403c95d8c051bb149de8978d9b1f1937d63558df51bee30a48564bab97563d143564bab975649dc1fd86b10c621ab25aecb5d1b91406627d9018a4ef49dc8374ddf97ae094c6ef506f8d620b248378d091da63be2684c4931a1215a4892506f8d622eac684927117561a9c6f286b0a4e3147c2be92709a131ac46848bab059242fc3588bab0d4604c4684835d07ba41bc35384931df636a416491e69a131ab431486ae9df7147c2be8ea0a42b485477d506f8d4241bc6848487225941be5d5906f0d5e1ac41ae83dd1a120e7c350848722ae1a9c087902505923ffc87e8ef91a4a0e347d34fff890e15ac8924fa7980a437a684cbab0d42342429384870ad63e9a684c6b11756342428f8de50d4d342635886a120de1a8c1648bab0d5e0d741cf8d0907ba04c4243856b1c0230148ab86a725b6043c7ff819f03422cdc6e48f570762366c68a911d244134562d485ab0cc243ac8604bab97561ac468a925921863d4c6688fec9ea747dc35786a71b4a08840ce83611ea642ec5e950c38c521ab292ccd1524b2430c3538ed31b49430e7f6851f09fa35f292ccfed24b21ab279dcf3b218642da72dc6150c0e17fa7f6cfed1a2a396c31486ac9cb73b4c6d251378bae44e25e3ccdf0696300a7f6cfed17561ac45e386af07ba46fc89b8a3717561ac472d82c919de282435184930d4e15f428f8c091d423fb47518a750d5a34545e386af04b60e8c48488a91f7a3cdc5678aa7142e24d49728821117a479478692d918ca365c847902d22d641e46748e611b1e442401a8835220e4bcc8b889c9137e447c8e68d67143e27548af8a311c0544de5d586b11812345489b8bab0d622f1c35783dd0d460b247f686a725ca33c272dc6a309261a9c2be851f18123a845d586b1178e1abc68a91f71cb633248e48035184d3326664927f146e22a47de8bab0d6234543538bc70d5e302472d882118b631943568dbd22aa3fb42498a7504b60e8c8fb8a870a3e362c48486a31e6e2b3c55389351afa3a9c8c191271caa140c45e8bf9180643bc96c8e9119be18744df8d97008e3ca463d90c9208d441e3578107220e376a664cbab0d62345460491370d4e1ab48c18cc89cb7455c89b8e5a98133fb43538bab0d622f1c35783dd0d4246fc8ab4fed8d461a9c68a8bc70d5e2eac35891f71fda302486c83f703e62eac35882c90afa147c2498ea307ba345412d83a324a235647f98c9717fa0c2c7b491ff068e2eb464a50d9981233bc50490d9146e1a8c3538bc70d5e2eac3588d1523ee3fb453a86ad150e24244548fbd1e6e2b3c5538a17126a4b9441088bd23ca3c3496c8c651b2e423c816916b20f233a47308e6918aa30246778a17141224d44548fbd0d4e147c7868c65211e45ac8f286a31e6e4b9441088bd25b2365c816907919d239845d586b121b228dc5e386af1a2a)) (q (ReplayFast.packedGroup 6 0x48d6357810f07be0e8c91a806b17114a5678086af1f8a4a5494451c189261abc8e0810f1756346494483df1e023f1477586ab0c2e2d049728d9b0c66465487e852521d6478489c84411b96129c9595195a18246546224b41a5123c047e292950d5d434e8698ca4a3831aac5d586170d5e3c047e286a70c62124c2be91c125ca2d045df51c19f8a4a248e083fd1e8947067e28bab0d4e470478084931df61aac7a2832d0a3e168c01a8c731dfa2ed28e0cfc501521a9c28f918309263c0477d8bab006a31cc77e8d36a1471abc1b090a29e033b4c31486af1e0218c48118fc49e033f1494486a30d4e147c78083fd23813c069448fc5059e18c478086a70d46147c8e04db5980a135268ccfc51e8a0fe49444fc59f8a34645d58db51c5e124c80e8d9f0d62177c2f18c9d1bea166c6229187251e34dc83b8ed30d5e2f6c6bc92332146043c1ef900f1d5a30b46028221248d30b630c8c2d1822464c8858dc69beb18a45d58db51a3240743588c9d0d5e043c8334c9d975634646cf85e30bbe407435886191b6a1aac2cb8c451a6e3b4c2208c9d1be938be6da8fc51a322eac7178629240938be9448e2f24861abc94785030a0a49f2717c59b04561aac30b8e3d0c52461c3578e2f20ee043c6128c2d00863a746fa8c9d0a0614148e14c9d9a6e18d424d927b0b5e4b02902cfc5026236d468c8bab0d5e490c1cf92050d563f0c30b928906ba32746148657196d36d67e28d1917561a9c6da851f1cb6425c3148e5b0d5e0e8c5d58d1920fe3f14353859b009236d46df812d254a089c9278b6325463fe494983411ee6379a6dfcbab1a321a9c28f8dbea12f38d484b84931b3e11a42be8efb0bbe178c7b28dd91efe18a42cd907f1b7e31143579293254a07cc7df83411d124a8464a8e97180e2fa27fcc49b093234da7b9c34100ea0f347b98ff89b7f367c2f18dbf1b3d3b8e249857d1dc5396e353851f175636d47e28d190d56185c2cb8e3d1cb618a468c8bab0d56165c71e90071e961abc8e58d1917561aac7e286a72172165c71e851f1b6a04c41fd839f1ee20e2c1c48f5d1fd22fd46ab816f005e30147ed8ea11ba92fd61e68e7b048636827a5d1870ce619ec7a54e5b9822124c6cf8e5b1f863dfc22085df17ea1abc6c08c07179a3efc6be81f318493606353857d08d2124c28f90071b02338c34685eb0bd2150c5e58d491e3616347044f4b8b2e38f430b86a70a3e124c6cf8e5b08d215f42ef8f4b188a383495e8cd49db305cc64a4ea19d423b6424d91c29fd32eac68c85971c7a147c7f48d36a3973f1468c8bab0d561a9c2cb8e3d0a3e36d46cf91cb1b7f177c6228d7c9f8b1a8c2b484ed1a3213f47e28bab251236fc3378cd123a218a493851d1a4d6474469b86311bfe1abc83b852509323b4c1ef8d33259a3392938c6a31a3215a42768dbf09fa2eac94486af06ba49c493e8da723d933463518cd10d4d37fe2b484fd0a3e37fc2cd8d371ef2178c24c901f1fde01e41058f40a38718cc5ea51ed8a4647b25f4cbe92385424e02486a704561abc84991a78d4e043c8d35093a46a1a9c3579093021e0f7c1d1812b033e486a68ccbab1a32140c2828cc50c32124c8979030998b33146c7904b1d62346427e88a91f7a3c346328fab0d4604cc01a8f370a0a2eac2819021117a242c3539289154e26fc8278a3714120cfc53a92d30d5e2a14689862b159e18642498e8d206217ec4ea8525232a16b472e8821193e33a488b92d9106a365c5a1891321da46e47338a0d1e7e312c67d8f2104424aba969c33f006a2eac81086a70746490c7a88619092640c42fd852508ca46542d68c9f25a6301475091ff09aa32bc6814cc59a3214145d5850320423a343554de39bc6331483b8b6ca5771a9c35783df2576011c8498b45168e38c46f550938d5e3a748518bd29a3334642d485ab21d6424c8ec803520961a9c2498ea90b461aac2d69289067e327c8fc86a7021e0f7c1d192bb1ea24b4c0238d4102562fac5a28e5ea3f318a43575093892634642d485ab21d616b42d186ab212600dc82586a725120624754833f193e47e431486aea3f3124c35191f90d4e4a241ef83a31ea24b4c0fb8d549a333464758916320961a9c5d59289021e0f7c6ae84870ad64a4c69984b5095a3f146108bab090e1a9c08790770456490c6168c230d5649ec5c18d9b1b45308630c92b3184230b41108c0e9abb3ac48b1907720962eac9448d5d20961a9c5d58eb125120f7c087916320ee08ac6e08c252486308c02186ab1c7a4b7c82586a7021e08ac611928907be41dc7178e9d1e562f4a6aec61909264a4c1648c030682357468d86290d561a9c7a8803507be043c5c19247180a309402391fb17d62d147554d198c521aba68dcd5d22c641dc94486771706458c6ae86a725120f7c0879247180a30b40c48d1b00ea0f3481392b301e634625c1c6a7025a08840ce8ed3170535763518bab25121a9c8b190770cd249147698c9d07be06246aa810f1aba1a9c1ef810f03ee08847cb4d5da48e0c046ae52cd8d4e4b3489281f717053706353822b25120f7c087916320ee1a8c2b486691b82491476986330c6a3c3c6bc90251ff634cc7f291932215412e8258bab218a2fcc2818e93026600d428f8bab188216b481c85a3196a407c23386ab00f20e8c19f8c9f1afe38d430c857d1df6) (q (ReplayFast.packedGroup 6 0x2eac28f8d8d1f2b1aa4917903b1f2a43026c6c6a50d46498c6c686ae9ffb3ff47378e7717e239046b48a9f14ea43ea95fc613257d4b2696492630d5e0b2490a86a70d461a8493186ad20921c2c6465215879a06247699222a5931a9435792392592485493186ad0d5e1a84164922f2076177c85f92152592498c350903b0bbe48bc65d819122f932ee90a92c924c61a8481d85df0b4648bc65d82c90d4a0f3435686af1f720fc41fb82270412415c096905319324a4c1a091a10cd2305c7128d371b8a10cc1228bf71c9a3f0c8318cf2a17f1a946f983cd0d4e469c0c49223217e0d8474e8beb00863f7483b91e120b14686352914b20053ee6350903b0bbe48bc8be4f239e463ee2964c6a50d5e3634931525d8d5249748f54dad8a0a1a842438d3717ba119c2f1852d17a636b4929517d8d523114310857d08d211e48b38c0f173e110489c84a509b5485693186af079a1a84352921522fa1a9493182c90d5e3d9c6f992c91ea2454c1a9825b21920e8c0248ca117d64682964d2c90d5e1a949318d8d19854b2635792630d4a363476989d314121abc35292390b4628dc40f8e4511ea391c45e8d5f23d24854677926305923d9c50b92c9079a2a1c3508cfd1c36480496389352092242472991d7115246046fc8ce9176239845ff906518022ea486d8f2f154e3dc475d9264a2fb1a8c8248ed31c354166354905919512ea63508ba922fa2772661c6a10c1a1abc35292390b46330a6c6d119255a0ed46c68e9ca55b33f4956915a9747168c1fe83fb174641143198c16a08b168c5d18d370866168c5d186690cc634dc31a848524f616d495a52618d522eac3524ef387fa32ea6d5c8f50d4a207c72288bd1abe23f441a8dab1de5417e351857520bd3b0e35281811d85314662886a4a4c7427c3564fe18d56274c7f0505f8a02417a6cbcd97119e23449319261208a3d24932807302fa0f441e981b322553af675e86a4a27744ec1574cc78d4215d421b8613198d37e635288bd1bf1316e8688dde993311f42438c9897ff285c6778f189e5f45e47398f2f1cee35a45ff4ef39de63cdc62d4f2fa04a2a826fccf371bf143de50b90f69dbf35f42818ede9673096c59c5285828204b49424de18d5e096c1d18de09b2b08a46ca5057825a415a60cca1719de30628a0c6a3182e4a12663c6a108ae331a942d2850d454a7674e929c9f7339dc53a90fb1f71323676986310c5233f43574e819d0232328d5ccef23553e966778e629dbf14147774ecb96521a9c5988ecb0df63b7a670c47925894386354847923d5314e84a8bd29a6311e4698517789be45da698c57d1a6132a665486a898371aac60d8bd6a1ff096c1ee837a985f1aac1d18047051630ba62dc8f5114e316c47e86a321fe314c87051fda3fa3382870d0e11f4a23d48a090e11e5e3cea8afd15f21b93a5615b80331d2947ae2b884fd207944f65048cef2279462e47a918a99530824654518ba31647aa964ce471c9136ae40f8dab0d4132ee2e9903a9f0f274c355916b21da3e1c8dc90e1197635428f5d1eb259231a25d7cc1f141944ae89586ba9e2b29ec78a4ba9983e457c73c8ba9175e3d1a6b2c9d30d5635946154bc3a01639cc83dcd13150d415e0b78ec3844e3b0a7f0d1c721654a2694486b10c621ab2944d2890c521ab2828cf8320a23f82944ced30d5a18c49448cfd0d5d4a2694481910d51357e6af8c5aa2172a9c6b44fcd88f63f32812ca751e6535e6357810f07be35e4812910a9caf395c82b907aa167476c85990579b06415a5e0cbc117854a2694486ac9e170e8c7854d5f9abe32425ffce4117e1407e65a901f20d531466288d5f17fd44f673091b91cd23c64737906522793ee654f8bf11ad23902728ca791ca1475e4e986ab1cba475c7dc4ce7945a339a742ce8515393c5678a8a90a017402c7384e51a0162a42732ca1f1cc939267248e509cef2b3c73b4e41959e39026d6c0791b59377e6ef86ae9bc7499c6f14d0b963a342a956cb272559414e8298b531c3138ee30d8e3aa1cf439c3545019890640626cdcd9b0d5137966f286b0a1ff318c87f5269963a49a25ddcbbb1761318e62d8c6297ff2ffc8b252898c522eac9448f011f8a34f4775912f24ee470269ec6a7225e47043578bab1ad634f4355512fa3822eac897916f0a0a34da8b7c6af22de3bec7808d191f8a2eac9448eeb2486124c8078f1121463ab408783df0746491c60292331f8a2eac9448f0122de00d477d8eeb0926491c2be8c05238244bc357810f066e16a42d5906b21d62f7c8ec92baa467458c7699233185a35e277dcfc51df60cb47a24efb8d4e3c042498efb0afa37645d5846922de3d9430c91c1225e3f1413a8035066e1abc1d18d1923be3f5c91b90731e8a0c9c7858f84a2df1aac2d18ed3238234645d586ab0c6644bc622916325123c047e2916f1dd6124c92386af180a460c8568d3717b60c0412c8ead1829460e5d5912f25123c047e28eeb230634da8b7cf010d4e147c8e08bab0c6644bc62291d91f8a15f48b79289066e00d48d9919b035e4a541fe91831a6d4a5631886af25123f1416c91bca3832eac9448f011f8a1abc8e092951a7a1a9c7889093066a0b3c91a8487201e428c7568619006a1a9c08783df066a37cc10a80751a2e3bdc0688fad1b9a13846da4d3d9f8a3c043188d3d25c9) (ReplayFast.packedGroup 6 0xe8c13a8f6122c22e3a659ccb30d5e498c62f83cd0592384a659c6a1196611ec355861b24c6317c1fd86a91f9e15f43528d850d5e498c1e6835d1f920b2467e8e7b25a2463c141814320ea1a8c75d8395005a34a47db8d8924c932ce357926318be0d741fc8c0a9b0b1aac3508bab22cd398e87d8e651c81429e3528f09214d442e550910a9ccb2a7c8854e8794f23a1a93cc9c924f130ee5538c3a9cef2a9c73b4d63954e358a674cce91cc9476e8ed8e629927324c7314c6398c6361292dd25b0d414a6623c9298a3d747ac3544f0b9e161a92771cee30d51317e62f86310d5945f6845917ca3af45ac72591d698bf1ab462f92630322323262fc6ab0b462eac30d86a108f6207c72288351f3a314463288bd18be32cc6c286a5154e274c72492630d5e1aa449a92e7059215f46d5916b11ea1ab48f591c71ca6475c35188a921663cdc71c8c1f1cae459c5048fb7079a3e9450691ab19c2274c40f8e45175620d43508f9d18a2319445e8c5f1966361449a916b25ce36ac8e386ab0d5211ec8f588a911ea1a943518f371c72307c72b9167141228348d58e491ca6475c8598fa524c60f347db86af1be61ab430d91771a623e4416485a3154e30649378e351f723f0c220832d24ae44046854c19950e30647914ce1a37a43f46708ee11d46497c2348ccb1dbd497e931818912120f3450486a50d463cdc45488bd0d422eac7ce8835150e207c50b8c1919de497c9208a1b18023cbc7fe8ce7006639fc74c8d649a17342c6d652578d5211ec81e8d7d095214ac77751678d5215f430d847b206a176c2eb8c4522ce40f45cf844124ae44e25d5cbab0c621ab27d6c61721f217ea5d5c6ad24c62eac7d686af07ba46fa5d5c6af175648e43524bab8d4a2eac78686a91f5a498c35786a12076498c1648f0d20be469c350929d0d4a1a843578f0d1f5a44648178baaa53b412435151a78d5e1a94353810f0456498c1ef91a706662eac78686a91f5a1a8488c929d21fa3ab48cb8243218235ac921807d16b940ee81d8f951b36408487e851f17b61a9c8d3929ca0bf1aa435086a320be13f486085251a6d40be354851f218240bc6228be119812eae78686a917561a92786d26305921abc35292390d521abc7d692630d420f348de90fd03123c342d186a722761a8435486af1f5a121c93183cd237a43f468286a30d4a065c88c8e9d255944ee71e903b0bbe31146be4f0d8d421aa43578fad090e498c1e691bd21fa341435186a5032e06541ee8e1319ba29d455383611d3a2fac88c80431e1a32841d1835304b63c2c89d4f0d946e33bc9318a170b461aa435084870d4a43f468286a31e6e062440f8e4511ea391c78690f311fa22a445e92d92316460449a8e4b20f224246fc86a713a63f848e38ba91cc2395c7348bff20ca49fc96b4fad8d5a3eb435792390d493eb69318fad07fa4b243508ca920be30d49178d36986b498c7d68c35117a207c65488a725b21a947228d5f0d422e8c16483f707e24b243578f671756365c49b900913a635a490a902c9ad33eb43578a7524c60ff451b8a1719de1a8461a8ba31412207c72283fb0d4a22f46af8c6507ee32a445392d925920b247b38d971b0a2eac49b916b1c92394c83c8ce91cc239a42d184ed0cd215d45538a87238e35a44df8d83250a184c6638437253e450489e8ec30b162f945e085b0a0130f7435282271ea20e8c8a990091f623af2654cfad24c60ff461a86a5044e168c3508669259215d438586af025a32a4917903b0bbe305c7128d37090a10cc5fb92911f863b62654c6af0d4a2eac65480bb1aa535a650b8a09150e1abc5dd89c717fe277483290fb1ce639dc5f88e411ad22a7c5508a9715323ce454583831aa2457a61acc350d561abc7d686a32236354e6a98ec8986b1ab435186a5186a3eb4931870b20ae125c65450578d461a9435092631f5a415c77983fd0c2e40ec09682270b460b243578d5925261bf4801816b0bda378a82bc6a30d4a30d47d6812d044e1abc82b926307fa168c16483f70e1635c48a586a49ae335c46ac8497195135c635286fd07ba35c46338c970692388c7fa836b21a6378a6acc6a30d4a1abc82b9263044e04b46ac8d710bfe300c801c6a30d5e1a9482b9263079a400a61ad2c90d4a2eac9318fad044e1a8c09686af07fa168c350922f2076177c6228fbf1ab2121c9498c3520ae0b241e690029f5b1abc35292390d523eb427e92c90d4a2eac35092e10d4a498c3508fad2592440c35652e18b46366c72192e121cd440e35484fd0c6a18cc8818fb50a4a43ac9238d2325c34b8480c4fad8d4a1abc91c86ad25921aa43528bab0d423eb428185051c861a8c7d68d8d25921a9488c833324c61aa435786a7021e08ac1ef86a105922eac1958d6b2486464c5a583b124a63ab2921c6a90a0a140c3528bab20421a8424385a30c2e1abc93191a722323a7488086a72486043c11583df0ad6484483b8d331c024b8465c8e07188a30a47818eb71ec534ce2928d369f5b1abc3528d8d0d4e043c115926307be469c35192c90d522eac3508fad0d4a1a8c6c6926325921abc8d386a10d5215ac1fc91191d3a34ca7d6d03b1f2a168c6cd902121fa3efc5ed8fad2326309474e803d1af134ce35786a7021e08ac1ef85a3090e45ec7df8d331f323eb48c98d789b1b1a9496486a10d52)))) (q (q (ReplayFast.packedGroup 6 0xd410a813104ee0e547745229a5861ab27c6cf1f095a37ba6f5c069015e37aa7afc4fd042a1a8a6d2c6a71b4a18a4356522d8c1e0cdc5dd4cdb806a08545938075067e3eec66d5173a0823b8a8face51015e47d25abcb5705d943d659990f49e4b02b45928f24964f2c8459391729b2b0fdc1d38d94a513082c944922ca0a341443504d2b9a561a8a87cd0f91ebd3b3e7678d109be337c47284ce999d23942977d2ef1f193b9616492ef1dc9303645e8b6f11ea3032944d2891ca147169448e50986f4bbc61b4e5da5de3972799d2ef1e65402e977900a9bcb4bbc6f24eeda5de3bb263ed2ef18f9488e9779222a2eb4bbc8ba51ada5de46b28dbd2ef236d468e97791a2a0474bbc8114c0ba5de302a676d2ef19d9445697791149c3b4bbc70e4d118c621ac26d9d2ef1b6532969778ca496cf125406086a8a5df18c435651dd96d64772806d00d25dd2ce6014915aa0a30cdc8284fad9f5a0bc26f8c0af1be12d5e5b58b569a2f062415b82b11a2d419e9448e50986f1ab461b86290d5d49b635586af24da419c59c83dd04b62d9a68bcd17042a34448434b398d560e7459c528b81a213846f551e3866a3ad48f1928a9a5708540988d2b2389478e0598029042a01d48f18ed4a58718c43584fd3841634b270fc6691c3d45ce6389172972b0f440e18b9505e13eb65c38c5c9c7b1ab45b086310d613ea61e682c905e12d5e1788b3b16ae3ea2810d0211c7a3eb267ace5119ea1a925b0c6ad032232328ebc44120812e062308b80a3d347a48eb4b6596ca2d840de4b6fa51239425b4cb6916dd48f685086670cd248f47e94e479c8e47a4961922919213d7e5ea8f5f1a952dbe5b781bc9c3f1a8c10a90a1247a3a6a85ac0a9216934760348d1ca11b1a8c35d908d072e387a68ecbfd19ed42465f090909fa71a8c14c8c6d02023f4c68e81c6a3230b241e6919099d30cd462e5289a5121a925ddc5d32349397651b8e5d177633a478c8e691cdd450e50b8cef22853a7e10481371d3e312295bc6a9256e31146be4e51975618a4356500ba016394473b4e6f9cde419487d8e779cee39947208bf09e2b3c543568a751a262f0c7328e871ac544867d19120975f274c5d74d018cc616ac6804f339d3a46b2826ca87141229d4677904d1e66285c5dd8e7f17fe3a0c61e8e8521f639cc8859156992733bc6494bab97561a9c93186ad031232326b1cd63153630ec5f851579876358c5f84bab975618c43564bab9756455c357926306ba0f741648cdc97572eac357926322ae0f340c882c923792eae5d586a119661abc93191571ea2431c1e686a91c6a46fc35484791dfe330487e8bdb258a35f425484a30a06407c77751bfa37e43f416491bca37f1aa430c8479258a35f425485032581431e8ab86a124c61abc1ee90c7237e4122863d1570d5e498c1ee91bf0d46431c51b881f1c8a1a845d58f9d106a314463288a918c6455c3578a750d5a32cc8dc9263059233bc1ee8a171ea2363c7248a870d5224d4930916b1efa394c1e68cd720f24aac8d48a091fce49e495f89d51f6e4902863d1571966431c35792631816458435251b988f61a8293cd27923723c648328c01229e453450d904d22f239cc73b902518c1455e350926322ae0fec35484790afa32cc357835d0d4a33f45d586a124c60fec35484790afa0fe483890491d7639ec2348dc30c32303c6be8ccb23d539ee93183cd04ee1abc1ce835d1ea21a841ee82c904b649b473d90d11f8e00b49328ccd171a404267ec6a3231e33f28f5c52b2581455e356915724c61c2c6465157926a207c72286a117563e7441a8c5118ca498c8ab88f523d245ac72586a908f247ac4548f7d20f21a8c1e686ad1966363c5438cef05924a0450490e51a7e439451b928114121abc659825b19de24d440f8e450d422eac7ce883518a23194931915711ea47a48b58e4b0d5211e48f588a91efa41e43518f511b1e2a1c87e915b1afa1a948d48bdb008e140c1d192791c7629d48dc91db1f9a39a44df8fa3224246ac8328f8d1d02413473e8a1b1c86285a69fcd3f14ea46a495fca3708f249e48dc91db1cd24afc51b84791a62186c7e78feb137e39bc7d191211cc54afe4ea914f229a46ac8328f8d1d02413473e8a1b257e285a731ce772356398a872d2811966498c16486a122ae1aa423c91eb0d460f3413a834b06660fbc1fa90e524824ab41da92070d494ab61a582750d5e096c9318f5119fa4ab40cb86a517d60e8c78552078d5e096c1ee83cd0746481c08081071bc20dfc5b981c11a7601b47c4906d1d394a063578cb324c61a843568f51250232cc61786a524c60ed41fa83ef0d421aa423c91eb0d46455c35783a3069609d4357825b24c60b241ee83cd17561a8484591671ec236ec17491fc985f498c16486a10d5a32cc35792ad0d4a30bc8be8b8ea5033234955c60d0d5243f48ad8d7d25562f6c940516187460d2c13a825b05920f747a88f6122c22d241888e9d17d63c2e90380471e1541c6357926306ba0e7435083f9217a43441ee83fb0d5209dc93f907105922f62838c6a908f241c45e38bcf0cc216ac81951a98d4a22f48d44f8da2f239cc73b8bf1204b3904812910aa1171aa48458f8d173e2e9c2818c8e9cc741947318bf0a3533cdc8d44b8f8d5e0e8c1a5825b07ba35ec8688b8ea2fb1aa4319917c971f) (q (ReplayFast.packedGroup 6 0x409c7c68c1d1c6a1a9c0c49087075a2d6260ec035042a30747aa8da5245a37a45dd4dc38c320854249922900de00d47aa833f079a370c68b86a71c6a15f42349283251647246074de99f1a38d2783c6a302023c1a906c331241a37a27aac6ad1eaa4b0a907c6ab056e483a7aacf55032232327aacf550d462fb471e84fd191a43f46be4bed8d4e06246464e3d9c7a1aa27aad2c31eaa1aa40c88c8d0d593d569618f55032232343564f558d5a4b0c8338e511eaa2fb406f8cda97db2fb49618db31eaa488c48486a70b3618d4352816f181a22f449a8e5120ce0854017807509260b245968b2b11ea20d42be8f09214e391c725916b0c521abc5439293142e33bc6468ecf21fa3b8c8998ea31baa29d45cb8d4700820e8c5cd8c950802100c6218e2901de3a52949d29306824b026a3c57d1ca236cc10a80751eaa00bc2498d4717c62fb42cd8a090d56274c667861b067e39746f78b811f21488e16483cd03123b4c31492229eab4b0c83383cd1ca2085403a8f550d4e06246938f1521113d567aa86a92586419c728819125120f3410a80751f7600d419f8b271a4203445a990f517ad2dae31c8c449eab2fb49618db31eaa1aac1649067079a394410a807516d62fb496182c90d4a419c7288197079a085403a8035067e2c9c9438c5d17d62da4080829302a92dae5b58c97200a47ba771c19121fa3b8c8c04f55a58639447aa8075192e46447d44f559eaa4b0c5f68e511d4a00a48338e51042a0f3403a8b69020248242cd8dd7209a41dc9358dd121423b4c9228d7a9d4b2fb49618ea520ce394403a83cd042a2dac0cb8b6524122da47dd8c7117a64a3c8808c45214a1a949338c051bb64b0c8338e51042a0f3403a8b6516d204049048be703d62dac0c490fd17da166c7608bc51fde39bc1784ddb8d5e0e8c6ed528f8b36413483b8ddb251e1ab26edc6af04ae376a935d067079a394403a82152412166c5b481011bae413483b8b6524d61abc76990fe9d4b18cc3564dd7a20213f46eb4f559eaa3a943568ba51a6d3d569619067079a394410a807517da166c2828f55194a0ecc64686ac994b394496190671f762f6c63883cd194a39449618db320ce3eec5ed8c7109360f345f6859b22b6311c1a092930bfe337c5bc8da0988f4b0c1e68e5100ea325c1784ca59da632927aacb6b076a0ecc7aa4ea59d4a0cfc7284f55a4122d947aa9245188d464619f8e509d4b394496180751d4a4a248c84ea58d4a4b0c7288ea505a6317482092c320ce0f34728821500ea0b4c5bb8b7b25362dd41788bb90d5a18d45ea84632586419c1e68e51042a01d42be8d0f220a3b02752d0411ca24b0c833821500ea3eec6be8ee3220231145ee8bd31f523a9464b802922b136ce5f6859b0d5a18a49618e51164e1abc6d992c31a220fd41f782cf0d4a2dbc1e68e51066a01d41788c91042a3eec5b08ef71daa2e547699022972b1a9c5ca8ce9258633d472883350d4a2dbc03a82151f763bdc76a8b611b66344416783cd05e232442be90e1006a33dc0688bfd16b637c474b8bd31bae040464b832b1eb12e5687086ab1e22456c5b58b9523ba00bc79680d09a1f2dbc1e68e5100ea47741d98d0f2412325a76ac3cd059e3b548ad8b5699d31ab431492c31b6633d43568e5119221abc67484fd066a1a9410a80a900ea3e7c7df9227006a2c7a674d2c31ca21a945b78c91066a085405480751f3e0b3c68883cd05e247741d983b51b6633a459c8e51066a08540548035163d2ce674b8bd7241204046878dd716ea2ce26d9d2c30d5a2fb433386352202491476986af20461a9c3198b611a7243f46464d11a5860b3c3528b6f19d20f34728833500ea0bc410a8fbb17da2d846888db31dca3a9487e81970d4e4b1465f8e511f762c845bd91b71a961aba65fd15b1dee2fac0148ed5197e0a4c6ea4d11892633d2911d2230d5d2fb65f68d110d593cb69068f2d211945261cb914897db2fb472891c5042a01d41e686a51e6e04040b5928916d642646e790fd1d661a9a79bc6a51e6e22f472891c51f762fb410a807511ea26fc827833f006a282492890fd032206240cb905b0d5224d435389091f5a34d46508f11008e1ab453a8835193e3d3c51b8f09092a3db47598e470a0622a48c09123258e46ec71b8ca320f238fc73c8fa32242324c8d58e6920ca4b048a1900b20f64bba7d6c2c9238a49440c48909032224d472888bd1f762c9c1e6821500ea23d419f8035137e28247d68a751e42403441a8f09214e391c7828f87137e274c45e8835214e471447a818912123c2472392c721da30340c8893523d21a9c354857d0d56394482d8bdb032e43f43528f371f762fb4504923b1d6635f42d1861b11524604891850323763cf471f8c931cf22ebc8d58e6b25aa3e848f152d5941224d48e288f5237638fc73c8baf13a61aac35489bf1ca228dc96a902120ca208461590f6a583394430c8e351f1a4b02928cc8d0d592e6e35283a7173649425f6c6a5025e3944961905b191a1ab2959d2b31fa22fb2737c71d1d9e1ab26a5c6290d5936ce16483cd1da636ca8f0c62d23c1303e60784ab09a93c663568f191a964b0a78cc6290d5d352e0c483cd05923b4c9114c9180ea0f3416783351f593c56961833f00ea0f3487a504d9eaa198a961d2c30d5943de50b8a1b21ee41348a18f149dd3) (ReplayFast.packedGroup 6 0x483c59d8c1a9da304349618c6d0cd213f48bd8ed10d5532869618c6d0cd22f748bd86ab0b5a328470a91f698db3ddc5ee917b0d563c648e28c6d0a0614147af8fc30d464b0c8338fbb1ca13f0e6508cdf1f864242636c6a3258631b46f986290d5d31b63518f7717ba45ec35591c5194231b48bd86ab258639443518f770202387c5f585ab248a3b4c8684beb8d462f7472882151e0e2fac5f0914b191e3c62636cc6d19be4864757859b2036011c5998bd29d5f4b0c8bd86ab17ba3ddc6508eaf1eaa300c6508e511e22321c5e98ed31bf5300e2498c02a12347148bd86ab18da3ddc80d4fc39f86011c024909117a53abe355823f1d5e2dfa90cd1f317ad483e7aa8e51066e183c3004cdf99be483c90c4f77a2f61aac31486af07461a925eed17b0d564b0c83391c51ca22f740cb80691eee0cdc13a8c450d46085491e8f8b20ee1a941d186af16d634027c5cc450d4639447bb8337258601a401a8f8b015e08540688b85164a2c745918b3117fa45ec35582751e3247142be80d52516458c72883370d4600d40688bfd0d5609d48e2857d01aa4a2c1a5908309b217dc7e18db91b32370c35751638696420c26c85f71f861a948b18f5f1b3131167288f77015e45ec3558275066e4b0c5b0806917ba3c6427e8c45209234e469686af24b634dc78c92c316c213f42d485ab191d34de69b91631b722fda7bbcf1917ba3ddc3518c450d5e13f49618e5100d22c8c58e917b0d5647147aa84931fa6454c5ee85ab1a6d454e60186351da6458c66f861920ee454c63d83dd04b62d2462d8ba71c762cd46b74c458cd218bc8358e149eef3ddc96184931ca2085401a8bdd22f61aac7aa863520d6300c66f8619188a0f7412d8b4918ed311631486ae9eef3ddc8bd86ab0c521abc12d8635174f2f747aa860d174e31142498b1d16464b0c63d8f190afa41ac5ea92b522c649ec83b8fc31c752e9e7aa8ba7174149ee58e8e5124f612cc253903d09b22ff47924f779ca23ddc961517ba2f6126c24c8d36a2f739448bd86a3006a4b0c10a8f191eaa49fc2be82c9066e46240578f771a3a47d28c4d2c323121abc1ee8e5122f61a8c10a86a50b463e840838f5f1e0e3efc7954fa19eaa49fc8bd86a325861a948c486af1be63e841ee8e51066e0b2478c857d006a41f48e28bd704a6314c7aa927f22f61a8c96186a523121abc6f98fa1059244c431a8ed317f2425479a4c538c6a314c5ed80b31eba3ad45fc8fc3206a40dc7c18f6b17162e1c14e4c539d3a314a795cbeb06c23caa8bdcf5524fe18a435792c31e321a9427e917b07ba41dc3198ed31ca218d483e91c516c20cdc16c8c0b24ba0fd41f78327065a15f430d90e922e6463c87c8441078e00dc7c18fcb246e11a46ef810706fa377283ec6290d5e394401886a51e324b0c7aa83dd20fa0cdc6be92c320fa0b64728833716c218a435783dd00622cb459586a50b463c6427e86351da649747df8fd31d9e34bc1958327065a3ebc828861b21d2463c0d68b3d225135f6351821502de35f428185052202375c5fc8cdb206a37ac7ac8e9d222a06a41968fae9afb2d8481e8b611eaa39446be90fd0a5a14ac7ac9035096644da7acc6a31be6085419b83dd00622cb45958deb1f423d648d68e1d23460fd41968faf241a41440db80ef22923a6a83ed27f1ea93c6678c86a69eb30d8474e8beb1eb144a63198e511a6e44a483e8f8301e64aca864c493178d3d7e72884fd1ebe1a8c8808f069a73126c24c8d36a38b4b0c8e286a30d5a13f431a863316c2323487e8d38a38b1ab496191c51ca201bc8648035042a0cdc16c8b290d5633e487e90b51e2e0c947658def216a432478b8325238a39440378b2f19f243f459486ab05b215f4296852b245a3f8c77b8be1188a44e42598d749bdf48b46f78ee7075a2d4a765cecb0d493c5e72890c9216a02cc16c8cf921fa3c5c59486ab1e661abc33b86a51d9614b48f050b59ca243240378035042a0cdc85a8b2f19f22ca43558f55170a4a2c30d8f19206a1a9c2eb91d71fa12cbe24a8479170933e672890c916521aac5b0806f19f239448e290c901662cba67ccb851eaa168c3068f1919f21a9c2eb92b6a45b48b48644fe3842a01bc07f8fe3038e0eb45a74b298d4a39448e290c91e222cbe5978b291f760f346ce824322fe2cc25d0cba11c41432631486af1eaa4b0c1ee8b2f165249fc35590c900fe44347f950c98c521abc7aa927f0d56096c31a90c917f234dc728821509264b0c1ee863300de00d467681890d4e15f48a88dec99db18a43578ed325860f746764ded9ca241042318ded169a03b45ad910f09a937b67aa8ded1bde4ae4307865b0bf9432624992c31eaa16ac6018cdf24fe186435582c9219134e669c8ecb0d492cc664391f517a548b67aa8633221a394410a806f245a00d45988b2f0afa11a467b8b6724de35142208f1f2082409c8cc84691ca212ac30c9082a21b394401a821524520cdc85a4b339ca200d45968b33067e44326e1c6a51ca21ab435182151e0e04040998e1f2489336e1408f589d971a9c0c483e11d95463e5b086a9092615f48c783dd1c3948a603780dd2452419c66d90bd245a409a5b7cb6f042a31b4914806f056e0ac401a8dc3217a48b45dd8c1d16de0854914806f006a42f49168bbb1f1a409c71a86a70312421c1d78b58983b))) (q (ReplayFast.packedGroup 4 0x49fc6464ee996c23ba46468ca12196394485c827724524952865d0cb0b5a32343528ca124061a8c92a905503220fec1138e9ea0ab2d8464686a51942480c86586a30b363ba42d6925524521a841d086610092174c24390550c1a31bc8158bab0cb216a42d58c251dd2301c1b68e0a984b3094602822b1faa35b2914c6a5191a2d8465092030d460e8477492291d2d49565b08c8d0d4a328490186a324aa3ba42e990bd234a1a8474782151e0e2dba865cc8d16c2432c774cc8d1dd2492435590c92492323465086ab04ee1ab4164862924d949265b08c8d24923ba6646865d194132363548191191a1ab274bc39524063a5c77490ab068244d2855c6ab04ee42aa705ce0b0d593a5e3518e971a5549d635181311ca201d401a92751d764a1a5b0cb610d5230dc650c6ad19421a92865c4932195328665086290d5d32866508c6d0cd23ddc8bd86ab258647147aa8bdf1c2a18d476986331ff62f1c8688f8497bf124c2d585a917be32846368f7717ba45ec3558f1925864714728857d22e644cc9348f931d3a095c8f98c7b1b2a435463e8cbd22ea2f5c0f981f707e2041c905926697bf4b0c6508f1918da3ddc8bd8bdf1da216a42d58cb520d613f47288fd31eaa2f7c5fc90410d5647142be917325323dd423192b91c5601e407e8cdf23fe) (q (ReplayFast.packedGroup 1 0x427c7748c8d19423bb40c890fd079a0b246f286a51d6649d2776c6ad191a32841e682c91dda0f7431486ae9bcb32346508de50d4d3ba677486ab16c2) (ReplayFast.packedGroup 0 0xd5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008080800000000004000800000000000001000a020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008080800000000004000800000000000001000a020000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008080800000000004000800000000000001000a020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 85, 87, 100, 159, 174, 219, 227, 235, 250] 0x40008080800000000004000800000000000001000a020000020000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j7.mp hpred)

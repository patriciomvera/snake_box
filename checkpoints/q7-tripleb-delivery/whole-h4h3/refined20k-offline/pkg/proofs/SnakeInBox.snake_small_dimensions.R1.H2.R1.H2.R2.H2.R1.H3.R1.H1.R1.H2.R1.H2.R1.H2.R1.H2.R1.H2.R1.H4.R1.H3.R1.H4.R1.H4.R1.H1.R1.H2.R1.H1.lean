import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x155ea4290)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1ba1742a81d) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be3746d8cb)) (.fork (leaf 0x15e27c4888f) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc3384f) (leaf 0xba56d236))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1c22844e899) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1726dd2a0)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d2394628a5)) (.fork (leaf 0x1762744d88b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021e43a839) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17a2b45582d) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1626bd578)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd619c31843) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da3346288d)) (.fork (leaf 0xe618c29833) (leaf 0xca58d240))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15229c52889) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1568fc)) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a432829) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x12622c41803) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 47 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 55 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 50 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15d6b3564)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x10aa13) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1a228448889) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d636c658c3)) (.fork (leaf 0x10616f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1538f6)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d21a433865) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ba2744d895) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ae35469893)) (.fork (leaf 0x1f61ec3983b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15e2ac5388f) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x168eca592)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1722644b889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21dc33857) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21b43584d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x109147) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x19623c45883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x85)) (.fork (leaf 0x1822c456891) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 49 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 52 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x159eac556)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xbe16c2b81f) (leaf 0x19222424809))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1be36c6985b)) (.fork (leaf 0x12223c46889) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15629c51883) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1776e72a2)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1656c3584)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xea19431825) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1d439855) (leaf 0xce595242))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d22c454889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2b3)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23a472869)) (.fork (leaf 0x1be2844f81f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be3646b857)) (.fork (leaf 0x19224444809) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1822c4578a9) (leaf 0x14be9051e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 48 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 56 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 51 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(start h 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1606b9296)) (leaf 0x1822e45b899)) (.fork (leaf 0xce19431843) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c23746d89d)) (.fork (leaf 0x13a2644a893) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a23346284d)) (.fork (leaf 0x1e61d439833) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x181efc2a8)) (leaf 0x202304588a1)) (.fork (leaf 0x1d21a433829) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2744a81d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021fc3783f) (leaf 0x12789e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1de2fc5788f) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x16ced229c)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023846f8a1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1dc33857) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x19231c62889)) (.fork (leaf 0xe21b43282d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1822844f89d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2744888d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x6a054)) (.fork (leaf 0x1ea2d452895) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 50 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 59 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 53 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x157ea8290)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xc217c2b81f) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19e27c4788b) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1ac3384f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14227448821) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x151872)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1ce19c23827) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62744d81b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1646c1580)) (leaf 0x1f22e45a839)) (.fork (leaf 0xe61ac31843) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e2644b893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x121812))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622a452889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1578fe)) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d61bc35863) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1be2844f897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x18624c41803) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1822c4578ad) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 47 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 51 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x15eeb6294)) (leaf 0x1722dc5a899)) (.fork (leaf 0x10218428821) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x13625c49883) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ca2d452825) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x154878)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xf21a433849) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2844e88d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b635469853)) (.fork (leaf 0x102a03) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1de2bc5582f) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14e8ec)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644a889) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1be33c6384f)) (.fork (leaf 0xee1cc33857) (leaf 0x123896))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762b45582b) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x19e31c61847)) (.fork (leaf 0xda1ac3282d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15a2744688b) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x5602c)) (.fork (leaf 0x1722d452895) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 49 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14a864)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfe17c2b84f) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1b634c4d85b)) (.fork (leaf 0x14224446889) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d633c658c3)) (.fork (leaf 0xde19c2782f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x179eec2a4)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe21a433865) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3a473867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e234466891)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622bc5388f) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x167ec829a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xea1a432825) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3446788f)) (.fork (leaf 0x1ea1d432855) (leaf 0x122894))) (.fork (.fork (leaf 0xe214426849) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762bc568ab) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x2bb)) (leaf 0x19e324638c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1de3b47586b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c4b857)) (.fork (leaf 0x11e23445883) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x2023e470881)) (.fork (leaf 0x1822c457831) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 57 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 52 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(start h 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1616bb574)) (leaf 0x1f22e45b839)) (.fork (leaf 0xd619431823) (leaf 0xda19416825))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3446688d)) (.fork (leaf 0x1e61dc39833) (leaf 0xc8589310))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x184f02602)) (leaf 0x1a631461883)) (.fork (leaf 0xf21a432849) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e636c698c3)) (.fork (leaf 0x2022043e861) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x16fed829e)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xee1bc33863) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ee1dc33857) (leaf 0x124898))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b42682d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1c22844f899) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44680d) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x610a212422843084)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 50 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 60 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 54 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x156ea6290)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xc217c2d81f) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba36c698cb)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x19e334658c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1822844e891) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1736df2a0)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da394628a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1a233c66891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12581a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x14c8e8)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe619c31843) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44a815) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3344684d)) (.fork (leaf 0x1e61cc31833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722a453889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x188f0a2ac)) (leaf 0x1ca324628c3)) (.fork (leaf 0xf61b435863) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x18622c41803) (leaf 0x128820))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 47 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 55 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15e6b5294)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842f859) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x340580a012223846010) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d636c6584b)) (.fork (leaf 0x1021c437869) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17def42a6)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21a433829) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee39c63867)) (.fork (leaf 0x17a2744d81d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1f61ec3583b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2bc5582f) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1696cb594)) (leaf 0x1822f45d89d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1422644a889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1dc39857) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762b45588b) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b435865) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee35c63857)) (.fork (leaf 0x13a2444688b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x87)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 49 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 58 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 52 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15aeae292)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xbe16c2781f) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be36c4d85b)) (.fork (leaf 0x16224447889) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x152874)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17627c4d81b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1de2c4578ab) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x165ec4586)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xda1a432845) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c6384f)) (.fork (leaf 0xf21d432855) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2b7)) (leaf 0x1aa33462845)) (.fork (leaf 0xd618c2582b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1d239464869)) (.fork (leaf 0x17e27c4d81f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b235c63857)) (.fork (leaf 0x19226444809) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x2023fc70881)) (.fork (leaf 0x1622bc54831) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 48 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 51 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(start h 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x160eba572)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe61ac32863) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16a2744a893) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba3446688d)) (.fork (leaf 0xee1cc31833) (leaf 0xc758730c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1558fa)) (leaf 0x18e31461883)) (.fork (leaf 0xe21a432829) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2744681d) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e635c698c3)) (.fork (leaf 0x2022043f879) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de2fc5782f) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x16eed629e)) (leaf 0x1822f45689d)) (.fork (leaf 0xd219c23827) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023846c8a1)) (.fork (leaf 0x13e2744d88b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762bc5582b) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0x11b806))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14227c4e821) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x73066)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 50 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 54 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1596ab292)) (leaf 0x1722dc4b837)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b6334658c3)) (.fork (leaf 0x1de1bc35867) (leaf 0x11d80a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1c22844e821) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x176ee62a2)) (leaf 0x1822fc5789f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b627c4d893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234467891)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x164ec2582)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e27c4c897) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21d439855) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1d22a452889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x18c7112ae)) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1ac2582b) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4781f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13224444809) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14b68f28a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 48 3 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 56 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 51 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 62 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14b866)) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619c32863) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1a626c49883) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61d439863) (leaf 0x11f88e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x180efa2a8)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d21e434867) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e635469893)) (.fork (leaf 0x1021f43a83d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1de2bc5388f) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x16bed029c)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b22844c889) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ee1dc39867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1762bc558a3) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xb5563234))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14227c4e899) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x5b036)) (.fork (leaf 0x1ea2e45a895) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 59 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 53 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15ceb2294)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfe17c2b81f) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1a224446889) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17aeee2a4)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd219c32849) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3a473867)) (.fork (leaf 0x1422744d895) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61cc3583b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1622bc5382f) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1686c9590)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1a432845) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13225c4a889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3446784f)) (.fork (leaf 0xf21dc39857) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d62bc568ab) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2bf)) (leaf 0x1ce324638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1be27c4b81f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ae34c4b857)) (.fork (leaf 0x15623445883) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x20238460881)) (.fork (leaf 0x1622bc48831) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 49 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 57 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(prev h 52 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(start h 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x161ebc576)) (leaf 0x1822e45a899)) (.fork (leaf 0xe619431823) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2744c895) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1a23344684d)) (.fork (leaf 0x1e61ec39863) (leaf 0x120890))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023c4748b1)) (.fork (leaf 0x16e2bc53827) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x185703604)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21e434865) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3646a895)) (.fork (leaf 0x20220438861) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x150870)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xce18c23827) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3a472865)) (.fork (leaf 0x1762744d893) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x106a0b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c22844f891) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b23544c859)) (.fork (leaf 0x15e2444788b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x640a813024043084)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 50 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 60 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1566a5290)) (leaf 0x17e2e45b897)) (.fork (leaf 0xc217c2d857) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be3746d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc3382f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1422744c821) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x172ede2a0)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xde19c23827) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d239462865)) (.fork (leaf 0x1b62744d88b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e434839) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1da2b44682d) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x14c868)) (leaf 0x1722d454839)) (.fork (leaf 0xd619c31823) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16a2744a815) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da3346284d)) (.fork (leaf 0x1e61cc31853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1622a453889) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1887092ac)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23a4738a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x14622c41803) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 47 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 55 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 61 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15deb4294)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1021842f85d) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1a22c448889) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d636c6588b)) (.fork (leaf 0x10a16f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17d6f32a6)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe21a433849) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1de39c53867)) (.fork (leaf 0x13a26c4681d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023e46c8b9)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1696cb29a)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be33c6584f)) (.fork (leaf 0xf21dc2b837) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43582d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be35c4b857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x7)) (.fork (leaf 0x1e22c456891) (leaf 0x14ee9628c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 49 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 58 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 52 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x15a6ad292)) (leaf 0x16e29c4b837)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14224447889) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b63346588b)) (.fork (leaf 0xde1ac2782f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1776e75cc)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1ec3983b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622bc558a7) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x165ec4298)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xca18c22825) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1be344678c7)) (.fork (leaf 0xea1cc32855) (leaf 0xced96242))) (.fork (.fork (leaf 0xe214427811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1d22e454889) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x2b5)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ec35863) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23a472869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15226444809) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 48 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 56 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 51 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(start h 2 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x160eba296)) (leaf 0x1822e45b839)) (.fork (leaf 0xce19431823) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16a2644a893) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da374688cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0xc758723e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x15587a)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21a432849) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635c69893)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17e2bc4782f) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x14f8ee)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1dc34867) (leaf 0x20238440861))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023846e8d1)) (.fork (leaf 0x13e2744d893) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1dc33837) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a232463889)) (.fork (leaf 0xe21b42682d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1c22844f89d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44888d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x72064)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15269d28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 50 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1498e2)) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc217c2781f) (leaf 0x12222408809))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x19e3346588b)) (.fork (leaf 0xde1ac3382f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844e821) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1766e55c8)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4d893) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x164ec2298)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe61ac31823) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae2644b893) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21d439865) (leaf 0x121892))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722a452889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x18bf102ae)) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23a473869)) (.fork (leaf 0x1be2844f88f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x18628c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x2023f4768bd)) (.fork (leaf 0x1622bc56891) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 48 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(prev h 56 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 51 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 62 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x15eeb656a)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a625c49883) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba344668c5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11f80e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1548f8)) (leaf 0x2023045f8b9)) (.fork (leaf 0xf21a433829) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1422744681d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e6354698c3)) (.fork (leaf 0x104a07) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x16b6cf29c)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722844c889) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x19e31c4784f)) (.fork (leaf 0xee1cc33837) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d62b45588b) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1d632c5586b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2744688b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x5a034)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 49 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 53 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14a8e4)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xbe15c2781f) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16224446889) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d636c678cb)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17a6ed2a4)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21a433865) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61cc3585b) (leaf 0x12681c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1686c929a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xd219422825) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be3446784f)) (.fork (leaf 0xf21dc39867) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2b45588b) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2bd)) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f63b47586b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ae34c63857)) (.fork (leaf 0x13623445883) (leaf 0x129822))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2023c470881)) (.fork (leaf 0x1e22c457891) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 57 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(inc h 52 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(start h 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x161ebc296)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619431843) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16a2744c895) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da3446684d)) (.fork (leaf 0xf61cc31833) (leaf 0x120810))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1857032aa)) (leaf 0x1a631c61883)) (.fork (leaf 0xf21a432829) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e636c69893)) (.fork (leaf 0x2022043c841) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1f63cc758db)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1706d929e)) (leaf 0x17a2d45683d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13e2744d81b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62ec558a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc35867) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1822844f891) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646a899)) (.fork (leaf 0x13e2444788b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2402803004003004)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 50 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 60 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 54 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1576a7290)) (leaf 0x1722dc53897)) (.fork (leaf 0xc217c2b84f) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ba36c6989b)) (.fork (leaf 0x15e27c4788b) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1bc35867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c22844e891) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x173ee02a0)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da39452865)) (.fork (leaf 0x1762744d81b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12589a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1646c1298)) (leaf 0x1722d44c839)) (.fork (leaf 0xe619c31823) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1c23746689d)) (.fork (leaf 0x13e2644b893) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61cc29833) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22a453889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x15787e)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4d897) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14624c41803) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1622bc568a9) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 47 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 55 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 51 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x15e6b5568)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1021842e859) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x12e25449883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da334658c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1de3ac738af)) (.fork (leaf 0x16a2b452825) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17e6f52a6)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21c434867) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ba2844e895) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635469893)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15e2ac4782f) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x14e86c)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1722644a889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be33c6388f)) (.fork (leaf 0xfe1dc39837) (leaf 0x123816))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x11a804))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x19a2444688b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x4f01e)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14f69752c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 49 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 58 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15b6af292)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfe17c2d81f) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x10114b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1528f4)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c234466891)) (.fork (leaf 0xfe1ec3583b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622bc5582f) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x14d86a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xea1a432845) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1d432855) (leaf 0x122814))) (.fork (.fork (leaf 0xc214426849) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2b9)) (leaf 0x1ca33462845)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1d239454869)) (.fork (leaf 0x1be27c4d81f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee3646b857)) (.fork (leaf 0x1922a444809) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x2023fc60881)) (.fork (leaf 0x1822c457891) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 48 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(start h 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1616bb296)) (leaf 0x1f22e45b899)) (.fork (leaf 0xd619431843) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2744a893) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e61dc39863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x184f022aa)) (leaf 0x19631461883)) (.fork (leaf 0x1d21c434865) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e635c69893)) (.fork (leaf 0x2022043f861) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x16f6d729e)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1a433847) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x202384688a1)) (.fork (leaf 0x17627c4e89b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee19c2b837) (leaf 0x124818))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1d232463889)) (.fork (leaf 0xda1942682d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1822844f899) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2744680d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x2102202402803004)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 50 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 60 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 54 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x159eac292)) (leaf 0x1ee2e45b837)) (.fork (leaf 0xfe17c2d857) (leaf 0x15222414809))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1be36c6989b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d6334658c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14e29451883) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x176ee65ca)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4d88b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e234467891)) (.fork (leaf 0xfa1ec3583b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1656c3298)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x103163) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1d439865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63cc69873)) (.fork (leaf 0x1722c454889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x18ff1862e)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1d239c54869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x15224444809) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622bc56831) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 48 4 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 56 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 51 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 63 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14b8e6)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe619c32863) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61d439853) (leaf 0xc658523e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1816fb2a8)) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d21a433849) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2744a88d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1b635c698c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12781e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x16c6d129c)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xde1a433847) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22e44c889) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1be33c4784f)) (.fork (leaf 0xee1cc2b837) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ce33c63847)) (.fork (leaf 0xda1ac2682d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227c4e891) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744888d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x5d03a)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 59 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 53 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15d6b3294)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1be17c2b81f) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x16228448889) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d633c6588b)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x153876)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd219c32829) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1d239c638a7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61cc2d83b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1de2fc588af) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x168eca29a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1d432825) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422644b889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21dc39837) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e2b45582b) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x63e)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21b435865) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x104147) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c63857)) (.fork (leaf 0x15623c45883) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x5)) (.fork (leaf 0x1e22c457831) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 49 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 52 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(finish h)⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1626bd296)) (leaf 0x1822e45a839)) (.fork (leaf 0xe61ac33863) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1aa2d44c895) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da374668c5)) (.fork (leaf 0x1e61ec39853) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ce2bc53827) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x15687c)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21a432849) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235462895)) (.fork (leaf 0x20220430841) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1508f0)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xee1bc33827) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b62744d893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e43b839) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3582f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1822844e899) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be3746d8d3)) (.fork (leaf 0x19e2444788b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 50 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x271a1b8c37106da0bb22bec37506e60bb22b1c99b14490d061a0834705e1150e86790de889b11347804537889a3bfa296c44d1df914962268efa8a47113477c438b8716384a290c38b1c21147e1c58e0e8a3b0e2c70645058716382a1e2c3c51c0913fe1e28e0289e70f1470044eb878a37fa270c3c51bf90f4e1e98de6898b0f4c6f244c187a6378a25fc3d31bc112f61e98dde8977002c6eb44b98816360225bc40b1afd12d62058d7c8967102c6bd4497874e357a1ebc3d71a9d12261eb8d4c87b30f646a0442387b234fa1d0cd3108460e8469144878846347a242ca2119962892240cb6b0c821ffa23dcbe7013e11de20d811088e726c452d8a1e88e31f0c64687c088bb1a4c5e0885e88b70dec17644598f8e1c7c3c64453863218e44d3862e889f04545f3444d9dea000477b44299bd21c9c6f5402d97ce04440168116884f2eec57644219aae35641efc64317d5028e32d80a317d90f4e6ed831d1bb90f166fc8dfb02d31cf45f6816917e90e966f48c3b1bd50e3e70a8e17032f065c3af8be88717381c1908e0887131a1c06d8bee8207371c6e28c351b3503fe6d780ff1b61002e0058dc11b5e36c41c3800b07ea102c6e081031ae236046c9800b08160e9c6e081031b86369c6d48d9b1b1e35fc2138d6e870f36146188d86820736c46d78d67184a35a2005c4290206102c6c183f51aea0f7c6b283d71aaa0e2c1c4838f074a0f141c3800b21ba436c672400b801633ca1c3c3871a010f161e28d0a874b0e9468c438f871e34a21c4c3891a710e2e1e98d468207102c1fa83a707ae0f646cb8d991b0a361c6c08d711ae6359c6b48d611a9e350408183a1071634846918d1d1a2205cc68741039a6234ac6968103084110a620583f5074e36ac6d68d9b084a364c6c08d73084f357c6ab8c1f1ab110966cd8d85185a361a211c4231a1a0c5c687442387163442210c6d317cd102e6bb831f1af10fd61d383df1ac50e9e1fa840b074e0e841c58d331a6a34b46908d231a3a34440b88d0e88170f646a143f587ae35421efc3df07b20f4c6a243df87ae354a1eccd3b000634f21ebcd490632352a1e9c389074e34da1c4c38f0712349a1c7c3a5071e345a1d2c3c5074a34221e2c3c507a6436c86c8ce287a7002c67843c5870e33fa1d3c389074234921c4c38f071234521c7c3a5071e341a1d2c3a5074e436486b8ce0874f002c67743a5870e33f21d0c3890716344a1c4c38f071234121c7c38f0742435c86a8cde8743002c676438f870e33ea1c5c3891a060e2c1c790d321a2336a1c7c00b19d10e2e1c38cf687130e241c590d521a633721c5c00b19d50e2667c838797c633d2005cbdf19cd00260048c8100150d360048c7f00150d260048c7d00150ce60048c7b00150c8e0048c730015001e0048c57001500160028c11000d0c860028c0f000d0c7e0028c0d000d000e0028c0b000d00060008c0900050c760008c0700050c660008c0500050c5e0008c0300050c565f28be117f90bc65f18bdf17f50bbe5f08be517f10bb65ef8be317ed0bae5e8800a85d32f3c00542e79796002a172cbc900150b8e5d1800a85c32e8400542df973e002a16ecb9d00150b5e59f800a85972cf400542c99676002a15dca7700150ab6538800a8557240400342a991fe001a153c8fd000d0a9647d8006854723e400342a191ee001a14fc8f3000d0a7645e8002850f22ec00142539172000a128c8b500050926455800a847f1d4c003423b8e9e001a118c74d000d08be3a58006844f1d2400342198e8a001a10bc743000d08563a0800684271c44001420f8e1e000a105c66f000d0826336800683d719ac00341db8cd2001a0ecc667000d075e33280068397198c00341c98cc2001a0e3c65f000d06e632e8006836718b400141b18c56000a0d6c6290005062e3118006830b188400341838c3e001a0c0c61d000d05fe30d800682fb1864003417b8c2e001a0bcc613000d05de308800682eb177c00141738bb6000a0b8c5d9000505be00385d7000905b600385d5000905ae00385d30009056e00385d10009055e00385cf0009055600385cd0009052e00185cb0001051600185c90001050e00185c70001050600185c5000104fe00185c3000104f600185c1000104ee00485b7001504be2d88008821b16b400441098b020022082c42900110406213800881eb109400440f388460022076c2f1000903ae177800481d30bb400240e785d60012072c2e70009038e172800481a70b8c00240cb85560002063c2a9000102de1508008816b0a7c00440b383060012058c181000902be0be8004815b05ec00240ab82f20012054c1770009029e0ba8004814b0514000408b82860002044c13f000101e609e800080ef02dc0024075816a0012039c0b3000901c6058800480df02b4002406d81560012035c0a9000901a6053800480cf0294002406580ea0002031c07100010186037800080bf01b4002405d80d6001202dc069000901460338004808f0194002404580c60012016c061000900ae02f8004805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x389247fc3d71be613fc29084c5871e387a1ebc4c511fe12d46df83d7096e36a247fcdd5096a36e46d78db11ba6371c61b8dc4896b0f5c6d28da3084a0f661d08d8a87af0e8424b8d90874312d447f890107ae0f6447e83a0920310846ae48ff91c635b247ecd2b0c1e34b247dcee7000e3ba247ccf21000a3c8a47bcf2f124a3cc247ac8f517ce3fc420f8fee91eb3fbc5378ff091e7419c58690688d1f1a3c84b883d21291a3e3478bf28eff42fc1a690c08973431c00490c8896f125c6ca84b911c60fd46b84497896e1dfc21084968eff238c6b7438f9c2a0e3c5f7877f1c2d23c678a8bf505b63c4a10fc21f17d923be2f082ef122e287a476cbf3085a173a475cbeb16d21c943fa48e78bc22d42471cd67014235a2470cdc51b8e237638488db8e060c5246bcf5f1ee63dd47b28f671eb231947a848c1922628f42f589488cdf17d451e866e917b2da45ac48bb85a20c2415748b9919a254245bc829104e16da45ac00105fa0adc157487b97d61c945f58b6910f61fea458c7fb17d522be39287fa915b2fcc15582a3151922ae33a85e90bc522a64d686370c5d2286339867505dd227e4848b0315e5226e12882ee912718f418c89ad0c8e1b4a446cbeb16d61fda441d043094e411210bc7bd042e062c18a488197e62a3c65e8a9090e32f9c0e582090dc10d864e08bf0842f1ee410b87bc86b70d841ad82f0909b227439a87b890932f9c44e87b90cc21cbc326831488b70ddc22d484595de32d457b4841875203941d7483f85b2122a3c4cbe9032a13bc0de47698f122fa20cbc1970ed22fba10ac215044e1eea41ecb7917d520ee5f386e3102620de377831484c32fbc0fc81a70b460a2c130483582ca087a418c919123e0bba417c49d093e0bc2410c0c501920bb2225c44b08920bb2271c4e309da2ffa40ccbf111a628cc4d28b671005204e5f386e3038e1b7a403c26304da315442f480393862fc2400c553086a15223ffca8b17e51fce4fc89fd06291fc60a886168fdf2fcc24f815108cd1f9e5f9849f02a211a23f1cbef05221f860c485c48fbf2fd4167849d0fb3125461f848e8fa729545308c008fa30b3c1e383aa8e1b1c2c3868c008bc326ec2f047b7921a0bba3dac9b90f69094e12987b5921a28823d7c67914551ea633f89bb14411a3e84a90970d1e2db45f847a78b6e0c54460894e8f3f427c2bc90a08ebf14243af479b8f8232243df47958ea218cc0dc81c70d711e4e48789488f0b393c732478394c628aa3afc2d9067d1d4e326881c8cbb2fac3208bf0823304645f3429d93962fc2129c253053a2522318cb810cb917ee31885fa8ea307ac0ec86b88e2328f4388474f84c62fba353cbe70522046a350c6a10d4e1b8a3a6c1b903ae1b923a5d07d067241fa38dca3d0e351d2662782628e8f2f9c145811a8e8b3ed41df8fb68e87046c5f34741862a23344e5473f913a2284227473d885e2fca399cb811716188a08acbe718420452018c03117d22c2c39940a38eba2bca050c0a101462f9a39dcf891f3d1ce63ae8b2d12122bca39bcffd06463ffa399c03117d2241c3ae8bbb0e632cb457c470fa14a1c3a396cbe705220452390c82117d91c6e33c8907144e1c5e66c862c8e231a145e0890714450d261a490b08e1f0d2485746cd8d9a2fc2383c6790d791bf648889488df72fb437e8bea858b0b1437d46fd904e208237dc8d717e51b6e5f48789044e1e1a36cc767177a2bd2369c6730c5d1b463428bc114491b361cd8c5b07391b2e3e487cd18011abe19c86ae8d67410c25090448d5f137c24c84fb0a4d1a3e84a8559212d1a1e4bd8c8d12f119be4a48cc5128d0d268548349215519b648689b9118222fa330c66117cd199651e867914ce1992335ca3d0c5919a62d185a5147a241c3164667977619964888a228c8726dc321466393062c444a546618dbe3264370465f97da18cc40b82e10cbb2e2c600465b8cfe1aea325c9070bc919165f781fd0bf917563ae8af884cb28f4132886d0ba9190e4da82ee8c6720845f6462d8cf218ae5318a228c5321dc5f5462783d608bc18a46239302260c600426597de099422788810c431aec64c86b88c3f2fa430e87190e3e0bbc18a890d1182252230ecbe90f0e32bc3c2461b96fe2e24600461991ca25c230bc46718b611a230ac973198a25c2309c86d0ba918464698b67151517fe1328bee8b5316a45f845fd84c22fba2fdc9bb0cfe18ba2f3c49118c2124a2f2c9b114b628a22f0c9b905dd177e2d185a70bbb2c2c3ae8b2d0bb72424578426b84d62fba2e9cbe910da1d9c2e945d9920a175e46389488bab28f434286ba8ba72fa42fa8b0b0f0d0bee17d82f505d9174618a85b711be25e2043c0870c8a2fc22e7cbf308c611ac057849d05e1160e18285828b9b142c28687b8810702040418b6b17e1172e5f68b91102d172618e87190e25171e5b58b528b8b09ac62882648b7f16fc45945c3877a0ee417845c197522d9458b8bcc8b7f20f441d85b68b7b21c443c8c008b772dac5b783968b732d6466c8b548b6f26144bf83148b6b2fbc2ce8203034e09822d8c42f0a9116b65298a5d180116164f585848b570e041c182ec8b530a944e3858593de0c522c1c2ff05d9020e04187f48adb15ac2b6881c8b03047c09082f08aff0dfc1be82ec84532fb41148c4104490a965f889c3054a) (ReplayFast.packedGroup 6 0xe3e479838f0a0a13846f68dc909790e3e1c78e1891e736cc3bfcd891b39108668e84208a87346c21044b98a8612e43bf90c4897312e486645438a8623cc3bf90c291e712e4865474b8e9641ec47990708e971d2c84348e391c641e4479906e91c71d2c84248ab915641dc479906c91571d2c84145378a6e23d47fd45378e6e4022296c52d11ea3fe2296c737200d149629288f51fe9149639b90028a3f147c29288f11e3d149647c8f2c8a3f23dc79d451d8a3a147c4788f1c8a3f23e4795451d91ee3ce2279c4f30a3a23c478d451d91f23ca2279c8f71e6d13ae27584f311e23c62279c8f91e4d13ae47b8f34889b1134275895f1dc913ae47d8ef2897f14dc25f895f1dc512fe47d8ef0896714b4259895f1dc112ce47d8eee89131494244895f1dbd122647d8eec890f121c28f80c31be213ca243c38f1c39108e211851d09d612fc6f74423871e386a210c4b311c610842448423090e23f2394c72917d520c638e8712883f29bc20f8be68b7f0a5c41882ef0c1222aa003c0070b7d290e5f781950d8d251e1a68ba7179924d65f78895128d11ae5b48bf316de2dac49a846a942f2fd42b4893c9177000445d4147863a10cc0a6814694270c6405d809900f522a618c88a8941f03640fc828b0b46069c1364a0d862e22aa504c319013a01ea3f8cbf3093e1fc2157c001056e10c41574a07863202041b4807a940b0c740cd8163028d1a863508be68cdb00043364a0186321b4a37dc1fd0df5116622c8be893ff2da45a949fb9b8e1bd46e249f7875e31841d8411b97ce016c022811a914f0ecc61183ac8ffb288464f8a2884cf2fbc3a78c4704cd1fee5f587fd19221fea004c8a700122cd45368bd2822b045408c474d8e9a2f9a30bc61717e502e618f80b88917122c5fa481f903e2fb240dc81b17d91fe63fc8bea8fef1fdc5f549f58ffa2faa40ec81d17d922ce00388b28f1f1e3c5f44397872e2fc245fc001117d27ce5468bf28b5f0d342d7485990b22fba42bc85717dd19c618f8670939327245f849c5938a2fc24f8c001055d271e4e38bf08c4b000c312446388c62fca215c31d028d0e561ca8bf087330e645f8439b87362fc21cfc39f17e10c8e191842a873b0e745f8475586421d524f6c31900f527ae18b802e85e70014179452788d62fca230c46117e5119e2338bf288cb11945f9446988d22fca246c48d17e9125624a8bf48927124c5fa449189222fd219cc3390a4d070e0e18be8837b06f45f441bf837e2fa20e0c1c117d11c4e18e87128447088c5f64225844a2fb2110c22117d927a65488bf28f171e2c5f4478d8f1a2fa23c3c78717d1265e5498bf290bb0d345e6485b90b62fba3fac7f517d521565448bf28227044c5f3411182222f9a374c26717dd09a61348bee8b8b17145f746e58dca2f9a317c3190c5d1b9e3748be68dbf1b7c5f346e38dce2f9a370c6e117cd17e642e8bee8b671b8c5f344c190aa2fba254c0090b65128e25184a917fd12d65f688270c650f6618e81fd0e261cd45f64041808217e45f440c38982030c6e781031b8a371c6e886f517ce36c46da8d9f07b236141c48d86870f361434b8d868187265c25a8db11b5e0e1c25a8daf132e030c1ec8da11b1212cc47184210912108c47e84871a36305468e43879b36367c1c383d8818736140618d8693bf0a2c13649dd97de215c659885893b72fac3208b6b0e4e1fd20ddc1bb17d1272e51b86850909270e184830f05d9270606b80d105d926fe43486410d7d26f650f8cc71449268e5f3829900a604423e7ce490f9e392a308c61117e525e6531890712f110e621c82ec934300242cb85b2822f045c5f345e3862e242c30585e2933b2bd46648aec91fb23f469744b5896a36e2347c68f21392666347909a932f12d46dd44218842356a471c8e31ad5264e5f6809f0532087a4c8cbf111a629344e1498f97d618fc4c6cbeb10521fe24c5cafb160218c24c4c5150a022ffa4b6ce9f105a3a824b5cbeb1802240c41587f890673a7c4198ea092cf28f43da8a2112260bba4b2c5f7129d258e3ee81f5062a258600282f092bf3b6c1478ed892bb3ab47578e9f1d423a4c6298e8a92b73d944c38f66902f205c5f64959912a21524a3c69310a914362868bf4927b0b6424a49378b56152249ac2c317e124ce52a8a1e92632fac5ab88050ff122e62db88b9062924ae06c859f04d9247e0b2888f17d9240e5b28b6118012406596883115d923fe4f689e9180122965f982bf093a119a44ccbf30586154c231483f97da027c2bb821e8ed72fb432c85ca8a27144c0c684dc852f1d8c3b582ee851f22645f7828f052e2fb44528be68d8f2fbc139874e84c72fbc13982630977081410182ec896f1dec3be82ee892f2fcc21a84e708c5123e2478bf4884b146441f440b862e178a1fac7770ede0bba1e9c909160625421e2cbeb0ffa329c3fc43a797d62da438e87f4874b269c4d182ee87172f9c2278c23023503fe1dd83b717fd03f65118cd1143d002e1d288ff07160f141eb8df707a612dc24b800b074e0fd42058dd71b8a37646c2842501fa361c6e3869d1ab103f66af8d7301fe361c6c28dc71b8a359c6b480fd0d8e2f9a07fcd811ade35fc6ca8da701fe36f224bc4971b1e12ec0818da2896f12ec08184b71b4e36fc0058dd891ff0e3c71043a59c6a38cc47f8e23074a))) (q (q (ReplayFast.packedGroup 6 0x25da610cbef04e606242ff4c0597d6209c602473996161ce260fce490faa392a5eccbf5205e1acc54f903b209e2f6260bcf03058a3c1260acf0311aa3c125ebc49b17ad18465f98b030e461842608c27704e22ffa415c82510552ff65fe8bf4981f23344a882a90539303618a88b9119a321c4a74c0b883e10444ba8c098c1a2f9a603c72517d130165f5827904e622c438f8be898071c4c1774bfd85aa1f62118c2311161145e28b84a897f70bbc38a8712905720ac60042179f5a3f0a03ec07d13d905ee0ad815502f6085a5fccbef05222fde0d085fc97cb0a2c3224be38b6e0c5446f897a97c3233c4a6417f8f0e05fc3c64bdf95fe2c246004bdd852e2bba5edcca30ed12f664af88f9069229c4262870f0a412f565ea8bee97af12645ff4bd584e61f8a37dc1fd17da2e5464b86fa97a7239446488be97a320a418a4bcf82d2122a281c50317e92f361498bfe97970a2c5f34bc9861a0c1c25d4bc58eae1d6c1774bb99cfa3a4a5dbcba5197e2eca5d8c5f317612ed64c28ba497671814596897697632c2c5d5c94b197225325d2c605165a25d25d1c82910390f4e2db8315119e0f4a5d0c71f0fe9140e24c850309252e7e414865110392e765f38a6917ce196430686de96b717c44a58b5b030a323c3604b9b8c6a18ba5ccc7ff0462265a5cbcbef0bfa3114374418b8be6252c0c58768972b2fb43978827103d2e4e58188d30e8325240c089508b0b2fc42d485850c7e1d025c7c5f10dde1b025c6c585062a23344e446fb83fa1bec5f64b8789d2144a5c2cbf111a62ddc4014b838bea2c544a444fd89fa13725beca4b0bea2dee32088770d752de63ae87790d8e2fa25b8cbef04e20a042e24b6f97de09c413f86e88df71cbc37d4b3990da2ce24c9cbed0aee059c4c94b6d97ce036414581108ab32dec2ac8bf096b706140c086bc969f1fd40ec88b096931bb431d86be93232fc45bb8990968f088c61e8224968708040ff8aa296832fb440f881d0e5e19342db4b3f8ad215e45a84b3d89160ea40b48633814218ca4f2c2db13ca0ea259dc86716731d6442f42df85be300255fc553157d2cce5f481bd1872070a598cbf105820ee41cf4b2f834e06a422d4b278c9a1bb43754b258bd6102a591c7710eda0bba58fc19105d92c66050809f0dbd231646288d9117d2c5e20880c107c91d964b88975053e085a3b0c7650ec20bba588c43308620bb2587c16308552bce3b98b2d15d92b3e5f8863916ee2b3a554c9c1155107ae0e481eb0dc92b3e5f888d314dd2b365f9899713d2233c3918314854f27a415387fe95971c8c3fb4ac9919222fa563c8670ece217a562cbf10c7e1fe410589c68af715bc2bd8b50958710b421f8bf315832da45a94abf8ab22d4a21cc43708712af65f88ab1155a02143664abb856a27c255cc2d513e12ade0a881c0956b08040ff82ec95670ae44f84ab183be078c2e1416182c210aa557c447088a0bb2556c1df03c60bc2555c0d9155310441f2483d8aa615223ecc7d917e9156641e855917e52a9e5b38b52954b00d40d289ea949b110c5364401880229345f84aa386220c4c1764a779f863f143a28fab1f1a3e5a537cbf11466200a2e0cbf50936158424a434d94760d3443c85c094db2fd42bb8165091529ae5fa82f1105e056424848aba08e22aa533d01f206514968078fe50a4929267dd8fce948b3e4c7d349b79ed63e02244c4891ea9258e7a08f5491f73d047ad48f791f623da47ecea51d7523ce73c8e8e91e339e474a44e189c2399217dc2fb1c811dfe7148e408a470bec71d44eb9c5238ea244c77f091213ac2918f0a8eff23c47a144898efe12245378ed08eff1b4c5368ebc8da714145358ea68a0b14145338e908a0b14145228e7a8a0b138447e8e6689c30e3c2828e50871f0bec2708e3c85f712f41c78e2a805f003c006831700aa0bec017407b8632031404081fb00f519563ea81ed12c519264db86350632195436945fb863219242fd474b90f20d345248b1716ea2f321d0c3a114ed108e1d08db5084623cc6e644bd874212f43bf8db68d1f1d2c3474a738e9629ca4afc95f14e52a868209052953f40fc8294a9da02e40aa54dd01720512a667ed8536952f3ec47e44a959f623f1a549cf891f412a467c58fa0951f3d847bb4a8d9ec63dda545cf631ef12a2628f8f4c889b3b142264a879d8e1132541ce9d1d612a0674d8eb094ff3a747594a7d9cde3a1253dce711d0d002e0058e5c94f3002c72d4a779b6a12f21d0ca770742363253bcd891b4112e685a84b88a4342cc25c44ffa16a42ea262d0b32175030e0618e44890f030c721400b8186002c72343d7890e38b2061ca77098a148427f80c307ae37d253bc4871c6129d62438e2e897342dc25c4349a14e0d22347d0930d1d29ce848868e9333423c4cc4a71a11a26623a5d0650e95257e831874a91c7418447148f9a0be238a455d05d115523d682d88aa8a6f3fb429b452d9fd614b239bcfe90e6e23d47fb47378e6e401228fcf110a3d1476787851c89e73c3427948f79e1213aa478c52311ee23e478388f11e2d23e647c8f2491ef23dc799444d9dae113225fced5097d12ce76984b291f73b3c244452394de148c47d8ecd12be3b7247dc8fb1dd529be75c8a6d9d4629ae7468a679cee291673188fd9c9a141671c84e1871e389a25ecdcb0845) (ReplayFast.packedGroup 6 0xb5455d40ed81da0bc26bcc89516752efe04e8a068a8740bc54f895f0692150c81d904f11f229c43878bbf1a6935de0c981ba9aeb2fc41ca8c67072d0f4651f841f07a228a269bcbf116d633d25ecc2c51a7a22fa54ccbef0d0a2f044ee4a898cee17e22a1c54317b129d669b8a988a4b402c69b85249157150c45548f58a8623d239bcd370e6d10a62148a7491ef305447b44f3982a13ca28ecc150a39121e60a8a88884310a424343d788520f5a17dc42108520bea061c429018512262108429182a1222282c42908421412291c4210852148a369c42108521b4c75d44e188521084270438f885210841c744bd8852108425e4103885210840814a7d801629f253dc00b14f5257e2a1895e8d1f150c3474a738a8629ca471c54311c523e62a188f8953b402c54e4a9ba0162a6a296cd370a5914de69b8fdd0a6d235680590128cfb402c80a45958cfa1a041774417949e2172162c8d5058a2fc214dc5730a0e105c14d8595095135ce0b2842a9ae31a344dd8a1e9adf0bb422d8d6d85aa0ea265cc869197135ae0dd80510381066e0cd819f05d925664ac8bee98672fbc1348c3304d535a65f882ef1ab6231c4014d678cea1ddc5924d65834e06a417649018ef224026b1c95d1ce639f26b0cafb16023002421c84710860c526afc829078935765f48273032a06ea65cc8950ee6217a16dc2db17e927164e28cb9138d356e4d589ad05dd35665f380c1022d32965f4878f194a1da26abcbf106c6170c3664ce9946e33a26aac28f113a08921e4c3c107922ffa17ec2fd06060bb26a9cbbd15e535466e386f51b89327e5f88f8f0e8a327a6a7ca7905dd353614482689a9721dc3c34d4997de0a2c05f86e89a8f1084214838f0f9e1e126a2ca370d0628826a1cbef04e60654135434586860d145ff4d4194b628aa69fca33144134f6482890b05dd34ee414864d103512c62588bf49a7310341b183a89a672c0c57b4a7997e62d9c46587fe801710a453c8d391c6e305c699800a9a73121c0054c1783ce388a214cde9182e37a46f58d3908522faa69cc15317d1305e5f987291bd5150e5969072884310842fb8542982b305460b8bf09a6f3f845288fde9a6b42f425c4d3387ae030a5c6cb8d17e134c634686530c5d30865f780bf05223082697c0bf03263422696c1951a57142426e4d298f9e3892693cbf505b23496284848a980f2eec3fe427984f2301c3fa4d238326340a0d9cbf10c7e27f41b041b1836606c436f404b809600c44f54425884a2fd256bcad715aa0c52690c3f907fe2ffa0d1c1a103462bba55bc1df156d03ce08080f3075d347e20183e497ab2fbc05f8bd49a3b320459882f09a370bbc1fa86910c0e102a28dc51b0a162bda68cc2cf0772229a68bc05314c62f9a68ac2ef0e3a0fd41ec82ee9a270fbc1f24d1197e61c8c687c8c90ffd343616c840d0765342e346869105dd303e6078bf0973f2e7c5f64d0980aa340a683cbbb16b9341659689709a0700cc4f54d01947e0fbc513417182e605c436f46e58dca05e436f4cff97e60c5456688cf0556254267ecb9116a933ee5c8857907651bbe37785f1171e323e64786bc97472fb43268ba299f3194c5cd46f38de21bcc6004995932a2bf44a84cf797ce1bb432686e699eb2fc446a8ce98c82200a565cce9191e2b2a679cbe7062a180c41d4cf1965a18341fa876499df2f9c376864d0dc933b628584dc99d7253c4a885f7161a06ea500c653140131165f98c4516062e4c65e4acb97d6209c5654ce997d6209c39188b099cf2c2c2ea4ce597d22c54392861c99c721cc43e8622928f2c1c4a34ce18572334a66fcb2d0c1a25c2151c94b0546252266ec5f70bea27ac66dc19317d12fee5f4875d08b11cae17783f50e562fea117c7f5045e1fe25d0cbeb10ee2e82669c2d313e1334601b89ea830306140c086b899932f9c32c8660843308643dd4cc7905e179a662c09100f9330e2ae86f98a96152237bc6f90dee3002660cbef04e606542ff4be18b6e2f8418a4cbf81620bc2238c7c70e5e11c2606c5b7181932f62db8315119e25423cfc79f17e914362868974996b15ac2a4445997d21f1c38f8459190e1e3a047c08f00f92fde5f7828917ed32ce5b587f8995f1f1c18a4cad8f921ef20dcc1d703721b82655d0372095329e5fa815d093e179a651cbeb105218fc2114ca18aae16ba64fcf970ea73eac7df442397d61fdc65187f887432fb42db88b70ea5040e1d08103084532560428aac980f09cc6038bea991b3d147ac4c898ca60bba240c71f10ee1202574cae916a532065f88085077a1b320f3ce4903ce392a63fcfb507963eda63ecbe905e22ab401c8b3298f72fa45f98b0518f52ede4c28bb698f72fa45f58bf310f61c9441482a702fe0c52638c57705b20ea463883b498bf2fd42478c5f092531de811903698e72f9c5edc09f02211e2e5ed878a98d739243ee8e4a98b715e42b48b5498af39d473e4c5585b215a41d94c3f96962bb23f9cc3f17d9072e0e5872084173ed43f98fb68397072c0dc89c683b3082c0ec89c6988f0a740ed8802988b2fcc4698b031731310e16a848a987f1cbc25a4c3d918e22fa61dc283052a2f5a61bcbf50ac2126c2474c3597ea0884249849b105e12641168bfe98630c3418382ec985b07e40fd82ec98530a0c2ff4c25812602e2611c975197e)) (q (ReplayFast.packedGroup 6 0x314e5f38a6919912f764d28bdc985f2fbc3a78c2f04d12f765b38b5295072c145ee4a7f950629fc74f8ea11d2e3a2c6298e889d631a242fe4eaf97e62da43ff4ea786d60d8c4de4e59946626945154c7b92462bba35ecbeb16d22d3a0ebc6bd03ae1aea174c1fd1a910b7e17482de986b033434a8856982b2f9c6d7838702052a6e61a8bec900f21fc63d405197e6119c0e081bb00a220ba33ec80710ad14de29b867c89e714dc54d44b3896613ca210c4211cad2a760618e588cfb19f454e47378cfa409a28fc7371f763f5228ec51d182a147c7a74ea58a3a3d2a46ac51d1e911cde39b88d48a5b3f642964e2f81ba38ba33dc3890cf62f9a34bc3890d2e2f9a43fc87f17d51a561c4869517cd38ce00a8e3297b3052c5ec4839804220e26f1c9c305da10e46f14cb98cee32e2562cac517d53386206841f08363a545f3436d860e0db46704e5b9496396a70cc99f1c3137e61bc8df88e5305243944a8997de22545444ab7956e2fa269dcd3b17d9342605e8d0895972b2c5f54cdb90d22fbc43f887719b617fa751c90f1879302e2068c0a97a7243c5e94b798ee62de24f2c57913c92a961828aa49b5310c416a8ab29acf24546b342b5888a0ad255dc2ff08822aea506c607141917b64dc8da88bc717b42f14ddda08641144418ddc886f10dc1b282b9117530ae6158bee833b110c0ce49c5938a2fc2691c0c91a453a760fd80dd06f6282245ac43106ee0b5445a477f88521dfa74dc28f1122171274aca370cf22892748cbe70126045a747c3631a193a3646589cc9c4f389c5f64e85924624841774e7b97ce046461781129cf32c2c1514e7791a62c0c4a44d159a2a2faa738cbc11b59399e5b58b569ccb110422182ec9cc7033c4f64e5d9646217a72dc6411c9d39462f8894e9c9f234c5bb89cc9c9b1c643fa4e478d0a2ce64478b389c8b10fc5fa4e43832a2fa2720cbeb0c8221dc4754e3d9fae14b271dc60d0f7138e602b89ea8ac703642b14e3585de0fd439a8e2a8ac70e242b14e33955e334a718c99f1c3138be06f82ec9c5b0a8c18a4e2b8e3a1c4a6b3c6071acd38a63038b248f7f1f2c3df4e27851608a25bacb7510b938860c181790f85387e1478b969c3b11942938153161a1e1a70dc1fd196938665b58dca8d4f2f9c02986a69c2f046401383e49c2b10541f24e1397ce0a2c06c8415022d158e51b85629837033c06a82ec98332f9c08b8c19023129d653a8a9a89c30e3c270878503ce38da3a1cbe7022e306c3a14e119f7e383e46a8fd30e6d04b609686f517cd1cb65f380590e592d1e5a38bec99071afc64186c0995f1f2c6574e0d9b8e37140968d5117cd382e48d8a63143d382648d8dec98cb0cdc7a84a49919622fa1aacf6518ca3d9a1a8c35106aa2ffa292ca490a49244e4d4836717e11ede48987b69c0f298c5e3c60d12e916862d08bc717dd1b7e5f38a630dbd38165318a371455326e4848b0d15ed20765f784c11936216a40dc81d1952206a2acc55917d5380e5fa849f02be317a700cbe70516045a6ffc2ef06e719fc31a83729bfb063c0c982ec9bf70fd45764df986ce2fc44d489ca9bef03a41784df597da3a244b68df39d263aa26a5cbe90bea352a630cbf50a1612446308dcc9be3037455140db9b0a036c6c34def80d22ab26d5ca6317cd1a263448daa993b11cc64e85e49bdb28a464e8a1e99d32dac6744c2599d22fc24d9c921117d20e62c08c248f831f1c39787c0906726bc4d982ee86e726cc32b862e85eb3a7c75088331072300215ac373056a0bd46694deb8352003418280350eb5048e0918125094616024aeceaf12ba3a247494de986ce15bc4004c2b84d230ac2fe4de783fa2d426f2c9b114be26f26f1c2d106ca2aca6f0c0d513d534fe4d28d3e8eb70bb441089ea8bd3182c3ad85e90815377e20f8a63005937762568bfe8bc71d6c2f14ddb947a17d435e4dd9934a375e51b8a20941b1d6c506483597da15dc41a47279d3e210c75041f397d209cc0de41ef83de07cc5ff415382a61c9c5f44dd5813627b26e9c0bb017a0bb26e8c67d20492c4e16c88a690d721ac589885c98b331641cd4dcf97ea142c2454dcd97ea142c24944af895e2fd2587cbf1058230720cec19d161d372e5c88b5c9b930b6c45348e9922e22fc47288e9114d31761d78c5d075930765f8839f183a0e626e1c2c105e1370604f83ae822b013c08a4dbf9b660bc26ddcbe909de36ea6decad700060bc21e3c003078e0bc26ddc03f037536e62c0838a9b6f058c2454db596d61fd26d9c003062936b63428dab947a28826d4c90d1591369e0f781f301fd36964888ce69b472c2c57c4d9d851e223c6ce4da1960633fa6cecd9d17d9343e5f98d0f05dd367e48688be9b3b027c10f4d99851e207a309c5f50c25011e02d8047037d19b646c866c829f2fac0a7814d0fea2da45f9472982b20644215446d82a2127c2364069889e01a4088415382a61ca45f94d9789fa00b442082f09b2b256c7b742a992a21d041544d9391a62c0c4a88b9305530aa418a44fd97ce047c04a811689bf137c27e4d9186c603342068d1283eb392472581ed03ea0bc26c7c41b1b1b027c1d448378dda20da6c5cb690b760b0c5f94d89837602ac0de4c9397ce16cc64986e29b07241c6c0ca3d144535fe0b4848e9afb18342d94d7b824604945ff4abb86ca) (ReplayFast.packedGroup 6 0x3e747d68fc309e62a7c25f82730472366c1c581331b8e138447988fd11ee258c4db8f991f563efc2968dd12076413c47c868f069234d4387899911ea412c81b90230a3e29147c78b6b12f907b651e89b903da2fc4463844d17d531d661d80689627183c02a8976953b0e5c038839e92fb19044e644bf97d22fbc2e28f2f16660a546d3444d97e219047a541ed97763d3451e8bf517ce26e42268ea3118e23941b18beb167e2dac32081ec889b2eec0a2814b12023d3451e8bf5137200046759089177621145818bf313720b141288943125a3cf45a88abf1aa63adc5dd8b2d196238941eb80c317de3d345f380db1b62040c0f38e6d14f62fa44228b0d160605140a5890117ea39cc7408a7f1ece121c5f5901b17e6256c06c89b91efa00047b58a9d1aa63adc5dd8b2d196238941eb80c317de3d345f380db1b62040c0f38e6d14f62fa44228b0d160605140a5890117ea39cc7408a7f089a121c5f58f8f20362fcc4ad80d913723df4000849f18ea118c0a684bf093e2f9c06c89b900020a2c7b28a5b12fa1a1c307841516da01a404d8f5b105d12fe5f68e8912da3a5c7308ead1cd23b0473e84bf16253dae2308151029a3dac1458f6514b625f4343860f08f533ae4d988d911ca2fac1b18be708223e8c16d9089108a2c0c80d8bf3160e256c6a98bef01b22cb46588e2507ae030c06d8db10206079c7368a7b161a2fa475b8f7d167e37241d48f291cae34641db809b17da3a245a9896d0ab22d847308b51150239a45c58f671d063a5c7568ec11ed214747a082ed19d60f5c0618e6d14f63a245f6896d15023d9c7308e691d063a5c7568ec11ed214743a2879f1f1e2fcc359901b01b2036c82b82731ce6366c73e8df51d7e12cc7528a8d0e762a547bb882f05e20c840a888e108c2138416188f31e7a23f47a288f711ae23ec7c38f6f1f363e147d68c9f14ee14b42798dd10a8533ae00385c31ce63dda0f6cdc9077e2732003cbe9064205446c481c1006e07b467585b719c6188c44486ff000d3dde00d803100923dac4f583031e793d065f98be717d2003c0a684331e823d5430b8d6b04ea30ec2278045005606fa7b6c165028d3dae7c78bed1d1225b474b8e611d5a39a47608e7d1ed22c4a259ca9d096523de54e88f69ed32a7425f4a87953a2a1a7b3ca9d0899122654e848896272354546873b153a15e484f8f8f0d66415c5f68df517223afc7d184b308221d141b18f45152a235c7c38f9b1f5a3f0c27985431ba214b464f8f851ede3d647a882d916260ea42e1809b1eb53d965f3841106c63d8e04f89f71ec300b42e14f5b85da30c40254f5797e6154c21785269eab2fcc5f48f4105da05340234f5397222d427a7c2d90d0d3d2e7a58bf09e9b2eec4dc8a631e913d2e5b588029c0b19e470242bd97e20bc42e182bd07393d2633c8a3d145525f64be892d117d3d0e41a81f917d93d065f982ed029a2fcc588882f0c2d3cfe0a189a88a1b1424286412797ce02fc09381169e772cb41fa8af89e7310e427384dc9e6f1fe43fa86b902f2189a726cbeb0c82393279ac0d90cf62e7264ac39f07360af464a4f3397ea0b6450b80a909153cc653187649e5f15442d74f2d97ce37ee04f8e0090631cd441849a9965a37ea1b5c36b13522fc2795ced7054e08fc18a4dcb9362372a794c3b300da0ea2793c5690af22d62792c45b05da2a8c55c4f2387d60d8c1f24f2180ae337278fc5e1063a378a78eca231e373364513471b94c61c6a78cca4b0bea1aea78bc36306d6121278ac9a50b8d3c4e5e089b116a13c465f4803f1ab93c3e33b886910bd3c360a581430c1a3aea62bcead12ba25b462b4f0b97ce01641c54d998bfe1d246cc44b18b6e22e42f98baa895f12bc25882f08c0f181c34047bf8c0a1efa421c84317d53c267558e7311e5087e258821e973b2e7444e8be69e0f247430589708f870a3c3e14f0582a6118a781c87f185d054e0a98bea971b056c0b68b8c9b7b18143e587bc9af32f046bc421f895e36f2053cbed05160894053821e9a4b2fd469285091e0302a424a4eff817e2f9a77ecbf3092e139c057c0af0a4d3bee14782689df30a2c10f4d259a4a2fd277bc0730449373e5fa81671b9d3bd604987429de724445198c069de32bf458e8af88eab1c7c41387c70ea93bbe5dd89111a7d3bb6586891115dd3bae5e58b969dd32eec48d85e49d973acc5a84ec98ab2154c5ac481d97de2ef440e4e57813e10441d44bdd97762f7254ececb10fe3b22061ca9d0186313471f40c38186395a626ce491c96313471b4ee79efa3dec1b589a917e13b965f58b690fe91a063408b249dc72fac5b5864102a621a43fa44538cfe114a770c88f113a3b4c5f74edf83060c5276ec5590a522d6276dc4ed0b5d3b663b9881c944b33345124d098332342276bcbf313e632ec4f44ed583ca07845ff4ed381b22f9a658caf719622bb2768cbeb16d6108a767cbe7082200b2766cbf5084a146416c8c75091939365f58b6b10ee39320f3ce250efe2fa47298e5503ce38dc2754ec797de033413987489d8b0a3c1458c090f791d265f787490bfd375e1d28dd697cb2f945f74ec3931e3af61178314943f1a5c2f08a1e9d770fd43dc4eb9965a1752634ceb3083e31a45dd8dec9d670dac4d28bf0970723245c14a499ab62922716c1d71c59332606c8d6717cd)))) (q (q (ReplayFast.packedGroup 6 0x2f921a1c05b1cf50cce5318f48863728f457e8a2b0fa6298c5308873022e1c3435f40f1813e15ec208836317d22fbc1458beb04e60fbc2e2826b16a60c6c5f780f11c02298c7a4431b8b7628f415c8a2b185a298c0198d891b2d0bd65dd80db135228f43d441ed88fa0ea2079cbef17d63c545f28a370cfe167c24240db965a2eec0a58145000226e44228d53196224047be8bef1d6e2fa471283d701862c347a68be71b62036c08181e71cda29ec0f68fcb12b62c0c5f98bf50d6611d47d182f50516027c2bb8a3d14521ed420f8a610d2e045c016811117d639cc7408a7f1ece0c6c43f827301e6366c1eb80c31cda29ec7408a7f1ece1e7c581901b17e62bf458380db1efa2eec82b8c2d03fa379c7308f1516a6015484482dd1cd22fc47c78f510e1a39f43a28dc71d3225742708ec111e23da428e8a8f0e762a5453a85431ba238f47e18fad1f363e1c7b98f5d11aa3a9479e84b3128a3afc35c8ea90fda3a82079ce5f01e639a479e8e7d090e3a644ae8ec11ed2235454683331d46231c5b5864105b631d44e683bf07550cce2bb879f1f462fcc359901b20ae2fc47c787450e762a5453a880f1eba3dcc7c38f9b1f5a3f0c71e8dd10a86422421788b286372fbc1458beb013e00042e2826b185a3c540128bf11b12170c1d582db117e24b458942f5977607b44dc8ded177621146a98bef165a32c45f48f4d03da05140a5890117ea2c0c57e8b0717ce036c6d8810303ce2c347128eb715da26e420f8a5506360f5c0618e6d14f63a245308bed160e2bf452a82f515023d9c20f8fa30f3e40bc5818bf30d66406c4ad8fcb161a26e47be81451776052c480800120ae0b14463893f12862fc47c787b51e7a1d1434b848717d639cc59f882b1d02398455f8e971cd233a462b8e7d1d8237d47b48ebf11aa12cc5468f450e76235c54a8f8714ea3e6c54f8fad1f8638f46e8903b0a86413c84488f9085e0d9c34784631b4e34641a4814d003207d469a870f133223d482590372046383c64f8f851ede3d6447d8f5111ee0b6447e83a911e6026c3c282ed09d6012c71b83330f4a2cf218dc9b3063628cc25f88d917da2fcc5f489b917d62cfc5b58f15157e2d7421783670c6227943f388e9111202846d383bf0fe6000c1a189cc897f11345f5431b937226cc4b48f5114aa298420f8b0315fa2c1c5868a3d1f9626e45dd87b50d2e2fac59f8bf10e8a3e3c75b8e2507ae030c5f78be701b636c408181e71cda29ec7448bed05ea2a047b38fa32036256c4dc8f7d105639847348e831d2e315c7608f690a3a2a3c39d8a9514ea40bc5f986b3153e3adc5f68bef17ce036c6d8810303ce39847348e891c4a0f5c0618e6d1d063a5c62b8ec11ed22eec4dc8bf1157e1d147c789b305b63e8c3cf901b12b62fa47be800120ae39cc73e8df51d7e12cc7528f5d1ee63e1c7cd8fad1f8638f46e8903b0a86413c84488f9085e0d9c34787e71b4e23a41d48f2906920edc04d8d351e820bb43878031009227ac4cc88f5209640dc8118e0f193e3e147b78f591e8a3cf418d82c3113235d47ab815307be164c4fa887f097d22ce1b388a58fe2369a407c09f1ea231946c7847d98ce0eaa23ac8e50c9624fc45f43438c7e0c52114c07305e103ce5f78be7114a2fac1458b0d13722eec135887f04e609d46f68c9d083e377c70088b302be11d411489b9177637b452a8c9d161a0d0c5ae880f01e508a6114807305e20b3c42087d10756319c5f88a3708f922ce5dd8bef051622941358273193a26e46f68ddf14aa107c13a887f17d62c3441f822b105a01cc1a18bf301e615645b58bf1058614aa23ec641138d11d65b58bf10b860eac23e847508d514ae67485c30a560bc2079c9b917762d4c458815301e50d0e1a18bea914b2fac14589b900022eec34b8c1b126607e40b2883f028e2fcc1a1cb6906862d72295c2cf07550d0e5f5898b10e622ca095cc9f1c1d03ce5f9842f13722eec6f6841f17d62cfc5f7889917e231d475e88a51bb228dc32082c504a2230c29785310a561a5c4e38a910fde119c1e885fd00060bc461d8bb3012a0f2c079834302560c8a459cacb17162fac57d8b01118a262c41588890ff218ec18a8705116522665f9842f113122ce3eb88b29d7b26e45f88c75058a232c2314da78b8634641d7809505e125f651b897c8b270edc5f4858b0b26369c5eb826f166533ae02e8e7a99d32fcc0a8849f08c131d66748bf09523263475e43d197d628dc5b5864103023b0a181c14d08c507b67a68be71aa62fbc06c8bbb108a2c345968cb1028a052c4808aed137200044ad8b0716062bf45f98a3d17ea40bc0f6859f085e2f9418182c5118e09444968bf106de2a445f68beb17e610bc5f8855308c6054c7ab836f17ce03645968bbb162633ac5f88be701b22a741e883ed07ce31d2675c5cf006227ac1ea830d072e1a1c4bb83df14c229543d187a110561fdc5a2881e952312ec59f883c86072f9c5f780d90b3e2f945f6879f1d122fcc21786b3203638941eb80c301b636c408181e71cda29ec5f48eb713723df40008bbb20ae26cc4728fa30ad20de46e48beb1ce611344b68e810fe21d1441e83bf1cc22a0474b85c3097639a47b38ead0062012473e8ec113d637d47b4830307aa0c3475f851d1e7a3d4425988d5151e3d1446b8f591f0e3dbc5488f85152a) (q (ReplayFast.packedGroup 6 0xf62362c6830cfe2fac5bb8d1511963092313cbef04de30a2270c4cf09922ae45fa42eb8afe22ea156ca710e1d03de07b8ccd05590b8e0a68e2e855b28dc4cd81848493152c2a78bfe830b19e452f8a2681ef266c52f8e9480871a145f58b6b149621a44a38eef0c822ef426484c3099e132c4d2891114563be43fa841f00861dcc42b885f048e09cc1758249047e189c70b82ad119a243c1718c011e462652021c9a514962ef44888a2b1dc62fac4348eef0c822dac26184cf09a2132c3b980f71dc62fac434864112221dcc5de8a4b0986134459b804316162be207bc18510be0a3c42b841f149617dc7a686c5186a03dc367867d07ca2f9c0938547013e24c45f6418583762c2c2fa82a317561b140c289ae808706ec6dd8042870f39841c384e0952739841c38d46936f3b9c4db4a7d9dce2a4a39dcee70e750bee1c382fa89130e1c73084888a0b0e1c73085048a470e1c29146d3870e3984369438f870e0e3a081c38702051e16730878494f7398453e400b9cc2002c7378e86869329ec1a4470f94f61c3a7b5cee71f0939ae7308e6a9cd339847344f5b9dce3e1a7abc77316062ef448487309e9b292c2fb86ba9e97292c5c24e679236399a7a0c5b718453be61e28ef89e7301244f54f37845e0a945628f390b6e17c479b8c229e7f19dc41b86c49e7308bc2d4418183022eca798c2a5135d189e152862697a3209c5e8402f806e00ba782c14d08553be63fc87fb0ab23c12736ca3705490a160a987f482530a140948e909ccf28dc5e186851a81397e5e1868510bd385e4348a370d0a189a6f9c91f1b39379e0a989f29b9f170c5f84dc38aee373a6dbc71d1d5d36ae30688130ec9367e2b4883c9b1b298c48d8a229b0f15c476a47bd8c1a2cb43de4d8582d21ee26bacbe9007e35d26becb6916a535de20f8a5f075535d65f4814d1ac713dc0dd4d3596062bba674c2d50759327e5f38a631af9319e2c18f3898cb01d402e8df68be717cc18a4c279222211258fc8131e610566469873c829305640a4842a955f2694733435586aa3d4253dcbf5213e15e48504a058c7626ce4d7823e8d872c8c44a885e847f1afc64286c2846308fc11847e9905a08dc5f646278fd226fc35d817d0c4d26be3fa86270ff105860a6816093172fc44cd8a37138d25765f68e8b1d2e358a354c5b30d52102a4a2cbef0b46290a02dc05b05e124766e8903a922f245c48e82ee81472c2c051493f97de0a2c60d86e880770ff401d493397e60b0c24b491583322c7a487ca371399240647e88f691cf2fcc16188e680f702741b4807a91eb2fbc1458c1b172d239e2a985268087010c35d403b80760c922f4c683123a17a246cca450a49235e1d88c270765230e11b8e731d4239f46f948b397de0a2c06c8b9691530a2c0ca8273017e167413644bd85de20cc45f4389897a0e1e6c28d87070e0e245f34899813e3be2407c8d51eb90d865f88a4b0c820d823f6c9af1b3d1e96487891505dd1e7e176809d075112f625e81031aa236c239ecbf114660a722ddce2f081a3c8a2c9cbf5155e0b646db4543955e281229fc77b0e2506460cc81910b550d7616282c318e904c6098835d064503ce04a80f28a572fa40198d76897f010401f894e866f182c19b447d97ce0a2c7b2447597e60bc416085ce868715dc6c643378d062c9211ecdc30b8608f4178431b85b215dc6c742f5877a02544fb42e597de21a44ee423d905e0bca11cc09f03d903c634b8a3d0d1228ac06c8daa81b712cc7548ebe800f2eec06d8d5313522fbc078800717da26ec5dd82390ca62f9c06c868884731a5c5cd8bea800f2eec06d89a90cfe001a079c3cb13ed01462a3853f0e9d011e1b282ec800f2eec06d89a913760cdc06d8bbb135226ec5968aed0eee03c45f68beb1736028467c8be70c6a21146a98cb10ef22fd40288b3f06322fa45f78b0d1e7e0d8c20883a913ee0b541de83b7000e21fc13980f317162e0440583c513ea1fe47a081530ab20b946b780470a560e1418d8a3d047a2bf435f870d1c2d03ce1b18b3f11ce2d742cf855916d22fcc21785490fce08e417a400781422f9c2088b2d17762bb43bb80db01e22fb44d489bb167e0d8c1d482d513ee2fac31a83190ef232c45f48d5317de21145868f3f06862f9c20880a106c627dc1db83bd17762cfc1d482d517d62fa45f78b0d17162e0440584750ab20b945b48bf31e8235bc003815101e5001e5f989f7077a2fa46b585c30a560b1451e800688eb2fa45f78b0d16a61fdc2cf81530e9e35ac2a285c316061fc21a1c8e716ba167c2ac8b690e9e151425d87e701e50cde51e848486670d9c6d3404797ce01240238e7a85eb3b3c2e140f38b8600c40248343037901464dd8b0d17762fc431b8dd9146e22a451580a1083e2fac63a8b6b1e2a34dc5ae89c706f2202c4fb87f70ff20f2c0a98a8510fe1cf402840f181b62eec4d489bb01e22f9c5318f4881e32eec06d89a91376354c5f780f10d2e036451e848481e3354c5f780db177626a44dd8b2d15da1de45f582f508ea036c5968bbb15da354c3bc8cb117de2fac4d48845161a26ec0798bf105ea027c2bd841103da19fc31a80f108fa21fc16d8b2d06662db4307833712ee25c450189390d7511f65dd8b0d17e203c404f841117de0a2c5f585c516a60b945b0831a88eb2fcc5b48b530b3e) (ReplayFast.packedGroup 6 0x14c41bc8529107a0f947368ac517760c5433e85ef01f22dea155c9a5177637645f48ba10eba2b9c56e8abf05562b144064841802e2fa472689ad1ab6283400b8be91c9a3a1241dc89917d920665b58bbb16a5203615283148b7f16fc177480b9212368a2dfc3170b7d1e3e5f78bbd13b91c4e39a87128bef2fa42fa8b0b0db5173660088851cbd0a1629384670ab20a122d9cbef01b22fe2297cbe90f8e1c7c3c744539786223c42f442b97d62ddc165c7250fe90aae5f487cb0bde1da2018c1fd10ad005e0188bf3002e2d9c4d28bbb05962f74155867f0d06341c5f58bf5054e052c4658921149231d44be8ded05b60d9c637841f19f50b2e5dd89a500622fcc26884cb17da0b2c33d82a1154d0b2e00b8bbb134a28dc24242ab9776269451b8484854f38d45f542a18d0a19e45f28be6839338dc0e44269923604be5318a26802f26940188bf317ba2fd40188bf316ce005c68341079df22a4440288090c0a173200bc50709f62fac320803117e6132c268801704d2390415082a70c4e2fbc26484c3099e2d2c5c8857908220de451b8ab912360aac43f874f0bfe14c425d810710320fb42c68eda820f041c09742ab92362fac3208bf316ce263c3fa8ef9188a202c791845318ea232c5428f3a82fb05f435f42a796ce2cdc5de8b5d17162e0451b8685123628ac3b9888f15f2295442f88651ac10a861e18be684d32694018801717da09a426584d117e60f0c5f38be517762a9a134cbbd00622fcc59b8773176504be581812e82f705ec5d242418d0638d210cc76f0e6a38aa0e4c523175506ee3208f4a825f33444f585f71496234c4a4401780622fcc0e4801717ce03645f78eb3177a0de45534017839219ec0188bf3098613445b38eb30542036406f82a717d639041bc8aa715d214bc5aa8bbd174e2b6c7148bf503760c7400b860d025e0904616807917da07047708cf719f220343de412f8c1a0c745f5867b099213442158b37099613445f985090c1a08645f5864101b219ec264812f1ae630d443f8873132a22041348837051e3b142d982cb055504be26484d11dca054c097442b97da3b8467c85cd0856353a406c2ef118a1f52215c16905bf054c21542ab94b20b7a153c4c90986133c26884cb19da2fd2150ceb317de2ef41bc8aa6839319ec5f5899700622fcc5f5867b0992133c5fa8c2501be072455c84bb17b9072633d8beb17b6309406f80dd01b22fd4284860d00622fcc5bb84c909a2132c59b821905562cdc26584d100622fcc5ed8bf50a12183410c867b17d6309406f80dd01b203345bb84c90392234461a82a7115a27cc56e82a083932fac3208837047e21fc4348269051e20ec373841f14d202842bb8f25108205940a48d7302a622340e4880d062a088c0018c2885572fb47708f2518fe234415587b902d210ac0a9899515ba0a9a4cbcbe701b23092155caeb15be265c15582a098ff20dc64f42a1854225da61ac4c909a2054c097cd73025d30a63f482f084332fac5bb86410e4608bc446887f10d23bec10c4c2597de2ef41724bdb8992130c26784d1099633b45fa4bb39606242457c4bab8f0a34a41c34b859336399a1e3ccef19e5082e7da8fb718fe0f1c1054a018c6e2802538c8d3100526560a98bf316ce23444568de7054214323eac7d50fba0c52497c16d02d620dc3738c8b19dd23b674f8ea8806300c41e889a517762d4a45ccbab0be222e2362c41117b518b65dd8b528a5f2b9c5a943d196d62faa1e1cbbb1236381210cc23b043106ee06f80dd09923c92097c0df01ba132479241019ace35a2024ca4b1ad1010e64186c10bee06ea018c04317de132426184cf09a2040451b89a517762fac5b586410092151c29c853117ea11b4774891b090a18b46f68ab917ce107c25d8031146e369c4e386c501e623b2024c4cb008624bc5f5864116d604045dd89a5146e2fbc26484c309a21b1c5cb874f025e02d443f827517ea142427d8ee9123618b43d48d4517ce2f945f687f502a6012429783671d7a2652024cbeb0ad2246c5b589a51986367c5ff82a5138e0f0c1e88a911b922eca018c031009237824cace3508c524be0808bbb134a28dc33d8484820304045fa490f925e2fba270c99517dd08562af86f88203010c5f784c90986133c2688101040607f42a38539040a14c45f58bed08da2dac32084e1149608545f389a51e4a10444878a711b4e2c960188f3894e32fac5c289c7054a118c29380f302a620bc3fb800317a1243e5dd8dca8203010c5f784d1099604041bc804317de03645f38cc901be037452584c909a2132c5f58b6b0c82367c792831d029a35cc6b48d5b14022fb2080c6c7172e1d3c05a887f04ea0de45f5864116d614244848a4b0a0e13ec26484cf09962cdc6cf85690df22ffc68f8101134a2eec736890f1c0a2fb45f38ec307a23cdc3028d0d1b9225da487c56b1002243a4cac26f04fe09a2244c489136d0cde4888777066d041e0248025020e36244fb884107920bc24a3c1790d7124c634185eb0d7514364bb8c8b12f5085628489090a162fac3208bed0992130c2688b3714c6183444e8cdf0a1a0b6c45b8ef9168221fc43b8579168a1fdc0a982151ad616dc18f864d105e35fc39044e189c238ba497c26f050209a2304c6091649243e1458be716d6298c3068621100624bc28646cf82a6))) (q (q (ReplayFast.packedGroup 6 0x18f44f789cc9b8315bc6e04e6b8e3a1ffa097c679025d14865f380bb1cd513162628520878f2b2c1e34a9997de21a454c48ed9836277a393c72711d9325e3908c9717293b9e6fa84b29db70bdc70a4a89820636c44348a889db3040c2754ec59eba30a67b98cb287032fbc1c083831c5e30a2761c09913d935365f781891a993a8e6858b9c9d0b2f443fb4c5397ce183444e8c529cdb0d9c07f83ae9cd7026c08c4e699f5e3f0a648c04d105d306604f8c1883e339240f88e4a939323ec4ad8c44918711bc142473d94661cf464889c88e4f3a2c5f6872711863c22637cc6f1c9137ae6fe85c499a72e4468347d59c921f547254c958702334a516cbf107fa32522c9c013001e164a497c92f17cd150e10180130a8519d609e8a2c8c13242c33a8608950f00440078dea8a3b2a1c28e44ff9ece1472243cf67090d0d261a484fe898b0d242624a7d9eb629f272acf5b1f3932ce7ad8f9a8843108473540c3818639aa503ce551cd115e62bc8bf4810f2fac4f68a07010e32cc5f841cb83962fb2420ca63108117be15285ee971b02fc5c645bb85ee16ea70ec5271c3907660ec8bf081e3241c0784d1b9d0a346a31fc63f17e127e64fc8bf094e329c45f843c3934a0f0a456c8ad17e10a8634b82a0915307f44544dc39b862fd2303c7710c0d35e63498d7885d30ba45f74e33877a15dc1b1840d012e0b641da4e29802238ca5ecc14517b120e600f8838912310b40c684e919d91ca64488bee8b13162471445f98bf22fba0ddc1bb17e10db6218836c8bcf179c5fa444388861ca26d4c9ab1d450d961b28da8805f064c01749e99eda27a46b948f79cda23da4c8c3ef1321119e2338bf29cc307f47304d5997ce35ec6ac4ec1911e17e208acbe7024204525c6c2731cc1237635c8b8d11b90b1e16389f08da71b4c47b4ebf97da15bc1124eb59d6a12ca75ec88f10bd04a60948be69d5307f4145892a9d0f19fc34182ee82eb05d41774e0994b6382240cca5f10311e163c288f09cdf2fbc14581fd172d39b673986d29ccf2eec513ca33122228a23d7cbbb1222297c3d749d197de167c0fe88b2931727444c54a25944a289a3a9c7530a59304e0e08c13037d079e0f38e6899f33dc47b548918cee224467c485b851e216a440c59f110139866fe89de9aeb107c07e4b0797d209cc0c78d7488a71dcc2294529854a08bc29441019a66040220bcba7160e21f420b4e5397d209cc0c487df18f9305660a83891842366a720ca6319bd358e2db8e069a6722746b148c38f0a001446181f48267371c0998dc498ff24445dd8d329873106c63f49e982a627a24fcc8cd13f21cf25d5c40317fd149e2938bf2945b050c5d545278a4e30e4232402f81aa00ba4feca2d14aa28a231fc63f13fa2712714c4f50a9e0fcc13e85ae82c3061c0b04cb78142160408b4a0d919a25fc4a74859826a28322fcc859196e17e22d3cbbd0991060e2d3859f16d62d4a0bcc18302f21eea379c6f3047d385e59981c302a61ffa614cdfd0e9d08ce1198c288e4f3a2c7548f091c2e1c9a47ec8f711fa08de74f8ea10e4e08dc119896098f3246c576427b83c209ea39bc7372075220620682f7110109b6137826c854f19fc34182a688cf119c63c84609c2f31ac3c24df78002098a6f3c67f152205f60be86ba9baf30541c48bd51b35372e5f482731a9d368e5f788210d8d36566ca8f6a9b3f2fbc06686c69b0b3d646224d6d946624445104d638e6a3c325d2c411174935861b180ff13ed353e5f4803f1ac5351e1b180ff076534be1868d2e9a8b0fd44ce4d1f9d823da268ad043095e411267cc86910b133ce2b482ed0afe35b2677c91b000d332602f8df6993f394c7344af5961a2bd255cc2fd1571322e0c78f6c8f3f116c3cf4c7f86fe2e921e5c09507960eaa637c6551c9531962bf8e3305d931167b78f6a83e700fc0f94c358d2e3bba612c4eb0f092f7651987fc97b7010401f8948975719fc6eb4ba581360ea245cca4b11712dee10489cc95d327046ea4ae78f0a39fa56ec8951c7526663c288f2925f1934497470f93321c3a111cd8504452b6e7b78f6b1f2d29c65b38a70958b18043dd4aa79c92392c0fa831f0fa909a633c8268954b2fbc542c88f1db112ce75f84b294b31e1473f8e9281db0ecc79480ec9493027c0534a0d826e2ffa4f9c09f134526de48d8006932f0b444f8499581220ec245cc5b7117124862f8894a915b234c5b38c4684f709ec0de4899812a306205ec053017a2a92446c71f0ff50bae17582ec91030de41f880cd07c921065f3841f14b6045c2c08c6501c60eaa40cca33122228aa3f4cbf311a62c0c5bb87fe839720a40e5478f92c626da33ec0cd017e1a5c7058be683b32fac31f81d9084518b65dd8f1489932dac5a9410792222be207cce9f0fd23a8205ac5fd016a1d3a00bc0f90d0a2fac5b5801717d221dc32080f90cf6132426184d109962fd43ae81070cf203e2083cbe7134a28dc72089db17e6118c5dd862d17ca154c5ae8bed054a041a2f7cbeb10ee2e84294cac5062903e651b80f885572fbc5de876710ad03e600b8be901f221dc5f540f9802e2fa426484c317d619045b58e4113b62fcc23182ab002e2fa472084c90986276c2318beb099e134426580f910820f0a07ccbe7134a20643c780d9134a10447208bf317d62dac3208ba10eba) (ReplayFast.packedGroup 6 0xc8465282f117e60b3c8014b158d0e252c16d8b151fd61242801c82f092140065f58bf30e463ffe1188ed68e7b1cf45f84ffd9d3a2efc1ef8beb17e22dac6b44cbf87260eba234c469197e07027fdc90316ad3fe654c8bea804f009c3d789b68d931b2411f4f318bc23d2258cc307061a30b41838c311bfa3db24f3cb1913ce0ea2013cbbb1e622fbc1ed8be7013e2db401383e107c624947fc87770ede1de47f4800107ea28f42f0867f1456296c4db4ff9965a2672798c92517862bca72bc3a91cae02845f388950dbd304e74e807b18262fc45b58bea9d9f2f9c04f8ece9dcb05f47984c2597d61c9443b8ee4839307246124ff790fe21b43744ff5965a202a7dacbbd1971310620a8fb489232fd424a8c4109213bee5f785a31df53fbe5f4829716163fba109c9850c4905d610981749ad70b0429346e397ce20dc18a864f0dc532fe6b58cbe9fe72fcc1ef8085105e0a127f8cbeb16d22b2a4c6c98d17d53fbe38c8d4a9fdb2fcc2168bd70c2d3e8621685a306163e827a0cb2d1e810f4e2db890912420f4a4a6cc851299263631d898c9fd720bc5f94fe985163f9e61685fc9fcb182c59686149fc72d6445e855908e903f653180fc9fc30ef41cd42af85aa0aba0f9cbe909de07ca7efca9d19920e7a7eecbef0976306c5fc46bd97d61c9443386bc942702045094fc997823f22786c41f0822288a072cbeb17e22dac5be86411c9a1a0c33f8d68814f2f9c06c841106f22fb41458e571e1a027c01680e5014e0bc27edcb0310893f660ca877517dd358e4838d62984b38dc5f48e230f9e3092780cf0109153f5e18d8bec8ddf28f43774fd583fa16e2533cbf107f6155c161839e8b9f2f9c0928409022d0b365fa82cd05e10afe5f982f1057e173a455ca6711553f4e5858eb89fa3107c52d83ae9f9f219c6da4fc185b62aca7cecbf505e220bc7ce461994b61862707cfc11c1d3bf65f982c31df936d66da8bea9f6326945f882c11f61374e5f38dd305da014c1c54fc79f8e2faa7e6c9111b593a564d28e94926b2fbc3b989348457059c14c822a9f9326944e54a2d956228b263acbf1134a31d27e3c59d153101f6046807c86070c0c5f94fc396d22d727adcbe7023e3d6a7dec09b13d93eee16d88e503d920e65f984e90b9d08d641c822d046a2ffa4f7c2ef0e3a27ba7dcc48f02d227ba74cc9071cb137ae46986fd96061bf245dc9070961112622488ba98b32fbc4108b97040a37aa3f0cbef04e61f8262bc19b1c710e665f88c590731257673e895d1d32315a6c0c9111b0137ae5f782731bd501b600f8019012a170c1d7406780ce39ec03a806f0731019e033806d07310b2e5f58877059502e61de8095023e02e236fc60d0dbd3ede2bb83b49f6b2f9c17689c100aa01a27d9c2d91e513cfe4928d3484f709ec5f4444197ea0b542208dc29ca30b541a14e1797d21d6422c4e1587de3852609c3df010227124e6ca4b1399078e5f481e30072385a5bdc9851ca118f631e8b7b0d7d2b3e0ad85f11e7d22665f3811f11311b4e74586d2934f304c5f4478f9e7a1e3a1a9cbf1134e2b3a19cc353067110ae2f08bbb16a507d65f58639085502ce0fa87cf17d102a605980a90441016e5998d8900b52aa61b18aa88f5f28f44d887ae9f633acc1dc8c1c9943170c60e44f589ea32827d4c5910b322ffa7d3cbeb16d21fda590c983164225da78dcf1b1b053e962778d2c9f4313a46964f7f85b6122a78cc91509de1372166c82f059a125242dca4b0bea1ae231bc6371e311cb62fa87688db71b6c18a40af815e118a227cbe700b21cb442d844e8acf104c2b389a086ef0ddc7bf4f9f8e762a525e6c18d155a0772140c28117993b7e65787688ff72dac2c2478d85463b7a11dcbeb0e3e1e3411d87fa9b9b2dac5a947ff97ea059c6e644ad960a1ffa253c4ad094e2ffa368c41f082a1b42655cbf5205e1acc65542a98f6e0aa222bc45709293cce5fa85691e650c8e09283229f3b05746e645658aca2ffa7cdcbf50ad2349a2c9cbf50ad2164a77acbe7023e3bd262fcbf502ba127c62f4f95881a0f92748cbe7023e3a427c9c8690d0a215a55ccab905d91ca608187291b613e4659186809f171dcc5444ec591aa3b127c4c60f0c29333e0a98d5c98fb006c63e4361999e0d827a6c3131e9931f600c801d18f929f67b98a7c9f0f19ec4974f85920225b45f541f383e62fa27c1c8691d793e0643f82730c8224c27bfc307132d3df605f8cc092ab241c4aa89509ef72fbc10280cf172d1e3e7a8895b0f1d3de61f48bd69ee30a3c7708b969beb39f46fa48b9921222e2718cbed1ee22fac5dd8e309eef223c3b98f66992b0c1c64a4f71802e26da7b7c5c3114d302660486de9ed7026c4fb47219496113225cc64d0e410d261a484b89ed324445e18af094df231c5374f6790d2397a7adc09502313d361888f2495132a245f74f4b946e04ba38acbeb104e1c543fb4dd59baa2faa79cc1ff1ed93cde5f6888f192d3c361bc8f0c9e4b2fbc25d8d9e8d03182c3404f0d88223702623cc4705520a72784c31115d22a8a3c1c6930f0514b67df852c963f2f9c44a8a63163d38560608e149df72fbc0ca8ec69df33a947ae4a138402284a6eac64110d208ba13ec27d1e5d325e5f6872f104e325a225c57f1ba90bae22582ea9dd316dc5f18605184527be5918c02939b)) (q (ReplayFast.packedGroup 6 0x19523b0c77d0c111b6e2ac85530c0d18ae7da8bea879f154c1b3856f0a910e565f88555079e0e52309c2b906ed12965f883631661094e51e8be90bea219c6ed861303ae18d4252890d04a60a8c5ad88530db5129651e8be90bea219c3c387610e3e1c643b487b70f190b1e483862a849f139c00b84dc848f096412e84a5049e091c1638be712562f0c4d289ca858f3ed45f542b385660b1a255c5eb1ced12964d285a717d51176443845c8817248c2054123824612942558d7a908f028404f8be7112a1a4c604465585de34f434040f99c96392474f8ea101f2211c32a4cd79b422fca669c2d917e933462a98d1c998f2fc40428fe0997732ec4a5497985b625e2516ca2d0379310e6218bf4998b15dc6b74cbf97ea13ec24c8490994b342c3db8a2299332fd4284843f142d32561b385c3076916c62b485b0833306641828cd099072f9c306887098f70dbc41e40e1819a03845be4c6d96fa21dc3208c9910b5159e5f485f519c9143e146850f0acd17ce5f485f30219315e25d854898972eec4dc89bb0bc20a5c63d4c4183fa30f65f58e731be916be13b85ae897b0bbc47284bc8f172fbc0c98ec6821b2fa43ae8caf0f1504265f58b6b0c821fe205bc0b7021204345ff4c1994c6241c7a44c1397e20fbc6ab4bf7851e223c2ff42c197e60b0424e8284979715a41b38d18977f0d9c5a949ed86262c92046cb690c0d01fe03f808d13d92e361898311171a2a8a594c7f114252c6e58d8b2910552eae5fa842d0a16329c5f387df1f3a16045cdc04d07152e360b1843896db10744d0494f9976253a3a8c7510f4d144e4e1851296b315dc21688a488730bb421c8f0483bf077c0a881c496af0ae46e94af397862bca58ac2db1e9d2bd65fa842d198d2b3e5fa856b085e380a398c91b0e612ae65f78dfd0d8d2a4e69e8c3c950b0d8c6894a1997e610bc509cbf305e220bc6b5478797d21d843c34a118aee1e7a507c36f1c2926fe5f88685146e21a43208ee5137d282e5318e98929b2fcc27487f08acb25344a8455d8aba1592501c5590aa610aa4d3cbe902a2077c4d349f397ea0b6453649e7831a33b20e4c38903910e1e549838717d1277e16c83aa93ab007c00c8eb3134a373c62e49b397d200dc6c44983887e2fd2088c60f0c1a2f2c088493f9f8e20023a7c87f10d21d3a494c4111e4510862108e4901860f5c7128e231896392a493c927119a24a476f490392123f4a476c45b1571237e6208be69037004462b481982ae2b3a11dc23b17d1062e0c58be88fd728cc7c0438198da0e023e1c99b10311dc64d88cd28e43052c7f7470b90d22faa36fc30b1e7d1afe7c98bee8d031dc4340427d87fe09f235ec72117e11aee5428bee8d3713bc57a415982b22fc234cc44703fe35ca303cb5919ae2d4a2f1c81b17d902ee1ba8a1280fb02ec03e40b9810a02e22bdc37f040a03146624543937634c2224c37d089113561878d08882f2d9420b44cd888a3252007c00f0a850f865d58d4687bb007400c80b287b7008c00f80b2875715dc1d5439b813a32fc4f6426193762e6a021c6bf10fe010a0f5c9f317cd06ae60c8be681df2fd42bb87de810f07ac3a68fa680df15e42b78aae804f24940378bc1004e298c44a80830eda3c3c5f540839782181c798402780de2f04013831306223fe4616830b07b60f741f1892517ce027c1458b6d1c023b3c30781ab165a03bc30a82db04c20e6c5f3806f004e0c4c1888ff9185a0f845f5808310fe219c5078e4311d9020e1ee83db004e0c2c5f38b2d1ff2027c5b6860f01de185413081ab130a01bc1898311185a0f8c5f584cd0d361a645058a1905de0c745518f09177e021c1ef80830fd614a2266c06f17d603bc01381ab130626047fc8be717820c4c1888c2d07c2249472c8bf100f62a8c5c6831d17d2385c2f18b3b0b6e178444b88850d7a240c2668bf2873728f43428a2b1cb226c44dd8bf111ae3e442e185e106420c742db8f090e060f7c5f58869047d098616d88e506862fd2077c0270356260c4c08ff907b62f9c04f83e305163b3c700806f17820c4c1888c2d07aa0f841ee8a5b14c2280c5088a1501de283c43f826104e62fa45f58e17167616dc44286bd12062fcc26681d884c3283c43f8bc1073503be50a8a03004e29840d58985130625fc4c08ff907c60f6c5f3809f1c020c4c1888c2d07c20f745518f0907be03bc18c8a15140601bc013831306223fe461683e3032a2fa430985e3177e3ff45f5826117e103be4ef887f01de1afc3858beb120626ca266cde916a50e6e4c2898312fe260404f8beb099a0f7c31d86410b6e2fc419085c3075e37041cd85790ab22d5a266cbeb047e26cc385890284c31c647e741ab97ce3fe401383db013e2db4307806f06160f744928b2d12ea308c4bb8a1105b61a145e0857b1cad01be013831306223fe4616830106160f6c1f083dd07c624945fa806f004e0c2c4928e410cf2009c3068bf50aee0f8c1f0831306223fe46168bf707b60f7416d8261099a13540d381ab032a3594245879f17d23a740b489b113aa237c1ef8c13147a17d464186210dda3fdc65787c284c30b6c531860d185a3fa42fe828f13ce1b7a037cbe704c2027c1458f091fd222cc49f8e011d9e0f7c26684d503562fa443f80ef00de28f42fa86b90d761c0c50a8b1517d22fd44bf85b7195e) (ReplayFast.packedGroup 6 0x399469347838b463642360cc8f0d811dee6de8ca90f7d1dd643f88670dd11d8620a80d906de0f922d2c4c50b4a0d22394cbe70822045a2e4c7350b911c5e0b788428dd72fac43b88ae8dbf30b476141f783ee0f2235fc2db0b1519de5f88677002d1aae41082ed138600cc40d4695824200e407d4677858a200a30acbf107a2271a2e5c89d0b9517e60ca8748825f1c5c09743b18762229c0508579102d172e3068a63164d162e48d8e408adb246c61e44fd9c6e1f3c62c44f992ba347a275cb0311921e4a19ec60f067a1852239cbe7093a127c2c08411071613f4648426d850609b2229c4fb0a0e2ffa12ecbf3085a1fba112ca631ae106f651e87a8808b09745fa402b805601140de41c9839223ca035cbed012e01ac11243a190ca21bc600425f99d60cfa12ecbc304ba2494239802917e6097c5f588690d12034c7598895111e3f5c5f3425f8ee61b7a12ec25f04ba248c3b9862f0d2a1cc21b9c0ed0929041e3b78bbb020d0cce6db8bf2856326c4759831a84d309d42c584f91e5d079e5458a8d06aa3d720e6cc31141d043e2b48332802300446d7810303ce31045f388950a75034e51e868517821ed43d48e5c80472fc4158802280232fd40088bed03fa1afc5f7408b871213aa008cbeb021e2fa4008819304d10046008810f17d2073448d826904aa31040f381031b6200043bc8b2d151218340c4884d1142298c306889d0115031e306889d14c6246c045cb270ec90046087808b002238941eb8be908a607f41028dfd032609540c48beb188238dc0f387791c7e040c1c48c9f1b62366c63c856d01a615f4063886081a72cdc1ed83dd1c960b4c0698bed113a000452f83730cb20e843cc85ca81a715a420d8da71e522fc405980d31c6115b60fe8bed020636c444e856d02d2247a2b6c2d30ad2122a229c10f17d62fbc3ba83cd17dd0e8644e884d0dd61aac68d426997de2f0c552410f97d624840878bed03fa2fbc43481031b6219dc5f681fd17de22542fc410f92420e841c48d9b020636c45968e2507ae2fa413480c108a621fc43487e31d3638dc71f8a63021d114e49081031b62227449083891b3609a40818db1165a38941eb8be908a624844848be91bae040c6d887611ece2f0c51e877b0bc21e0a229ce371c7e298c087867708a50e862d08c510e51043e6208c9f01822fbc13985c50216043c76383a101822fbc13985c50216043c10282031a5e3c946798d331ace00046ff43a19212307c3068bc712e216dc4bf88b707421934376863b0ce22a9c2b689d30fa109a649081031b622cb471283d717d23ddc6208dd7123638dc71f8c9f1ace28f46998269122620cc1d28bf107b60f745e585690b862a9c6d388a712fe107c58a492183ce31044908bed111e14ea5e9c90917c524860f38c4103fa2fac3b983cc8d7f07f45f58773079b2f0c35f439d97e202141e683f907391506108848a8a771dcc7b38bea8a6b160409182cf0fb102962db89211979004665d8bf517de2fac2178bf303fa2fb410c8cd5062e33945f48cd517ea10bc65d8bef0022029429d85411882079c0818daf1c4a0f5c60a8e371c7e327c1ed83dd17d62fcc0fe8bed04320c5c29a8da706e620cc5e982ee99cb2fc41d281ba99772fd421f862e8047008c00e8ca117e1259665d89648e4f1c9c2594b7b96f626142f88cba99ab07342228bf498832fbc75b8c410965073625d81cd17d62fbc7c581e6987b3904596829f1c0d073625d8c3d1d69039e0e68dee81a7034c07383b2987b2ad461e4c599c7e327a052c53b014a2fa45f78eb7096631040f38103071236c46d78d9b021e3162524ca4917d931e608186791b612d8e17f89f096ab009c58b4b478042008c00e8bf30aa62862598c1fd1a99088e5a38222963f10bc70d4707906e1c1a13fc27f051a2ffa579c71b1b610fce1f98f78956f2f9c2088dfa853b2fc44cd829c956317d473c459397ea14642c9418b92222fa4585818a8efb0be43be4a258e6a205a3e5cb2d18f118963e58624937f3a5c756472d96161cb23b4c67b0ed233546c049bd922218aa495c9111fb51d5639787548bef3d444ad8d84831728f42fa85f7031638b2491c47317ea248c06a80cf1cca33ba491cbe714c6248a035c06b00ee0eba491c71101b22f9c7da8bea923f2cb471d4407880e0edc46b490d978636022a1c6350a85221e1a0833e82631024098483b97da15bc41d48619c622fc2429cb03020d1e365188a2488bb218422e424790d2091a34acb0d1a5511ce3c6869501b211ca3c6cbe7178632e45f54787862a2f44328882288e72f0c48d84728d932f04580886f14822d8c42e462f92362bca315ca2319aa28822ebc5791db900a62eb8be701aa00a40678b1117e9175e5e18cb917d5174e5f58bf1134a2dac4df436b97d213dc1b58be8896f21a45e089bb0c6a18bc36489bc87c72d845bf8b5486d72adc55885c3007a2cca1a1c60d163d0b7e52585d6848f18ec11f402980523ed45f5402997ce00a45f540cb8aa616c2014cbf5048e0f8c5e187690d2a360466a836b083e249451e87b50f5212dc067802904ba09644348f6705be0bb406583431eee2fb216fc62b123e0b7c2e946d997be2c7436c477d89ce34aa3b4c9110d1119562738cec8c573db42298bec848f18ac5f38bc3048e2fc407889b913762fd41b28c1b063a))))) (q (q (q (ReplayFast.packedGroup 6 0x249433c8a3d02323bbc5f841298cf228f478e411983da26c40c2411397ce106c1458c1b005903de027833e80bb2fbc5fa82d9085a07cc00a882f0a1203dc5f3841b009e027c02e8be7124a0c2c5e082b11b5901763b9833f00ba044c147881c81ef2fbc3498bc10ee6256203bc1fd141d01c63b9875d17de3e845f4401581ee130407b8bef0ee62f0c00a86970e16215a00ac07717ea2f9c14d837b00ea01c42bb840d004e32740c38097085a349c28482d913e632fc094872902320f2410680550b1a269400a845b05da3e541bb8a39058a11345f5437b81ee2fbc03b840d030e025c5fa8b8513bd03de03b840d012e2fd416c80f71d3a0dec0388fb681ef01dc5fa8509085a27cc16c81f30b46009c07b84dd08aa0ddc20680970ac601dc5fa8509085a27cc16c81f30b46009c07b84dd08aa0ddc717818714663e845f48c9d012e01d41e08e1301ca2fd42bb850905b210b42e08cbf17d610646bc87488ac7277c3d78be70516237a07bc18700ee2fd44d2840d193a025c284842d13e60b6459781a91f6e31c40388e9d05da0ddc162873d17d501de3ab818700ee2eec07b8be70836327404b8bf515c224d45f3809700e62fac7008b6b0c82262c2b149359c4e38645f5475795322faa03bc187012e2fd428482d9085a27cc2bb807717ce106c4ef8075126a2eec5718e010d2e37643ab8bea95c72a645f549cb95ce34a43bf493597ce363c7598d0500aa39ec5f78bc3139501de0c3809717ea15dc2168d2702d231e45dd89a51ad601dc49a8a370cf228843068aeb15c61ee45708d549ad7061c4d28bbb012e2fd467089de89832fbc5e18773112a1a4c260441984ee304413f8419134124d65dd8934993b061c04b801917ea10b42bb82d9091e170c7198d6b17ea38cc48d8bbb193935ae4ef841f08362f9c5dd8e94830f025c5fa857705b22fc47198d6b17ea2fc4719842d0aee0b6424780190b86025c6bb81871776246c6f64d6b97ce106c0f6891b17763272666c59d086a1372570c1fd0c5a2faa56ccae115ca2b643984c4d82a61c945f9855312652e6e5f98ccd1651281e5f3812117350e261c48c9f140e31340454d4d97de036414885fc857f1f9c15f4d479ce6351c5f542239d7e0a3c1114d4781b612cc4b68e8b1331350664f8c17020534c652b8a2f145534265f883631a3907ce5fa8509092102ae0f980ab1b7530e62b482d9187134162bf831a8acf21dc2b34cf9883e296c087447780b211da4f8ca5b13e12b2669e8ac8929717d451e894a979b142c5e64c7998f22fd2513c9a5144d20fe41d883f051e1dcc260404980922fc2675c91b1a090d0e5f386930685040e0818c9f140e313476c4a7b991e38fc50384fd1c4a3b621b0cbf111a62ddc1b081ba89f329ec27c44ff91e2251c53f89bf09fd0bee64782fa99673dd46594c639eea39525c6cf731ca9079e75281e696873a947af48d591aa079a259ceab096510862108e828017108400540c381863a024a3c0c31d0523c6061800a870f0e1c47848f3870e23ca3bfc3871cfd0e261c4877e88530e24214410382061dfa3c8c16b0f21249e6318b428763235c1d840c78cf2031a48bc18d17191b5e36a860d0dae1d923ccc92717d11d862cf89468dbf37f43cc468b801a1b7a0e7c59f0ec1039e0e780e6896f1a2c25b4655885a195225ec91709792a4e0a58a9299cb318c7a648639782391a3acc759110a218c42f4b558ee62d52666c4e91dd91d5e6668f148b931d5c2e445cb8cf2172a3c1c30b0f052dce5f6809f1c4d0f361e68bee96632cc45f74ae986c62ba2065c36701952436342890c96db0a545b6486b96e621aa500cccd1e2927567be8bee830f26c44ea4147830e051a155c2ab17dd27b606a830503522c9219ecb37067900561bd8014921726b450043fb851e028408586e684d30fec13440d781ae27b2390c1430e411a0648586808e2f055c38b434386862f9a657c9071a811e46657871f0f21199e517866699ab178460c4cbd977a35f265dcbbb122228f42f087fc996b2cb470344f994fe13e2654c9091aa517e613985f889ff347c27f44f989f213fa650c75d15df2c2c5dd891115dd227e596889e9923106c4554c8f820610a263cc1671d9926fe5f68e8912da26fa61ec11f010a03ea0efc4f703bd305622985e690fb21f4600414782c6051a604cbeb0c8236d2369c5031821141628286d297533d447ac8d94928f0de470d42ab90ce0aaa0bbc177128d2d0e5a18cb496ab223c40e46d39f0a1b4a587cbf316063aba4b0ce0d0266258447043b987722fc24a7c5b7129e02921dcc3b9161d2c9e2e18dc8922b1c243818c0c8873245421c4ae987de2d524bdcbe9002e3c62455cbed17ce027c1458a491b2d1c3e455870e8ae7188c3e9897a895315cc2544aa597ce02fc1458ef4951b28ec5d48a2295172fc41b38ca095130de42d849f1920e3ba222bc45713e1283e7e38de893a72e6462349638d2e1a142fe49239f8e10fc2a44921988a33e41aa896292272f0434287731f0522be0fe8a9917d51db63b68f0e90df0b1415c833290cb2fb444e87350ed5218631c8676909b2f9c346865318111e36529878c812302441d648438602166c26e483385b6370a00ac01500262ba240dc1690fc739147cd431186220d92247cbf502be127c2474799985a3db4176479397ea) (q (ReplayFast.packedGroup 6 0x4b609686b88b0b10bc2c245db8f0a351a2ecc9211f2d163671f8d4088c31554230458586de154c70d4575988a318a2b1c6850ac508065f8899f0401158e5e083b48a9f1d9c5858bbd15e114ee62f82cc8a6b2da43b8439797e20ff4040839684bf3d1412f452f95ce1e1227ecbf50aee31e221dc43b0c25097e5a1825e89b3107c2088dec87d70c041f58aaa874b2fcc5bb8e6b0749091e3818246887b10f4181447f9fa2360a226c58309b90e5e5f882c30aa60e5a207c2050406270a201c9f511620f7c6c54237826608da1e8ca3d16060f4a1dac9b109f90e7e3bc84d915d90e1658685da870726ac5b38e8c86ef2c34274884486b738dc14d8523139509fe14d827e855726945ae427f9c6e36bc6cd8d510a460dda127c36f07d63b6a0d2c99b0b09024e5f38bed01260692113c2c30649088e5f7869312b108063fd8bf083ff170c1b183b483ef2fa427489a683e32fd42858af4838f2fd421787de8167392472581f103ee02ca0dfc9bf1cea25720d2cef70e85053e5f382911e15050633c8de481d30d9c49f40d18a6a2fd2053cbef0b3e3532035cbe917e213a44d38cd0806f00f401b4041905e0bc41678490806f3f1c5fa803717d60de42b48001087e0c4c62b8a98806f03445f680a7120a2fac59681ff01d22fd45968beb006e24140e380e91f8e0de45558a5100022fd4544809d0ad210fc62b80d70822037c5f580d117da00dc0a081450c1e18140208cdd034a053c3d187a100d610fc27484eb0cda22945c881be80d72fa4585806b0f2a187a0a7c03717ea03a45f58fc706f20004544809d0ad210fc62b8411155629443078041034a037c66e86051372035c59680d117da053c43f862917ee2fa42748201120a285450e8bb31736229418f86fb17c508065dd84eb09fa22920a7c6050c1e2fac5f68569120a3374100828f04462fac5f68321192e209c6d3814e84471e9c3a8898d0c762d140c842018c0a18343078beb120a0e2c03480f50f4e0c842978ff1104e284c0a741c78c3206947e383791556294454489b9000202742b4843f18ae035c2088beb120a369c24f81c71b4e13a4452846d11920e1447441c797d22c2c2fa8b8300d61d740e3866e83ff2f9c306889d14c62f1c45b8b4117162d145c08beb116e2f9c3308ce31022193445887bb044e16da0e3c2c51c3906fe37d8786834b2fc44638c748083037c4f58d131a4601045f88be9161617620c8c6b9038e178a0a7c10917e103d6381863b0d7103a654c8bea81a32fd421f876115322faa05ac6c517cd029e0538bbb1205029e1bc8bf5087e3f1c5f48891014e2fd45f48fc711220c4c21f856906f2000401e8c5716aa2fba053cbed1066249c6d4855317e101ae43b8bea80c32fa44338e16807b05040a2814b0ab2154c32e8048806f00dc1618bf1134a0d745f5403780d6029c5f8803d165a00dc5dd8da4807b2fbc1808fc70282052c2f08bc118322f9c4948ee10a7500de5fa806b014e2fc42a9836f07d60e5c1cf8a9d0002246421f84e717d2065442182691f8e0c041ef83eb0aa60dbc01b800d00c601845f58c5707ca244c2ad80f5016a114a01bc43f09ce2fa40ca88431f8e0c04236803717d206542738fc706b633240748cb505e22f9c5f589ed007a03642b182ed029e06fa01bc325006e12ec62b847f0871029e03584e717ea10fc0538be9002e210c0ca8b5517dd029e7e38bf5087e0c0403580a70002093c4318bef013a032a053c9a517d628dc463844c813b08146b2406b97da069403582c50586088a035c91917ea2fb42b584e7060210fc7e38001134a01ac00b8843032e029c035809c814f2fa44bd818d07a206441008c7b165a029c0688fbd07be29ba0d2c91917ea15ac1808fc700022fc41b7855307d6200458f8ab503fe2fbc0d28b2d0ee62aa4053422398ea2faa053c34317dd02765f78beb0d0a0aaa035c30117ea10fc7e3824f1f8e2fd421f830109ce15d45968bed03fa26940a2856b0002065c6b281a7035213441c18937042a2a4c2a780dd07062fd421f8bed03fa15ac00082db11ca122c3cf8cbf00d605a42078403013a183456e827f044602dc1e4406b97da07f45f380a7051610440354575834233b22b1c8690e9e12ec5f744fd947a32ba263cf4711f513060408aa2834b0c140d28654891b15fc2d8404786d2011a20cc8f31332383463743c997de09ac62486e8878315d45b64197832e3f645f4437b949629c21bbcbe71b5e27ec4e5435589de210a19fc5691f650b7e5fa849f05bd0c261c484fd1c490b7e0af848c84730b642bb841b04710a6e71b8a7a84bf30a4659820d86aa3d620f9cbe7082a04520c3cbe7013e00b20c2cbe700aa11ea089cbeb17e219045b585f10a5101c614788950bf901763db82df05dd00565fa82d90a12044c21681f3002a20bc02e81850e36168c2bb8d2702d231e44f98071165a247c56e828f030e131c22a83771c5e04647f34187830e01745fa82d90a1210b40f98015105e044c0c2871b0b4613740d4840d13e610dc3d78a10830f2fc45fa82d90a1210b40f98015105e017408983c3030b2f9c20d804f013e097a08cc1a90095044e02e8bf5085a0b6400a850903e620bc4f989250612270c185809d0226046420f812882332fd42bb82d90a1210b44f981f3002a20bc02e83090616270c04e8113013a) (ReplayFast.packedGroup 6 0x74e16281d2843f2fd45fe849302c62082043cbed17ea15a403e802917de1a5c4108bfd18862b44569821f02d2021c69d81c716962d34698427997761df213bc4551515094e6188d90847720a430f41f597de167c6cf41d3873a087a0e8c6791b01071e44588a31801068e41585e2833f0b4c22b419b93862e1a0bfc3f105fa0f92068ca3510f22dd203ec02917de2f9c03e859d0b422f540e98be8817b209c446407d80522fbc5f380bf0522094c5ea8be917ea2dac03e85b503422fe428585c50c8a081443f8bed131e301414b8bf30e4a02f203ec02917de2f9c148807d06fa151c1bf81d080fb094c5b5802917ce2f545f48bef052202fc48d81a300522fbc5f380bf12360a445fa8569072a2f545f4842f038e03445fa8569038e10bc5f38bef05220e5405f8a07033e05fc0cd84bb00fa026c3748cc305e2173c0ae86d281a32dc42e28c2b04ee080c10280d1194e2cdc5dd8cb083472fcc3928b0514f22eec54181a30c7209e42e241d1833630aa068ca0717ea2f9c06882f11ba622644198bfc82ff2fd45f382d517fa074424f8db8817b2fbc05f8291034219145f68bd517d2171443f85b517ea142c21f8bf9040a263c602829717e607d42b48b05096202f47ee800117fa08ec0bf42978f9612c20bfcbe9052e2c140bf451792b629f2288c51116d9094e28b802917de2f9c05f859d17f214c42a28539040a0a442da8bf117ea142c1298bf3140e071c653858116ae2a2a129c51717ea142c0148bef17ce02fc2ce8bf90a8a14e42a381a1052219145f682050b8a09dc2da8bf117aa2fa443d882d11763464503839501720bc4780815d05aa094c63048bb80522fbc5f38291017e145c0d0859d0c8a14d45f647cb817a319a28bc02917ce2f545f48bbb03a71d743e541d183a2074c2454395883a145a15fcbf105860ff41ca410d961604320f9cbf309ee0afa060cbe7018207ca014c563005122c659689f0914b186c7fd486b89ce11aa42fc103182e0bea42bcf5112b62a3a3d5ca9f123a1eac82784c511f20ab228fcfbf0a3d21566e88aa090873ebc7e2481d9f5a2a5a3fdc8f11501002e0058a808f7723c453f47aba112257a2fed08914e50ab684482ac86e70dcc5fa444b8bfa2fca006c00d08951e9e1b183ea828b05145644113990a044a3c8c16f0f211dfe283881c847708ec5f941df8312077a25cc4b917d9098633f8260870b13a41c2477d8eba3fd21bdc37b17e11db644a876c8d17033c3454587885a1df211ac58f046909f62c3827c8447088c5f7427f84fe2f9a08cc30f02311d9e5aa8bee870f0e1c3a8c3890efd19be1f783630cdd1cb63968be88dcb242437283148df7328c606453b97ea146429d46e58b6e2ec217dc2fb193d129e5cc8cfe844f13dc113439d873a129a2fbcf3d0bed08ee4688ad510a905fe0bf8b4f04760c521cac341068a02141ca4433947a02920b0c1f90866058221ec43d17e513c65968c22867313c419c45af9c1a04cc50c44e58be21d42014c869136e1a140148bf5085a2fcc5e08ac3137626e4591868113de1eac42f447f920e28f4511847f1bbe170a1e0c973199625da014cf5700510e8e00180ed0c26107c05086e485332fc44d281ba80a7014c0cc42538246374a014c68517e626dc3fd80150052298c48d8dc30c1a0b6c56c897081df298c74c8bf10fee3a9c640406f934a3812014cbc10f4e1fec1448bf3005226dc12980ef17e201bc48d8bf517561ffc74882991ae908d6272855707fe16ba077c7fb17ce094c11a8ae90f4e0a245f98029140e26dc7e48bf51b8603bc285857702ce3e741e08503023e0e8a11acbf30ff61e9c4db8be704a60a240148a07013e173c2cb858f17ea03bc2bb81671f3a140c04283bd0469094e2e987fb17ce027c5e08bf30f4e26dc00a828900522fd42208dc30a1615dc0b382db194e3d9412988430ece2b1c37d8d9d19d61eec616484397e60a240148f6517d2210c20f8710908715dc5f3828917e607ac0c388a506d21b7a419c40917ad01360268bcc903b15c44d048118d0a1d9c0c547fb97822fb434288690e9911de04d847685830b0417840d3911e034a366c4bb019512c6585862888e72c2c65184b084a7139c58684e904a50e8e5f88be7013e2eac2e781ab077a02141d186cd07fe08d214ccbe7053211ca3fbca3f07de0b1a3ddc41f13451ece79e8f5112b63b121b9c2f1059e0dca3d3c773079918a651988ba8bef3d142fb43a5858a0baa0c6cbf317e2234c5bb8a3316060e944e9406b97d2063463e806a89db2ebc314427d89da09f20a6c14d15451e8e5f984e916b1088e3b98bc304451e8652b8a2f144508367d1820c8f3f107c6c0420d94ee08347d647959f462a5c54a8fad0e8a3e3412f420d971a083463147099b8e1c246e247879936269a0a4c44702911dc63b98b2d15d912267a8895b091119767a88ef90cb916160508d388807167c2c242e19faa0b842014761985a264a3abc91b13f91d4638486c08e9b1dcc75e47439fb62fca39eceb3177d1ca67a38f591b29077e139803f03bd1c5e5f88be9007e28b2385cbe9157a2cca333ca570ccd1bee3d98f668d8b3a8438b8e9e8cdf320457a465d92b630a232acbf11f1e1d1446c4629947621aa30fc74d0fed184e1b385c318b912e641484b888bf117c6a7455f8abe15222fecad71599))) (q (q (ReplayFast.packedGroup 6 0x181a010c12517cd0076007862d177600740078bf3158226e44dd891b16063cea00ec1f700722fd416c8bf117762fb4007802917de087c077836502ba007475989bb137208f401083bd1902053c51f8a63194a0c74048805706762654176409197da003c01c827917e207dc014801d1d6608f464080ef17ea0d945dd8bef02ba00840a7891b137626e41ff83f914c628fc652877d063a0ef410f82d904e6062469182ed012215e42b085711e4e175c76a8b6116ca307459982c517b612fc57e8981116e071c5a0423d803a057401c827917e22eec5fa8bed00522fbc1398189047a098c63e423d9d660b642e1823d05e20cac7d88cfb1d9100760ae8bf117ea03bc0fb803904f22eec0148bef031219f455f8b3f1d9a058c13d802917de007438d814e84f709ec010871b029d09ee16c8bf1047a0bc419783b91a06011a0aec00f17da087c0ae40ef801e2fb410f81f700722fd416c827917e22eec0148bef04e606241988335065205740778bbb0ef903be63e823d0042053c07786970e363d6a0aecbf50036007c0ae81f1136d07de01c802917de2fd413c8fa117da003c10f89b68073003c316800f1776246c01c8bf3158226ec4dc8b031e7500e60078bbb1f1e2fc45f6896d1d120f1c71283d70ff640bc5fa8f5100523adc359895b0e8a00e479e8487151e1cec0fb8fcb04f6246c0078bbb15822c0c4dd89b91e7509ee80d827b001e087c5f6427b9f462a5453a8a9f04f6251c4df8d1f0f66085c71e891d209e17f41a482ad11c632ac8118e111f563e5c2fb8ee71ce639f213dcaf3020507de13c81f700522fbc5fa83a3136e2fb4007821e83bf0cdc66a403997e22fd40fb836504f2246c5dd83c700522fbc0c4803f05260ff41138b07104200e40148bef04e6062401f8b3303ca13dc13d8bf106d62c1c6e582c307fa077c63e8bf506c63424609870b14ce11442aa80811fe60d5c7d4828119b623b201cc0391d660da4023875b1a2e37b201cc273031200fc5998bf106d6372c1fe81df18fa2fd43858d1d1902299c1ab84510aaa361c01c43c797761df21d1c5a3112107de0fb84db136e2fb4007821e872b2bcc76c438795e6323a1a3cb910c862d42149c27909ee2fc40148bef04e606245b4845f0e7a1c5a0fbc02904f230845f381f71776298c0e841f783ee00a413c8c2117ce2eec492806e83ef0a4c0148279072a2fbc5dd8925001e09cc0c484cf068e2fc45fa8c7d03ee19bc609816309810d1e5f98ac1160626ec4dc8f3a8527415c5f6802904f20e1c7d18bf10e8a3adc6108daf191e0e547128103128e26fc68f8f8f07461ecc10b84ff10ae1cec54a8bbb124a003c7ed901b09e60a4c2968fab1f2e17dc1a38ee687472fb41c3830119dd0e762288d08872b2eec3be4387801e087a1a3cc211b5e38940818e731cf90a4e8178bf517e6406c35987aa850b104c2cc84a884fb3be428b403b868e00ea0a7cbe7017e16040a7427997d22eec3be426397761df2129d023209e32ac2fe88e3055a169211dcbe910ee1cb210fcb9102e907d63b18c4a83c72f9c208889883ab0b3c11e41d382d234ea0cdcb0b0f4a21120bacbbb13622d42062cbd7050902b616282c317e61c945b484ac810f02b430b407d8af22cf2035cfab1cd214b427987aa801f003c1e1807c80732fa40ef8e528047298c33c83c6801f00a45f7800f00fa167c2d08a6303a1003e48d8bf50ad22fc41b3802917de09e45f4818904a605d4007859305b2109464c8d2502d2008c13c8be900522fbc0c482d904e62cc45f6856917e20d9c5ea807d16d22c0c01c8b6917e200a45f7878306ce09e45f48273031201f410286ab177614d40008449058a21bc0f18d0b03e900e661586c701d20a3c34b876b09720e8c225402397e6066c102883c801f00a413c8be917de09cc5988bd517e22fd40c4825302ea142c13e8bed0ad20d9c03e800f00522fbc5f88bf504f22fa40c4825302ea142c1398b310ad20d9c5ea807d040614c453180c5019a1a5c4108a8d070e0b540118cc700d63c041788aad17e600e45b481c302a6021c76b40c580522fbc13c8be903122fd412981750fc201f4531850b0ad2337c0ea8f7e801f30ac363890f01d2248c14782930192031434b821f17e615645318b03001e2fd42b481d51885003e176800f02a63abc76b823b03a5094e2a28447088a368a0bacbf50ad205d421281690a32285c79982d917e200a45f7827917d209cc598836703122f5403e8395005209e45f48bf102ea164c5f78bbb17ea146450b8f330ad2109416c827306ce062403e820504a60e7434b8de504c50e76014827917d207543f0439598561b1c0658549051e1a5c5f985590ed612e41d18b030895098e0fa8c7d0e8507d63cf80ec82eb00a413c8be917de09cc5988bed17ea15a45f88367031201f41ca8bbb14c605d45dd8bf50ad22fc40148bef04f22fa4139818900fa080c29881f517763f6a0facbf3168e31f40fa88210d2e2ff4077882e83eb00a413c807d0e362fbc5f4818904e631f45fa856917e20d9c1f78d090e16127c0198bfd04c505d60fa86c7019615246b886970cfa2fcc2ac8a8d0cce2d344dc8b0318fe34d458d8ba30a36207c10f816902ea112c245898512f10e565f48bef04e62cc444e8bec870f340466c87f681a32eb4068437f870e036a14bcca30c51) (ReplayFast.packedGroup 6 0x1ae44278595089e0cea1c0c68513b90cd65f5807f134a2fcc1858b6b1496190472788d310d21a1431e83348677083c710431b86f23ed45f3831b17e90c2e03f8a4b17d619041858be910ee0cec498805c86172fac03f8641134a2dac18583ad17de0e045138407009205045f38c351cde14cc145841f17ea2b3c2234407938a273c5ae43ad861601244e887af17cd0e06185807f17d62dac4d28a4b0c822fcc4698e4f139a0cd65f986111222364a185cbeb00fe01241858bf306690d6e33b8ccc866b00544db430b934a3384525864114e20d9c72783bf11ae0b645fa404997d601247bb8bec809301fc5f5804917d221dc5258641067624c402e413f971620aa024cbed17d601fc70c8bef17d601fc4d28a4b0c8233844db8fc703962fcc48884e917ea3e8419a8c350cea04fc0248be6839726945388e4f06ce2fd41df8c5480932fd421782d90ad22fb45b589a5149619040658b97054a34dc4e28049051e38c43f783cb0e6a1c5416681cb1b650b1e5b589a517e629c47278d0706ce0efc67d405d97d21c842fa8b0b00b9074e3c888e0839f063c1c0418b9b3602441ad8ae71b8e3714706870318dd01fe5f8807f039e0c2c03f8fc7039e062c5f88beb153210940ca82a1058e074a185ca0f17e5074e1508a3d03a50b1e51e89110c5509064348a3d0f6a12dc36141d397ea08e41638be6821b2fa42fa8ab10219073e5fa81d317e6073c5f78bf100fe167406541d39222062c0de8beb17da2fc40e78bef00fe1674212830b032a2da451e8b0303a62f9c6178ff110fe263466b85f116b613ac120430b81962fd20e9cbef0b3a28f433c86ef0ffa2d343f181d30889073e5f68f7717d5062e03f8bf117d6166c0c5840717ce112403f8bf10316114403f859b17e21a145f58869080e2f9c0c5830b06de10944ee850f008a06541d6826d039e2fd2228ca0f17e511264598425141e2fca203c18b00fe2fc4224818b00fe2fac7da8bef0a1e0c2c5f8836f0b3610940ca84e10f5e114420382d917e911460e78bf48893283c5f941cf887e34b4271854d0abd062e03f8bf117d6062c0e78be683232fb431d88290321073e2cd8bed0d7611245f6859b06160dbc06c81cf07da0eb40ca826d0e9e1144185836f0b36200421a84df0ab911465f98b691fe226341e84449884a2fcc0658bf4831701fc5f88beb17da227440d84b90cf21bbc2248be910ee1d740c5444997da11245f9832f17e911262cd8b69160611165fa8c990196112a212c56717d1071e31a865a80ff26dc03f8bf5084a11144958bf306121da40e38be7195239bc5f785330a7a0a2c20d8bf10aa61f9c223407f99422fa2016cbe7013201fc0168474888f2f9c16c809f030e3252222c425122226c46f68a5d14a62fac20b8bed1722211457e882b13c6178a212cca917de167c5f8836f12562fcc2a985b117e9091e12384e50629108e71b808a883317ec1e8437b97e226941bd44138f4a12aa13fcbe71aa236bc6cd8e7d10be09fa026cbef18362f9200cc019009910162048e6c87ff0a3c7c343f993763062109c60304250eb620283ac87ef36c447943f192222c2c4a543eb97d221b440841f5961607d457743e78cf23bba0e3ca5f03a1040e0818e7d1b363a4c06d84b30d8a071a1f2cbe70522033c23b43d797f2244434443c781aa06121dec0c30f750ee63428d6c827f04fc09e868312cd0ebe21b86cc875b0f9c1f2436b8fa625bc4448cac867719fc31b4335885a13a47d08d2d124a2eec33c8dd886631f74562432f9f421d9a127c0d9049d0cae3ae88750f921cb2194c7010d95078e71b8d9b17d2389404581e286132c3461342ad8ee62bf458e8f6883bf2eec0ef429392121dc20f1c9991a52078a11ecbed013e20d411e4289965a1d743bd428197ce0c54371864f0cf6387c330427b82ba26da13ccbe705160364767426382661412129cbf320361acc12941e39b36078c4cc408394c6241c041423d93823b3a0fbcf171e1a27da0f8c3630b460faa0f2cc1b08fd078e60f88f3083205b4470400997160022098c0ff07ee04c20f0cb2d12362eec58285d483b736ac5f341d594c6241c5968bbb066e34cc79841c791c223ca0c1c6ed047d05865dd890282bb26c45dd8e08829f2eec48141258b96358a077ca3d012f3c5c23f409188520c2202bc1d505e100e64dc89fe805326c47a9401d9052076c211400f801e26e44dd891b003a2fcc5dd8b031e75003e007801d17e62eec560401d803a003c316401d80ae2fc41de827900522fbc00e809700f62fd42bb816100722eec04880ef01921c6c5f3811f0d4d015e0148bef003a2fd413c8167177609cc0c480570efa31f40f889b681df0bb40238ce8812326c4704405780722eec4d88e088073007427e827900522fbc00e803917e224240c48ec71df62eec0c189ad135626a201cc909007200745fa857700522fbc066836300ae025c0f183bd075a0ebc16d841f19bd015e02b800f0c59015e01c801d00522fbc144827904e6062461981fb1df63b1c5dd83ef06c62fd42bb85990b2209cc0c485df00ae2c44019870b16660b3c1dc81e103ca15541f04057965a1e1c7294039801e2eec01c8909001e09e45dd802917de015c13c801d00522fbc0c485df1d8d015e02b8b6b0c0d015e0c4827318fa0fbc36d8d0906ee269a01ccbf116d6)) (q (ReplayFast.packedGroup 6 0x2fb44c68ff1062a253c336869f074e0bba0c1cb2d020e077a0bbcbef0cf619e4775416597da28f45dd8911082e2c0c45e8b5b02aa2e045c585eb1ace1ddc15186c117ce214c2058ef117a21c3420d860f0f621eb43198e7a82ab2da410c842a820316e439e8cfa81f30da47b540a797e610945f386490202029a079cbf3084a2fb47b8821917de359c07c8155032a03ca07ccbf3084a2fb47b88d6702aa03e444f415597e62c0c5f68b691a221cac32987f282032fcc5b48b031ace344439540a79212029a079cbf3084a3dc407940f997e610943bc8bed04323dc451e80f392122fcc5818b6907a603cc4978f03169103ce5f9867b11421d3c4648741131a129a072c4131ab5037e15180de81c305540b68a0481bf075c5ad8314802f2eec00b40dd8c76060a069c741094d029648080f911ed01be0a3804984fe2fba01ec3ed04ea13d200ec5db0f9e03e4712837e802f2fac00b871b147a241c5f381bd003a21a47e4868517e21ed46a986811532034c5f6883b00ee05a44f78bf2803b2fd400b8a3d17d615a401e8017120e28f42f2856917de1c6c5f38beb00923f1c0ca8c2f10fe00741b380e912462fcc037833b0ab226341e8406f97de2fb441d809f05162f9415081651ef603547868cf28093005c4838a3d0bca26da01ecbe9007a10945f980e901c900f648383f1196207d44ab8dec803b1c6c5f38bef032a3f1c617887f120e06f451e8bf10c8226945b58d3f0fd635a475881130a520a841eb8b2d051e1ae45f6873502f1005e5f58017003a2fa421285dd17e63f1c21a868516722df45f683cf17e100765f58017003a00f44348b6905260cd4391806f17e900f65f98bf51bf215a465480e90636248a00ecbf5007a2fac00b80491eae2fcc2178ca91f8e02942b58c7b003902961858bec80df3f1c0658ffe807b2fd400b8df917d621a42b48ca91f8e248c2ac803d1eae005a01ecbf309d2032c5f886411496269477189c51a6e14a42338003103220bc5f3841101e50076484886917e204043208a4b130a05dc278401797ea005c5f7859f17d600745f4842510ee17745f9840317e2190452589a516d631b4070885b138a200c5f38be50412065c22c8799122a2ada00ec06f06f2005c4e88be7007a15ac5f7859f17d6007449188010ab22cb45f9872302d6055c5818bb31ace1dbc7958d0f0c6a3e9a037c909002e27445f38bef0b3e3f6c5f980cb00de2fc201ec049002e274401e8909034100f648483790092005c4e88be70c1a15ac5f7859f17d600f40ca89230ab200744008bf3014a18ec37681d50cf6037c06e823f10fe30cc14783fb0dce204c323841f1ade0c7434c81531606359c68741d5802e27445f7859f17d62f9c376863b032a1d3c150823e807b3f6c5968bf301962a2401e8bf10ab235143208a4b134a224c3398b8f101906865f7859f014f2f9c534860d1e822edc0b68280814b27445f385b7165a298c5e3401d86f215ac4918559032a10fc2cf8bf1066a190452589a517e619dc2748f3909ba37c43a783ac802f2fd405380a517d62fb45f7859f0092068401b801d104e005c5c88f35192e178c1478f710cae1ba45f48bc504cd005e190843f0b3e0de4065856915122fc42ac8641134a2e845f48b2d032a005a00ec1a100922fac5f7859f003a0754065820084cf21fc22c421397da194441485e284032fa42fa8beb10ee01245f881010c82292c4d28b6b0e96216c4c28605138a1c14483866318462cd447f41d597da2fbc5c8859f165a3dc45cf89f082032fc45258200803b2fac05381a103aa2fb40528bef0b3e032c5448bf10ab2190452589a5138a0a940808be9003a1b92080c59f01962fc44d28a4b1a6e2a242ac856906f210fc596819509d21fbc00bcbf10c82292c1528d37138a005c0808be701b210443a780f31522000c1b9410197e2292c485810083ab2fbc2cf80cb066906865f68bf31fe2029c5f58bf317de10940ca8b6917da167c0d080a503aa2fb20d0cbe701b21d3c4c683d0831315342ad8922814f2fd45f585dd17d22fbc2cf8bed1ee2029c64b89b6814f01244848fdb17e62fac5f7859f019624245f88641149626945b589b7176e16a2052cbf50092029c5f580a5086a00dc5f68bef0b3e16cc629837917ce22740d0850b1212032c2b48a8917e215641bd8b2d1ace099c3208a4b134a22e448585b70a1a0bbc4018adf1282302c16d87130c421f9459e40a597e62da45f78bed0b3e16cc19d8be7113a06844848b0306f616dc0528565149e321452388cf11922f8441b82130fae1e5c3ce87db0c1220c4644865e814f2fb45f7859f0bba24245968be91fb606245f980a717ce2fd40658a8917e200f44858d44875b044c310433b9fe22fca133c33b006e209c5f7859f0b662f9c0d080cb04ce2fc409e810907021d3c1d180dd122d0e065f487210b7d0dee4c6887f0e9e0ffc6194267904e2fbc2cf80cb15122fc42ac86411496042438a8d6910fe242c769826686773fc45f9433597e219041bd431b97e215646ea430b90d21a143a6405d97d221dc2fa8a3d038e1904498805c84ff306c1488b9682fb3e8c3a2875280ff366c73e827f0b660242024c30b17d601fc4d28049066a0ee4434838106362fd45b589a510d2292c320804508061af44638fb50ee62f9c3688c090a523754089817d11ba) (ReplayFast.packedGroup 6 0x37b2021c3bf1d1d005e02180e1177602445f7867917ce0a2c51e80dd17d221dc2fa8017120e010c4d885e50bbe258c3bc84590cf22f9c33d8a5b120e28f426c809f1e5a044407a8bb50ba103865dd83b481bb010c00b809101ba296c4838a3d17de1a0c33f8177177617942d189a9108a052c4728093097903765dd83b4812724b43434017802e2fbc0708a3d008603745dd891101221ebc5f389b11442036410f8093039103c65f4834d0bea21dc51e8bbb1222339c19583f1021a05d458e863b0c360aec35c40dd81c2010c00b89b1012219e45dd867b1222087c0e48175012627846f6409381262fba048c0170086087c5f640439776010a03fcbef0b4622ca038cdb117ce0f74131406f859e346463481ec8087010c4818be8808701fc5fa857700862f9c04f8bef0516241c51e80e1191626dc21684e900e2044c00b807f03ea010c5fa89b701c213a40388f5112b63adc79e8d9b085201bc04889470f76121c5478e3717de2f9c1458db10cf61a0c33f81770792168c2c7859704de39cc4ae8e7d1a3e03741ca85231c4a371c6e281b70d3a04dc6128fec81bb1d147d1895b1e7a3d444078a7d152a2f9c6d88bef0b463f2c73985970b1e1d145fa8577205e027c4838fa31d6e366c2658f151f1e1ecc10b8e3d0a6e03740b5816d11c200742fb812b0e6e08045818f3b137203c42f640dd813e2fd478a842d120e01cc20f840909b22f5c4dc84910e560372089cf0d1e2e07dc72883bb076e23d460d85a30b1e0f2423f826f02be127c60a40f189b23eea06ec5b7162901ce5968bf50aee40bc7d18eb717de07b408882db078225fc2db87d50e56176c2f685f7041101c65f7857717ce027c1458907147a2fc463a82990c822694162861509b203c412e87d11e5a061c1e482f110fe044c096406f97ea10b42bb8be7013e2fbc145816704561f7c28884410a161ffc281801901ba01bc57a849b0b1e01cc1168bff081206aa021cbbb047a038403f81f50e36009c33c8a0b17e22fd41b28c1913720fe45318907147a2fbc6458e2f136e065433483a3008601c4678423d983226e41fc838081bb033c06a84388087168c27481950c761bb406e804305c61d3a0fac07f034203820e4cf1517e1068600a89b680ff01fc0c5cbe9069a17d443b8bed147a2444086875d0c76064411d86b917022e2c1944147947a2fc469b8e30820b06842fb407f802e2fbc07089b7020a40bc75b8f3d1d12366c2148bed12da1fec243895b1ea22a3c7d18337047a1d143168f8f0e762a5411f801717da26dc0828bef01c2051c5f3823d0e8a3e8c75b8f3d1d12366c214896d0ff6121c4ad8f51151e18b47c7873b152a2cb46d8902f120e28f42d1818b0b6607d4048901b1ce6251c03f895d1dce347c7a285f7101e08347cb84f31f5605f448e82010a3e29143c789010392078c6e38dc50e121d7455887c111b508fe7e5814f1c4a05541c4901b128e29d44df8d1f0f66085c71e891d040204ac2fb8ee71ce639f211ec62d17e1051e5f6889d0b962cb46b187f30ca60cdc0ef814b0e55041600b8bef025224444db8a3d01c22fd416c842d0a123e842e08fcb00fa36c43168bf102ca10dc5f3841b085a13a45f78195028e0a4402c83e50a26306c1358f0b0efe270c6f1858f04de1d7c7908e3906a204140da89651fd9062e5f785a31ee105965f887451f463e3c75b8f3d1d12366c2148bed12da1fec2438091128e26fc68f88d50e762a5480d8a751c6e40bc5dd8bef12063894045818b1dce3d1412f82171c7a2474100812b1392240473981e282532fb45b4821902ca1a0c215407d977624440de841717da28f433c889d1ace19943338129180e1ed465d8a651d660fd439a8ef1105601f440f420982560822118d02f1f463adc5f7901b123a080409585f71dce39cc73e42098e6e0802049cbf50aee2f9c145809317ea0db411e81ff08f6292402bc32d00ad07fe5f3841505b215dc13c809f05be07fa100cbf5205e1acc54f825283eb10945f7819517da2da458181f517ce03643a7820083eb2c0c2128bef1ee218340fa867b01b233dc7f883d283eb2c0c5f7819516d21d3c4c681f4840326340facacb07a5075e1b686de81c32fcc00b80e116d22eec30341d5977624aa070c1d5002e03845dd8bf3084a0a645f7892b0b4607d45f3820904022fbc070801717762fcc49585a3120e07540fa8be7013e0a6451e8b69117a1cf45fa8b811716075c5f9868302a9075e78d8f0d14aa279456581550bd6182c360894f1642075c37f887c841308c45f785a31776241c0de828b032a19ec135887f041108c65fa81e5920e28f47868f17013e0a2c2bb8f431ca229240f242098d06241c51e8bf316d200e417790010e3a0e9c5a7869f129d080607081d503ea2fcc14c8be704722fd20facbef17762fcc334892a83ab005c5f980f317d906863a88ee681e70cdc0aa40e197e62c0c0ea8be717de2fcc21280f305162e5c06a80cf19de06844838a3d11663c6c20f8195185e21fc04f829916d22fd42bb8e6503da0b5447a80e113d208c421941d597e62c0c0c140f397da2fcc2128bef19de06545b481d517da2fcc5b4842517de33bc0ca81f5147a03ca0facbe7185e21fc4c68ff107a1075638d8be7185e21fc4c68ff107a106865f78195147a241c5bd8b690cf61a0c33f81770e9e)))) (q (q (q (ReplayFast.packedGroup 6 0x24040f188f313ce3714099831307aa3d540318d5681cf2fb40798bea81cb3fc44c683d080bb2f9c02acd67008624245f58a3d196a15b433c818303be24e40a1814b0d821cac41b40438086015402e8bea808703945f5804310d21a145e189dc81cb010c00b8beb00aa3ddc5708bec81bf0f1c5f34043802e2fbc0218beb00aa07f431640a3812a0b32021c04300aa2fac5f6807d96d62eec5c882aa8087010c5fa40678b960fda021cbef002e019c5f58055008601f45f640118022005a03ec9a516d6246c2a285470a6215a416c864114960f9c7778bbb17ce1a0c33f8ce10396229c163833f06ee01a6034864107220efc594846312fa000c0a988cd1d0901a667a8d6908c61dbc367404397de005c5f5805517da019c0218bf31f4226945b5891b0a8a10342b48379067e2f241018205149601f45dd8beb082e2dac3208f490cf2299452b8b5d108a2e0457e8069180101f65f380d900fa33d40a384cd18ca3ccc1b980719bfa012a034c8730de5019e5f5862d00a9010e5b5821900ce316c0dd80431cb5019e52589ad01c90156033877317d6005c02a806903fa0f32034c06717d63ddc5f6405580d2019c02a8beb17e22fd40388083047101c60338beb1eee2fb2034c0670ee62fac5f388951ecd019e02a801717de019c0fe806917d22fac3ae823b0f9a21dc2fa832b0e422fb451e8911038e043431d8191131a1ae416e80a303361c045958bad180101a65f8805517de019c034807117d6005c06f806717d6005c5f781fd0a6a2fb206fcbf503fa2fb45c88911082e26c45dd807d1bda211452e8a5313c62bf40d1407d97762fcc21782d90ad2154c20d82051792036421d84bb1bfa0c2459287e71652025464a40718f5e2f9a034c055136d00460088b0b0f9e2fac00b8d9b002231042fa88770eba2ac40e982fa80cf01540348071194201f406f8be917de005c0348bf103f601c4033807d17ea1ebc62780d9030a075a06fc9b1177624446f689e102e901f65f8823917e901c65f387af00d2019c0d0406980d2087c5f6406980aa26da033cbf300aa0752032ce251b62366c71b81e300e223f202acbeb00aa2fbc3b983cc80ab019400b8203040a270c5f88beb147a0d9c03484350aa610dc6f18d6500fa2fa42fa88771616071c212861d02a61c7c38c87b712920a8c06f82c50e0e19ec2328be7164a106c02a8067105e2fd203ec017040a080c62889c300f22fd2034c06517e6005c101820503fa2fb45f5891b06762c0c0348a3d177608642f084191e760514464895480d30c5c1d288c080cb03d403289b101ce01a403e806481cf2fbc5e08fcc80fb03c45f54069802e01a40fc81fb189e03d4032818717e201f45dd82570282072203ec069002e07e40fd89c3030e2fd403cc4e9085a34b2034c065043e2fb2032c18717e22fac0d580651532106c21b8a3d002e313c0fc81fb185a306c4e1811d039101965f5818b002e2fac07a8a9903ca095c1258bf1030e06ac03e8bf5085a106c094894d00ca005c5f880f503562fb45fa8187085a2fac54c819500fa07945dd824b04ae13a409484db129a01e416c841b164a01542e1806903ea040203cc25b048636c420d8fcb029e378c03c861703821274073816480cb01947b080f883eb156450941e597e203d40c381ab00fa36c45f58a9917ea10b4274902f1d12366c2148bed12da1fec3a28fa31f963e3c00b8f3d1eee04a475b901b1ce6121c06189bf1a3e235439d8a9514ea079403c80890c2e12740a78e25071239f47738f4504be04b471e891d040204ac4e4890103c623cc02c82911c1a2f320f2cbf5030e10b407a8beb153204a40ca84e917da3ddc695807d1b623f2c4e183e502c901f65f58bf50a1210b416c807c8357061c00a8bf505b2061c216850901ea2f9c03e8bea830f2fac5f98167030e2fac5f98a9917e204a420d8beb16d228f400b8c4f03f207ec04f89c30b7215e40f682d1185a306c02a8c73023b19e408e416d861e05b44e1418781ea1c6c5f3412d9f461d1410b40f5830e2fcc5f88beb025a06ac54c80f517d621a45e0868517da1dcc75e41ab825a061c5f98bf117de03d40d541c9830a378a07acbeb002e07ec62785a3147a24443d78be717ea105406c8fa106da2fa40868c2d1aca17d443b863b00aa03d413241ab97de061c5f98beb03163e845fa412d830e2fcc0d5801517da218c5f4812c823b005c627818517d6027c02a811d19ba1bd436041ab97e2061c5f981ab17e906de147828301fe0ec20d5cbef147a2fac7d08be90bea2c2c43b81c70c3a1c7c38c87b705461c1c5f382390315061e5f58b6917762c0c488803916a626ec79d416d81121e4a0b3cbbb0119056e4838a3d17762c0c19b87310f521dbc1fa85e10bda23246f689530ac902464838a3d17762c0c19b8b2d020e1ea42f0809105dd044e7d18654810724443428a3d082e21a45de89b11456297452982ad0ee6397c44288a4802f005c5f58f7717d6005c5e08685010609045f382e517da158c7e48bf103ca2fd2041c01717d63ddc00b868517822fac17280830ac6005a041c0830ba62f9c5f6811317e904b61978bf481072f043b6808280d72a5403541138aee0364524847c81c3027c2bb822a81bb3a2c6cd8e25071239f47498bed17d2036c3938103071e056c11b4017802e2faa048c5ed12d2) (ReplayFast.packedGroup 6 0x10b427382c3000a3acc0238abf060500165f984e70586097417c850908360b6417a8005068203da039c073177a2f9c039809799722faa039cbe700e6298c596891b178e000449d818280e72f9c38d8bf117ea00045f7807317e626dc03ac2f7116a139c21685090b4613740d385ba80e72f9c581818280db168c5fa8abb05b2142452685ba80132f9c33c8e0b1372246c5318d7107ea36345208a31165a183444e800919261aa435086f10d5a23bc4b58f3b0e26083c16487c480b3106c02c82f9110d016e5fa82cf1b8e371409a813709461f64179856106b22162021cf5104f900963b08bec802f04ac129400597e610b46d382f50bae20e2000c0010ac60012008cbbd0e99001600083eb000a00045f58869002e2fac0088a98802f2fc43208b6b045d00465fa8005064200045f5801704b209340088beb1f6a0002008cbe7147a00442bb847d013e1a145e08096802300445f6400597d62a645fa8beb00023ed45f38017049a00445f6809f0ee62ef45968f5717e60e14484825900da2fac0008fb517ce027c00b81fb03f23d5c5f98b2d0ee624241268255048a09642088ab7016a33140128a3d0086213c123800512fe2ac4589805b05b601d41d5406d9ce21c442e98eb3083e377c3d18d52808721a472f4011977a21a4342874c80032fac03680a5002e2fac0218001002201b40398092814b2fa443b8bfa80e72fbc0fe8bed1fe22fcc5c8815d0a8a151c4138203040a31445518037032a296c3978f350bc6366432b887f0e56042418b8fe517e23f0425d406d808600444588bef002e00045f581fd00222fb45c8821280cf366c03340698c76357a02ecc1f02490156484847280232eec4db8bf5002e00042a285470a7214c45f781fd17da010c5f5890900aa2f9c6d88a3d03160cdc02e84e9002219045b589a509b201a42748bef032a080c1028aa300da0d6a034ca270cea056c3ab8a6100e60b6c6e48f2900d101ce5b582ab17022cb448484171b523cec57e882b0ae621cc084401197ea1acc79e80431ea23adc5f5801717de00040fe8d9b085239cc06189bf1a3e203c51e890900223d142fb820d12b60ef42438a8f14fa1e540b08e25066e062c81785450a623e8c5f6896d1d1231445f88f8f1f2e05f429b8a9f00da3f2c0ad812b2036253439b90230b5e413c65588f311c62404347878f098a044c387406d89d22fbc0ca8205040615142a385390a6207f45f68c51154603642088037062200f4666862700da12ec27d850701ae358459480a104c238d202ec337147a242420b8bf306762da4581821901ca106417785e110e623247e1873312a100060218bef000201745dd80630b46024a031ca3d0c9500065f5862d136e01cc02e8bef0b4619a45f38db100c6056c7e5814f1c4a00040734073829e2fa2031cbeb031640bc5fa806317e61acc5f7805d0b463f2c5f887451f463e3c021895b1ea23adc79e8beb17da25b46cd84291d121fec2438a8f0e762a5480d8a75153e19a46d88be7029e38941c480a5128e06fc0b78d1f0f66085c71e891d04a639cc09581030bed018e02e8bef0b46056a02ecbeb0c5a01740ae89b700ba03cc031814f1c4a0002031c0431b3601740a78e2507123f2c5f5815b00c500065f880431f1e3adc6cd842917de005c73980c30712257468f87b3025a1d147d1895b1ea23cf41de8487151e1cec54a8fcb1c7a14dc73e871b17ce027c0fc816b120e2fac0ad833717762fcc0de872b000226e46168c1b09b201cc0f5842281e7017438d8db117ce3f2c0a78be91c4a056c073cbf100863e3c75b8d9b08522fbc73980c30712257468f87b3025a1d147d1895b1ea23cf41de8487151e1cec54a8e3d0a6e39f48178bf517d62fcc80d86b3085a247442a894d04a62584095838f003a17da052cbf100863e3c75b8d9b08520e244a381bf1a3e1ecc09687451f46256c7a88f3d1d122fac5f6896d0ff6121c547873b152a38f429b902f17ea2fbc5f9901b0d6610b448e8855129a094c4b081050255018e5f88f8f1d6e10a44a381bf1a3e1ecc09687451f46256c7a88f3d0f76121c547873b152a38f429b823117e5017602e816117d101765fa804300ba024c5f88bef01ce2fcc021805d12122edc5968017014a07ec0fc806301b22fac0ca8aa309d210b43a48a5b09ba1fc443f806b17a626c40784093965a242452d8bbb076a19fc57b8d4511ca024c3f640f197e60cdc5dd83b50cfe1cac36d800111ca2f642318c2d067a06d46f0406b97e610b40fc81fb154618ec03580d7185a0dc415c88c31565039e02e816717d502965f6821f00b901ae18f863b0581018e02e87af17cd017602e816100c601ac5f58b6916062cb419b8107085501ae4db8bf117de10445f4836300aa09e43d18bf480cb36c40f18e371c4a2fa46cd80650e120292031c06320ae039c80d8bf300863e3c75b8d9b02c238941c48429128e06fc68f87b312b63d4479e87bb090e2a3c39d8bf10e8a3e8c5f58bf5205e1acc0358f970bee3b9c7398e7c80c7039c5f9816117d213a45f7819517e21d147d18f8f0086256c7a88eb71e7a366c2148e250712251c3dd8487151e1cec54a81bf1a3e1ecc10b901b09e62fac5f6896d1d1201742088363002e01546d88bf5205e0bd4188842d0fe239cc73e8ee70bee3e5c0be8fab123a080428f8a450f1e)) (q (ReplayFast.packedGroup 6 0x2aec0ca806b0b0612ec60d846f164a3dba00bcbbb06ce246c3208a371bb2005c153404992362eec19b85e11d6100660ca8c2f17960a442858049029206740b181af03ba006430780c281bb1e9c67740c596be2dfc5ae40a9800a02a40ae859f15322faa054c0051f8e26da033c99907b631ac4b08066812b410c82280c50152025425740d785fa24a206aca4116022172067cbf30586154c27b843d005e15f2062c569110610146ee40c38ad233e408785c3083637244b840a9910604c46ee40a5947a26f204bc43f0059001e00280070b42029435d859d0b3e09ea03ecbef10d21a14760406b832a1132003c07d000200140528beb016a2fbc5dd8bf1134a246c3208b6b146e01ac10185450a62081469b8097165a001c165887713b61d7424b8aec800f00045f48e31000e0654277844c80d701f400280a517d602d45dd8bf1134a246c26c864116d628dc4e38bf50ad2031416c83cb00d60b2c05485ef17e6000c061406b97ea001461c8bef00022fa44db802f00d503165f889a517d62dac32080a5146e0a9463a891b018a21dc72685e90bde379c44d8180818b2cb403e8001000a02945f580b517de2eec5f889a512362dac3208a37054a34dc63a809717ea2fa471889b7087e06540578c2f090a19d443f8b5d0d2e1fe45488181100a2024302825117f23aea061c42f0a7502d64348bbd0d0a1d3203ecbeb17e201f405240af832a0d52054cbf117d6190414485ee812f02a45f58bf116d6029400289a50c822fd40fe85d3146e2eec04b8be91da217bc41680e1051102a62e98bee814b174c5f78005014a167c2ce827a814b00145f685d317de07f441d816917ea264c5f889a517d6190451b8b6b17762cb404b8be90eba1efc2f7409797de07f44e88177090902463b983a10b99016e2d68a3114550016002856300b502367a182ec810f2fb4145809f15763d0c60d407f904e120202dcbbb00b501ce7398d9b17da3a244b6848880df35942c3406b9cca00b202dcbeb00b600144cf85c680b700140ae800117ea00145f78bf100b601bc5f9806b085a021c5f48073011a024a035c00117ea00145f78bf100b601bc5f9808717d201cc046890900022fcc27b87f1165a2fac5f780d91362296c04985a30602065403f84dd0e9203c443f806b1dd102364848b2d06da3e84017899d108a1b7c3bb876f12860c6425e408780022fbc5f8805b165a246c0f88cb080e72fb410f800480df2fac046800480cb2cb457b89a911ca26d44a188be80b72f9c3d7800480b312e4198831480a70b642068a10800b00145dd89a516a62dac5f5402d85f23e9200bc9a511960e0c1df88e8800b2eec5f58a99136e00140398bf117ea000400b802d1eee005a016cbed0aee027c145802d1eae00042778bf30586097455d8bed013e0a2c7a18c1b012e07c4029841f1219014e48d8bed05163d8c7598dac805b2fa42f4805917e6139c216802500021a1459d88970bd21d645f6809f0aee025c4348b2d123601bc00e84d918d23c342f08a5114621c642ea853f17be05a46ce8b6105c100965f6815f0152021c110401d97da15dc04f81ed15760a2c7a18c1b014a3d8c5b9822106d2095412d84830899005e02d807317e22fd40298bed0aee027c00081f1000a246c0378b2d1d16366c21480af1ce6030c5f986b320363adc7e58abb1ea21d147c78fa3205e1c6c6d8814f1c4a03741c4802d12ba13e46348d1f03ce007432e873b004a04b454a80651c7a13cc394891d153e005a02dc14f17d1014e0578bf117ea2fcc216814f17d20654712807300b60a2c04f8577000239cc27382c31d6e07c455d8b2d123601bc38d8db1005a102420e8c69003a30b436f8c8b11ea398c067858f07be09ac43f826f018900765f88bf517e610b44a6857700e600044f68b27003900b66d88bf117ea2fcc216894d00e60a2c04f85770002139c55d81ed05b600b400ed02f17ea2fcc359901b000201cc5f881f11f961d147d18f8f1b3610a4061838909f200144ae8d1f10ae1cec54a8a75153e39f4216894d1ea227b406a819900a60bc45898e37063e3834045801d0cba04b471e891d04a604ac3948505183e16da016cc2d0dbe033c1b4839b0059016e4b68d9b085200045fa8bf100e602bc73983bd01862fcc21686b320363adc0f88fcb000a3d443a28f8f1f4640bc74489bf1a3e147442b873b152a29d454f814f17d238944a683891cfa3b9c32e812d1c7a246c48e825302561ca4480809100b613644dc89bb0e561a0c51e8f0c80b7366c7448c1f1332022c71b829117ea2fcc216894d00020b0c0f8877f00b61cbc48d889d14c6162c25a8b951bda028475989e480b736c44798e0d026607cc17885c30aae016a057c03912362b044dd8b031e75029648d8b2d03da044416d89710b16377c11481168123366c4b088f30e3636c2033ce251b3623cc0338db10ada0c5202ccbed013e0a2c7a185770e4a21dc5b48001157600e447586eb07be18d45e28c030e7a05a468c868b04420bb44f68232800b2eec5fa8bf100e600145f582391eee2fb2002c9b717d62fd45f8807300022fbc002800100e62fc40f88090800b001400081f10bd21d7448d8b2d17e610b400084e7058608e45f6850908360b642e485d5140617842158aff161202bc6f68b3f16c207b41b5809500b100165f4802f17e6) (ReplayFast.packedGroup 6 0x38447d580a90009013e027852081cf10b416c85090b8208d420d80bf0146035c5b68121009e12641c58283018a30ea072cbed113a359c0e88cbb0dba2892062c0ff1a420312070c509086e10b41b38569067e167479982cd02321b3206fc0dd12222fb45dd8b03043207545b48cd30e7a2fd479380df0072019479d40df97ea3464284841b017e2fb42ce8c99087e3ccc07685810006013c08c873f167a20a41d7844a819310fc16c8be7001e326469280c90896000c30080ed0c26107c05086e102f22b9471040c98aa610bc2b4836705b2167464c8509086e248c69286cd040a02740b680c9199a012c13b40dd97ce24445dd866a81b32bcc01640a397ea10b420d82d90a12349405181ec805f28f401786b50df9030e5f6872f172a030c44e8efe80ff0a6c75b807e812f05bc0b58157113a025a068c8a901a1035e5fa85091279035651981a4817b2fc41a981591466234c154407f81b6310452180ae80c3018475b86c5120202f403f8e8a81a3018405f828b03fa2f943ba819708b102d639787c708e21e6c14780b4818b0d3c191405d9c6e0a6c62c805d1b61030e4138c051b3102f671b8be91c461f3c1ca8998816b27545f340af853638dc5f48e230f9e3b6452c40a99c6e388c76c8be90f9e2fb44b68e89120239cc4cc40a7817e1a5c07e8be6812b26945ee407d934a3732036cb6b00d901d674381bd12cd01b6602829680cb04f4215402d80fa1082011c52f1a8d00265f781cf00a1001e14580de800b131c2ec4001800a008c000800717ce167411140018002001c38d8be68003001c5f38beb1f6a2fd40028023087e00245f6806517d600045f7840317e601b4016842480db2fd4002800917da01945f5800717de01b420181fd014d01b60048bed000a2fbc5fa806508062fcc0118001000e2f9c036807503c22fa203ac43f06de2fbc70d855103fa06242b58195015e138427d85070d7e0f82032c0a917e1008e4db800717ce2fac32480011776246c0324009800e008c5dd80088047008c5f98767017a02d45fa800100ea001c5f3802317d6150c0028001016a02f45f985531266054c3b38fc717ea00dc2b48abb0d9a03a418b82ef0ede0f62011c00717ce22743b38001017a00147e38bf5087e02d4011802d012a206c5f4875d123d008e5f58b69004502f60038c53136d02d65f8800707862f9a054c00707862f9a04bcbd1062a1cbc411409597ea0ad42c985ba81170df4157402397ce22742b68022810f1454146828480fb0a6c647858c80e74144347406ba0a2238a034c73b1039019e53e8a9480b724847cc404d988a3e62011c02317cd01260ff8bf4808708045f9403d8b3a025a017c06917d5004e05e8bea801b004c006401d8b2200f200dc1f91915005e58480d0800f00145fa801717da006c0038001047202a400e824f02b9007654c8bea80370014003801b002e2fb400e8bf3115e283a00ec005000e000400d8bf5002e2fb4054802f03c22fa402180a9000a006c00b8bed005e07845f4819505422eec5f5891b0d921dcc43487311cbe2bec44b8885003a26c4062805b0121007600280070002006c00b8bed17ea2eec1b38beb10d210fc01787731cbe3ed405481e117d2065415084ef165a386c2a881fd0312246c2b58bcb149237cc41f8087003a05a4136841f0812136471584530bc211347838a0907263722021c0871cdd00be54c8bea803700bc00b8bed01520014677815d115e0784317801a805f2fcc00b8bed0152001c0028bf5115e032a00dc8b317d1005e0548007000a000400b8767049e006c0ae8bf5012e2fa415a8c3900de07845f9401b800a000400b800701521d9c127815d19dd00665f9802f09ee10f4176401797d6005c0ae8bf5000e00140008535003602a4021820504060062021c0cb17e5006e5dd86ba802f2fac002800706ce02a45fa800100fa15a400b8bf30aa610bc0658205040626dc55d809d0b063bf427384bb199a239c4f6846f1edd006606c80d6802f07840028beb01522fd42b4807d000e0d9c0008be901ba03840008bf5000a001c0548beb00fa02d45f480dd04d215a45dd836712362da400c85450a6208141018017165a26dc10c84ef1576065403585830976306c27d8507164a0c5c0cc86270bc2183c07f8ded16ba030c6e4839914c22e044d983c107be21fc06a83c5104a188a00cc00117ea001400380a917d601f405a8be901ba3f2c6cd84291c4a0e244a38eb70e8a15a47d1896d17760d9c48d902f0196406459689b704322aec0ca8e731fe239f44ae84f91a3e215c00c8e370116005c7c780430e76006c00f83db08862a5468a8785009a29d406d8e89153e1974033812d120238f47a38ba9123a04ac8279023206e412c471868f098a1c3c089871b066e06f46d885e11c6a01cc46288e0808700140038beb015202d45fa856917d2000403e80dd17760d9c13489b7002e38946cd891b165a2aec00c8e3701163fc40ca8c2f071210a44a38eb71ce613e44ae8d1f10ae09bc73e8219019640647e587451f4625b47a8902f12c2012414582951d123b9c04a80671df2010c4808a951e8e2ea453a820d153e38f448e904f0256408c81b904b11c61a3c262870f02261c6c19b8a3d1b621784514807307ba33e2024c0a9009103865f98553058610bc06584f70fce149c102820304f6))) (q (q (ReplayFast.packedGroup 6 0xff45838789008e01fa032cb2d17ce0194182806680ff3f7c1924079800a2fc40278be90eba31345858d4a80cb10fc2ce8be70b160b6c03286cc809f013c5f9804d97760132027c15d136e18b45f8800500f200fc1fe871b17ce09cc03e8b07017e06540558047044e30f43c4805f05e203ac1ab84f71e22054c5fa842d08d60cdc03f804f17d901fe215876f0e2501f63ae8b2d1776202a03ccbe917761df203acbf5085a142402e8115083e399a039c09f0b9d01b67518be680d72fb4145807b013e3d0c2c1401f807e0ff45f9806b044e007c04282bf027203ea035cbf30586089c1a08151038a07a405884610689011e18283fd187a160c04080fb0242011c15e4069825e1adc35887f50596333a033c227120e261c703404197ea15ec020406586fa0adc5b1406397021bda030cbed03fa20ec36a8169123d004e48d80a6800f2f9c5f6856f03fa001c2bf801280b71de46fb83f480ab03545f840218c1e18340108e7a805b0bfc045400b800a2fa4277803f1aba054c3f44005801600145f889a517760ee2011c57700b9002e002800b177601f45f8400b8046002c4db401397ce02fc6488be68017002c0028bf10b3a01545dd800517e2008c00589a5005a00145f88b6b134a167400581fd000a2fc45198bbb120e029c04a8a2917ce107c145809f1a920344088812700da07642db80130df501565f48c350bf100b62ce856f03fa28cc48380a7012a28a45f3841f05162f9445585b5035215fa009cc870c49002e0028bf10c5a09ec5f6800517e228cc5dd8b6b134a244461a806117ea002c64c803909422fa43aa8b0b181e07642f9400b97762cb4033800517e22fb44d28bbb17ea0184359902f12b63e3479e800f12da30d42ce8e891de636c403f8f51191a2b6c75b8e37005a0a6c0df8d1f04be008c7d18fab1086002c24388d500d23f2c71e8537153e289c20f8eef13062dac5198273032a290c274805117ee080c10285310026389476c805500ca24043c78a451c1e1cdc02d8b030432018a033cda517d1016e80d87e718ee082c02d40659ce62fc44d28b6b1466266463586410d4a14a202acbed16d61cbc06184b5014206b467989e5062e36a43954013965a004c02a4063915a02f2009c0b50f02004a011cbbb000a008c5f8406197e62fc451989111ada06340b98dea80bb380c166405b8a4a01d2002c0051776018a021c121023e2ca201cc59d00f2103c521402394b6241c519899b145100164db8023000a2fd42bb8bbb0072010c02d8bbb122219aa02dcbe7017e0a2c04f85cf009a2fcc216894d009e1a14077404f97ea10b411a809f051602fc0ca857700f627546a1859709b6132c1b286df164a2a6c10380b9008101365968b0316d2041c5d987770855010e48888a90b3a01dc5f38bf3044a2c0c7ab8f3b0bf226e433e4039965a2eec6d28be88047008c4db402f97d209cc5fa8e0302a2013c58840239eee003c0178b2d000a2fd42bb8bbb1d6e00e405f828b013e008c05f857703fa0d9c454859d124601dc1748be901a22de42ac88068047008c2c5890305b62fa44ea8d430996134c2a040239b62008c4ea8d430b2e163c26584d30422122c24982db02463cb43a3841f1f11008e3a28fa312b63d4479e83871c6e03643dd8487151e2cb402e8e7312ba347c4078067205e3f2c5f48e230f9e078476c80232036323453a8575025a38f448e80431c223eac56d804d1f1e1e3c5198b6b00c2015201ccb2d12222f9c44e858b1a66240c16d8be9007217e426584d30916086c1088d4280732f9c5318b2d0d2e287c3bb81da805f00145fa89110aee2eec00a823917e62f9c581889d16d2025439e802f1036032401c88290c9a1dcc276869308ba208c77887a10c6100e65fa850905b215dc03d81fd087e1f8c2ce892314da086c10e8c2b18ba06a41c682ea805f2f9c44e801517e6086445e803902aa019440a8d1b14c605c2002c9b717da3ddc5f6902f001e0014596895b1ea238dc4b68e8900161d147d18f3d1f963adc2438a8f005e406c1c380d900ba26fc68f880f00ce29d402d862d1f1e1ecc0968e3d123a010c7088fab15b6323406d8e731771016e5fa802f17e61acc817901b1f961d147d1800512b63d4479e800f1c6e2fb44b68e8900163adc2438a8f01b226fc68f880f00ce29d454f8b2d070e01742168235014624445dd85690b3a03a47398c41191a15d40968e3d123a02bc4a689d5052a28f43be8e25072a02a44cc89010f1e016c7d58e1118ee412c035807306921c3c0898d3f144e190435186a519f228340018b6b152102be5968da517d102a65e5856906ce0f740598aa719f2229c4bf8b1480eb412c035870f00e60d22017cbed165a24445dd8b030432214c3bb85e1147a3fc403a83d3119200ba051c911177619ac5f3400597da3ddc5fa8004809f0ddc2954005936e037c5f980dd083602fc75b8bbb001e038400280dd01be2fcc5dd804f0af20392027c42d05b214242e08235083602fc24581ed0146035c5b6809b0216046424c8de301120f2413880c5182100166d880e70af200147658bf309d21354216894d0af2106c17a8337085a106c5a88fe31e3e04840274005a0363f2c3a28f3d1c6e2fb44b68e890016121c016829b037e347c46a8fa30af22abc7c78f9f14ea40bc05780db04be04b471e891d0086) (ReplayFast.packedGroup 6 0x2c0068005134a2fc40048783136d002e0058bed1eee00443168bf080232eec0028009001a103400b8273019a0fbc1b18d910f060c341838fdb17e62fd400e82d900222eec60c401197ce0bd40088dfd157230c458885ff0c4e022414a8c37001e03fc5ff8323069e0d2c1938a6a80232f9c16c8bbb06c62cfc5d2400f97ea140424c85e6801b002c10f8bec8017002c5f889a5001a002c5f88bbd099100360058bf1134a001400680171d8e063c3c580cd0bf2002c004845b081a2fc45b581d5004e2fcc5fa82d90aee014c79483b3086227e431f848f056636fa006c00b17e22eec4d885c68017002400c800480130014004800f0ee6246c59683430042005c139800b1d523ddc5f6400b802e06543178009800a0334008801704e61de40118bed17ee1dbc3bb8b2d0bc2004c4db8021000a03340088b790406005c1398009040a0034208817f0ef22b7c6728b17150a29440058bf109d200dc6668b6b10c20fd2008cb2d1236109c0068005019a008400b827300122cb40ca8ce508222c5c5dd8a8514a22ecc5f88bf316d626941c28ccd0c8219da006c00500462fb4007800d002226da004c54700110036007802317ce2fd43068bed113a0084596801704e60014066843f032a251429c891b14c625c44ba82db053e00343ae8adf109a016c1fa803304a200dc7578bf302a61c8c6ae81c309862f3c02c400d97ce1834596897112ea0a7c5f6889d0f7a05ec3b282d717a206e4438800d0c9a19c45d38b65135e0b9c57c4023800a0334010801703fa246c5bc85f917762cb4576402180423ddc011402180422fc45dd8f148043009400b8273000a033401087790e92008c5fb8b2d005626dc009cc97002500ae3bb876f0bc22eec00280cd0ef22cb400b8273068e05545f98bf506c610442748d13183200aa005cbf1000a2fcc308800a804300845f88bbb1e290086011821f136e00940028411019a005c139800f165a008c1f78bbb1766087c1b1802d17ea2fcc1c2801d155606546608627052a0cdc063802b0bc20c7439a871315461ee40a9809b00423fb2015c4d70fe210441b182f517e62cfc55f8da51a32369c0218469005614840a6402d802e00140668023043e0a3c66089b6804b008c4848be7004a2274531860d19be00b45f38bbb183100960118be7001e24245968a63178e25fc012402d850e06c41fa402597ce183444e8b2d02f62122011c00f00461dcc5968bed000a24240128bf1134a169a012cae90685008e5968017000a2fb47638779019a17e44848bbb15d9007e4138321000a033464b801517220a3c5f385e3082a32da00cc0271b2100465968be71a66004200bcbe9165a2eec6d240159722196404b40139722084c4f8401197ce2e74036860d14361862006cbe70c1a22744148c83037219345d186711716018a005c40117e2234c5b58991188e18e41998d3c800b0054002800d0016004400989b68017002c5e086850149004e5fa803d0c590036009800517e2002c008801517ea07547da8be7001a3ddc041823917d9004e009800500220be400a8bf5032a13bc5f8800b008a1dcc1398bc10b0e08d42cb801f165a214a009cbf317ea001400a8011007a0132008c00b1f92002c009800b0c5e00145f88011160e246c007800b0ee62cb41a180bf07fa005401f8273187a2f0434d8bf5032a10b478887891b12054c023822700be20bc178886b01c639c419b81bd13723c9c7dc40139eae2fca008c00b0c5e002c4338bf50d0a0044009401580163ddc00a800b17d23f245f881e117e6246c5f680771aa500560058be91af22f9c5f68bf5002a0ac42d3800500162f045f48d7917ce02fc5f68015154a2fd41588cbd002e2fc411c83e31e26181c5c48b650d0a1e3404887590db1005e5f98be717ea0ac400b8bf10aee01d200bcbf50a120be45f9842d09ce02b401d8022802b002c5f48b2d1236153c5fa8be9002618b45f8401383c22fcc216800509ce2fb400588470aee246c5968d7917ce0a2c05f83fd015a01ac0098025006a2a1c192860f130e21044ba401397da211c03d8abb011900365f98bf1056a154c5f88bf30586006406783968017002c0ae89b680172fd40278005001600f45f4800d03c22fca006c00d134a2fd4005800505f2013c2ce801300de005c005800d1776386400a8bec802f30e47798be680270df415b8e28801b00145fa804f001600f45f4800d03c22fca006cbf1056a16740378375072d002e028800b1776014400989a517ea013c21f859d000a139c00681950bf2290c1028203089a0d74718400b97e60784005400d97ea01440078be9002e246c5dd89a513fa004c5b5804f0b3a001475c8aff00ca00b4006875d134a2dac48d8b2d1776382c36b8ca300c1003603381a9034e134404e8d65091a00341ef80411da204fc155406795fe2dac5f28bed05562e2c5c0882b0b7a0422020c09b17ea15a45b6843f0b3a2fb45248b7305160ba40398041016e046c1af86ae80cb2f9c02889a512363d2a028c04f0b3a2fd40028bf107fa01e4139803f09de06540328bf303c23c443c480ab02a6019c05f8c2f00a208141018531161e160c162807e80cf00145fa807900ca2fcc01f8b6909de246c0348be680cb01e40ca800509de00fc1398bf107fa013c21f8553058611b403280bf00a201f405f8bf10586)) (q (ReplayFast.packedGroup 5 0xfbc001859f1776168c00389111fb62fcc640800d17d2003c5f68865001500465f88bf506da0fbc5f4827305b203342bb807b0dbe0b7c58c8dfd0a56012c1ce400f97ea0db40668577003601ec36f805d186201c2006c0050006168c39c400b9ace0d1a004c21f17d9001e00380050006168c4db4007800a000c2d180928007000c00387731ecd001e00580050012005c001889517ce223c5f682731d52063c3b9884f051e21444258031000e003400e858917ce34bc1398ea9031e16ac20a80c1154a03345fa8acf0ad6021c21782cd05e208542808d590132398458c82b2801b02ec0e64003800a0334004800b001a005c5fa8039136e000c005800500122f246c88bf103fa004c5f64003801600340028011002a002448880cd16f2005c52182730dd20a3c0078bf517e20de420682d9085e15a419f8b6b1a1a0ea44d2863f13f202843f98315000620bc5968d7f187e205a00ac00d0016032c5fa4011800a033400b82730dd2367c0c9800b001a00245b7828d06f203340138f950021003e005800d001e00545f8801317d900560658bf4801f001406680171b3e064c521800d00160de4004801917e200545b580550006003a006c00500160de40048881122210340668bf3003e07f45e48d911f2a06345f88a51062e2ddc4698b9309760b440068bed00aa0a7441389d713b2178a006c00d17e9007e0028bf3002e033452181d4801b2fcc5f88b770ad200341d9401d86c22fca00ac005019a002c00b80091cde00645f38b6b177628cc3e186910d1a1cac0a586411ad100461f4858917ea004458f83f30a9609244c481ef0671004e5dd8e1880230fa42c481fd019a2fd42b5842f07e61be44c4805d092a023c16986de801f03340fe8b7917762fd42b58b1f085e267459b805d011e2c640cf86de8017004c0078bed0012002c5fa82d91e6e223c5ca8579000a1fcc0508d3917e210341d48eb30b4d003e316800b00262fb4397800500120c8400b8273019a2fc41f7878303aa2fcc5fa82d9002a2f9c007800500122fc43c181d517e60fbc0098bed001626c467e801f0ab21292007c00f01021a546ab400f97ea0b6400e8d91060e0c341b1840d04e603346188b111bfa2ae404480110bfe003c09d81b6802b2fb444e8015172a1fcc2bc858480270014004801900262fc44d285a68027001400b8009001600645f8861100261e2c06682730e92063c22d89a51466009c5fa8053086234dc4cb4013800a00244d8801917e22eec2e3401197ea0b641398ab90bfe189c04482950021002e0048005001624946c88a0117e1004661b800f17fd00365f88bf31606234c0d980d28017) (ReplayFast.packedGroup 3 0x5f58a990002001400380030b3e18b2003c007000a000c2d189b6800f00240058b37000a2fc41b183ef0006167c5dd85a3000e24447ed8bf319022fd41b6800d17d2033423c8aed073e1ddc3b7834717da01ec36f802f1632003a004c00b000a2fc41b183ef0006167c5dd85a3000e24447ed8bf3190200345f4800917ea0db416c80cd0aee01ec36f848f163237f4007cd230096015a005c0050006167c5dd85a317e2001c4888fdb17e6002c024802917d9002e00280030b3e2eec2d1800712223f6c5f9800d17d2002c1bb80110011002e0028bf106c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808440800a000000480002000000000000000008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808440800a000000480002000000000000000008000000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808440800a000000480002000000000000000008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 157, 175, 178, 205, 207, 219, 226, 230, 235, 243] 0x808440800a000000480002000000000000000008000000010000000000000 hsat ?_ (by rfl)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

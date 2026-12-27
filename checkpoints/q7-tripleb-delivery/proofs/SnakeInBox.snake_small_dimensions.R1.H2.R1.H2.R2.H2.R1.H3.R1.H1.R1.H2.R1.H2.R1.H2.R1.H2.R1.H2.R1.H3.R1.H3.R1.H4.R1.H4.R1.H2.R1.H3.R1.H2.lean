import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xffdf825e)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1736df2a0)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x13466127c)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x19a2744680d) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1368bc)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21bc3584f) (leaf 0x1722dc5a8b3))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x14ce92522)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16e2bc538a3) (leaf 0xe3dc037e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x133836)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x18ff1862e)) (leaf 0xf61ac1d82b))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x13ee76282)) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b62ec4d893) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x125643484)) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021e43b859) (leaf 0xb956b236))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x15eeb6294)) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0xf1ddc256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 22 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 55 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 37 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 44 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 40 6 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 33 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x105603262)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x154878)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1408d0)) (leaf 0x1ba3546689d)) (.fork (leaf 0x16a2744a893) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x11de34270)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1488e0)) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762bc558a3) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x110e1a432)) (leaf 0x1ca33462845)) (.fork (leaf 0xe21a433849) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x145e84506)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12d653278)) (leaf 0x1b635c698c3)) (.fork (leaf 0x1922a444809) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0x168eca29a)) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762d459893) (leaf 0x12e8ac))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 24 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 31 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 27 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 42 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 35 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 52 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x102dfe260)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x152874)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x136e664ca)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16224447889) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1378be)) (leaf 0x1b633c6584b)) (.fork (leaf 0x1021c436851) (leaf 0x1a233c668cb))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x150e9a28c)) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1d22e454889) (leaf 0xe6dc638a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x10e615266)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x63e)) (leaf 0xba15426845))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x14267d4f8)) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1c22844e899) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x12964b276)) (leaf 0x1c234466851)) (.fork (leaf 0x18622c41803) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0xc214427849) (leaf 0x14c868)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622b454831) (leaf 0xf5de4258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 23 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 57 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 26 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(finish h)⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 41 6 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(inc h 34 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x10960b264)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x15687c)) (leaf 0xbe15c0f817))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13be70280)) (leaf 0x1ce394718c3)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x121e3c272)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d42a835) (leaf 0xb5563234))) (.fork (.fork (.fork (leaf 0x19a1342280d) (leaf 0x15a6ad292)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2c4578a7) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x113e2043e)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1b43584d) (leaf 0x1de33c5788f))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x14968b288)) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x13165b27a)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15a2744688b) (leaf 0x11f88e))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x14f86e)) (leaf 0x2023fc60881)) (.fork (leaf 0x1e62dc59893) (leaf 0xfcdf23e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 25 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 39 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 32 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 48 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 28 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 43 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 36 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1308b0)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x176ee62a2)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x13f84e)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19e2bc4788b) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x117e2826c)) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x1ea3946a8c5))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x1468dc)) (leaf 0x1da394668ad)) (.fork (leaf 0x1ce2dc53827) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x10d613266)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0xd619431823) (leaf 0x2b9)) (leaf 0xea1cc1a833))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x14167b4f4)) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x13b846)) (leaf 0x1a233c64851)) (.fork (leaf 0x1f61ec3583b) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x161ebc296)) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e22c4578ad) (leaf 0xf3de0258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 23 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 56 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 29 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 26 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(start h 4 (by decide))⟩,(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 41 4 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 50 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x106e06262)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x15587a)) (leaf 0x7a0d40e815))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x13ae6e280)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16e2644b893) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x11fe38270)) (leaf 0x1a233c4784f)) (.fork (leaf 0xea1cc32835) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x157ea8290)) (leaf 0x1f63cc71873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x111e1c436)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1448d8)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x12f65727a)) (leaf 0x1e635c69893)) (.fork (leaf 0x15623c45883) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0xae15429843) (leaf 0x14e8ec)) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1762dc598a3) (leaf 0xfbdf025c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 24 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 31 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 47 7 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 27 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 36 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x103e00260)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x153876)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x137e684ce)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x11be3026e)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1f63cc6d8d3))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x15369f28e)) (leaf 0x1de39c5786f)) (.fork (leaf 0x15e2b45588b) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x10fe18268)) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca19422825) (leaf 0x1a233c2884f))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x144e82286)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14227448821) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x13c8c8)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x13224444809) (leaf 0xc05792f0))) (.fork (.fork (.fork (leaf 0x1a21842884f) (leaf 0x165ec4298)) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2d459893) (leaf 0xf85e925a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 23 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 30 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 46 5 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 27 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 42 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 51 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x10a60d264)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x15787e)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x13d673282)) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x13a844)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x15deb4294)) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x114e22442)) (leaf 0x1b232463889)) (.fork (leaf 0x1da1b42682d) (leaf 0x1da394568a5))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x14585a)) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e2a4538a3) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x13365f27c)) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2744888d) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1706d929e)) (leaf 0x87)) (.fork (leaf 0x16a2cc52835) (leaf 0xfedf625e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 25 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 40 3 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 49 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 28 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 54 7 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1005f93f0)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x151872)) (leaf 0x6d05a))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x134e6227c)) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15e2444788b) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x11762726c)) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1ac3384f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x14d693524)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x10ce12266)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x2b5)) (leaf 0x1622bc1882f))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1428d4)) (leaf 0x1da3a472865)) (.fork (leaf 0x1422744d895) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x126645274)) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1ec3583b) (leaf 0xba56d236))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x14b866)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822c4578ad) (leaf 0x12c828))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 22 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 56 0 (by decide))⟩,(filled h 44 (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 37 7 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 29 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 26 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(start h 2 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 33 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x105e04406)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1816fb2a8)) (leaf 0x7a0b40e80d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x13a66d280)) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16a2744c895) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x11ee36270)) (leaf 0x1a233c6384f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x156ea6290)) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x11161b434)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda1ac2582b) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x146685508)) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ca2a4528a3) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x13d84a)) (leaf 0x1b635c69893)) (.fork (leaf 0x13623445883) (leaf 0xc357f23c))) (.fork (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1696cb594)) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e62d4598a3) (leaf 0xfb5ef25c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 24 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 31 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 47 5 (by decide))⟩,(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 27 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 42 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 52 7 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1035ff260)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17a6ed2a4)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1376674cc)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x340580a012223846010) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x11ae2e26e)) (leaf 0x1ba3346288d)) (.fork (leaf 0x1e61dc39833) (leaf 0x1be36c678cb))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x1478de)) (leaf 0x1de39c678af)) (.fork (leaf 0x15e2b4558a3) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x134838)) (leaf 0x19a324628c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xee19c2b847))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x142e7e4fa)) (leaf 0x1ea39462865)) (.fork (leaf 0x1822844e891) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x12a64d276)) (leaf 0x1e234466851)) (.fork (leaf 0x18624c41803) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x164ec2298)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0xf75e725a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 23 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 30 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 41 7 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 34 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 51 5 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x109e0c264)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1887092ac)) (leaf 0x4207c0e81b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x141852)) (leaf 0x1ce39471863)) (.fork (leaf 0x1722644b889) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x122e3e272)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21dc33857) (leaf 0xb6565234))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x15b6af292)) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e2bc4782f) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x114621440)) (leaf 0x19231c62889)) (.fork (leaf 0xda1ac2682d) (leaf 0x1ba36c4e89b))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x149e8c288)) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ca2b452825) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x13e8cc)) (leaf 0x1be35c4b857)) (.fork (leaf 0x19a2b44688b) (leaf 0xc6d8623e))) (.fork (.fork (.fork (leaf 0xe615c29843) (leaf 0x16f6d729e)) (leaf 0x85)) (.fork (leaf 0x1e62ec59893) (leaf 0x12f8ae))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 25 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 32 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 48 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 28 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 43 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 54 5 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1025fd260)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1776e72a2)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x13666527e)) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x118e2a26c)) (leaf 0x1b633c658c3)) (.fork (leaf 0xde19c2782f) (leaf 0x1de39c678c7))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x14fe9828c)) (leaf 0x1da3945686d)) (.fork (leaf 0x1722c454889) (leaf 0xe65c5388))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x10de14266)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x2bd)) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0x108139) (leaf 0x141e7c4f6)) (leaf 0x1d239462865)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x128649276)) (leaf 0x1a233464851)) (.fork (leaf 0x12622c41803) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x1626bd296)) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622bc54831) (leaf 0xf4de2258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 23 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 56 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 38 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 29 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 26 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(start h 6 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 3 (by decide)),(prev h 41 5 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 34 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 50 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1328b4)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x184f022aa)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13b66f280)) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1398c2)) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ea1d439835) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1498e2)) (leaf 0x1f63cc59873)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x11361f26a)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe21b43584d) (leaf 0x17a2b44e88d))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x148e8a288)) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2b4548a5) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x13065927a)) (leaf 0x1e636c69893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0xae15429813) (leaf 0x16c6d129c)) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0xfc5f13e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 28 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 43 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 36 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 53 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x131832)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17def42a6)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1386694d0)) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16a2644a893) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x138840)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1ea3cc728e3))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x1546a128e)) (leaf 0x114a27)) (.fork (leaf 0x1762b4558a3) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x110619430)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xea1cc2a853))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x145683504)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1c22844e821) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x12c651278)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x15226444809) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x14d8ea)) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e2d459833) (leaf 0xf95eb25a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 46 7 (by decide))⟩,(conC h 9 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 27 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 42 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 35 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x10ae0e264)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x18bf102ae)) (leaf 0x15a29416825))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x13de744e6)) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62744d88b) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x124e42274)) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1dc33857) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x15e6b5294)) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x115623444)) (leaf 0x1d234464889)) (.fork (leaf 0x10a16d) (leaf 0x1de39c578a7))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x14c69128a)) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x133e6027c)) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2b44e88d) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1508f0)) (leaf 0x5602c)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0xff5f725e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 25 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 40 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 33 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 49 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 28 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 44 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xffdf83ee)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x173ee02a0)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1346614c0)) (leaf 0x1f63746d89b)) (.fork (leaf 0x19a2b44680d) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x116e2626c)) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x14d69328a)) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x10c611266)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xce19431843) (leaf 0x2b3)) (leaf 0x1622b41882d))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x13f677282)) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x125e44274)) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e43b839) (leaf 0xb9d6c236))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x15eeb656a)) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622bc568a9) (leaf 0xf25dd256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 22 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 37 6 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 29 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 44 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 26 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(start h 1 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 40 7 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 33 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 49 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x105e04262)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1548f8)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x139e6c280)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2744a893) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x11e635270)) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x1566a5290)) (leaf 0x1f63d479873)) (.fork (leaf 0x1762bc5588b) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x11161b268)) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21c434867) (leaf 0xf61cc35863))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x146685286)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15a2a4528a3) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x12de54278)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x11e23445883) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1696cb29a)) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0xfadee25c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 24 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 39 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(inc h 31 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 47 4 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 27 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 42 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 35 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 52 7 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x102dfe3fa)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1528f4)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x13766727e)) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a224447889) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x11a62d26e)) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1ba36c668cb))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x14785e)) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x10e615428)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac31823) (leaf 0xde19c27847))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x142e7e284)) (leaf 0x1ea3b472865)) (.fork (leaf 0x1422744c821) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x129e4c276)) (leaf 0x1e234466891)) (.fork (leaf 0x14624c41803) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0xe214427849) (leaf 0x14c8e8)) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622b448831) (leaf 0x12d8aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 23 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 57 1 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 30 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 26 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 41 7 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 34 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x10960b414)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1568fc)) (leaf 0xee15c1b817))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x13be704de)) (leaf 0x1ce394718a3)) (.fork (leaf 0x114197) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x12263d272)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1942a835) (leaf 0xb5d64234))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x15aeae292)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1de2fc588af) (leaf 0xee5d53a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x11462126a)) (leaf 0x1ce33c63847)) (.fork (leaf 0xfa1b43582d) (leaf 0x1ee35c5b897))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x14968b514)) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x13e84c)) (leaf 0x1be35c63857)) (.fork (leaf 0x19a2744688b) (leaf 0xc658523e))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0x14f8ee)) (leaf 0x5)) (.fork (leaf 0x1e62ec598a3) (leaf 0x12f82e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(prev h 25 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 32 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 48 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 28 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 43 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 54 1 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x101dfc260)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x176ee65ca)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x13f8ce)) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19e2bc4780f) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x11862926c)) (leaf 0x1b63346588b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1be35c678c7))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x14f69728c)) (leaf 0x1da3946686d)) (.fork (leaf 0x1d22a453889) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x10d613424)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x2bb)) (leaf 0xf61cc1d833))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x141e7c284)) (leaf 0x1ea3a472865)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x13b8c6)) (leaf 0x1a233c48851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x161ebc576)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622bc56831) (leaf 0xf45e1258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 23 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 56 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 29 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 45 4 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 26 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(start h 5 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(inc h 41 5 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 50 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x107607262)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1558fa)) (leaf 0xba1540e815))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13ae6e4da)) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x139842)) (leaf 0x19e32c6384f)) (.fork (leaf 0xea1cc2a835) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x149862)) (leaf 0x1f63cc69873)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1358ba)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21b435865) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x148689288)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x12fe5827a)) (leaf 0x1e636c698c3)) (.fork (leaf 0x15626c45883) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0x16bed029c)) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1762dc59893) (leaf 0xfbdf03de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 24 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 43 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 36 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 53 5 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x103e003fe)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1538f6)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x13866927e)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13a2644a893) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x11c63126e)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1d239c728e3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x153ea028e)) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15e2b45582b) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x110619268)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb215c2a853))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x145683286)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1822844e821) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12be50278)) (leaf 0x1b6354698c3)) (.fork (leaf 0x19224444809) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0xe214427811) (leaf 0x165ec4586)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0xf8dea25a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 23 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 30 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 46 6 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 27 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 42 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 35 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 51 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x10a60d418)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x10aa13) (leaf 0x1578fe)) (leaf 0x7a0d416825))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13de74282)) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62744d893) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x13a8c4)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1cc2b837) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x15deb4566)) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x11562326a)) (leaf 0x1d232463889)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x17e2dc578a7))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x14be9028a)) (leaf 0x1d239c728c9)) (.fork (leaf 0x16e2bc548a7) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x13365f4bc)) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44888d) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x150870)) (leaf 0x4e01c)) (.fork (leaf 0x17a2e45a8a5) (leaf 0xfedf63ea))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 25 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 40 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 49 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 28 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 44 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x130830)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1518f2)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x134e624c2)) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x19e2bc4888f) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x11762744c)) (leaf 0x19e3346588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1da394668c5))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x14685c)) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x10ce12422)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xd619431843) (leaf 0x2b7)) (leaf 0x720dc1a833))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x14167b284)) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x126e46274)) (leaf 0x1a233c66851)) (.fork (leaf 0xf61cc3583b) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x1616bb296)) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622bc56891) (leaf 0x12c8a8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 23 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 56 1 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 37 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 29 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 26 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(start h 3 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 41 4 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 33 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 50 5 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x106605262)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x181efc2a8)) (leaf 0xbe13c0f80f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x13a66d4d8)) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x11f637270)) (leaf 0x1be3446784f)) (.fork (leaf 0xea1cc32855) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x1576a7290)) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x111e1c268)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1ac2582b) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x144858)) (leaf 0x1ee39c718c7)) (.fork (leaf 0x16a2b4528a3) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x13d8ca)) (leaf 0x1e635c698c3)) (.fork (leaf 0x13623c45883) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0x1a214426811) (leaf 0x14e86c)) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1e62d459893) (leaf 0xfb5ef3dc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 24 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 31 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 47 6 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 27 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1035ff3fc)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17aeee2a4)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x137e6827e)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12e25449883) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x11b62f26e)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61cc31833) (leaf 0x1be36c6b8d3))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x152e9e28e)) (leaf 0x1de39c6786f)) (.fork (leaf 0x1762bc568ab) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1348b8)) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xde1ac2784b))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1438d6)) (leaf 0x1ea39452865)) (.fork (leaf 0x1c22844e891) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13c848)) (leaf 0x1a233448851)) (.fork (leaf 0x18628c41803) (leaf 0xbfd782ee))) (.fork (.fork (.fork (leaf 0xc214427811) (leaf 0x1656c3298)) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2d4598a3) (leaf 0xf7de825a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 23 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 30 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 46 4 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 51 6 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x109e0c416)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x188f0a2ac)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1418d2)) (leaf 0x1e6394718c3)) (.fork (leaf 0x1422644a889) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x12363f272)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee1cc33857) (leaf 0xb6d66234))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x14a864)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x114e2226a)) (leaf 0x1a232463889)) (.fork (leaf 0x1da1b43584d) (leaf 0x1f636c5d89b))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x149e8c516)) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15e2a4538a3) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x132e5e27c)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2744888d) (leaf 0xc758723e))) (.fork (.fork (.fork (leaf 0xe615c29813) (leaf 0x16fed829e)) (leaf 0x7)) (.fork (leaf 0x1722d459835) (leaf 0xfe5f525e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(prev h 25 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 32 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 28 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 43 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 37 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 54 6 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1025fd3f8)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1776e75cc)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x136e6627e)) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x11318f) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x13783e)) (leaf 0x1b633c6588b)) (.fork (leaf 0x108a0f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x15069928c)) (leaf 0x1e23bc738af)) (.fork (leaf 0x1d22c454889) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x10de14426)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x2bf)) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x14267d284)) (leaf 0x1d239452865)) (.fork (leaf 0x1822844e899) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x128e4a276)) (leaf 0x1c234466891)) (.fork (leaf 0x14622c41803) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1626bd578)) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622bc48831) (leaf 0xf55e3258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 23 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 56 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 38 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 26 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(start h 7 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 41 6 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(inc h 34 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 50 7 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x108e0a264)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1857032aa)) (leaf 0xea1541a815))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x13b66f4dc)) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x12163b272)) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21d42a835) (leaf 0xb4d62234))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0x159eac292)) (leaf 0x1e638c698b3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x113e2026a)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x1da3345688d))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x148e8a512)) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x130e5a27a)) (leaf 0x1aa34c62855)) (.fork (leaf 0x19a2444688b) (leaf 0x11f80e))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x16ced229c)) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62dc598a3) (leaf 0xfcdf225c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 25 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 39 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 32 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 48 4 (by decide))⟩,(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 28 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 43 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 36 6 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 53 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1318b2)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17e6f52a6)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x140850)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2644a893) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1388c0)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x148860)) (leaf 0x2023c4688b1)) (.fork (leaf 0x1762b45588b) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x110e1a268)) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21a433865) (leaf 0xee1cc2b853))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x145e84286)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16629451883) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x12ce52278)) (leaf 0x1b635469893)) (.fork (leaf 0x19226444809) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0x1686c929a)) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1762d4598a3) (leaf 0x12e82c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 27 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 42 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 35 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 52 5 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x10ae0e41a)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x18c7112ae)) (leaf 0xda1ac1682b))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x13e675282)) (leaf 0x1da39471865)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x125643274)) (leaf 0x1a233c668c9)) (.fork (leaf 0xee19c2b837) (leaf 0xb8d6a236))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15e6b5568)) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13683c)) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc35867) (leaf 0x1622bc568ab))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x14ce9228a)) (leaf 0x1d239c72869)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x133e604be)) (leaf 0x1f23646b899)) (.fork (leaf 0x15a2744680d) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x172ede2a0)) (leaf 0x5702e)) (.fork (leaf 0x1ea2e45a835) (leaf 0xff5f73ec))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 25 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 40 5 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 33 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 44 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 55 5 (by decide))⟩,(filled h 22 (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x184a5d6c39507062eb25f6c2a30c920a625f5c2a705392fa61558119053d2f9e1ef836097cb0aac14f4bd18bb62f425f1c3c5077d2f861e283c90c252f7e581826b04be09fc1494bdd82320a925edc60109321a4424b4bd989fe184a582ca21160a288a5ebc3870ad12f565cf85b097a7174c5e8c38708052f2e2748bca979f0fc41f78ae8979b18142428bbc9797139c5744bc9876e19fc1dc4bc78982130c3094bc58bfa0e9c33f83a49787180c259869109612f0633c860106d22ba4241845709312efe27683f106760c625dec60509c614a42874bbb87da174c2014bb989d62ba25dbc603176a194c0df4bb58386180a5d9c3ed0c0d2ec614e8606972706945c94baf8baa100a5d6caf307ca0d9c1b04bab82ae047c0a94ba9844608845754ba79612178c2c885cf0bdd2e9625a868d09712e8e30385b90d3216d25d0c5fb00b6055c04a4b9f8a7614f45744b9d898a12fc5764b9b8ba2181a5ccc34b0bf52e5e292852b0c252e562e684690b0615aa5c9c1a315cd2e461c1853d06c12e3e2ff83c10cfa0eea5c6c0b3016a2baa5c5c1f703ea2b9a5c4c4b70c052e1e0f981f115cd2e160e381cd15d52e0e5208a50966b2cd445b4b81966a22d25bfcb3511652df659a88b096f72cd44574b2396461f425bccb230f9d2dde59187cc96eb2c8c3e54b7396461f2258bcb170f852dc658b87c096df2c5c3df4b6d962e1ef25b5cb170f752c6e58d87a496d32c6c3d14b6796361e825b2cb1b0f3d2d8e58d879c96c32cac3ca4b5f96321d125aecb190e852d6e58c874096b32c6439f4b57964a1c8a58fcb1f0e252d5658f871096432c843824b1596421c0a55ac6f5156a2c543734b53956a1b8a5a8c5f906192d3e2f980ce969b17cc0194b4b8c0a141c34a850a969317442388568968f01a411b80a6968b181427185290a092d0e2ff83c10ce20efa5a0c37d077d2cfe3018285032e06ea59ec45b0af6157a59dc45b0af6120253eca7d15cd2ce646488cb166f11cc0cc8602966b22ac57a88ac9667133c26986129663180c01c81c314de02aa597c05100952ade30081b314da06e2588c5fd075a19b41d54b0b83d208840c4821c961b1c6c02e871c96371e64579879a962f1edc1c487b896271e9c31e87a8961f1f4c58ec0ed01ea17f41cd85fe96471f1457d87c6965b1e1c3c2875f0c721d82595cb2b0eea1e0a595cb2b165a2c643a38b270e722c8c3948b1f0e322c745878b13162e2c6c5868b0b149e29343544b0b96161ada586cb0d0d892c6e58d86ce962f2c5c36e4b1396261bb2587cb0f0df92c7658e870a965b2c645938b25163e2c843ad875d0e921d2c3a287350e6e1cac39287130e0a2cb458a8b110dca1b9c37086d5156e1b4a596c6f5014a1bba595cb19164e2c943b887730ebe1d8459487570e8a1cdc391871b0c5a1c72594c7610ebe1d2431b874a956b2ad43688aef0da52ad658886d496331cec57c873c964f2c945918726964b2c945938b19162a2c4437b86f90de21b9437386e10daa2ad43694b2796421c1a592cb1f0e292c8e5918b21163a1c22591cb1f0e2d2c8637f8af70e012c7e3868af10e1d2c765878b190df52c3e5898b0f0dd52c4e58b8b130db52c5e58d8b170d992c6e58d8b1d149a292c3534b1d96161ad258dcb0d0d852c665878b150dd12c3e5898b0f0db12c4e58b8b130d952c5e58b8b19149629243524b1996161aca58bcb0d0d812c565878b110dad2c3e5898b0f0d912c4e5898b151492291c3514b1596161ac2589cb0d0d7d2c4658786c716222c4c5228a430d3d2c4e58586ac96232c3435d4b0f961e2c445238a450d412c4658586ae961f1af4586c5f70d712c2e2f986aa96130024335800a960f0024334800a960b0024333800a96070024332800a96030024330800a95ff0024327800a95fb0014311800695f70014310800695f3001430f800695ef001430e800695eb000430d800295e7000430c800295e3000430b800295df000430a800295db17e42fa860e95d717dc2f9860c95d317d42fc860a95cf17cc2fb860895cb002c2f8800895c717ac0054ae18b3e002a56fc47f000d2b7623e800695b711ec0034ad988f2001a56bc477000d2b5623a800695a70e440034ad1871e001a567c38d000d2b361c5800695970d7c0014ac98672001a563c337000d2b1619a800695870c5c0014ac18626001a55fc311000d2af6175800295770ba40014ab985ce000a55bc2e500052ad617180029567001c17080049563001c16f8004955f001c16e8004955b001c16d80049557001c16c80049553000c16b8000954f000c16a8000954b000c16980009547000c16880009543000c1678000953f000c1668000953b0b0c0044a9b8582002254cc29100112a5e0ce8004952b066c0024a9382ea0002548c17300012a3e0b88000951b05bc0004a8b81be0012544c0dd00092a1e06d8004950b03640024a8381ae0012540c0d5000929fe069800494fb03040004a7b80ee001253cc075000929de039800494eb01c40024a7380de0012538c06d000929be024800494db011c0024a6b808a0012534c0430009299e0028021000d2996002801f000d298e002801d000d2986002801b000d297e0028019000d29760028017000d296e00080150005296600080130005295e000801100052956000800f0005294e000800d0005) (ReplayFast.packedGroup 6 0x2e045bb8ca311312dde64b88a696ff2dfc5bb8ca3112d2dde64b88a496fb2df45bb8ca311292dde64b88a296eb2dd45bb8b670f5e2dba5bacb0f0fb132066408b7516da2d943d64c81961e1f5a5accb5919022c345aa8b1516a6326269cc2ff163e17ea69bc9f1163227ca53ec5e704d203ec53e4c4395e2018c6214d3595ea12342368452985f2bc418f831898d317fc1e18c6898932bc4027804a98df2bd46374c6b8bfa0f1c6354c4b826e03246258c4897d7181c0f582a717d6192c1514c0595e63012628cc510c0d30c62bb8579186230ba699caf100a207b40254bc39786180a5dfcaf1177d2cee57e8b3a97232bcc5c84d318436195410e4c7d810a2bc403281ed023a31f2697c21f0c6208625d6c53d175934b657c80789a570eec2ff4d29878217fa693c2a10c0d349614c86069a470a8c3034d21877a17fa68fc3bf0bfd34761d785fc9a372bd42294d198962180a583cb070595345e04a85fa9a2b0d1c2fd4d13869217ea5d3c52d174d344657a81769a1f01ac2fc83309a1b2bdc18a4d0b89421802684c49f0c012e965d286029a0f12ec3014d05896a180a681c50f0c093406283860499ff14243024cfd960208f267dcafb072533e6578804a99ef02642fd4cf5812217ea679c0930bf533c604b85fa99df06cc3004ced8a1a1812581cb03052533ae08385fc99d32bcc1b04aff95fe05b2673c1bd0c0533960dc860099c706d43004ce1875617f266fc3ad0bf9337624b860099b70e9c2fe4cd98932180266bcb070bd9335624e860099a707143014cd18376180a667c5b50c0d33362dc860696132c242f74ccb8b62181a664c5bb0c0d331e2db8606998b16cc3034cc38536181a64ecaf106312c7e017802d0c020c0c2fe4b6796ce2c7c3c78b2d0f221dd43bc8765193a1d24044874a963f1dd458f4cc18c0a145c19f8b4a997f069c0d48ae6997b18142828693186d32ee40383cb101132e61248ae6996f2bbc243830905d92d062ff83c31681326664c86f2963f2c7c3be4c8d991a285a65acc8d14292c36586871e990332043974cb389361802658c91f039e2482657c8550832215a656c96709f625a2655c855083e215a60fc6050a36307c283848b15d132a6250849f0b120c042fe802d0bf5329e1e7811315da329657e8aea994722440b5888e9943218c42a864d10ad327e48f84c712412ad60db860096c317ec0488635011d2ca657a81e918dd2c6614585970c052c9e119860517722d2a592c2f509312cae094812715cd2fb65f6860696bb17fc1c38c2696bf07043014b1b95de0bb258bc0cd06ea17f2591c4df09b62ba2589c91f03be248264dcc9b16262c8c58b8b690f6a2c6c5af8b5d16562c945938b190f2a1e5c5948b610e961d243c387850e361c7404583450bf52d86391873716c21d243c2809d0e552d863a287330e861d643b687750efd2d765ae875316c22cb43b44b5f96c22cb45af876d0f022cac3cb4b13961e1f7264dc7f10fde326c3ef8b130fc1326e5b487b116e22de4590cb0f0fb52da65b48b21163e1e0464d8b5f0edd2c863c98b1f0eea1df258fcc9b0ed61da45948c9d96b61d3a64dcb5b16ba1d525adcb5b1936327458f8b2119322ad264ecb0d0e41326e640873099331bbc61286f0992f227457f889e992b235c57e88d8992718144728c3b11cd32464ca82391325323e64789e90b16279a647c601191e279c2c689e8991f17f44f3827913d132365098c5314212d5e5188b071465322e51c8b0914752d7e5ae875916be3204593873496bb2d746458b0d16ad322e6408732991318145dc8ae9091a1412643c3870896102a642c8550292215a641c607179e2ee42d84c818e5601ac3964c7f8f0a1e1c1ac835315d92eee1c3844b177531f6029804a98f707a40bd820897e318142798bf098f31804245851b05e6126263bc6070b7216ec2758bce98eb180417e851b17b531ce123817d04b531c6300851b0c020bf4244849898df06440d3817698db181c26e8c5098d70bdc1d74c6986fa0ef2633cc530b420a8a632c3250801318e0f284c70c0131862af86890ac1317e0f381e115d5317614f860698b703ac2fe4c59875217f262bc603046e315601d81ba98a7171c156860698a3170c29785ba989f09b41388610989b0d342fd4c4b8c5e04ca624c137019204d2623c095013610f401585fc988b2e3457580270135310e08b804a984b309401f85fe988302040418ae6987f094c1288ae6987b133426b8aec987712440d5860298730a9c12282a4986f142c3024c3582722baa619c05b012130c61aa83570c2530be2be85790aee15ec576834f06a2184a616c9d10afe274a615c6050a1a19dc2874c29825e18a40994c27876e17fa5f5c1eb17d53096020830b0c05308e2d881eb040a171c15585b897bb0aec5ee4bb989da2ee2610c48915d1307e30284eb0912141a60ec605067613b42834c1b884a184a60cc5810b06184a60bcb9d093530560df8602982720344114c1190aa04ec42b4bc388e216545e14c0f8c0a0cec276850c981b11bc5744c0b86362efa604c56d0d1a15c2603c39d180b0da41b04c0393f62c0c4fe4c01890a14325ffc967044a25a25fec94312a52fee4cf8b0113412fce50e8bf297f319741504bf7848a0a6a5fac46715d92c165828a2697e72c145124bf189c6142a5f7c5790aee)) (q (ReplayFast.packedGroup 6 0x2ffc5964e299b4214bc6044e278886336a712c16500fe054a711cded16b22dac6098b6319761fd2710c1c903961842679c5fb19e618a46784c338bf600ac1168c32993732c44898e1f91e623f2707c4050d02100a6a9cb591aa6383c3f98e011c3e326a707cb21193538066fc87de991726ac29a89ac96b31e9c58b87a89bdb37b45ac8d39191537b62fe8ded16b238042fd8301191537b63008c8b00622d626eecddd1bda18026f5c989130e37ac70785fa9c3f2dd46a84e1d99761f8270dc2290462184270cc45508c6346a70bc78701761e1256dcadb0ae1385623885749c2717f42c48373178938460c98d109c1f148c117860097932f242ff4ddf80be377a56dcadb0ad137663008b9d1bb22bb2706c5ff07860dec5a14d0b8c022e74576845b1a15382e2978cce9bcf379c6854e0983aa2baa703c3c315d93816403810f1011320642a842310ad2cb64a5895b12d92da65b48b2d1901380e58f82fd19e938066458b1f16b137fe4948dfd91fa244a6fdc80707a22022535cd1714d633d26fcc80702162022568c5ff06fa15c45688d1e9bef26e44e34df596f22d9a55fc5ff16ba0e1c55f4df3900e0f3c4044df1905a20d2567c5ff06f6102c5678d1e9bdf215421388569713046c08e8ae69a0b180c682868b171137b645c8461117537ae4c38233131137a61b18ce8957f2afc68f4de38822378a6f3c66f1a1137966748ae89bc7105c3094de192be25c26efc04d19f1377645c81851175376e14282689a0f180c5ce8aed08ca341a6ecc45b19a9375e4e489d69bab35ec64c8b051a962de45f98b669ba710545764dd1872a0e645744dcf906a21226e6c3211939372e1778b1a9b930dec209840a9b8f2b4c566840a9b8b181c08f8dc38556330a6e0c60105fa162466c4dbf887a36da6dec2750bfa0dcc2c685609b77144c28f8bee9b7310e46dbc397086936d630382bb17d936465ce84211b2136ce2ff859516b936c61798b1a9b5f0e8c1d08ae89b5b0e7c1ce8ae89b570bd458d4da9873a30126d3caed173a119c6834da58a6214cc5744da388ae346a6cec5311b3936862bd857d15d9367e31782069b3b116469a4cb9848e32e2619c5fb02b630ca6cdc17b1a2136660ca8d1097d32fa43034d9782fa34426cac05b0401364e29b853915d136465e3841b1739363e29b846b1a353636117851d0c01362e5ff89709b13051c0954d878bf633dc3158cf2961b26bc4c58b0c9b0b25ac4bd4d479a8e25726c1c94712b936064a389589aff249449d4d7d9926243a5f3c8f9121d325647c8914992f325c64a4b0f90b621ba69ec85b10e9351669d884496fb20c44224b7b9062212a5b1cb6310452dce5b987fe96ef1f943ff4d4396e61fe26a4c7e50ff1351e6a38d491291351e6518d471279328e59c8ca3124d2ce66498b391221324e6498d4316ee2dec4604c93992623ea6a1cd4316fa35144434d439a82350c4384d419a7e350442e4d3f9a7634fc4234d3b9a7634f44194d3b96c634ec4124b6396d62d8c4074b6b96e62dac3fd4b2f95e2295c5c38b2e96e72dcc58787e6994f0f340888ca695e70e842998af307060dac5f34c0b95e20ca46054c0795e614e41f98c06991b16741874b57847600da647c28f01a12d6e147803496d32da45ad4c8196d21de46408c8f0f192dce5b48b7316ae1dea601cc03191932466488c8c9a9b300c6a64d7b992235326bcc9cd13b535de4e789d89aeb27344ec4d73936a270a6b8c9b5138135be4c18b149adb258c4bb4d6b92ca25d26b4c96312e9359e4a189549acb246c4984d63923a24c26b0c91d1265357e5b28904966b21ec59a4d5d90fa2cd26adc85310cd356642888669aaf214c4344d55905620f264dcc9b1035354e64d881896b71de45b94b6996d22d6c3a84b698e9a1d9a5c1ca2b17052d9e5148b8296e328ac5174b79945228ba6a8cd5110052c866a888009937354464d880496eb2dd43f44d519aa22c845bc8b7116ce2da43d94d5196ea1fb26a7cb750fd52e0e5168b82960b287c5824c8d941e32326a6ca0d191932d65058cb49a97282465a4c0393ca300a648c9e3180532664f08c9896a7277c5a94b1593222c525aac98f16a92fee4c68bfb192226625fdcbfb1349352649c8d479246328e4868b39992623da5b2c8c716c92db64628b6c96df230c5b74c95917e2dda649cb7b1926325445e8b391199325664a88da9927324c4744b35911a2cd25c0c88b17012dfe4448b7e992f22145be4b7b9a8a2dec64b88831946224a64bcc97114135164368d4390b235064218d3f905e34f64108d3b90162d8e3fb8b6b961e1f8a5b9c78b19012c3e6478b0f16e62dac3d5878916c52c3e58787d4991f1ddc5abc74d0ec52d663708b5899171b7c5ac4b839706322c5ab8a369917322c51f4b839706323c5ab8a34991f322c51e4c03980627e464789ee9807300c5014c99993227dc64789ec9933300c5004b5396a627d464789ea96a7300c4ff4b15962a32444ce4b1597f626a25aacb551922266a5aacbfb134d2c365868c91132d2c365fd89a296cb2d945868b3911a92c3664a88e296cb324c4784b6d96da2d9459c88d296cb32544704b6d992623ba5b7cb6f16da2ce44684b6d992a237a5b7cc9311d92dde5bb8b6f1672233a5b7cc9511b92dde64988ea966b2cd45bb8ca311352dde64b88a89703) (ReplayFast.packedGroup 6 0x3c7e57e8aec9e3b015404d4f1b850a097278cc13702653c5e5508aa5072a0da41c08f029e2b17947374c018c0a14a46004b5f8c06334c3138b5e9e270f941f38ae89e23247c61e89209e1f0db420983c319f53c36301828d007a3342785c16b08962eaa784c1ef199535464408c1510fd35ce6b98d511e0e1ff26a8cd5110293c1e40388090fea19143f94f05926e07bc49a4f039b263792780c37308be3bfe2ac869b0ab53bf662985c304093bee02d815b025a191c0954ef996320a142b84cc98c0e14bc6644ef78916372a6e1c607170e370a6edc24b1bb534b62fd822d00562d82529ce8b14a529c62ae86870ac129d65758c3500b229d453b8a711a593bd6228852d0bb22c22779c96d12de32b44ab8d8097b313f45ec4ef18bfa0f0c1b78cde9ddf016c0964eed89ba1812775c60108ae3702774c1330c5e04d2773c05915d52d9642a814310ad3456103862f04112b1e1588b069aaf181c1548d269ab7356c6ab885510ae213432688409a27344c5638d1496df04947124cc98c0e33143428cc89c83247c4908cb109aa18026f5cdeb1c812c5658a8e409ae32c546b84b7f96fe2dba590cb21102935ce6a888169c8339046b94ddd9c8226fa5b6cb6d1bba2d944834ee596da240a771cb6d12012d564c08b54982b05742fe8161088a17ea5dbcbb71829369e6d386029dc3302430185710ada166459b81ba9bab2a9c6ea4edf997e2b9c65c8e989b2b0acc6ca4e0b9c16181a71ace350c0d36f61378dbc9b1f139c6c74b2f8c0e170c29785b29b2f090c0ca8d96995332a43004a5394a62cba708c1a71c213b760d1824d1a9d397e2758e5e996f0bd465b4edb848e07a40be8c6e9b3b136c6ce4b7796b22dda76cc323177f0cbc5df4ed78592331a707c16b02ca383a76ac5d119913b4e2ea8cc69da30a043084ecf849a093c5734cc38c0e30fc6614ecd979e38d2765cc3f1a213b262e186069d8f0cfc22583ed1b7d3b1622f86009d87181c26c85d11c1538461268e109d8325fc5aa4ebf8af611a42b64ebd95b62bb275dc3c71a4137a61bb8de89d7302140438ae69d6f117c6e04a799bd635c253dcb1f19ed3ac647a88fc9d5f3abc758861094e72dac5b18c131bf21fca538ca7114e604c25fdc96d1c87390c4be8bfa94ef29dc53d813094eb29d453c8130973317ec5cc866d1899381e1e38e069d6b0fac1f48ae89d671e1c05e87849d63247c63189209d5f248448f81d903c63ab63018c9f0c01322e48f86591241318e63181dd0c0536166c28c8a9843122c6104d278c0e330c32f8d269d5703cc2ff4ea9865a109c753c4090cf6101a752c0e501d22b9a678ccf10bf53a8e4208caf1092217a713c5fd05fa389a5a2c605168a19d45de4c35826e30d2627ce21189d3a862fd807f17413a7e15582a4975f0cbc1f88bae9d3b13842728ae8994321946508841109130e60f582bb18713a6e2978da10ae13a660c881e91b2d3a5e2e88c509b3309346cc4e9586123a4e1cc82f116353a466408def15d932de1cc8cb69d1f02147464ab58c022ad43288ce29d1b019467c4e8b80f601f45734c379b1a30da744ce4113793a1e07385fc99af10ec2c38cd6989f09b46278c93045608d467e4e8586860d045744e83830239ea740c0a70c6a02a273fcb371a5d39f60c284610c0139ee104862b040539e62c785709cef08dc3014e75966e065c739c5730cfa15b260acc15176a2c6459b85689ce3157433c85629cdf0fb42e985bc9cdb00e40574cf3804e33ca735cb371cc939a603580691775399611b8e649ccf031c0964e6598f608540358bba9cc711bc68d4e618b8a16f2644c605168a14a42478c88978714a45e14e5f8a6e396a72ec0c502b604b272dc4891b4539660ed8610969316545a44e579b1a14541004e5595d22e7c23784891a352bfe05b8afe9ca714bc2e885bc9ca30d0c5dc4e4f9212180c494892b193e23d45f34e4d8ba6332a725c0b300c202b2724c807101204440898aea98f708dc03482149b3f07a40bd8d9f18f5391e30284850a3633fa542c12d150a04c2672c60102fe3392649c0b7017218426a7c1e9032a366a5fbc607054e2fda5eac6070ba62f52586cb0d03fd38be02d8e2f05662c3632d82009adf0aac1004dd59b26368a69bcd371ba9324669b8c909bd737ac6b74c8b991637ac5864b539a6e2d4a5fdcdeb17f52d665ac8d4e992f377464b4ded96b237746f68c9312292dbe6ee8b6e9a832d646f68d4110e92db66ee8b6c9abf37746af4b2196b22c825bacb5916e92dce6f68b5916e535465ac8d5096732d646ee8ded167135f66f68b591bba35f26a2cb591bda351269fcb591bda34fa651cded16b23774651893a9a8737b45ac8d429c8b37b45ac8d4110dd2d8e5ac8ded16c52dae5ac8ded16d52da65ac8ded16d134ee5ac8ded1a76212a6aacd531aa9351e5ac8ddd1bda351a6bdcd371af5300e69b8c029a9b34dc6a64c999a6e32626b9cc8b1ae535c66458d7096ab37ac5aa4b159bd6261458a4e43991626c2720cc8b136538fe2fd80b5004a33da71ec0f901f62b9a71dc64104d138ce2fe8c6b05ee0f1c7194e3995da3684233856e9c6f03ac2fe4cf199e2189468b4e358ba6382e2e18e0a9a3b17f468e8e338cf23162718c855028e215a717c05b056607fa716c60707da17546654e2b8ba60e1c2054b2d928a))) (q (q (ReplayFast.packedGroup 6 0x294c48988f319623e5a5aecdaf15d20c242258b5c96cf2fb42ee83871e492de65bc8b669acf0e1c6b34be583d62f926e4c40d0ce637227e4cb691a913f1e48b8fc5925a3db27e1c2ab00b604c27e0c8f314a53efe2978f149f7b08a46784d678bb611c47924ea3905a20d45bd8ea296db25844b84a53992a3e5c7b78c9f14b3242c5f34e45905a34fc5878f691c893d8e42a8857190a3d8a7cccf99100d3dce4038f73101133ee1b88cfa94af295c52c8a529e2f2aa41f78f169abb35745b64b35966a2db26afcd5d1abd2dc659a8d5e960b2c145b84b79960a2de2651cca31acd3eee65189509edb328c4a74b2196423db26b9cd731ed92e0643c8b809ed7204c7b54acb9596180a627c271189d347e5a18d1e988f30546234f7d9efa17f255acab50c012ec65d886069deb166c77a4dd5954637527a0c48b1e81312603d8c489e6f05e479b4de9872a37a26d4c3e90a660e146d44d9783d2365a5a7cb17169d2d466128b509f730c245ae4bd187d60cbc2258bd09b970c146e54c97830e3442621c053188539167228c969f6f112c1ea84349613175c5844b7f90be34f26a0cd4116fd3ed619d833d15d13ece3018b8515d6061c5da4fb1854e349a7d7cc1316f5300e64c8b5318053dbe4958f6e9f0f32bc42f4dff9bfe3e1a7d6c787017e1e12686c3071a193eae57d8e089f5331fc6be4fa795662ab45588e389c9f37744e44a7391ea1804301890b19623dda794c91f12423ca45394c8b9ede322c7274fa592263e5a751cea31822217a6abcd570c0d3e8e57d8aea9f4321dc5c04f9f93a215fc4e94f9d90223daa7cdcdf31d2133960e38ce49f33329c4044f9792523dba617c329185d3e566a48c12987730ec3024f9386fe15f41b8841319f53e46097863b02613e3e609883697e7304c5be4e41923e248472084d10c2532d665a8bf29f1b23fc4894f8b96fa2c3a7c4c9291f0f3dbc4a54f85923e07544904ad1957e2b427b2cf7115fa3a42751c83710823a8c4248f649f07256c5fd4f8190e62dfa7afcc13106e212275ecdff1edd2b465688ebc9baf35d47448dd71ebd3dfe17c8cb29efb0f0c1b78ce09a5734ac2ff4f7b929a256c5ff896c9ea33d445734ef7860a3bda6becd7d16723c147bcccb111e53dde5f38f049beb0f5c1ec8ae89613113c5844ce9870233a2635cc6b15d93dd63f98f750bfd37fe48586030c0223d46588dfe9eeb350c7ba4c03980632d46fa4f75982638747ad4f73879a0f3c5764f7190aa3d7442b4ded95f22bb26bfc385180934de6be8f0494e713245764df5960a2fcc6fa4f51971631ba6a5cd4b17e53d6e7ad8f5114e5388e7ad8f511c453d7e7af8d369e0b3c146bf4d519eb63d446a88dec9a833d447ad8d409acf3c146b34bfd9e0a2ff25b9cf5116e535f67a88f5b1af935167a88f5b1a8934fe7a88f5b1a7d350e7a88d429c8b3d447ad8e4496c73d447ad8b6296d73d445b54b699ea22da2609cf5b182534ee7ad8f511a7535567ad8d549aa73d6c6a9882b107d351e7828f5b1ea235446a34b059ebe2c125f9cf5f17e53dbe782893e9edb3d6c4144f6b9eb6209a651cf0512813d161be857d1e89374e2098dd296733d6c7828f51167235fc7b08ca29ed330444204f6798a6016c5864f6590c220b45be4f63827e184269ecd3d16fd3cbe0638f2e9ec32424645890a9ebf28642ee8a1a9943213c6504f5d828e050c5754d57823e355a7adc81d0242207a55ac029039a2ad27acce8913913d5e246848f15d13d565588aad1b4133be7528cee9ea715ec2b14b0f961e325a752cd39006217f2565c1a11c4218441408cd29d2b0cf42478e949ce315ec7384a71843a18cc10f4ad795ae2b747394adf975207ac1054ad995b22b7c7394f43845a3d0a7a7cf510eea385c5b54f4d9e9a3d463a480890e953d2e771891697d310c44354bb1857607ac1558bb10cc62fa256ac3df07c22ba27a4c38715b6165458c8f491ce6118c56a8f4b1ea20e1c56d85950c062c647a48e731e96181c0d08f471e9239cc56a8e7101d617f27a8cf510c0e047c3038f4f0556181a7a7cf4f14e20b1c693824504a239c42ae85fd15963a943038aef00a630fa752cae915e23a92538c6010c0e04b458b8a71048a0b1c6ab4f518c020f7430382c70c0e0fe45388cb9848a355a7a7c607058e055469385fd048a39c27a5cad715aa118c1ed8bcf0242181457786031e9606847a7826f1c7631f465c4f4f9ce203ac2fe4f4b9e9617ec7a7805b02ae2bbc76d8f2f018e31f45734f4f9ce203ac2fe4f4d8eea2da27a5c60105e6122c28d8d089e932ab45588da09e8f09bc1228e3a9e8b15bc34785709e87060c7174f41867a36c2698c22300c234c262fc91f18be248279cc0691e713cfe5bf885f10e53cf60f48ae69e7705ac7154f39842a196c10b4b2d965a390a5bfcd5116fd325e6a88c96970335445c04d5d9aa2357259acd5116692ce66a88b389afb35446be4ca39aa2328a79bc1e90312344279ac69919d93cce30385e509c6332a624c12303ee01946244f31995a255a6f8c863194232bc6f84f2f856604b2796cc530b8a04b275dc5ff060e3aea795c80707a62022794c91f09962482793c2770b161802792c5690d3615aa704c91f12422c4c7044d1f9a52347c6128b1919a13c8e21b843f0c2534ae18383c71a553c861e283c9172d) (ReplayFast.packedGroup 6 0x3ff43004ef58bfa0bf47094dab953e30846d54d21860a348255ec5db08e215aa6f6cdfb1bda392276ac4e31da92c1e0ac8b0699c73a747314ea595da374c211811f1f85346678b8ae8a03f016c80f4cc583d633125fbc60716562fda684ccb30d0e342280ad0150409401630384dd20093c363018237032e3c32762c6010a2a3b12644c5fb02ae345a570c4e30a52123c5708ced01fa36345708c890c02123c238852901e617fc18485951636346475281a119c609d42fe82f10bf6055c02d8b6099c7180468c84bd1636073c6714ae18c822b8428184e3157a048407985ff1dea2b8c7294abd81120cf41a18ab9157a17ec0798db302d6055c0a94ed58ba23b543418cca98d305ac0b38db29deb2b842818ef518d12b862478bbd0bc6177c634cabd1572123c23885290ba2138c63484bd01e617fc6d98387089234840758ae10bfa2f647038add0a5e15d2634c59501e617fa644cc890b2a03cc2ff4c8989c614a424784710ba22a7c55080fd191203f42718529091e11c42e885e30bbe03ac07985fd0bfe0c2425e8db318d2130c81e4c899912340c55c8519097a130c238852901d603cc2fe85ff1b6631a477a903d88922e745ecc32d17b213da81dc0eb01e617f41cc85fe9a4b390c6e3cbff12d936ae1cf8daa9c0b19047124d578c0e09141638d56956b17f46d68cda99e317ec5c68cf115d53d6e5dc86069eeb3d347ba4e239c463d6c2fe4cef8c0206846774bc39786180a625cc4b15692c8659088071ae62dd43f087df0c86202269dc6010b1609ea69ccd390bf93f4e7e98c1296c72d8c69d4d4189ba35027e5cfcb0c052b965728e049b4714c46d14e638a62398a566cacd1b8d3e167c28602967f2cfc3014be597ca181a584c59316112fe63038bf91a492e461d08b909cb7396c2054c6f83ea31ba7f8c4271fe13b5676a8606a073298452e8e48a06f05fc1108d149b9b13b46e64e5d98a6171402d8e5c952b088468a8a95043929a66698a6919a140d66d08aed08d239ca5dac31b1769319e2ee8c669f833f043004ab784de2ada819c26f1c7540c62978ed4a05f0dbc5884f759eea3e52816cc15087a054a563c273158d2ad60aa8ab514e9338e7528ce29b2b060c6ca502b82f6080277dcb171df540a602c902784460812812c0511d1d38b6044833f18653b4e30385e509c63b4c34e8e2c9d973b2c573502383d205ec103502198a60aac6664c4b822a05546254f958fe617fc2fe87df19763e52649c27f0506324a777c1570556047c777501f823e0aac5424e6388ae398a7a3cb191e8d34166268d05161d407630383db0ba62e8a80dc603050a064c6684f258b2a3c925c8c3f3172140667188e489cc30f8c73050179a26381a80aca6b1751400e73e817d02f6400c2ad501389ba06046a04e5980b6397472c4d3586860d045cf8ae9177234d2678c05719e139562718e549fab02cc7ea4a5780ca295a808c52719fd403e2e2900d89c6394a805c44d174d38fe19f80890bf6056c5428e3f15d531ee15d8c7a98df09446374a7780b229dc1054df1906a213c6f84d678b2a359a7c3c4851dba18027f7caa11fdd34ee7a68b590ffa3e7441b8d3b1f0e304a69ec3e119393da62908fcc9fa734fc7e94ffb8eea385c6a14e05883a36427f0c8f31fc12ed61958c9c99cf180c67386571769368e2368da299f3014c67c4e49900e202472485fd197617fc7028ffa9c9b181c1f68e4c9e67181c2e88f329a8307bc1108e7a9c8f2ea473d4f358c0a3cd47234e2582ae04547124ea38ec217ec3ba8e171c89304e7a68b590ffa3e746a48c131d4620b469f8d411ed234f2804c2fb1a39401e30085891d892cfe11b8b3ea00b181c2e190049ec73d8c0e88c84a00b364c6624d8980aa3622801c5890c0139c622e8e709f0b071c7c24fbf89ba3efa800cbfd1ad12e661918b989cb303bc5734c8590aa215c6428f71027e075c72c4dc795a6396c6e34b139bf63cac5764cdf88720dcc66f4c6186de15f46304f858316334a7e5cf971f963e145898f71161d3ffe1e38ce09d6f18042908eb70c013c062e585891e013ff629082fd17b53b4e30383ed1da53fee0868aea9d2f181c26c8e96964b18042458b24950f2a1c0954ff781ee3fda6f3cde70c013fe60a2814115d533f605c8cfc969b277464c4d399a722d32606cc0d09ed3c163008c211b81296652c8f049fef03c45734ff58bd218127f9c85f17013fc62118f1f1eb93f1e7718fc69fdf0de41b28f029fcf3d347f34fed925a328a7f5cb0f195e3912626ce451a8a31327f4cc9f11e931366578b0e986330c46264fe796ee3e72776c2c71dda181a762cec519b13f7e2978fde9fcb14fc66c4fe38bfe0e1c55f8adb88062b6c2054fe18c06242464f8f769fbf174c2ff838717a638ac55f8adb958a2b6a7eecdef1c623e627edce0915f23c427ecc603121632c47d24adb8ae22b6c6e38aec9faf1dd459c4b839d222bdc7b84b05960a2e0a7eac061015d372622583d51b913f4e6578d3c96ab25b45aa4fd183d63712682cc8118fd3a3677289169f573eac7884dc986f6104c6e44b8b84a630fc5c58e8c9ea330fc7a84b5d96ba17fa683c603173a341c1838d049bcb36bc6f24e5b8ce610326d2cda51cb62ba27e7cb171eba04aa7dfc5c31f7d3f3619384f909e12f7615581eb17b93f2e485860311fe)) (q (ReplayFast.packedGroup 6 0x14bc3038535058e0adc5fc852f023e181a70ccd4917e533065918cc0956b0bd455a4ca190822fca659c60105fa146c6594b6996d23e747b58f071f913af67ca87fd1ed641743f08fc89fcf17f43ef8cbb1fcd322e5bb8f8f0fc232ec64587de98b3355462c4b739f2a2dca7b6c92f1ed93eee4978fba994724bc6514d61925a3eea772cee51ac13bb677289189dc73b8c6b04fd39dc624625c0c86117013e064308f8096432c8441c4d2f964220ea6a9cb211aa535ce6b9883896f735cc6a94e239c462dea5bece2316f92dde71188369e9b3d345bb4b599e9a2d625b4cb6916ed29c65388d2ea0df41bc3034b6396c63f4a7f7c3ef1fdd3b1e2f28ec6968314f45a04ff59fea3bb2835d06b0bfd40c6818860695bb2b743004c1d983a1812799cf330c0d3396672860099af172466b4cb99972181a563c15f158d36ae5508daa965f2cbc3034ed59daa181a812c1ed20493f2e7e58ebc99ff33fc3024f15891213847314ab58bfa10e455a501d8a5e407262ccd5b18b22cd272bce5701d617f272bce571ae63d345ac4e579cae357c0798f149f2b2da45ac4f158eea3c540758b6910763e5441b8ca09caf395c78ac0f301d641743ef8b74a0fb2104657904ea0a702cc02b809a9b6f10e41ea8db7175a39442f283ed0ba63a145d2853b1995395e6a9883b1ab5411e0f490469bcb2e3404d4c1b89ba18127f5c5951fc534fe69f8fea987b30f460d4fe19fc2180268bc5fb0466345a75dc5ff0b2a3aea5a0c3831691301e1c18c069a5717fc2ca8d2b16822bb2652ceb31f5a329463f4ba5974a17ec19f8604974b0fb4302834106862e7c5d28e85070a03cc2ff8de5162e395c7774ba5974a414c044860500b63124155834106862e7c2f2907d0c0207ac1f685d315522bd427584891e2a38645f386031846174c83e860506820d0c6158af518923fda611cc2308ae088472a8d1b166e31ec7fb85ff1cd2112c1c38c871776399457183ff052a343c72c83330bfa32341cb8e07171e347c6128b51197e02bc57b8b8d1eba030c6144c2b8c02181424484eb1b1a30ac5cf8be71c323c5457a8c4905560fb42ff844b070e39ac15d8295190e2eec57183ff09ea343c72c83330bfa32341cb8e07171e2d4456084571bcd39ae301860509d612240f58e631cd637525f3cda30c092e96079860520fa180411b8603090a08e402d82ab06820d0c5cf81eb07da174c2ff844b070e16545d282bb02322f9c7308b490ad211b473f8e850442088c6d48e3f0bf92e9630185ff0b2a321c5718ba5159e2b4c6d7846d0ae939862e98e610bfd395e2ff85d31cc133563008cd5196639f472b507da0a641f411681eb189241047fb507da0fa180c0d081eb011217fc7348d33208e312471e4d33852e09446998e3ca0fb17fc1c3860506820d0c5cf85d30b2a41f4125856908da3a146d4907ea0fb17fc1c3844b0c0a0d041a18b9f07da174c83e834106862e7c1d08e511a6a3c5473e9054a0fb41f457185ff0b2a112c1f68bf5159e2afc7aa8aeca0ff38b42fe507d858e2f7283dc33f0c09414e7df86049de7360c7794b5d8bfe16545ae4efb9df617f2730c34106862e7c2f28af31ca239826e2c607170e3712634c3091d2a31a42fd807f20a5371e4a28d831b8d344e2fd82fd1a25322e6fc85fe9fb33f646458f9698730b1c61c4da3890a13ac6d14bf58b2a2eec71585d3070e2afc5628acf17ea15d283cc3871e492f9e15582c704960a927b7cf971ede3d845f35077961e41d681c8f2b1ec936561168d949b4f08b48154dd98c0216246ec4ba58c062e745d28595060e369a839c24b058e41c608f8e9ea0df1754836cbcf199531862c48c60a0d734ac33d8ebaa0d3305421c815298870214621506796f20b245824e9f83d63a7a832c90b0c0635846b28f791dc5418e1169040a0c302d401c80b0a0bf02d4012809a9e3b02cc78e4cd18c0606446684d2f843a34bc03585dd080533460d38cd0a0bb17fc3f98cbb20b531666f88fa09ddb3bb46605017a02e3162654c27f0506184260ec51b18393dd67ba8b7c9cf32fbc73c4d9194d22baa6b1ca91151a395a595c1eb15ce2cac8124d619ac2358c7b089169c8f05e47234c1b9cfa33726a4cf4d1a912b9626184c115ca306c6c84c818c02146c2428c809eff3dfc3004c818c0232046f78f7f973a3dfc6854e4794ce29847234add95ba32a27d1ceb31f5a3e8c63f505b8ffa3e725ccc5fb0a2e0cec5cc50598346344282bc535049639ca799c52f1e6536de2258db6a0ab08b47b3505382ae054a55bcab70c01414630382b704822faa827c84d10c541367d68f649e1f0dec7874f8b9eea3e2a7d2c6031212327c7d250458c0e0494822504b91ea06b44794f678b863d9a6f6cf2b1bd9412661f8bdc999b0fb46664e9f856e3a7a7a9c52f08b62cf47a98b171e593f467e88606a08f06446cd4ad988d22b6456b8b3a9803181428d8c0099b7336c2fe4dd395da374c196840ea08b181c15c8bf8992f05e464b50439e8a17fa671cae91842338a820c05b055640aa81fc603121638246b24cff99fe1a5c6804f1981963c62713c58906e6389a7d8cfb10c0d336e17e8cdaa07b17f421c8e12a04f015c8134add8d0e32ca55ac37315692cbe26e8b2e958f08c45634e5394ca299c30181a1170a06341428b5e95c7102c56284029ffb) (q (ReplayFast.packedGroup 6 0x41ec2258db306120e1c2ca8db50a6a3e9c3028d9d1d6a03ac2fe8da91a562d745918c2ea1272fb423685dd1d6a3f8a68dcff31a362e027efc5ff0b2a3f7a70cc5fd0fbe32ec70c4f2b9e56252a7eec5ff070e2c7475d4bc98bfe16541c38bc8a09b41347ee4ecb9d962cdc849504d9a863cfc55ccab9209929d66eb860314ea3fac29785ff070e16542e985710af215dc6e3846d0b8617ec3028e951a3242646058b991eda3a6c1ab83551b7d3fae07585fc9b7f177c2f186129c3b180c6eb85fb1ffa03ac2fe4a7594ea3b7463e8e3c955b3414556908e94eb17ec3018dd71ffa03ac2fe4f199e3229d27fec60108be16247fe4dd79bae181c163811f1c3a180c2ff8dbf086210cc2178bb11fa22f9483985350bba3faa6dfcdd70c0e0b1c08f82ab1c3a180c2ff85fb0c0a0cfc5f28c7d03d641cc2ee8cc3089641e4577846d1d6a36fc62d4dd79c3a17ec30285ff1d8e03ac2fe4e4d8a5e3932775c7751a7d41564dd90549c3b38742ff8603128a3bac5ac882d1ae62d444358c591be23e847aa8bfd106a1fcc07585fd0fbe32ec6a48c7b1c8632e63038c2d0bfe2714163811f1ace255c5ff8cb9136e25e44ee8dd69c3b3bac83986069dd703ac7758e1d18fa3b7471e4e1d8c0a180c2ff85fb0bfa3a546e385950a5e174c1c3846d1812302c6d08b1d20d53b5e2f384e320de2f3c34e8ed69f5f14a46c7851b090a303c68c50919fba42447d78e1d16ed34de48486031a6e2ce2689cc2d1d1132664dc90551931346674a8d18978317ec2fe8e950c020bf42c484850a362f141b78bc10676344a64ccc2d1d123262775c0eb1dd53dfe63f8b7c9fcb15047f24eeb8c0217fc2fd85fd0b120bf47758b1d1ef93bae30085fb0bfa16242ff86030c0a146c2428eeb1d2a3dfc605cf17181542661f88bcf212f11b484acb9f212716545eb509198223f72605cc0b15d12b6e5cf8ada98330d7460c508f905a2c3c8268d3ea1072ffc8414fdd9082212479f8fdd18f52d465ac8b50a11b3b0458a8ddd1c9e32666bd89d71932419a76bc60709c6175476b4bf592ae2ffc5fa508b9a96419a795cfd91e55422647e8e3f1b1635da5facd6917e93ac610789569a8f351c5fd4e019c023d326b0cd611d622eea843cfed15ee3ac664f8eb0a10b2c7c66c4bf594f22fd2841cd6b16da35da700ce0120b52dce5b48e0116e5375e6b48de114f2375a5facde117e942066a58b789a6b26e469a4f559212180c6b28fe91dc53e9630088f31f492fd66ba8ec11af63d6458289d7193135de53c8ec11aea3d646bd89d716f2326664c8d4a9bbb37746bb50559bba272a744ce891aed34d674489ca9ab325844b94d6d92be35b25bdcb7b1ab1354e6a98d589aab35546ac4d5b96f6356a83fcd531ab534ce6aa8d5a9af728146bd4d4d940a35326a5ca051a9541065038d7a9f3b281c6a54c9d80ba3272711c5e50c0d31a61cc8c6899833304302506da0da181a6e6c33b1b992ad654f8ab49fdf2aa47f74bb19762181a5bbcb771c45411e0cf90469b570d0c6d54e6b9cd6390a5bbcf4d16ed377e6ef8ae696e72dcc7ce4e7f9b4239fc5764f1f97fa35aa795c60111e63caa6f1c3d51bc53e9647e8fa512953dfe28d8f7e960f08c45834b3b88ce12fc59d4fc791e618043018909193e3f1a7fdc7611ff532366468b0e9e5723f47d24cd78bc2335a7a8c17b1ea137ee6fd8f2b1e3d362e4ab8d8a95a723f45dd4d8b9b162eec4af4e3f92ae2ffc6b44bbb9ac22eec7dd4ab98f0e0d643c24e439212180c7468e42998b07bc6624fd991fe244c7ec4d379fd234da52fc85708462152533ca6714ca3822559cab115663c4252eca5d14be3822721cfc51fd2343a78fcf1f1c9132564798fc1192a3eea7bdcf7b1c85335e28c8cd69a7b0cac18e8d3c9baf3b045038dd695772aec55c84349a0318142f28bb91a0139fe22d85649cc32b8c5764faf9f5e304272dcf6f129539563fe8e549bc7378c72d4dd5995e3fca6f3cf971f752b066a28b7e9cd73a3464d4c2992ce089c4b44d0f91fa343a7c7cf8f1f5d3d7657d8e089d5b3acc7044d0f9dda343a5a9c5891965348e30382b70496348a65accb513ba2d4a5d8c1191761363e2418d8e9cdf14bc7374f6d983616f2768c2871da1326e7e28c9b1ed930466088f3e98bf20b463d4ef39de6390a804cfd91f813bc62fe85891de2381c8048aec982f32b44ab895a9adf016c6b74c238c060a14611507da0fa20b46f84fd391fa3f4a613cc25184d344e3008d13182d2a1e47f8c9497af174c5eb4dc78ba641e2779cef31b8d3cf60f68f3c95172a2c5434f298c82054a6c7c4571b1d3dee4ab8f7a9e233c4479486011962180a704ce0918be3ab257bcfed1776328a5a8cf4d20ba1f8279cc197057e08dc79c4b8f99763f245f94ebd8fe63af2646cded17e5343e7e28f6d17773d844894b4780762d1a67cc151022a3b6c71e806703da33e2783cfa11e9530e60928c38a06708fc14281a120653dae7c28aea99b717f42c48cda9e9b3d347ce8f6b1e0e352262ecc530b8a3172836c5d320d931ee7d78f3f1f02346e6088ca09cab3e747008b6898572fcc7008b7c9cdf170c60d8e6e984f00f46134ab58bfa162455a4c23832e08dc62a4cdf99be17f25f3cfa120c931563018cbf18aa2b9a822c607058e411277ac4431de9384e17a8e1297f3) (ReplayFast.packedGroup 6 0x3ac2fe502d81e617fa713cbff16a938760758e1c9c9b39343034c5595ea315472f4e1d8bf638743038e27205a181476385fca05b03cc2ff4b5396a61802529cd491e9a20b441a8c5f0eea294a62acb3718a9389e3208e27205a32e475589570bf61804302851b10d623cc5ac8e27105a3ab45b88d7301d61f7c7a68df11f423b8c2fe85891c3a181c4bc8e3f138a27745ff909511e621ac5ac8e27105a35cc07587df1e9a37c47d08cb902ca2f044858f4b0bfa387471f89dd185a27144bc877519763aac7568b711dc620d407987f301f235245698c5f136e387c5299088a12b210478b90951efe3f2c48588fd1e962bdc6c58d69211a2cb426e845f1c6a0fc4782502d81e629d25e0c6050c0203ac2fe85891c3a181c2fd8bc1205a32ca71fc9790eea03ac2fe8cb919763aac2fd8e270c0a31c443588f316b220b47568b711ae61f7c7a68df11f423b8c41a86010b12387430380f30fe6352462f88fd1dda2bdc71f8f3910823c5c5568fb51f82362c7608b151966242c8438f7b13ba326407c80fb1dbe26da659c6010a36121465984a71e6932e607985fe9d5703ac70e86070c0a138c2fd85fd18e2180475582c919723b5a755c6011c4e03ac2fd85fd1d563ba470e86070ba214bc56c897913ba2714479886b0ebe2d644168d730fbe3d346f88fa11776242c7a586030b120bf43ba80f901f62c740798f7d0fe631fc5bb88fd1dbe4022774ce1d0bf603ac3028ee91776180c63e8cd3034e38f2837ccb920dd334e3018197046e181c14285fd18e2180428d858905fa2cfc6698c57184a3b3c07c8b1d18aa3df47a08b29181630f2774c0f30bfd31c6300858908ae31c2663c69d198d2eee30286011c3a181c2fd80eb0bfa03cc7d785fea013244c479875f16b220b47568b711ae63d346f88fa11dc62bdc8048bbb136e30b477489b70c0e14bc61688f30c021d7c2fd8945210613642e1845f1ed239c4630894d1e222c4c6eb4ee99296420a5e5cbcb15d13fe65338a5d1d5e3fe41578ee91f2203247734b47832e29a25cfcb9f168d34968248d25211b30b48464e279c3a40743024f499e922e8a80ec6070b8a4072753c32d082a3a9a6e9c5db070e112c6e94e1d9c3a18042fd80eb163a389a557d0491d813bd677a85fc9c4f389c2fe4d259b063492824cbff16d941de5ff8d6a94a723cc47e89130c0220b43af8a530bf538760758e1ca0872c6414490429c3b0b1c70e4bb584a238f270ec2ab1c3a349c63e82511c7938761638e1c97972f3c5e58bb496fb20b43ef884116fa17f483b8e449c53302c7144e1d8bfa38742fd86051d8e03cc2ff4e1d9c3a2f741288c7d1c793ae60b28bdd18fa09441298eb92091387670e89dd155e26dc07988410fbe21ac7bf8b59105a35cc7a68df11f4223cc47e8eed0eea1fcc2fe85ff19762ab464a8fc11e2e3ab46af8ee315ee17ec30086050a3625e42c4907317fe271484a8d6b185a242c53c90871aea25345b68ec11eb2275c60189d5138e26e45fd8f7b1b063adc4a24e1d81e63872557c0f314ea03ec07c8ede9d5316b47544eb78c023adc76c8c209ff329747fc8eae9f97242c4798f7f11fa244c3ba882d0ebe3f2c5578eb316f92abe416875f1e9a20d442488f30c02180c2fd8b331f2e2df45598aae96ef20b43ef8f4d106a17f45bb8b6b1e7e38c44168c7b1e7e37bc6fd50099f2e40245338ab31bda3912599c90b1f0237f47e5502d811240b2655c85510ae32ac748842916653dfe416877516d220d4424875f1efe3cfc7c08afd1ee23eb45be4f7f96d220d43af85fb10923cfc7c08a5f1efd375e7228f769897339408a8c4a9d5b35cc6ad4c198f0e1e1463f835b183134a66128d289ebb1dd44208b8112163d2c8268f5c94a7294c7cb8ead1bae3912843c775210d3ab647988fd12263ab265cc60515422a7c19e8c1e95a7059476d8eb91dbd3d767ae8ad297ab2a941f78bd4a09b20b45a88835108221248264fa9867a0cec7d48b47968e2ba276fcc7d1dbd3c6660a8f189f530cf47d44ead9d5a3f02843caad1c113fd670c8b0e9d5b3e5c7568d3e9f530cec5cf4e09905a1d7c2fd8f771c122acc57d8b651f5141367c0904d1c313d7647e8f5c968f11bc5eb50958c023a542428cb3094e129460790949ebb242c4898f5c9baf2bec5598c7e955f3eac5578c7e9c1320b47bb8a6714ba38247b88dd699373f1464d8a6714ba3dc479f4eb99d722d1a70cc7f31c3217fa7aec82d0ebe17ec7cb8fcb15663dd463f8eb31eb9375e7598b389c3f3fb457b8cb11c3d2ab6416875f1a922fcc55685fa94eb29d430390730bfe180c6eb8a751fea03ac484875f16b220b46b98b511be221ac7d088350fe61f7c6a485fd197631ec7468c591eaa421c2fd8ffd0eea2ec465c88411ac22fcc7ec8fdd211d4136416875f16a220d442088490fe617fc82685fa970320b43af8b51106a21245ac8d731be217ec7f98b8115723dd27fac5fb0c06375c2ff8ff507420e8c2198cc09feb375c30185fb1fea29d483d860704960adc0f58beca0f729d430381eb20f6180c2ff844b1b660c242ca8a751bae2afc29a86051b3a3ad47f185dd17ca29d408f8606957f17fc2258db30612165455f838716ce424c233846d0ace3ad45678e60a12717fc2258db3061216548498b66a0f729d430381eb0bf617fc3018dd714ea))))) (q (q (q (ReplayFast.packedGroup 6 0x11245f14fed9dc63fb26e1cdc30c0d3e0e4ab8bff1f052f0e3018595070e17742428bc30a52084c1088ea7157a341c6128e8102d62b326e1c11f01f603e46e14c8d8fe617fc2fe87df197635245f94e2781f603e45954d599d7a1fcc2ff85fd0fbe32ec7e48f5e982f3b046a6ca791a992db65b68c171ab13c1e83e8f06983f2a1c7b74c1d9f6a307460f4cfb86fa15f41e18cfa9a43425c53c8f89155e3532555c5ff1556381c6904feda002343c7f64f0f8afa3c3a700c0f31c02389c30385ff0bf6181476380eb0bf938063f98e0116a217fc5ff8c8d0c063874658890b1c4e181c4ab85fb10d618144bc8bfb105a37c462c8c2d0a5e3e846b28ba719763c5c07587df1a9232847468d371e72210470c8c6d0d32178c2ef8c71138a32944db8a791a9a3b046f08e6b1bce25146fe8f8d0a2e170c71a8e7111ea2c3c1f882fd0b12117c6558c6098db2fec41680eb1e72210470c8e1d191a242c3018cb110d61fcc7008b5118b235946f88fa10bfe2e9c65d87df1a9232847468d371c4e30b44bc8c6d128a39ac6fc8ec1162a3a244db9033138a3fa47c6877515593a2663e8e1d12f22ffc64686030342389c4ab8e891a9a35ec4e290671dba2cfc7298285032e308c6a5803916be093c5a68f711c7634d4587904b1ad9318661084a29e733874646890b0c0632c4435875f0fe638045a88bfb105a31646b28df11f4217fc5d38cbb01d61f7c6a48ca11d1a34dc71386070a5e30b44bc8bff12ae17ec79c89c5194a26dc53c8d4d1d8237847358de7128a37f47c685c31ce223d46308c7f1dd5329663e8c8d194a180a5d3c0eb0bf92fee3028e272039329676d8e3c98db389c30385d318da18126a6cf591d1235327f4cbff12ae379c6fc8ec1162a3e247f44c118ebe17ec79f8c1116ca3292646c0f3191a389c30385d31c3a2fec302852f0bf617fc1c38ba718e2302483c8aa7095e12ac2568d191792303c2248dba991b03ac2fe4ab394ce2acc52e8c8c9d9b3e2452e8b0e9b3b181c6ce8ecc97f72fec0798a7497f71814713901c97fb2ff44ad8de114f22fec5aa90819a6a4202845cf3f1d193fa64ad8bfb1fd20b247144d4d969a35348455081985a42025d3c451174d38a67278d791af638a458250819bba42027f4ce4f1af235ec5bc8e299a96411e6168b4ca10335ec5a690809c4f0b1c08f8e26a0eb3cfc83a8ca09c4f03cc71380eb0bf9389e0f582ab0c0a41cc63e8e27208e094471e50478c06387463e90471c79389e63e8be51c4e17fc1c38f2508da38a458e8eba9c4f03ec6614e298bf63a541c385d31c513fb66f08b769f033d645a6507f964241fa700ce011a5d395672a8d2e99433e3c608cc1119423e0252eca6714ba3dc25f2c5dd0ba62f9269bc95717fe34dc6588fec9b07360c8248e26961314ac5844d379212180c69b8fed1fd237f269cc9090c063e3469c4e5b950e396a7ddcfbb1e62328a795c9091e5535b65fd8a871cb6256a69ccde71fd23dba84bcbff1f7540be2fe8e07205e2bb25bbcec1162a35d48208b7720cd30167c78d1a9d6b3ad46024b779eb22d347ce4c8b905a322c5bb4d2383d6348a6a8cb631a7e23fc6a84bd58c0e2a845ea4aa795462a9c84b4e0196b238045a84e559d7a3e5472a4d4d93ae35325a6c9d716992d5e5ab8d3896b72d6c69c4eed91fe3bb2820c9dd208135ee4ee8d7a992327746484ca3994635b25fecbfd1ad93fb67f68d689a6f328c6b44d6b9fda35aa7ddcca31ad53dbe7b78fba9f2f3e5c4a64d2982d604246944d7d9afa34da80bd0170bf9322e64590909ba70f546e94c5f9916317a821c285208530ae6158f749b9b0f9c6e64ab595462ad2552caa51fdd322e5b98c8a9d6720b47598e311f15310e0f98c42994b32946a14c05980a2ba265ccedd19713c4e7898de898e331f476e8e3c9eaf18147ab8b4496e72dcc5a84cb998fa38f270ece1d023e32e25e6c6050a362f3265cccb9203a18125a9c601090a2d4a756c33d1b9537e64ab8bff1bc132e665c8607023e387265cccb901e629d265cccb90c0a137470e8121023e38d265cccb9029e387265cccb90c0a37e411b875f16b220b47568d731c3a048447985fb10d6047c08a811b023a2dc44208cbf12f231c44858cb318e2242c4bc86010c0a37e470e811b023a32fc08a884116b220b475688f310d62dc408f8cb9046e2ffc4a289571ae617ec0cb82851e1a308c62a8a690fe62d440f48edb049a20d46f88d311c2226dc64b88491f42392473e8f711e7e3b8c47e8d0f17fa244c6b68de114f23b044ee8e3b19323c9c5968c7916663e5c5f98fab1a92302c3f04cb3938a30b429785d3070e2e8c4ee8cb3136e2fd45a8803d1dc21dd42be857b18fe2dca5facbff128a255c41a8df110923e847718f4b17fa326c6b48de117ea0b246bb4cb3846e3b7c2a5803b1dc131c62fd86051bf231c407585fc98e318042c48c711a320cec6594df981e617fa62fcc5f1bf22dda65cce1d023e32e47698604980b0e046024cb99972387408f86070c0a048408a89dd205a21045ac882d1d5a23cc4358b710bf625e47d7890b170217ec70e811d023e181c8168605023632fc7d780eb19a52e064e28ec30eea251407580f30bfa1f7c3f98f5d1702413465d8a531dc63d2c70f9087129641dc6924cb981e629d2663c607198e332a7d7c6011f5e) (ReplayFast.packedGroup 6 0x29fe2fd8ec701d617f2540ca8114fe04aa573cb0920392a26297902095072a0c5444e578c0223d46588e571ac9399e5c48e6715cd3d8e7b181d319092da65b485ff0fe632ec7af4e4b8a36345a598c603046e2cc47258aea9e3b01fc78e50199ae637c4827901920b53f5e3b08fd6998b08b40bf90371ece33127b9cdef1ee5377e5c48dde95132a240954d5b817208a404d4ac7858a2b1a686ca5f1bde3d945ce82fb078e3432797c11b1e5d30164168f951ae63af46f887f30bfe17f43ef8cbb1f9230125bdcb7b1ab632bc4168d72960b2c7c2fe815b160933ae2fe8275005633aa719ce431a1e06844794ed582d6112c794501d8c0a407476a8e33175a180c7008d67049641c276ace0105920b1c76a852f0c0d38ce07985fe975b03ac3028bad1c0238cc5da83870bb61054196840707b63d62719ce331b413d667ac82c71edd2ed67ac82c718862ed45ee4e338bfa17ec2218bad163a38ca6d0cbad1eb217f41638e011b423c9c2ed8f0f15da11a482b8fd09e4f36845d68f59058e3c9c70e81a11c02174429785c5201e36f41fb8ddb19f640d25d6c0f30bfd425e7e28f89212d3c9e07586051e4e0b247b7cf590556047c07d80f9170e31f46614f279e4e3d647b785a30b5616b42ef8bad0bfa3c3c1648f591c3a06846ed85fd0bf616b470085d106e63dbc2218ea71c3a310c7a84ea79d4e0e1c75f8b1d18d53c9e07985fea06b40d47004bad8bfa2eb470085d106e617ec2218e1d1e4e36f45e285770af20bc417b8da118ca10ac5648ac5172e37346064f6f9eb20b2429a85a91fa13d6680e8604a12f425c8248f589ef33e347bc4f619cd63d847e24f799bce3de47b74b8f8fe62e3c2ff4c91868632da808c4850a224042582c63f19d53d6653c8ec11aea3d648208b049bef393c5a68df71922275465a8b78960b2d347ce8b7996f20b245824aff82c62bfa713cf8d1763396c7bc8f88952b027c54a506ba0d638ea6c1c9451f12360a584cb091762389c52b8f5181f603e47a88e3c9c4f40743024bb18c0603cc2ff8b091762389c7428cd703d6371c59b8af304a2366a66bd01d0c093a16839901d0c0940968128e3c9c4f389c80e86049c4f2c240d18e26a0d72c648354af3989238f25cfced9173d2e3e2fe87df171d295e0948a569763181c5d882511c4d2ec630382c71b852fae6168b4c9ebf3f246504b0996123d7c3028beb07b6403a822cedb18453ffe7ff85fc96132c248228f5f17622fac30080f30bfe03ac3028f1515e63a1466b85fd156a0e5c21c85891d3a2b5469e8cdf1f6232f46dc8ef11e420ec45ca4fb18bfa2ad466f843915aa0ecc21a4b098c0e03cc2ff860117d63d7c5d88b090c0a0b1c7d84b098bb60f5464383870c0a2c245e8844b1b923c5466b8af31b5e30846718e851f6e33fc6e583fd07f614446e98de308b6161477f4bb18c0e2ec461c86050c022ec47af8607058e3ec25d8cbb101d621ac07987f30bfe1dd472a8ebd20fa3e844798607108232bc1638d591fa6354c5b88ee31c2e26dc30089790bfa1f7c77a8cbb1e021d846268945150e3dbc72d909720922ddc1258dc29ebf181480e80eb03d63d7c16381250576317461c860101e617fc2fe83730b123bfc5d88bad16de2e9455a903d092612546804b6f9ebe0b1c0ab8b6ea08b181c1259044971701fc30382c71fa2016c08f8b8a9ebf03ac7af82c7203a18127afc0f30bfe18145f585fd1ebe36dc7af83db0bfa2fac300860501e617fc5d683870ba60dcc2c485c50a5e40742de84ed09d62ee47898dd105ea338403f83c71cfe2b8c0b58baa9ebf03cc4bc87751c2e17fc2fe8cbb0fe61f7c5ba905b1082180477a87611a923d7c6578d4516fe34bc83e8dd50c0e0b1c4798d531abe2ffc4ab8c2d0556348c4e28d57136e3c047f64b77938a30b45bb4beb97d603ac2fe4fed928a3fb26acc86b1ab12abe5438e5b212e2aba789c5891e26374417a8f7c9e273c4c5744beb81e617fc5f583c31f252fae3028beb0bca35341648e2497d72ec46a64d3d9d3a34f46714fff85f63ffa6a6cd4d17d6181407985ff0bca0f6c20a901d059201fc79d8baa97d72fac6a64e0f850a065c5af4beb8b8a18042c483730a5e39fc07985ff078e180417d8bea9a9b353416486010c0a383c07986010bfe414417d83c717d541463008aed08b641442c4837305922cf477f853518a6349c08f86069c1f0cb407985ff070e3c542ed8e0f1d4e01fc07581211bea41a47094beb8b120dcc0758b1d19c1356679f80eb1ab1414630282c91a9a18047d8c0f30bfe181c1228fb120a22fac0f58121178603ec5fb4d4d8eea35344a28d5712ae181c4bc907301e617fc1c38c2d0fe6395475e907d0c0e07ac5ff89b7195e2104300858906e632ec16488f3138a341c78880f311e621046578bff0fe6395475e907d185a17fc6a98d5f0c0e180420a8be91fda03cc70b8607195e21043f985ff1bc209441298b2b01de1f7c77a8d590ec22b026f0c2c91fa13c467888de10b2a2f241838aed1c72116c23385351dfe319c83c4de18fe6354c6af8bff0c0e242c6b2900116ee37847e28f4b023e3fcc52b8abd1ab12fa6164811f1f4221ac5f48be5190d341e3f98d531abe17fc22580eb10d635647d08f3f1fd92af60778c3f1fa135366ab8f010c012abe5578d4c97ef3b6c5fb4be38bfe)) (q (ReplayFast.packedGroup 6 0x17f283ec8410fe617fc83e904f1f36416a559c82d19422aca820cd0f1e3d3dce3f985ff1d463dcc5874d75936e3b046b889c5136e30b46ba4d21928a2ffc78f4f4d8fbe17f47a68d491a412b462ff838715a13e063f98c7720b52dfe5bf8c7717e536566ef81ef1b2a38025fccb9d19a93c961be84710afa3c945fc8e149aeb35d47c08d4a9a43373c83a50979f8a425c690506fa0de18126a5cd4b208235ea625cf9d189530763028c1d0c0d3ad61cb8eb49b273a646c986069ccf2c247334d9d9ea23672641ce9919053ef67de85fa9e3b055c78e4a8985562a243034d7f8a6635fa62fcc5f191534560f78d149997388c6654aff82ae2bfa808d0110c093cbe5848f2e9d1f04747474bb197623caa7bccf791a71389e7138f2a9a2b39f42778d1496f32c244168b591ae52f9e6f88c5917cd406e612830920352da63ef8b6899171fcc2ff8d431915352e6a58b7896132c2480e4f9d961240727dfd01d105a2d646b94d4b9a963efc7ce4e6f9cde181a53fca7f0c0d321664286069b7f36fc3034e998ba6181a662ccc50c0d425e7df9096a00714bc30350419f7e41025e6cbcd0c0d3d5e7ab860697972f2c3034c0b9816181a6c7cd8f0c0d3b1e763860696832d043034da39b46181a7b3cf670c0d2b8657086069cbb39743034b919722181a809d0130c0d402e80586069cd339a43034aa5954a181a77ecefd0c0d3c0e78186069e2f3c5c3034bbf977e181a661cfbf1985394672886069cbf397c3034e2b9c56181a5e9cbd30c0d2f3e5e78606a0c713ac3034c6f89da181a579c5a50c0d32be1f786069e1716bc3034eef87e2181a7a8c4dd0c0d310e297860695b7170430350998bc6181a6f2c5df0c0d39be73785e50c093a2e6d3802b1d163792598c16b16613efe0798fbe9d7717fc1c385d318d23aec2ca909915b53efe7df80eb0bf93ef605c8fbc9f7f3efc2978c430bfe0e1c7a88b091dde2c5c02d811f02ae07ac2e982c700fe31f47858b1d195e08dc5798251034e0644637906320063a6468f86010b4e0f1c2c48e2b15c63d4c7524f5194ea387463e8f509f7f17fc3028f171f7e145422f858920e631245928c1b188617fc78b85c30c0a3efc83985150b12117c6248b2515e20e1c67183f1175e2abc8064af18a5e0e1c2e98af107e232bc7b68af3046e2abc0fa819118de07e45384c1b95d22bd457950738b12117c839852f070e18142e18c1b1e2e174c2fd8e011ed23b6475f8ce318420e640758ead205d3efe3f98fbf0c0a30fc416907f164241cc2978c2d188617fc1c389c512f221ac78b8cbb0ba6210430088f516e231242fd875f1c0229d428b8b51195a2d2475f8cb1034237c44858d651f423d2c3ba8f5d01d6413411b8b8f1ad61f7c6fe8d051c123e5c5b68ec1162a35d47d4890b0fe6210458c8f471f0a26dc5c18fa31a8e37da7d4c5711f522e7c7a28bd707322aac17890350bbe178c1938c3097af18145eb8fa917e131266248f51195d3efe7df86049887310c65782c71d7130fe584901c99e702247da80b519e52d8e2fe85ff19761fcc3ef8ec510d60cfc3ba87611c2e2d8a762c5fd0fbe1dd45b44ab39bfa2aca736c0b51cd92d1e3018285168d40c6818860694df1dd470b8b7294db29b4537809a97171fcc5ba905b1a92328263bc0f30bfe32ec07585fc9757047c5d586069b27364c63b4bab8242174c6634adf8b7e181a6efc4e30c0d40c62719030968b17ec5a28e009883310479e8ddea0df181c2fd8e010a5e3c54271906e955f0b2403f8aae956720b45594fc39d1a359c485501f9bce27146168d20995f32bc0798a74995f32bc58480f30bfe055c08f807f058e180c30282ab00b63bbc80f8fc315be2eac5848eef195e2b7c0818b1f162e055c80f805b055603cc2ff807f0c0618145c585e51d8a2e2c56f8b09023e055c7e1805b055632bc301822d0046009c61f8e9f1c7a30d40f8817b20b22a5c1054e9f81e617fc1cb811f00fe0b1c78583ed1d3e3f7a762c601090a16245e28ec5087a10b40f58cb7202a301c5934bab9756381407c80fb163a38f40b5816902c62e1c61f8dc515ea38341528a9d19c208b45c9817b1b3629dc1058a97188933865c38b1d02062c7c58b8601090a16246708fff19aa0f2c6ec84c715f23ff4213814b029a323c5ad8b4f016a29ac12c825704aa345c70d8b031fca2f7c1338eca97172e2c52a8e3c95bf2c247778b17195e03cc2ff8adf0c02370c1cb8cf5087a03ac66d4cf59612370c67a860302ae407c02d807f19ee2e3471e86051b1a0aac1638a5514b609440bc8dc51a8217945d28b4a9b87181467a8d8d195e2b7c30085890c0612145848eef162e047c0ab8fc3203e016c07985ff00fe0b1c0758bab1c0a03ec58e8e3d02d630fc7068fff15ea370c68585d31ffa33dc5c6809f01462c2c7548bbc9ffb3a546054cf5995e2b7c300858900b6055c03f86030c0a33d47fe8c751cfa07ac6b74adf9612016c03f8157203e0aac116809b016a2e340bf8ade995f03ac2fe4a75a03a29d2559cf891566389a557c16b085e2eaa835cb1d20d5333666686069997181c27683f51995307e60f8aae982f255c6fc8bff2002305a666c5d319993d7e30383ed0ba613742f28cc694ff18142978a7e990b364c2768cc694ff03cc2ff8a7f0bca174c1f6902100b62c240ab814f1509) (ReplayFast.packedGroup 6 0x130c5e38f23088e2aea648cbb31d32388c6638f1719223d6a7afc0e30bf92b9e80e8bb31d32388c663906315ce07bc7af8a891a2636a40ab8c4319062bbc02d822d2056409c81b8e0117122a12700d01d00fe311281bd01d045a40da662d01d1c462cbc6218cc4a06f07bc7a89036a03b1dd480e882d188638045cd8e1d0ebe17ec65c8ed310d631dc07985ff0fe629d40d080eb0fbe2b8460c8e73166e11a47df8fa31a7d3efe60c8ed3197221ac80e8e01105a3efc0798b511be23e842ff8cc31f86387453a8cb11e2a23d4570890b1bfa379c62c8ee51e323a5c0d089790c0a310c5cd8a731f2e41246ba826f18fa3b6c53e83871df13e8e7d18c7f038e410c5af4c199da631dc65c886b203a38044168fbf0ebe03cc5a88df11f4217fc66187f301d61f7c7e18e1d14ea32c478a88f515c2242c6fe8de718b23b9478c85fd0c0a3a5c6f29099138a377c4bc87750bf615ec2be8c191c8a29cc6c18f971d92145c8248d750a8a153c2a68fcd1c0e2c745884ae19972380407985ff08e2371a78ac0f30bfe32e470086051bbe17ec78a890b08e22b846008b410676369278acb1d1e2a330c769886b203a20b47df875f01e62d446f88fa11d1a387453a8cb118b23b9463b80eb0fbe1fcc3ba85ff1c0232e45cd8c4315b217ec2fe82fd0b122c747be8c7f1c8a3e3478c8f79138a25e43028c2d024204547618ba3108225146c190971afa26dc74885571ffd3c562fd80eb0bfa0bf407985ff0b123df47008cb91736310c56c86050a363c546ef8f171f6a405c60a8bbf0bf603ac2fe82fd01e617fc7008cb91736310c56c85890c0a146c78a8f171f6a405c22083871d2e379484c8e1d14ea06846ef848b1e8233b461282390a4a2fbc7704bbf95d22efc5c38bca977f2f3c5df8ac3193a40d45d18f2d162e3ffa74bd01d105a3efc769886b01e62d4462c8df11f42330c7728e1d14ea32c42ff8cb912f218146218e0117363a5c818894517e2150c2a98e73136e11c44858e8d203e37f483788f497e3380474b89450c0a40c480e882d1f7e3b4c43580f316a231646f88fa119863b9470e8a75196217fc65c89c512f2310c5cd8c2d0bf62fc419d906d155211bc78a8f571ce623d4485854b1fa637f45a2506d8c0a17ec5f8833d1c02377c621906c968b26dc84b4bf197e22d144854bf1a0de23d45f88e011d2e25143029031203a20b47df8ed310d61d7c0798b5118b237c47d08cc31dca387453a8cb1034217fc65c89c51bbe25e43ba8c43173630b42fd8e8d1bfa425c4db826f0a96155c739846909e630dc55b8ce510822e0c7d18f8a97e3380474b89450c0a40c480e882d1f7e3b4c43580f316a231646f88fa119863b9470e8a75196217fc65c89c512f2310c5cd85fb1dda3d846908bf11da621ac80e882d1f7e03cc5a88df11f42330c7768e011d2e2514302903118b23b942ff8cb9138a25e46218b9b185a17ec2388bcd1ce623d42a58bc497e3242c7138d83209229cc6ba851b0a9639cc5c38bf10c0d360e4a28e271f1a41247798d831c9d330e07987f31da631dc4358775198640744168c109da718147698e00978b26dc60f4f199bce3eea65cccb91c392d163028e0115c2377c6218b45091a41b2625d0491ae92e6e5c38b9a9b2b2e1c6ca4e6f970e39ba5fecb8717f93aee5c38ebb0c0d2d165c38b450c0d29fe5c38a7e99972e1c665506f970e41ba666cb8719993d7e5c38f5ea0632e1c8184c17970e305a642cb87190936fe5c38dbe9b272e1c6c9501f970e407a74ccb871d3133165c38cc4983f2e1c60f5003970e400a6cecb871b3942065c390809c532e1c7144fe9970e3fa260ecb8718392f365c38bcc9eaf2e1c7ab4f49970e3d22663cb87198d39365c38e4c97ab2e1c5ea4c0b970e302a6c7cb871b1d41b65c3906c9b8f2e1c6e386069d8f2e1c7634b41970e2d026d1cb871b453d9e5c38f669e672e1c7994ed3970e3b4a802cb8720092cbe5c38b2e95c32e1c5704e5d970e39725c8cb871721404e5c39012a0172e1c8054e69970e39a274bcb871d2d2a965c38aa49dfb2e1c77e4f2d970e3cb43034f03970e3c0a784cb871e1133265c38cc89e2f2e1c78b4ec3970e3b0a5dfcb87177d39465c38e509cbf2e1c72f4e65970e39943034e0b970e382a715cb871c55320e5c38c8298a32e1c6284f5b970e3d6a5e9cb8717a52f3e5c38bcea0c72e1c8314ddf970e377a637cb8718dd2bce5c38af2995f2e1c6574f0b970e3c2a5d9cb8717653bbe5c38eee9ea32e1c7a84adf970e2b7a621cb8718852b6e5c38ada9d932e1c7644a7d970e29f43034ba3970e2e8a667cb87199d42665c390989bcb2e1c6f24cef970e1a643034e23970e388a55bce1d03424074159818304de045455b8cef1896339478c8bc499871dd4661901d105a03ac2fe87df1fce32ec7c78fc901e61fca661c0f30bfd304679f8a5f18212e1e08f82c701f203ec1558b8718fa330a7ddcfbb1a41393e58a8e4e9ff73fec2fd4e4f9c9e35e48238d4a9d673acc5588f729d671d843ba87f31d463acc7cc4b7f905a373c5bf8ca110aa215c81c8df31fe12d3682e8b7501d61f7a609c7f30fbe30146098e6a97d73d2c4168f8f193637e2689c0e30bf934d669a8d1317d6352a82ad0551699383e70786029e9b2b9c4168f4c985720b46158c5f1bfa3b347134b6996d2))) (q (q (ReplayFast.packedGroup 6 0x1f7c5ba8f81206e3a545f390011aea31f476e8e3ca06f40743ef86051c463d440ab80f3161236544db9037045a385c4bc8ddf14ba37e4760886b105a1fcc83f8b3500b62ffc4a2895718ee21043b08a6b1c323d347b887751dca2c3c6a89001176235c47c18d34962b23cc7719001162a3c5c7ad8aef1d1e36b409086031daa0c245e44f4180fe407258ad01d12f23b0458a88f31c2e181483180f30bfe31bc6e887f31ea2377c5ff894512ae388c4358b09105a31dc4208f171aea3d6c3ba8f410ec23dd46458f0b16ca03ac7cf8b0f0fbe2a1c59c8d809e17407458486051c4621ac07985ff0c021dd470b81ef1bbe418c6778f5118de374478b8f5b18423d043b08c8b02ae3a3c0908f291e162bcc4db88f30fe6016c4a2897916fa40745c680a3013e08840c7821c96fb33dc5be901d1ea22b1c71181571e5205a40b1860105ea1624584805b1bbe07bc0818025020204140968ba9055e322480e805b04523ef468a8c78991318446548c89203a31e40468d14991332246c68add18c62c0c130826315d6158457c8d3106de2e7473b4c89a03a016c6448cf101462a525becb7d1cb63e0c69a4f418c0231f474a8f41184a328252ed01d01e61fcc2ff86051ea22514711886b19de31bc8318b09105a210452e90371c2e01fc5a98dd11e2e3d6c3ba8e8f1d7a04846e78b69203a388c03f81571e5205a40b1822d1612016c4358ac71a5a417c7fc8e951ee23f14485908a96d32da47358f6112163bb474a8c3296a703ac2fe4a5d8c0a3d444a288f31a1e180407987f30bfe2c24711886b105a21047ca8dcf16fe3cfc52f8def14ba3f147a5890b1a922e743f08b531ff53e5607987751d79364653c8d909d67407441687611c2e1dd47ba8eb30bfd30ce3b08c3316f9399e80e815700b631f40be8e669d1f40747a8805b03de3a647478f95151238f27cad01d10821dd47ca8b7b1c462c244168d731ea22c6c3018ddf00b62bbc0ab8dad136e08dc0f78e8f00fe2a8c4bc890b128a2a7c5508e9910d618044798c211dee2dc4537876105e636c428d8c251a123f5465089c5185a310c1c38ad71d22413c7d090651e96305c7e28c9b1f56373c57183b51d7929be80e8e23161220b43ba8f951ae626dc70b8f511bbe180c4bc890b17fe25144ab884118ee21ac5378f4f1be2373c5f38d1b17d630ac8008ec11ae23e0c69a4ca18c0608dc1428cd11c792a8e80e8f511c46377c58d860312f2242c584805b17fe25144ab8aef15462a84420882d02ae31dc4358fb50eea1d846d68f9514de26dc6b98df117ce3e848008a791e9e32847358df91d822fcc7c18d3497e740745518aa11f6a1d845378e2310d631dc584882d19422fcc70b87751ea225146158e2711e62c3c116903719e63dc27a7d01d1c2e1dd47a78d430fbe03843f94b1ba03a388c5848f511bbe2ffc4a2895703de2bbc5518aa1108220b40ab886b091e0c2458d80f31ebd2c6e58d877501123ed42808e171f2a25e43b08b731ae637c462c8fa101e6322c7ba8ee5200236cc5ff894512ae3a64435811b17122a2430088f31a1e37e47608b151a12131425f8e91161e2a1c72d8f831a6a30b44db8d811dbe3f826d9ced51b65342668486009513407402d8a889ebf40747a8805b03de2bbc74c81571ebe01fc76a8b891512180417a8e369ebf0c246d94a89845a2a248154e239c463d7c5d98b2f1d32331c637906320422a845ae5021a03a2ecc71190211d32331c6378f5f0bfe418c6d78b0900b607bc0ab844b165e364c6428f5b18a63ad45528ce9070217f458b855108162b8c5a18d89194e2c146758601090a2fe2810cb0917663d7c2ff8e231d32331c63790631b5e40845d98e231d32331c6378f5f20c62cbc5508b5ca04332147ad901d1d323c5c67490211df52cbe80e8bb318862cbc73786031ebe17fc7118e9914fe39341c38ccd1996418c02d8daf02ae0544784818b1cea2e342a485470a86392c5c88f0318f230848428d869e1340743018bb31ebe17fc7118c431d3205440ab805b1e1229fc7998e69046e399410e8a9b175200e48308ce702c605a40ed8e1b14d936467608d349e6f180c0cb8237050a308c65f8f371b212cbe80e8bb31c462cbc07d822d00b633147b38f9d02b63b1c7438f3d1d3229fc5448e8a9d8f3d7c76385fe9f3b3d7c2ff8ec70bf93d9e80e805b188608b47378e2302ae2d840d88f67199939be80e890b0c062ecc7378f5f0bfe388c30088f51f3a395c4168c47067e0d0c1a08e2d12f21d843ba90050bfa2d8c70b8c05128a32ec6fe8dff18263d2c7dd90491aea18047298a7f203a1804623833f011208b45c68ba0988f407402d8601045a2ecc7af85ff1c463a642258a7f198e31bc83190371b5e2e3421a8151188d2b9e7678e3a9cdf39bc5734d8197623bcc6c08ddd1b0a41546a54ae7a03a016c573860319f23d7c2ff8bb302ae3d0c58481511d3208dc1598c871cd239b4648901d1c463d7c2ff815717aa2e448098fce99232ecc7118e991eb6331a7a1caef1b5933e65738cf90c052b9e80e8ae71e8618047af8c910bfd2b9e07585fc9b5b3cbc76f4f5fa03a3d7c5d98e991c46331c63790631b5a07bc57386010b12016c5448c431afe33347288f5b18422b7c56d81671b560bd466a900b203a309414482370952334474080651fed402e301900b2022) (ReplayFast.packedGroup 6 0x3f6a574d01d0c0606442fe8f1715ea305c03f8bcf15d20cbc5988bd299ef407403f86051c4621ac4798b09105a41fc5b88ee301d617f42c487df14aa055c02d8e4b108233dc7a68b1f1fa630b46cc824d1cfa33745ed8603168e383c1428b5718c638ec13e8d3a985b2c2463b89c5185a3a8c60f4b3b98fa38f25e4d01d0c0603cc2ff807f02ae04845e78ed501d60c245e485fc9b0f2bd430186051c4603cc2ff8d87024203ac5e78c690bf9361e80e807f0c0a055c02d8e4b15ba407403f8605128a388c4358b0901e61fcc41688410c062d6480c8fa11f8e31dc82d8dcf12f2055c6c38b3b20c6255a59dc603193e388c43588f3161220b43f9907f16e224246b2901d0c06388c4358bff128a3d0474c8c43199e314c73d822516762e0c79f8fa517fa26dc71b85550aa631d256ec60521323794079901d163e180c2ff8add09862b942608f411d32310c7158ccf08922b7c30950639b1e03ac2fe4d319a62295483189b7203a2954717901d15ea01fc3028e2310d6408c4798b09105a03cc3f9907f16e2210460b8a5b02ae2e3402d809b01d61f7c5ba90191f423b8c2fe905d1b9e2c7c7508c7d12f217fc5ff8f1d128a3a642c48f171f6a3004301890b1e96326c78f8df915b2180c52a8b471c1e09341428aeb16ae38ec814827d15320ac469d4ad998862b6458e8b831efa3cfc7ed4d3198fa38f2831d01d1c5f0acc7338e2e9fb73f6c8314df99bf235d4698824d1e6d30062fe85891c4621ac4798b09105a1fcc83f8b711dc61f7c4bc8bff1e8230046408def20ea37e47c18f1f1b21305e60b901d12f237ac1648a5b14c21814711886b204623cc584882d01e61fcc59085ff2132379457e8f1d00b625147a08e99108237c480e822118fa0acc74181e91c7937c64db8df11f4229945ac848514be41746998dcf14f23cfc6878fdd0c0a03cc711886b18fa32fc07580fb1c7a37bc79e817918953f767d290491d82420462183870b2a3f747c18b1d17c63c94576852908e238542bb8bd894cb1814711886b161203cc6f88fa1136e299481188f3105a1fcc83f8b7118fa299c4a28603121640fc7a580eb01f603e471e8f3d197e05e46cc901f188237f260bc0eb0bf9296e80e8a5b023640926b3c945138a359c60b4c4b9b32312a6f8cb09105a1fcc5908b511be137ae80e807f0c0a388c4358a6715fa298481188f31e3a2c244a28f41105a055c5d58f2916f2059c4bc8deb1d822b1c80e81670fe617fc7a08e99198e32bc7778c211c462de443588f31612016c4168c7710822d6483e905b1f42373c7ba8a5f0bfa1f846a48b7f1a1e37e48248f571d66396a563c6031216062c5638fc51e963e846f887751d792b1e80e8603046e242c03f86051c46055c7a08bab1e52059c3f985ff1d32331c6578eef184205a44358b0900b620b44208df920922d447c48dcf1bfa2dfc79f8c41158e3d8c67380a11c963fec6818cff1f6a13cc72f4deba03a01fc3028e231e822eac5bc81571e52059c78e8e99198e32bc7778c211a6625e46f586051e3a2ea478e90231cba2aca5d4cba9203a3d0474c8cc70442016c0ab8d35136e0acc7978e831e7a2bbc6d18bce97532ea48228e289eeb40740b38e2310d6385c584882d10823cfc6878df920923d5c72d8761161e1dd47ba4d33a03a1814711886b204623cc584882d1a662dc43f985ff17fe299c57e8a6514c23c7402d894518ee21047838b5920fa416c7d08dcf1dc641045bf8f3f1a92297c3f04f07961220b46998b71121640fc78f8fc516a23c1a72ed01d1e822eac63e8b0901de33246298e5d1cb23cf47234ab3a03a3d045d5897900fe181471181571e52059c3f985ff1d32331c6578eef184221ac53088f31612016c4a28e17105a31dc42085fd0fbe2acc52f8def1f063bcc7ab87610eea2ce2559d01d0bfa01fc3028e2302ae3d045d58f2902ce1f7c5ba905d0fe621ac4a28b0918ee2104301890b12f22acc80e894514ce01fc3028e2302ae3d045d58f2902ce1fcc4858979188237f47c48ef31eee1f7c7a08e99198e32bc7778c211c4621ac5848c771cc630747514ab39f0635245594def90822c2441685fd0fbe2dd482e8dcf1e7e23cc72d8c8d161d297e80e807f02ae297c6f78f651a1a2e7417d80bb1c963422822d01d0c0631f402d81571e5e41125d4c9b71a6941d64208b09105a31dc5ba905b1b9e1814711886b1a1e352483a4e29938a38a2811d01d045a408c0138c7d1752367c71e4d8f8c0a3d046008d8f01e63ed478b85fea047407481181670bfe055c116805b00fe026c04f80a1014602d48298c4516c23c743028f41161631bc57a81a31f6603ac60085fd1e2e3ed2637d01d01f62e248124b0b961631f471e5023a03a08b40ab805b00fe414c62280fb0c0a388c7948b890442408a78ed01d0c0208b402d807f02ae3c746228c7d0442408c71e50639bfa407a620ce2310d621047a64f1da03a18041168f1d00464074300822d0446367c80e80f918813e563ba8b8e9e8303cc584882d0fe62c843028e2310d63d047d08f951be13d067a080eb0bf93d067a0901d0c0a418c07985ff18de37447a88ddf14ba37e4711886b161220b43f9907f166a016c5ff894512ae33bc0ab8b1501d603cc2ff860516123d446ca8f171eb6377c52e8df9105a1fcc5908bff128a255c711886b12f2)) (q (ReplayFast.packedGroup 6 0x416c6e78f3f121639ac6aa8d5d1dca32fc2ff89d100b6298c7a08e991bfa3f4c6118e0f032e09340f48a991e360e1c62182b5057a333c70d8adf1dfa083c4ab8bfd1f123eac720844915c531c630088f518e23f4a7aad01d164a055c584805b150a047454589d1181226dc3018e2310d62d94420882d01e61fcc590904f1f4235546ae8f55128a31dc5838ca904ea1f7c5ba905b1b9e3cfc7218a8d1dba38f2654cca9203a388c4358b09164a2d94420882d181203cc3f98b21209e3e846aa8d5d1eaa25147e38d21160e055c02d8a851e822eac16489b712f229e407f8c9e995303ac2fe4b07a03a2c94584815700b62a0c57f8841105a2d946aa8e23181203cc3f98b21209e21ac7d08d5d150a3d045d582c9136e251463b8b071952050409580c90fbe2dd482d8dcf1e7e3b946148e431a423e9480e8b2502ae2c2402d8a85023a2a2c4e88c09136e3d045d582c91852180c711886b16ca210441680f30fe62c848278fa11aaa357463b8b0715062bfc6548141025603243ef8b7520b6373c79f8ee5128a390c5468edd1c793e967d290491ae2327a614d01d128a2c940ab8b0900b62a1408d811d1516274460489b701e63d045d582c9160e2a0c57f8ca91852050409580c9208232fc71d8f9501f62e240f4902a9f2b388c079894510d623cc4bc8fd396122c945b28841105a1fcc590904f1f4231dc3ef8b7520b6373c79f8fd3138a35546ae8ee51f29410680e8e2310d62c245928b65108220b43f98b21209e3e846aa8d5d18ee1f7c5ba905b1b9e3cfc77282c9045a25e44798fd3208229e464f8cbf1c7627147ca4e3b850a29f41268e3a993f2c245928b65108220b43f98b21209e3e8463b87df16ea416c6e78f3f11e6343c30089790c0624247d28c9f191a41245878ec11eee3bcc8404affa03a04f457f4b07960e4072654d01d10822c244168b2516ca35547118c0901e61fcc590904f10d63e846ae815700b62a147a08bab136e2a2c4e8811d023604844a28c7719522c7c07580fb1c7a17f43ef8b7520b6373c79f8ee51d9e407407d8b2502ae2c2402d8a85023a046c65f8979171e0a145734b8fa03a388c4358b09164a2d94420882d181203cc3f98b21209e3e846aa8d5d18ee03ac3ef8b7520b6373c79f8ee502ae016c542811d1c7a2c746548b1f1e822eac4db8a8b13a204844a28e99138a310c6678adf171e407462180f30bfe0e1c2fe8de521323a6458080b904522f847508d1d088239e46df4b8f971e2a4c6d388f31fa63fd460f4ecf8c06390c5468ecf15ea30ec5c986011ac62b7257ad01d0c0603cc2ff8af5164a2bec8358e3b050609fc6498e1b1d423a546058d4f1f0e3762654d01d195227140ab8b0900b601fc6ad8841105a2c945b28d551c46302407987f31642413c4358fa11aba2a144db8a8b13a204744a280eb1c7a17f43ef8b7520ba373c79f8ee5171e2a4c6d388f31fa625e47cacc1f1f2a2c3a5c7ce2301e617fc4358b09164a2d94420882d0fe62c848278fa11c7a03ac2fe87df16ea41746e78f3f1aaa35747728b8f128a069c71989791ace180a5c7c9451c761dd45c78b0f1dda3d845468ed10c052a3607985ff12f2359a654d01d02ae2c2402d807f1ab621044168b2516ca35547118c0901e61fcc590904f10d63e846ae8a851e822eac16489b7023a2a045458945195203ac07d8e3d0bfa1f7c7678b751c7641740d181a7151a2a3c5488dcf12f23d547e3825d1cf63cfc1128fa512d23ac45fe4c099812407459281571612016c5428a8b0196047471e8c7304ca365a604d01d16122c94079815700b62a147a085ff02423a641c38c43199e03ec2a58c091b5a180a592c605164a296c7a08e991b3a04847055023a04640726ced01d01e617fc03f81571daa36742ca903b1f712c9680e8603164a068452d8ec900fe3d040ab8e990c0a388c07585fd01e617fc58e8bb7163a181452d8b250c0603ac2fe8b8515f2400c638901d1c4601fc0ab8f411d923a6466781211e5203cc2ff8ed50c063d2456883871c0e2c64694823719a240925dbcc43176e2c9430181a11c1d2ede6678f4902420e1c76a8f29046e2edc01c8d29184e381c58c8af91ed5408e76e9024964b40743008a5b08be181428a80eb0bfa1624592902302422f3c57a9024a047296c7a08e991c153866584882d1082386252dc64118fa296c0f48e3c94b7407463e8a5b2046305c5c68f1d1e823a6459d8c3b197e2d6457a8a8d1b0e2f246634b5998fa38f259dd01d18fa2c243028e2301e61fcc4358c17171a3c7481188f3128a20b44208b3b046e24245ac90191f423f1c7a58e3d203a08dc3018c9f00fe1814711886b11e62c2441680f30fe641fc5b889091aca2ffc4a28f1f090a25e40ab805b1c96295407585fd1d8a37f47d290491aea366473e85891b8229ec66c4d75a03a25144e28d751fd20acc733820d1cf52cee07985ff14b62cec52a8d31136e0acc7338edf048e365c3018d11166e371a698ca5b01e617fc74c8a551a620acc7338edf048e365c3018d11166e41e2698d01d15ea34c41188c7d14b625e43028e2310d6408c4798b09105a03cc3f9907f16e217fc60b8b8d1e3a2ffc4a28c77108203ac2fe87df0b123c5c5ba905d2032373c7d08ee319ee3ed417e8c010c06242c7a58c9b1e3e37e4574848b07323a4c5c58f7d2036) (q (ReplayFast.packedGroup 4 0x2a1a76aced50c0632c44858c091c4621ac4208b09105a2c945b28d5501e61fcc590904f1f4235748328c7d128a0acc4db8b4d203a302415882af1c463b5430181a100fe055c71080fb1dba2e22710cf2902c605a47108e0e969b03ac2fe8b4d12f2373c79f8e8d203e3e3470c8b0e98fb3d0474c8c7d0242382a63ed01d1daa180c11b81a11812388c03f8f4102ae3a64794816302d208b415782b103f631f47108c4f19fa2b2c3088c5103220a0453e4c8d991a2c3a76ad01d1812314c711807f1e82055c74c80f3188633242ff8ccf0592048477780eb1daa17f458e90231d75302680e8b09164a30247a081571d32382c090805b1509302680e8e2310d62c245928f4102ae016c5428c09136e03cc5d590991bca2c1c7aa80eb15164074711886b16122c945b28841105a302407987f31642413c7d08d551aba31dc07587df16ea416c6e78f3f1dca17f44db89451c2e37bc80e8b2502ae2c2402d8a8501f608b45c481e9205537be30088f31a1e34846f78979209229e47608d351f063bcc6c78fd69517407459281571612016c54589d1128a25e4638901d164a055c584805b150a04747a08bab0592046c4bc8a8315fe04845408a8b128a2ffc479822d035e2c325ffd01d17fe2c245928b65108220b43f98b21209e3e8463b87df16ea) (ReplayFast.packedGroup 3 0xc0a407482e8e231c0941763028979203a388c03f815720ba3ca40b3886b16122c945b2882d1082302479f8b511b9d302680e807f164a302476a8b0920ba055c3008e99195e3bbc6108e03128a0acc1578e231e52058c0b482b11d5e26dc4798841105a2d946aa886b16e22de48278fa11dc6059c2ff8c531e82343c6908a7901d617f45ba8f8920923b046648d3505923e0c7798e1919c62c3c6348a589c07407402d860102ae14540fe8e0301d617f2701d01d0c02380c8034e999812314c7a08e991886333a82ecc091e82314c74c81211886333a5bac841161220b42fe87df16ea41746e78f3f191a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00000000000800000400000000000080004a000000820080080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00000000000800000400000000000080004a000000820080080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00000000000800000400000000000080004a000000820080080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 43, 53, 59, 85, 87, 90, 107, 158, 183, 229, 231, 234] 0x4a00000000000800000400000000000080004a000000820080080000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f23646a899)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0xc0d7a2f2)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x5)) (.fork (leaf 0x12622c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf85e925a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021c437869) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xdd5b3364)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x20238440861)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x134838)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1d61bc3686b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x122814)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xba16c0e81b)) (.fork (leaf 0x15e27c4780f) (leaf 0x150870))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x103e00260)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xee19c2b837) (leaf 0x1468dc))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1298a2)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3cc728e3)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x11ae2e26e)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 12 7 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 23 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 30 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d6394718a3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc7d8830e)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15626c45883) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xfedf625e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63d4798b3)) (.fork (leaf 0xfa1d432855) (leaf 0x148689510))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe35bf37c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da394568a5)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x114621440)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f63ac6586b)) (.fork (leaf 0xfa1b43282d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xca15422843) (leaf 0x124818)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1622bc1882f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x109e0c416)) (leaf 0x38c3986b0ce19031c43046)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xf05d9256)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb7d68236)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x122e3e272)) (leaf 0x1be35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 25 5 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 18 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 32 6 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3746689d)) (.fork (leaf 0xde1a433847) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xc4581300)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x6a054)) (.fork (leaf 0x19224444809) (leaf 0x14c868))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xfbdf025c)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de3ac5786f)) (.fork (leaf 0xf21d439835) (leaf 0x145683504))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe05b9370)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1b22e44c889) (leaf 0x2bb))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x11161b434)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239464869)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x123816)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xda19416825)) (.fork (leaf 0x1a228448889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x106e06262)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1021e434839) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xecdd2254)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x11a804)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11ee36270)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 21 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 13 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(prev h 27 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 17 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 31 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xd219c32849) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xcbd9031e)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x19222424809)) (.fork (leaf 0x19a2b44888d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1308b0)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63cc69873)) (.fork (leaf 0xf21dc2b837) (leaf 0x1458da))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe65c5250)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba354668c5)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11762726c)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x142854))) (.fork (.fork (leaf 0x103145) (leaf 0xdb5af24a)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xea1942a845)) (.fork (leaf 0x1aa2744a815) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10ce12266)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023e4748b9)) (.fork (leaf 0x104a07) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf45e1258)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xbcd722e2)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x126645274)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 7 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 12 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 26 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 19 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c23746689d)) (.fork (leaf 0xee1a433863) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc2d7e23c)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x5602c)) (.fork (leaf 0x18624c41803) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12e8ac)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1e61dc3a873) (leaf 0x144681286))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xdf5b736c)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023e440879)) (.fork (leaf 0x1722644a889) (leaf 0x2b3))) (.fork (.fork (leaf 0x102159) (leaf 0x110619430)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23a472869)) (.fork (leaf 0x1d61ec3786b) (leaf 0x140850))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd1d9c244)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1a224447889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x105603262)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x106a0b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xeadce252)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb1d5c2b6)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x138840)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 13 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 27 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc9d8c240)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x18620c21803)) (.fork (leaf 0x19a2744688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xffdf825e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ea1d432855) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe45c1380)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1de3ac578ab)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x115623444)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1bc35867) (leaf 0x13e675282))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd8daa248)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2744c895) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x10ae0e41a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf25dd256)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb9d6c236)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x124e42274)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 14 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 11 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 18 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023846c8d1)) (.fork (leaf 0xde19c31847) (leaf 0x13065927a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xc658523e)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x610a212422843084)) (.fork (leaf 0x11e23445883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfcdf23e2)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023c4748d1)) (.fork (leaf 0xea1cc32835) (leaf 0x146685508))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe25bd24e)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba3544e895)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11361f26a)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f63bc758cb)) (.fork (leaf 0xda1ac3282d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd55a3246)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xde19c17827)) (.fork (leaf 0x1a625449883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x108e0a264)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xee5d53a8)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb5d64234)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1398c2)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 6 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 21 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 25 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1d21e434867) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xcdd94242)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x13a2540e815)) (.fork (leaf 0x13e2444788b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x102dfe260)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e634c59873)) (.fork (leaf 0xee1cc2b837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe75c738c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b235c6a8d3)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x118e2a26c)) (leaf 0x1ea35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdc5b1360)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x10de14266)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12d82a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11d88a)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x128649276)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 29 7 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b23544c859)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x11e80c)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7)) (.fork (leaf 0x18622c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf95eb25a)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1021c436851) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xdedb624c)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0xde1ac33863)) (.fork (leaf 0x1422644b889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10fe18268)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1d61b43582b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd0d9a244)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x14224447889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x131832)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xe9dcc252)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb0d5a2b2)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11be3026e)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 13 3 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 27 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 30 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e6394718c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x120810)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x12620c09803)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xff5f725e)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xfa1d42a835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe3dc037e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x17e2dc578a7)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x114e22442)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d632c5586b)) (.fork (leaf 0xfa1b42682d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd7da8248)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16a2744a893) (leaf 0x154878))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10a60d418)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23dc798b7)) (.fork (leaf 0xf61cc3583b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf15db256)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb8d6a236)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13a844)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 25 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 18 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c237c6b89f)) (.fork (leaf 0xee1a433827) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11f80e)) (leaf 0x10f1a5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x72064)) (.fork (leaf 0x19226444809) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xfc5f13e0)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023c4778d1)) (.fork (leaf 0xfa1d439835) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe0dba372)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x13e2744d893) (leaf 0x2bf))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x111e1c436)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f63b4758ab)) (.fork (leaf 0xe21b43582d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd45a1246)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xea1941a825)) (.fork (leaf 0x340580a012223846010) (leaf 0x152874))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x10760740c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xeddd4254)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xb4d62234)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11fe38270)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 21 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 13 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 24 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ca31452865)) (.fork (leaf 0x1d21a433865) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x121892)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xda1341680d)) (.fork (leaf 0x15a2744680d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1025fd260)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e638c69873)) (.fork (leaf 0xee1cc33857) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xe6dc6250)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3946a8c5)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x117e2826c)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdbdb035e)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xde19c27847)) (.fork (leaf 0x16e27c4c897) (leaf 0x185703604))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10d613266)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1021f43685d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf55e3258)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xbdd742e6)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x13b846)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 29 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 3 7 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3546685d)) (.fork (leaf 0xd219c31827) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xc357f2fc)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x5b036)) (.fork (leaf 0x13224444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xfb5ef25c)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1e61cc31833) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdfdb836e)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722844c889) (leaf 0x2b7))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x110e1a432)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1d61bc3582b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd259d338)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x14227c1081f)) (.fork (leaf 0x1a224446889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x105e04406)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021e43a869) (leaf 0x1478de))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x12a824)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xb2d5e2ba)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11de34270)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 13 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 27 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xcad8e240)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1322240c809)) (.fork (leaf 0x15a2744888d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1005f93f0)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63cc71873)) (.fork (leaf 0xf21dc33857) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1288a0)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0x10615d) (leaf 0x1368bc)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xde1ac3382f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd9dac248)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15587a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1338b6)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12c8a8)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbbd702de)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x125643484)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(bitC h 45 0 2 (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 11 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xee19c31827) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xc758723e)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x640a813024043084)) (.fork (leaf 0x15623c45883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12f8ae)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xf21d432835) (leaf 0x1448d8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe2dbe37a)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be35c4f897)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x113e2043e)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d638c5586b)) (.fork (leaf 0xfa1b43582d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd5da4346)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16626c49883) (leaf 0x153876))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10960b414)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1ec3585b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x12b826)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb6d66234)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x121e3c272)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 6 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1d21a433829) (leaf 0x13766727e))) (.fork (.fork (leaf 0x10813f) (leaf 0xced96242)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e27c4788b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1035ff260)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfe1dc33837) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xe7dc838e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3cc6b8d3)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1378be)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1da3ac728ad)) (.fork (leaf 0x108a0f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdcdb2362)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb215c2a853)) (.fork (leaf 0x1ae27c4b893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10e615266)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf75e725a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xbfd782ee)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12964b276)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 26 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23646a859)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13c848))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xc157b2f4)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x85)) (.fork (leaf 0x14622c41803) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf8dea25a)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021c437831) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12681c)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xd219c32863)) (.fork (leaf 0x16e27c4b817) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1348b8)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1d61b43584b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x122894)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x12223c46889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x103e003fe)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe95cb252)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f63cc758e3)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11b62f26e)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 23 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 30 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d639471863)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xc8589310)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x11620c05803)) (.fork (leaf 0x1962ac45883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xfedf63ea)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f63d479873)) (.fork (leaf 0xfa1d432835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe3dc024e)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3945a8a5)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x114e2226a)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f63ac5586b)) (.fork (leaf 0xda1942682d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x124898)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x720dc1a833)) (.fork (leaf 0x13a2644a893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10a60d264)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf61cc3585b) (leaf 0x149862))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf0dda256)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xb8569236)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12363f272)) (leaf 0x1ee35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 25 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 18 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 32 7 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3344e85d)) (.fork (leaf 0xde1a433827) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc4d82302)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x6d05a)) (.fork (leaf 0x15226444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xae15429843) (leaf 0xfbdf03de)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023c4778e9)) (.fork (leaf 0xfa1d439855) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe0dba24c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da3345688d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2bd))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x111e1c268)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239454869)) (.fork (leaf 0xe21b43584d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x123896)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x15a29416825)) (.fork (leaf 0x1a22c448889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x107607262)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021e42c839) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xed5d3254)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xb4561234)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11f637270)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 13 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 1 2 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1d2394628a5)) (.fork (leaf 0xd219c32829) (leaf 0x13f84e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x121812)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x13a2340e80d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x101dfc260)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63cc59873)) (.fork (leaf 0xfe1dc39867) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe65c5388)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da394668c5)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11762744c)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xde1ac2782f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x105145) (leaf 0xdbdb024a)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xbe15c27847)) (.fork (leaf 0x1ae2644b893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10ce12422)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021f43a85d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf4de2258)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbd5732e4)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x126e46274)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 19 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3546689d)) (.fork (leaf 0xd219c31847) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xc357f23c)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x5702e)) (.fork (leaf 0x18628c41803) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfadee25c)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da394668ad)) (.fork (leaf 0x1e61dc39833) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdfdb824c)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023f44087d)) (.fork (leaf 0x1b22644a889) (leaf 0x2b5))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x110e1a268)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd1d9c336)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1422741081d)) (.fork (leaf 0x14224446889) (leaf 0x151872))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x105e04262)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021e43b839) (leaf 0x14785e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xeb5cf252)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb255d2b8)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1388c0)) (leaf 0x1b235c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 5 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 13 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 27 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 24 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 16 7 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13466127c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xca58d240)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12222408809)) (.fork (leaf 0x19a2b44688b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xffdf83ee)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ea1d432835) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x128820)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f63ac5d8ab)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0x10215d) (leaf 0x13683c)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xde1ac3384f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd95ab248)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1722dc1c837)) (.fork (leaf 0x1aa2744c895) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x133836)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1f61ec3583b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12c828)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xba56d236)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x125643274)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(bitC h 45 0 0 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 11 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde19c31827) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc6d8623e)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2402803004003004)) (.fork (leaf 0x13623445883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12f82e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023c4748b1)) (.fork (leaf 0xea1cc2a835) (leaf 0x144858))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe2dbe24e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x17e2dc4f897)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x113e2026a)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfa1b43584d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd5da4246)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xee19c1b827)) (.fork (leaf 0x1a625c49883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x10960b264)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xeedd63aa)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb6565234)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12163b272)) (leaf 0x1be35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 6 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 25 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 17 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 1 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 32 3 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1d21a433849) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x10613f) (leaf 0xce595242)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xea1541a815)) (.fork (leaf 0x15e27c4888f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x102dfe3fa)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1dc33857) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe7dc8250)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3cc6a8d3)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13783e)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1de1bc3382f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xdcdb224a)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e27c4b893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10de14426)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x110a1f)) (.fork (leaf 0x1021fc3783f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12d8aa)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xbf57723a)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x128e4a276)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 23 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 26 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 4 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23746a89d)) (.fork (leaf 0xde1a433863) (leaf 0x12be50278))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x11e88c)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x87)) (.fork (leaf 0x14624c41803) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12e82c)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021c436831) (leaf 0x1438d6))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xdf5b724c)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023c440871)) (.fork (leaf 0x1422644a889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x110619268)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d61bc35863) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd159b244)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16224447889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1318b2)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x15069928c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xea5cd252)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb155b2b4)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11c63126e)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 13 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 27 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 30 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e6394718a3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x120890)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x14620c11803)) (.fork (leaf 0x15a2744688b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xff5f73ec)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f63dc798d3)) (.fork (leaf 0xea1942a835) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe45c124e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1622bc568ab)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11562326a)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21bc3384f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd85a9248)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1aa2744a893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10ae0e264)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf1ddc256)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb956b236)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x13a8c4)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 22 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xee1bc33863) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x11f88e)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2102202402803004)) (.fork (leaf 0x1922a444809) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xb615429843) (leaf 0xfcdf225c)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023c4778b1)) (.fork (leaf 0xea1cc32855) (leaf 0x146685286))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12781e)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x17a2d44e895)) (.fork (leaf 0x13e2744d88b) (leaf 0x63e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1358ba)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de3ac718cb)) (.fork (leaf 0xda1ac3284d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xd4da2246)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7e0dc17827)) (.fork (leaf 0x16625449883) (leaf 0x1528f4))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1328b4)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x148860))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xee5d5254)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb5563234)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe619431823) (leaf 0x139842)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 17 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1d21c434867) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcd593242)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0xde13c1780f)) (.fork (leaf 0x19a2744680d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1025fd3f8)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e638c59873)) (.fork (leaf 0xee1cc33837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe75c7250)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da3ac668cb)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11862926c)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e23b4758cd)) (.fork (leaf 0xde19c2782f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xae12423843) (leaf 0xdc5b124a)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xee19c2b847)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10d613424)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1021f42e83d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf5de4258)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11d80a)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x13b8c6)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 29 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa3746a89d)) (.fork (leaf 0xee1bc34867) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc3d802fe)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x6704e)) (.fork (leaf 0x15224444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x102151) (leaf 0xfb5ef3dc)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x145683286))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe05b924c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b22844c889) (leaf 0x2b9))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11161b268)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23a472869)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xd2d9e33a)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x7a0d416825)) (.fork (leaf 0x16228448889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x106605262)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021e43a859) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x12a8a4)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xb355f2bc)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11e635270)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(prev h 21 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 13 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 27 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1da3a4728a5)) (.fork (leaf 0xf21a433865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xcb58f240)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x15222414809)) (.fork (leaf 0x19a2744888d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x130830)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f63cc698b3)) (.fork (leaf 0xf21dc33837) (leaf 0x14585a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe5dc4250)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x116e2626c)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x12589a)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xba15426845)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10c611266)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023e4748d9)) (.fork (leaf 0x102a03) (leaf 0x14a864))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf3de0258)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbc5712e0)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xd219422825) (leaf 0x125e44274)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 26 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 19 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1bc33827) (leaf 0x13e84c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc758730c)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19623c45883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xfe5f525e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f63d4798d3)) (.fork (leaf 0xf21d42a835) (leaf 0x148689288))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe35bf24e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x14227c4e89b)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11462126a)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f63ac658ab)) (.fork (leaf 0xda1ac2682d) (leaf 0x141852))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd65a5348)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1622b41882d)) (.fork (leaf 0x1a626c49883) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x109e0c264)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x12b8a6)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11b806)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12263d272)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 25 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf21a432849) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xcf597242)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xee15c1b817)) (.fork (leaf 0x13e23c4580f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1035ff3fc)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14685c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x129822)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da3ac728e3)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11a62d26e)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021c43786d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xdd5b324a)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b23542c855)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15787e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10e615428)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2022043e879) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf7de825a)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xc05792f0)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x129e4c276)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 26 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b927aecefb15c53d6e77d8ae09df33be45654f599df22b227abcef9158d3d5677c8ac49ea73be45614f519e362aea7a7cf0714d53d367838a689e973c1c5334f499e0e29927a3cf1314913c367868a389e8b3c3451b4f0f9e1e28aa781cf0f1451397650d8e5d1e0628327a1ce5d14113d0648387609e7f240c3094f3d920a01da79dc90100d13ce6482803e9e6f0c8c76a4f35921e11ac799c28705c93cc634b86090cd93cbe2f585ed12413cb66f38ed49e572f5c7718bd89e531bd437b86f90df63b6c793c79b0f3e2482792c15112153c8e414882b1dad3c86484866d131e19aa78fca411486397e2b8806712213bfe2c1807512193be655f8ee115813bee56e8adf1e133c2430f80e112193c2606f890a9e0b2b344a98ace9e032be457d8efd820e044c484863d12153c2e5758ee915d93c665568aab12962a0a78ec0a5152d3c6e78d8aa7152e3c4478d8f151e0e2a9c78e8a5b14d629ec78d8f071e262a9c78e8aa9151e2a445418a7714d23c6452c4f11928e29ba78eca9714a224f45294f1b9e363c747838a6d1e2a297c7888a4f1e1a28fc7858efd1e023c147848efb1df236546c989ce9df33be44ee4efb9df627aa784cf0913e93c167828a029e033c045094efd9dfa288a785cf0b14613c767838f151e263c347878a7f150229bc5358a5b14ba294c5258a3914563c747818eff1416283450389fb1cbe27e278eca1b0b9a285a78dcf071e2a3c4c5498a9515063c5c53d8a6b14ba3c665248a411272290a78bca83128629ba72ece5d13ee3b744fc4e5d9dfe27ea783ca611dce298a78acf131e222932789cf131e2a3c1c7818eff143a287c50b8a0b141a281c4fd8e5d13f13c567878a2c9e273c3451d4f119e223c3c7858a2e9e233c3451e4f0f944a3b945134f0d94663b7c51a4f0b9dfa3c1c5104efd9e023bf45084f019e0a3c045004f059e123c144f94f099e123c2c6c98d9113993c2e77c89da9e133bec4f44f079dfa3c0c5074efd9e023bf44ff4f019e0a3c044f84f059e0a3c1c6c88d8f13953c1e77c89d89e0b3bec4f34f039dfa3bfc4fe4efd9e023bf44f74f019e023c0c6c78d8d13913c0e77c89d69e033bec4f24eff9dfa27b477f8f011b1636244e24f019df2274a77fcefb13c13bf677e8eff1b1a362c4e34eff9df2275277ec9e31df724144ef4ef99202274277bc009131a002a77ac0091316002a779c0091312002a778c009130e002a777c0091302002a776c00912da002a775c0051262001a774c005125e001a773c005125a001a772c0051256001a771c0011252000a770c001124e000a76fc001124a000a76ec0011246000a76dc9071206247276cc9051202246a76bc903120e246276ac901120a245a769c8f100153b46477800a9d9f226c0054ecd9132002a765c89700153b2644a800a9d8f224c0054ec59032002a761c771000d3b063b780069d7f1db40034ebd8ed6001a75dc769000d3ae63b380069d6f1d940034eb58e92000a759c74700053ac63a280029d5f1d040054ead8e7e002a755c631000d3aa631780069d4f18b40034ea58c56001a751c629000d3a8631380069d3f18940034e9d8c46001a74dc621000d3a662fc80029d2f17dc0014e958bea000a749c5f300053a462c880069d1f163c0034e8d8b1a001a745c58b000d3a262c480069d0f161c0034e858b0a001a741c55f00053a062ae80029cff156c0014e7d8ab2000a73dc557000539e62a980069cef15440034e758a9e001a739c54d000d39c62a580069cdf15240034e6d8a8e001a735c545000d39a62a180069ccf148c0014e658a42000a731c51f0005398628e80029cbf146c0014e5d8a32000a72dc0070a2e001272cc0070a2a001272bc0070a26001272ac0070a220012729c0070a1e0012728c0070a1a0012727c0030a160002726c0030a120002725c0030a0e0002724c0030a0a0002723c0030a060002722c0030a020002721c00909fe002a720c4fb001138fe27b80089c7b13d40044e3b89e6002271cc4d3001138de26880089c6b133c0044e33899a0022718c4cb001138be24380089c5b12140044e2b89060022714c4810011389e23f80089c4b0f140044e2387860022710c29b0009387e14c80049c3b0a5c0024e1b852a001270cc2930009385e14880049c2b0a3c0024e13851a0012708c28b0009383e12980009c1b09440004e0b849e0002704c24d0001381e12580009c0b09240004e03848e0002700c243001137fe12080089bfb08fc0044dfb81e600126fcc0f1000937de07780049beb03b40024df381d600126f8c0e9000937be07380049bdb03940024deb81c600126f4c0b30001379e05880009bcb02bc0004de3815a00026f0c0910009377e04780049bbb02340024ddb811600126ecc0890009375e04380049bab02140024dd3810600126e8c0810009373e03f80049b9b01740004dcb80b600026e4c0590001371e02b80009b8b01540004dc380a600126e0c051000936fe02780049b7b01340024dbb809600126dcc049000936de02380049b6b00a40004db3804e00026d8c025000136be0028023000d36b60028021000d36ae002801f000d36a6002801d000d369e002801b000d36960028019000d368e00080170005368600080150005367e00080130005367600080110005366e000800f00053666000800d0005) (ReplayFast.packedGroup 6 0xc441cd834ea1ab055c48550d381b6036448687331215434646988cd1241433e48a826b094e0fea866c4c1214d432e489839707620e52864c10504360852863c90d0b023e52862c47301f61142861c7750a561e22860c6410c8e3b5a85fc2310e76243285ec1a303423b5272ec3bb077a3d462c085d09e3b39c473b87869e2f0e0c3f789109e0f150478ac2eb121d3c4e32a86571dad3c6e23b90629e9b3b742924f4f8ca2192c76b4f9f81963e7c4844ef99bd2383c76a4efb90f6208c8334f0b86de0dac48f4f0598920c2c62550b9a1723c147858efb1eb22b6c77c8f4f1e9a3c6c7898f151e0e2aec5558abd1e2e3c745378aad0b4a290a78eca4914ba3c745378aad0b86294a78eca6b14b229a453e8a8f1e3a2a8a7a6cf4d14ee3d4478c8a8a9e9f3d4478c8f4f151e2a9478d8abc9e0b3c0458250b996322c5c85c8b071e0a2c2285ccf5915ae3d847b48f0f9e022c0a7accf591e1e3c3455290b91e9e2a42787cab91e1a2a7c54b8ab7155a25345554f0da1722a345458f1721773d2c53950b99e963d3453c4f4b9e9642e485d8f0d1e1e42dc72e50bb9e3e291a85cd0a114ad42de48790b7142e150450a50b79216285c01e8a14a16b2f247768bcaa167300c7758c04a163243c6088913056a304a857cccb1fe23332856cd2d110a34ba7e8cfd11aae23646aa4fd19fa224527a3cd771dea35e2855cd7f1dee36027a7cf4d14fa3d3c8508f1514b53d367a690ab1e3e3d1a855d0a114b142a65fb828917e9429e0eb890ca14b034c0ae8156a1472e040fd8b82a143294477f8a52a13f2aac55685f10bde3b6a84ec537120200ba84dc911062609741a7509991ae1ad4461509785020abc12a50958a5a19ba847cee3054a423a849cec11db5424647a888110d1423e12f8254a11b15a436f5013874a0e6c80985baa11721f44365089922215b4402907aa10f165c2938524a10b1eb42b38560a10716542cb8ed6a10321ec436507f9a2210dc689507d9cf23b6a83dc91120f226ec3e150798f76244283bc90b20523a74347507592161ce430e9028a0e72434260903520672434819907180de3b6281ac90d01aa40d2837cc9b193a400c4018910a0db22ec4dd88c29e6f0c7c79b506b83be2432834cde11bb606c2833c869135221c2832c8d91229418e1438420a0c3207c4108ed6a0bf19a4484505d8baa3a1482dc5df1db5416604e8912a0af06240c58ed4a0ab114c22d891ea0a724ec0da505183ca030c0db504f893e07a40d9504d81b6075a825c91508b20f441fd5049922a0f2c1fe9047886210cc76c504587ca0f8c76a504388aa117448f5041921e3fc4177503f8f321e8c76d503d9dd638e471b829ca07724443e089b50f853a162ea8e850ba140e63de8910a06f20e448a503583ca0772819c1d703b637b4818c1e71db140be3ff88051db540b63ff87fd100a3b6c815c6a312413eb60628faca0531a2c4855027922a10cc06283fea04b245421980c50801408e143890ea04309fc218901f885625642124fcf89723f3a80ec6a90d5a24827e8cd551aae3f4446e8910a0371fe43fa8eda9feb1cdc7fa50198ee620a4434501792ae055280acfbb1175404e2b58910a0231dcc3c4500f85d2243a806cb351695402e5c081eb17053a263e289109cf739ec74b8ed69f8323947e04e8d9d1a3a242da500992163ee44ac8f88a00f18142fd50018f2a4002802cd411de2350a801cc9b06e63272800c5e310353ffe76d87530f893ff61e489149ff731b46414ff999ae3bbc66c4ff39ac23fca7fbc6f112193fd638f859911f219147e487189fd3169c2d58fe91fcd3f2e7e58d6a9fe73f2c6b44fdb9fb624427f8c3c1121d3fbe7f485d69fdb3af476087869fd71c7c2cc85b89fd326542ec4fe592121c7c7f24fe384da3f8a7f3c5a70b56175a7f2c6451d453f8e3ae89149d4724243348ea30ccd3f7e7ef89089d373a6c4844fe18b2a15827efcea91d4e19927eec90f08e60baa7edc34b12e20d327ecc90b08e63e227ebc86d138621aa7eac6990d3a24827e9cd11086a344a7e8cd550952355a7e7c18d091d3f363fb89209f9735947798d669d373a6c74e86649f931b243638ed69f771ec47dd4fc791ee23fa7e2c5d1133e174a7e1c7370b3217427e0c8e912413efe36286c31dad3ef638f85990b6d3eee3d78ed69f7305644854fb7921a1bc44d786e89f6b1a2c4d3868c9f6716dc4cf85b49f63242433389a70cc93ebe47188e712413eb61ff897108013eae7618eda9f531d6446a88389f073e0c4884fa7884e25dc2144eb59d6a3b5a7d2c90f1f4625d41744fa385da243a7d0cef309a93e7e066861112293e76484871f0c8a3e627cdc74d0f113e6648485331106199a7cbc90b01ba11b47924f95921a23ac3734f939dc21ae430185fa9f2303742104f8f8d72236c45e4f8d9dc2180c32085fa9f170dc41b68ed89f13054c4854f878792123a7c0c7e91f013e16195832d1da93e0e75d87c11f031fb476d4f7f92d21b7a7bec7a50f523b5a7bdc329064e3b527bcc90d03be256c0ed4ebb92221ef475d87c09eef0c6c18b8ed49eeb0bcc17c8ed89ee7361c6cb4f2b9e562f8a7b8cf2b17c13dbe7958bde9edb3cac5ee4f6b9e562f6a785cf0b15ed3da67858af49ecf3c2c5794f659e162bc27b1cf0b15dd3bee77d8ae89ec33bec5734f5f9df6)) (q (ReplayFast.packedGroup 6 0x2c8a780cf631e022c3a777c8091dde4002875c6a102f643aa7f0c7b10aca3b7c35d857d1fc147f647d8762a3f711f40c251f988fa01128fbc47d006547d62648272a3e7132403d51f1899201aa7e8c4f100853d1e27783aaa15b13bc1c44f4b89de0c3a7accf591e9542867ac8a9b214242b45594f639eb23d8c7a38a9ca00b40147e851b5a36a3f428dcd005237147be8da91b8a3db343c68f51eb9a1a347a8f4cd0f1a39479e6868d1ca3cb33b467f51e399da33f28f0ccbb1e05477e64c8caca3bb325c65651db993232aa8eccc971955475e6368c84a3ab31bc64151d3988a316a8e8cc4718b5473e6238c5ca39b3d546174f2b974e3caa8e5cba91e5547265bf8b92a38f2df45c951c596fe2e528e1cb5316cd47065aa8b68a17342e45a151bfa1722d027a5ca9b1ec53d667ac8f4b14e93d665388a889ee735bc7b94f579ada3dca7b0cd6f1ae53da66b68d72a37b46f45954f0fa37a2ca285cd1bd21722cb27b2cf65162146f68de8f0f1ed23d847ab8f5915b146f67b28b14a3773d945894f739ae23dca7e5cd631f953f466a98fd0a37335447e850ff9a9e43fa8dbcd4d21fd40166959004a36b34a480250b79a4e42da857cd25216d3d0e6918f429e0733247814f45998e3d127fcccc51ff242bc6684ff99ff233728d9cc89236331d48d7cc63235b3134873cc37215342c46104f5597e63d527aecbf11eb93d7e5f78f5ea1672fac7b350b19ed642c48598be921522fe2859d0b3180d42c68588c149e572ee47954f71976e3dc27b7cbb51edd42d65d88f6c9ed746ac7b590b5175e439c5df50b5a16a2f328d5cb9923532e148d3cb6f234b2d648d1cb4923432ccc7a9cb1f1eb73c045854f6395624282780d0ad1e023d8c7ad8ad1155e3d4a780cf0115f942b654c8f4794e22a127a4ca071e9142ae5028f489ee73dcc8558f471af942ae8558d849ee73dcc8568f471af542b68558d82a00b401469f90ad1a6940168028d48a16f42dc69e90ad1a6542de8028d469e873d0c69d90ad1a613d0e8028d449e073c0c8578cd49e073fe46704f459e8a42bc6694f459ff2337a78fcf1f215e333a78fcff919b53d567aa8f1f2152300278fd0b3181d3d568588c1c9ebb3d747aa90a917fd3d568598c0c9ebb42c460d4f5f9ebe3d748548bfc9ebb42cc6054f5fa16230627b3cf671ebe42a45fd4f5fa16630227b3d0b1182d3cae7958f6721ce2f1a7b3d0b517a93dc67b88f6721ce2f127b3d0b517a53dbe7b78f6721ce2f0a7b3d0b517a13db67b68f6721ce2f027b3d0b5179d3d967b28f671eae2b547af4f659e022c02850d0a11eca3d747aa8ad2a1433c0457f4f499e92428478f8f451e063d0c85b502b8fd61f9c8158f80a05b200c816519f9dc2043406b80b4a1c7086c06481b4a0df326c64e906f21c53bd677a88f511f9436e25a90daa33b21bc23c890ea12f3b8c84b519b9dc20f3405f80b4a12b242434d9094a10b3b7c84250519dbe1654842505383ca030c8299050a10f3b7484350239122408c21550079dc2401a7d6c91508663eb28cccee304be0f2c12a4fc79dc2042c06c80b49def3bdc7e351979dbe3f828cac8eb11da3e444864f319e6224228c9d0bf0471464655685e51555463e1b1897706c946362378ef70772137427e518b8b7226642df51899dd210cc069815d018a03d28c3c909025a253c09751859dce024a8c1c68f1215460634a890aa2ff1bbc486517d8dd624328bdc6ed121945e6374890c9ddb3bb43a151778d22242a8bac693121545ce3378908a2e30d1c488516f9dc61d2a8b6cef1113945ae41d89149de73bcc47951699dea13e28b3c395122545967738592a2c71efc4884f3d9dfe3cf28b0cee304a9457e3e08910a2bb3b942aa515b9dde206a8acc3fb1229455e77080b4a2ab0d244885153869624428a8c34f1221453e1a68910a29b3ba4319514b82aa242a8a4c4031229451e1fc8914a28b0ffc48a514387fa24528a0c401122944fe0998908a27b04b4484513b8252242289cc131121144de77085faa26b0764486513383b62432898ceed048944be0ee890ca25b0b9c487512b907a2452894c83f1229449e3358908a24b199448451238cda2422890c6671211447e4208914a23b3bd447e511b85de243a88cc2e5121d445e77b88fea22b20dc48a50bb9dbe1582889cef709f93c4648686f71f6d3c36484869d110e19aa87ec1e503ea3fda7abcf5721fa2ad455585e5155943f687e8f0d152e3c447868a9721fa444c85d8a8914e23d248508f1f1e8a3c0c85b8f43140a24cc5034f1195062a1c78890baa2270254537501b9936406c64e511182562422887c2af056e3b52886c4c101ba3c6a885c90b021a035c7924feb8a663faa79dce5f1e754426597869f16613ea67d48914a20f0f4c76a51059dee137c27e51038ff62004490510190de26dc43350b7a16e2862786cf0d153d3f467e88d5aa1ff3f446ac50fd9e1a2a8278fcf1f148942868508a54a1f70a8448750f99a6e11e469c50f7836625540db50f588ea119c48f50f38eb21f12878cc4905f6312a877cb810dfa2e0a876cc9b0fde3272875c6a503023b6c874ceeb1db1439e5de90bf177543965c78b9117022e0c5ba896b16d9438e3fe8920a1c31b9c48650df922625041ca50dd9dc60c4c84b50db850e10aa86ccf85091d435e4888f8b1222) (ReplayFast.packedGroup 6 0x4bea9bacc35121e315c62c9373a1e230f49b8cc1f184d4dbe6298c5521e2307c8ff536d9f9646dc7f993649e331cd435f8f18a53b220c94e502d9d9e40b285cc3b506220d729b1c87b10e14dae48a88d50ea240da8dfd0ab237e4dac58d936926c642e29b5cf0f21714da69728b06a577338c4168ce4a1572b347cf8acea1f343e44874f499e9214dc85552b9a5724aec48853679982204c65f53659aea3dca9b1cf6523794d86082935f88d611429aed10916114d6e143935988d610829abc09b12254d56488856d26a7201483c5351986a30f29a7c85310a23b6a914c15d24514d3677f858106c14d2e23d846d10e14d2648a860d268f1d3c81b5345850e0ed41b35283a5062432736ce6d1cea174a9a1c5d71cd617429a0c9151db648ec3aa8ec10f214cfe47592aea67b23ac2618366a677177c29792772673265c2dc5285921a15d494253378bc2178c49053358bba15d42ed533392221d6c2b79038a6632664744532f8bba15d42eb532d88da1142995c14b028e10a2994c78f0f2214dc4429110a64f15ec8cb53258e4e14cc7d9532390c6217445d53219212222c3078fb0a63f178498ec7230b7d3bd643f8ef4a63709849894eb98f163ae43c45319921600e4485847701ba043c7925317921218ec79852a79dae3d3c30b92a6a62b098448a881d0c1a4c3a989c28322c14c4643d8914a61f2454131887b206d3f162c08fc49f6b3ed4485530d8bd2179c490530b876a437a984c90b0d2e186c8c05307884210a413f93059bf23b6294ccc691902324c94c52ada55a1e42981c3011db14c0625b848e9e63242434b86091e62264c8b952ff8d2e3b6a97ecfd31a314bee03292d2a5f3341468a52f7965e05cc59852f581a610cc7d352f397021c045c152f1a2122c748d752ef894245a2850cc7b191e328a78cc57b21c13d667ac8f1921414bb615582a525813bb637f8eeca5d7309c61e52e9965e1a9c59852e79a22214c68952e5965e059459852e399360df464e52a79e464a9a970c42512ea10a296fccf51a094b763828edaa5b73bfc87052d9965e1a9459852d7898612d495752d596ae2d7a964d2c912194b4e06481aea567430495952c790524b1a968c977084d4b3e5c08705170540be64d902f19393a7e8bd8e9f21c14b367448e8b20714b2e48a881d0eb221ec75352c98c363c42963c74d22dd4b1615982ad1da94b0e0cc819b1da94b060c781911da94afe59786a116614af66808fd323ce342468c9294a5772f947f18be6a5732f943ad8be6a56f1d6442152b5922a207443d860d1f514ace2fe9136a56323ac2c090c71d3e45ea957c8c1138622fa94cd1df242a478465b91e31e8a4a62952c6f525494ab64c9878e9d6f1d4c75b8e88a55744dc76b52a9850a407a953ced70bfe44da952c6fb12414a8e6498ca6a54339e47379180a53f39c473485d29c5338a448f529da18221a294dcf0921c14a668f38ceb252a4a5e67c8d091a313c5e78b8ed8a52b47bc8578fcb236e3da47f98f56a52739bc73b85d2a5231be476d528f8df24592946c2b3055a42f2945cb5f16e94a2644192878f1626c43c652858df245ea941c6f90af245ea933c52f0f16499c73b89970b793a9e81b8ea7223d4a06298878b1cf2417a93fc90d0c361bdc8bf527d8bb626742ea527b90f649e63ac8e738f1239cc3c84fff92223e0c7c0856d1ffd49de29785df0b7949d62ee85770bad49ce22c90c4a4e324443ac88e1207149be299888b0f1149b62be90baa4d7202c29992698ade1c9c2db525d8e3e4972832c4ab20c9499e73b8e730b7149962ee85690b75404e1d185dd202544ce04b80991da944d689a89572265498e76b92511e99498625a84c31175497e14487e506b9497631b8718a4b7242489e8951227d4966488826906da454292bc11702323cda92ac5291e99494e48681e501a248ba928c64d0c923b5a927c1011da9493677f80730ba1492e321863f1dad3a3e7478e911dd949261e683cb1da9491e76a90572481491605e924381b2455a920c0bd01ee455a91fc90d03ce01bc89a523d8ad617742dd523b922a447c89487550c1a3b6a75ed1291d7a40da91cc74f22dd48de3228718a46b059c0b68f8aa467235c45e52319276453a917c90d225e24fc83550179216405c7c4521d8936487445e510787a2441a867c9150192118c13590cf1306451a916c25d22c148ae1429160a453031489c522784c24582912c15d02c23e2a911c0d722ad48861f083df1da9487e0ae81611db1487646c84a91229486e46a881d1179486615c82bb1da9485e41288271dad48566538ca92006323c909cc7118f5484626080db0841483e6798d06a41b33cc6814f1f99ce330c78f520b993e32ca904d1ad1921481e63b8c90a40b31dc6455203989e3192900d0b1187147fe6118c38a167308c61f50b5a16a42ca800cb871735468e5c38ba0a35746845b84f6b96b62dc27b3cb5b16ed3d4e7a98b4a9e033c045934f6d961a2c9a873cf01164146be5868b20a36746c48d98ca0a36346b48d88c8ca35b46b48d78c78a35b42a48d68c66a15342a48738c50a15342c48548c3aa16342c47b68f671ed62fb2858d0b118493db68d48f6d23562eca8d4d1a723522e728d3d1a5234e2e228d2d1a1234a2dca8d0d1a123462d728d0cf5323422d327a9cf5b1ea62cda7adcf011eb6))) (q (q (ReplayFast.packedGroup 6 0x244a77bc88f1ded52b6475890d098a4eea914d22912114eae72993aaa957243c143847908414e8e08693a2a657381c701832f06cd4b460a3814b25a24caa958d2b112193ade75b8910a9530f2c98d52c78ee64b1a988c25d04c609849888790a61f0984987525f8986497a922c0f72489489e1e58285244d522e157948aa7671dd49d9542d87be50b2916c2a707b648b2a10c53d2841508e6888d1320fe508aa53c3d10626098484b524387ba490a8afd15f12213c6678c890ca11f0f2c18f8285211d52967098e1f0845528e7f1890104dd3db68dd8f6ca9430c441da828706c9527e1889344a93b1d443e3549b91063ae2a4cc75910f61e22a4bc09d1225525647588c0a9270f6c1ee8ed4a92300e488c548f8ade1d6447087c6a91b1ccc360925ca9170f6c9895489996e4f42a43c82b1f1d52160509220a90711948b45481843a085c48f547f9dae3d3c30e86b128d551f69109312a8f7220c2998788a8f3207446a88c4a8ef1e9c46d94758d6a4cfaa39d24926363b52a38c0a11da951be48983b909c2459aa36c9090a4e4f9aa35c607226d4ece29e93b2a76f14f49db5469833a4c02a33c3d507ae3b52a32c75924dd4f5e9eb93d2a8c7514ca28891ea8c33d6c7a9900d25ca2c6a9f2d3e50a82242aa2fcdcf1ba606ca7fccca3279f4f3c65a8ff8a8bb2124689545b965e05d45985135a26a24326eecddb1bc206ca6ebcdd71bba06caa2cc5bb131e16f297fc69b25fd515e39a8718a8ab3f8c8955385a70a42ba88ec8df223951466249451189545be830875122dd514e6258c49060a243aa28c309121d482e9058f1ea89f38748348ed8a89b242489f89352271512e8bd89a522f94b8621980d525c1512607f81031da9511e15a890ea88b2424299872d2241510e70e8ed8a88306bc6ec81b4a87f24345b590ef287b2dd45c55381921214cc9c0543b88da109c4bb9412a873027c90c5297a79a4a5a852d0a512153bde39e8ef6a06307948185437863250d624d848ea867108470a8428a86324543059036a85f242c34b861b22e950b618e942b84ba0a7c98950e5972243945b58b74a5431e2c75c92a11db550a64878f1512e6403aa13c3db2455509697992cf1db5508e21c891ea84318e4843504d921a130482653a997024ea45c1541f82fa05fc48f541da79a33e2a0dc96f22a550669a780db25c1505e2b58edaa82b11b4210541388da10a2921c10d248544567cf9114a8231b0447588c6a81f0d8c4b98360a81b1cd48705407a80e2452a05c71f017a2422a04d34f1dca3b62a03d16b1342447aa02cee506ee3b62a01c0d9084150063ff8edaa7ff24443a888d51d114ff643d9340a68f245476b9217268d4fee47593c912194fe603191529d7f1e447398ebea7ef1d6443d879124f63afe75f8edaa7eb202c40989110622459a84dcb2f166205ec0c08ed8a4630c4c12e92312135416e2ee905aa7e744446f8913ca7e317544cd85d8a7df06bc6f981b2a7db02e49f5c0cf22ad48b6189828524594fa67108ed8a7cf2424307887d22414f9601e890ea7c7166c2dd53e19f8224329efc267228d4f7648480c927b700ac0819110a6a306ac0d491589e8b3e1495ec4992601478e48580d302ba452a8f0cee91db54aee90b9238a6cf20244088920a2c7244446d9332a66324449989162a1f343e49b392bb1886473c7fd91d923c2478c95e8cf919d63d1465b8ca7192631fc635935118b14a6687c9367257631646358c5325314f6687c92bca52b43e494a51b5a1f246d29ebd36723c13c7e95d93671e3d3d0e87c8f429ff34d9c7fc51bba15646ea85ad2b9216942c685592b91e9242c461f4f5fa5723d7a8d3d0ab1e92469c5d04f5da5723d728e6d2b923993c3e8558f0e9ecb42ac7b24f019e9242ac78051bda15646f28d6cf49257242ac8d68c8aa4033d2485592b9240146ae8558f49235546968558f49234946c67a492b9215646c2854cf4921564ae48548c64a1cf3d2485590e6a35342ac7a491a8a7ab3d2485591a717353d4e8558f491ea53d6e8558f491eb53d8e8558f491ec53d668558f491eb146868558f4923422dda8e1d1bf238547068df91c0a41342ac95c8f49241147be87c91eea00b43e480251b9a1f246e285bd0f9216d42be87c90aea3cb4aec8f253d3a576478a9e8d3671e893c0e9b38cbd1e054f3e95d8ce8a79b4aec67553cb902244727f1c75b1fc624429e4c0db22ad4f1e76a8f37278b0a141ae53c38e3a4e9a9e0c9151db2411c1349142a77f44446de9138a77b042c0878ed4a777037489753b9929208529dbc5970ca23d329dac9111dae4e943a69038a767165c3289254a763045c08c8ed4a75f1adc35a890d0456252410a53ada0162e3a9d5ce550a7641729d4c7090e0e3b6a9d3c7370c9e1c628afd1631362457a9d2c7ab0f5a3b5a9d1c46d01b23c929d0ce191db145ce48491731342417a9cfc91106223e2c7ed539d970207e45c1539b854a0aac76a53998d8223ac45d5397a4c213049cac6c112194e4e55685e515554e462cd8a6ea71f2444639900321414e3690b8ed70ea2210a9c5d21726d63b5a9c4c111270f08ac10a53859a36340468253839212149c9c0c72722414dfe688934f1a254df67a490ab1eb640347a9910916394dee17a82f7123d4de63ad83451cbe40e29bbc90b0456037486a52fb894e) (ReplayFast.packedGroup 6 0x57c604d8912a2d73e7c8b589bf222957be5c68b571ed557b66db82f0abd721f43228868abd3221489e55e7aa8e108aa0ac4c12829579630394beabc757249c890e7201a4da47a951a3a3463dbaaf0c909017e118c88855dfa442123aaeec87b103a21a28fdd1fb03053706784919a9bf738846fd8ed89bbf377c6e09442abb7243406e922eabb320749b155d79bf237d489f55d5819e02dc8ab55d38192552a9cac4c1272957466ae84c31abd4706ae48b512381573e5bd90e4a98f40fc487846b05620a1c1da911aa46b48d4a638f0a9cef16ec4c885be9e3b3c7473b89b70f1d57360fc81f51db1572e32980fd121557265a28195168d4eb64868b6d16f24eb2ae3cc490f32312aae2d14912aa4512ae1d03121ed57066828ca32af156fe25f9112ab7b13b427388c4ab77507468455b99f164552927c109249d56de82995aaab6b47fcad9d001216956c629a802d121156be6f78dfb245d56b6902920aab5740c476c8063036d56a61b2893f06cd569e9c8910912124e4ca3055a5970207b45c1543d96ae402c5af943cab4703048cf55a1921e11cc1589118ab3f204c8b3559da7222a5c9c98f5aa0d740c48354f63a7223d8aacdcb6116ea5502accd4b71881565e488880b0ade41e2acac7730eea3b5aac9ced52b2301c41ae558f922a21ec88f4f63a7263d8aac6c9131292459aa01d221050e500aac5c7790ef616daac4c655226d561e7cf80c9206d534e1cc94d2a3c30ddc3ff91e0ab0b130496b8fbf1219560e0399576ab033dbc5c58b9eaaff37dc76c557d8326139ca60557b9bca429aabcd3cf19e955de1ae897d06bd55a6ab488baaaeb4e3c9e75573845a4a560c393b8a7bf242410d89150192438c9df9139288237dc82393df1db153be8b88ddb22a155ae488856f2ad53dc606d919a9edf46f47b74f2ba37a47245bd8f2b171e47345d191d31ee23feca5b91d918824f5c62b91e718d653bc94a50b5a37a42d2ab8d1bd1ee1472e8de91caaadf46f47955201a37a4802854d1bd215155b648a84a70192451c4c19158aad7244446d9038aad326b4462556791924cdaab2c4c100de0d828f0d1e11db1558e13b9160aac30a1c86d8def084155367f183f1223e4194aa65169892645a2aafd4f91d7a3aac76d555d81ba10b26e6cdc71b9a0d72aadd3e50a7a3c926eac3671baa0d72aacc4b50986230a94bc8db0f4e22fa8eacc271886555c8e78c6b23aa31fc8ec8c9327ae329c8f39489252e4a52aabcc4326e95556064821b258201840d755538b321c7438c5551904251aa9b2cc7b192a477c9eb91e723de3f2c9b28ff3236e42bc68c8d09283a5224653921521da321a96acb8f21ca43bc96a4e8b9d161edc3da8ebeaa9f126425a83212a9b064c247554b894e06baaa4d06511ae06baaa3c43b087a3b62aa2c53d2a19550e59786ab166155068058b8aa81310f4a04553f892a45a2a9ecc4918963c149815531aa6244daa0bd417122154ee7758edaa81310eca045539a6b211aca9bcdef085554d60f281b4aa6752cc7c1d0bf0429505ea0b8f82a9af24443f494d6aa633c249ac552f9c8e392c31a86050c3a542aa96c827200d505606e9414aa5707a40f1891eaa5321f4a93c46b233954967849136aa4721dc4468872aa431ae435d8ed6aa3f312481f8c4aaa3b243c23b803b2231546ea5a844110dd5466784861d121611dc210551788ee243aa7dc47729f55456a6c88baaa27242c11581111f2d533ea67898f247946f65d694b3175547968f291bd2a222c928ded1bd167954465978b31163a258458d550f98c2536462f550d8b3e4952a85d21725553a66487827b06ce38747d14e819d023a6476b5509a0ca1224461550783120f749e4550592c606b2a81cdb92a0336dc89f54ff903a2452a7ec27922c153ee25b8f90a9f324548b589b3225153de48580fb1e4953d60b1815f123d53ce2b390ba9baf3b6481880631bae3774a2f9184a9e33c6c23b82871306108aa77cc7f1a32324c6848ca729125072a76c91306220ed4a6854eb96123db44848b3916764b9458d91aea9a3244c15094d0a9d3242c7a79028a9cf1cd42cc85d6a9cb42fc115917aa46f23e439a8599246d538e47c8f130e6a53862cc8718a9bf328c65290ed190e48127e6c7f31f99537648486970c16448aa6dc72f0bc2176aa6cc3251225535e3ab9330a10f392484354d58a7e4462807c53f201d534e1d0891ea9a30e6c8b3526f8e9e49ba8b7d3a522dd533e2b585dd0b7953361ed83dd28e1532e0da94c9927606daa63c16902e23e2a843d0c1210d53165c081f51705453e488914f12764542a61c4a522d153064a28214a38b2354a5e51c9a39247145c08b8316f22db44b58b6aa97f245446b90369b470c444894e878b723a1c2db4d9d9b3a368c79b8281076a0d72a5ec8bd135e2312a5dc0c11f8d3d7e54b93911eb14f3662487a1189536f648a9145227244446de90469e073c0c9e653d39e064f4a7b7cf6f1ebd3c3e7878b3ca3cb46f459f53cda79a47927aad3cd19f53d767ae92b91eaa30c2a5ccf5d185952de7ae8c2aa7a332e49e85471813e51c2a5ac479121d52ce112872d12114e3646a938ca8ff4184a3f547d9b4251f28b7ce4d22dd4aee72692baa05b3aa4816538ba71624529e1c599278552c61da8912a6370ab418b931aa91f202ca4754af8142)) (q (ReplayFast.packedGroup 6 0x20a47df96211e455b4679196cf9e9e4402813c40f2b0a41948a155c5921224540649145277e5714813841127d15b36484846327b5598e9b1966310e15b2e5d19570ad93063c9608f3724555986484821b032608547209660ad6f028479b96b6acc3243c23b83b52cc15b1e68895471a255b1608180ff2b2547861be91e0aa7f135c1d0953eaa2f545c48556c39e26418443753c5896a3b547bd93c4ad833754b5fcdc328855af659c9602ad7721ac4df8866ad734b64a124e29a0c23d3c43756759212245423180c9228a104c20891590946409c9ee908f2582571410d93b9277e5134b3a8e4127d237fc1d78e28ad6f027ca3896b5a73648aab59c0ff1ee1564e79b9592aceb423c79b92c12c1d571620b840f2b89471640e91c4a3e750147fc5679acf242d2b30c193096a0a1c484821b0642139c15093b92cc20d746ea81cf1b9a028479e947d23e602f411d9674ad6302f49e456af850e3cdc9899592a1d743ac598559186525642b56c06f03c151f67bd947d1da95aae6299606ad5346bc80656a79ba63784a07530b92260c849858912a88f511c489541f99363274b15837b06ea507ab52c6bf2c415a8e43689ab10e15a860d8894f03655a7e4849471017a59f2b4ed00d16c15a6e1409470ad332a5c9c991a0ad2f061c8715695a01a3daa838c3111f1641c2b49cc4918964f343ce8920ad2357bc5c5900d273a426a7f9cf4321ff43fc7f95203a8e24b14b3455b5ab6a480ab47cc29187956bead793e8a3c320148f0568d8ad6201481d568b87ce438ab44c3112b195a1e629960718f55a160dd81bd06b95a0e7cf94ed06820d0c93d81af1db638ae36e923c9c4f389c7159138ad0331241808c4aa6df4dbcb03561f91aa587ab3fc7592b1d3ac648480c924b644e4a26888510da202c29b8f4f1d621e22b3ec909043603e4a26567bac263baca12567996d624345418a972cda4e4c9ea900121de2d5ab3bcb2f1662426c7739618aceb530410a944d1bfe464a795cb091eca4794b028f6329d6580c5b295cf174655c4a5b8c4123824724ab791cd23a63fec64389091e564a649719629187a426c61391a12b0159ce6438b7925aa2e8cab894b716ea2e2c8e88c41173e315c7b79601184e475c61e9298abdf2d84af753dd9212086c9ee53dba7b62422af7cb6b287e2dd4af7507186ce0d8c13d9070ace32354463566f973e3dba9f4c3671baa4fa2b36ca83152e4e4c8d5536da912479ca0e8d091a3242bc9b64f39a7ca3ce2b35c187093a07a4871566985024582b33cdd51ee954fe111953ea35346a485a56659cbe40e2b31c8851c65598610d957cacbf242448a80c91b7951863ac88d5259957ce68895f31a25449e34b860b224d537e63e8c8f29be51846515097a12e3b52b2ec9150eb221ec4709036acb71dd47e45201a40242a49019659a1e2307a719ce331229595e8ff9202acab1fb48af560bac162452b29cf2320d959467df9326ac9f03048ab564d888e1104225844d08924d7c487564b9f924e9ab24c52d0bbe462ab23c22b121948de3609236ac8b1b0cb21c61d226d3a8e484853311063a8ab20c9090c7621f4a6e55c5ab8a2452b1fc229042e0852b1ed05b231558ee3ac9078ac6f1afcb1b563992121a6c296905eac4b2c6cb12890aaaa3192c30e9550ac6f15fca795187858e461ab12d0e72c4958d67c0856b207558ce85b936ca4e315bc938563190161d643c4562f81424b02b16c18727113a669f28e98ac574b8c76c962999360ddc64e5627832e583ab12d00d26ba4e429b7cc35121e30a461e936ea22f205c88b56239dce487aa02cc9b193a4b8ca02902eac43159c993561f8eb240e2b0ed4b30429586ea6b9416a6a715ac9a956198d421a9476d5507817a541ab0bc7512661585626384b7118957d6a59871f2be9584e5c095cd17054eae82d93ab0a7658464ce85daac1f02f48ab4e6b9cd639d48c1560d9dce3b6ab05c0c92ba1582640593b49d233a447db51b39dc651c2a2cd4590b7a14dc88850ab8d721aec9da4f498432089c10a52b9843208a410a4f1f8d664c9a8ded20b237a51868018c70a12f3dec84b51b7a36e3fca8ead15728e1574683288d522b1569e8b08dcd1da95726ae495a6aa1f543cae891d4a6cb57449b25391ab924e44a3051bdaa1e4e44ae491bd1e3e4ae47a490ab236632ca795d50f2ba23caa94cd50f2ba24a6287cd50f2ba243e29bed5c927224df29ecd5d127b1480ea879202a16357249c891bd2161469e9c895c9234d475ea8791d69ff7543c7fd4f01a7223c028d6d50f272257248de91aca4034e44ae49200a3574e44ae491aaa34b4e44ae491a4a363543cae49391237a46c2873d39121cd46a69c895c923514f569c895c927a93d4e9c895c91ea53d6e9c88f5a9eb34e447ac500dab9240328d0d5c9272246828e1d5c9238546feae491bf16a62da2904d50f2b924e448de92089f9757447e54ff3aba23fcab03d50f18d15816ae48b50ac0757245a75601aa1e31aaaffc91329a6247c1d79166a47f451491f8dbcabfb419424c88bca47f104c91f5271901649c2a74c90b0e6e14f4a7452918dee4a42afdc0bf22ad38ce064849922b138a68a28e2922b238cc8a250a9ab92543c9c88c3521514db6ae891b926d957e6416932cabef402c5b555f59212030ca268df7036957ceaa38ee7269d) (q (ReplayFast.packedGroup 6 0xd9a9e5c8f510fe1ca49e55675a0b6420c2de5667850e599ab30c53b0bb53cae832915ea29324548a489512285518e27684e711b622f27a2d2391dad5616774953cadb74cdc73b56d5a1de2db27bdcf7b21695b8692d913f1f3e40dab42d67724013cfe9e7962b194543a65418b0912122a5c9c99390a14342849e75541aa8224329d4cb8117064ea40f781ed21d13d7e7aa8d08ad8b02744894f7bad2a4002a33c1a3034242f4a338f7aab932a0c58495c920193dee7bd9668a47f416c7f7565f961224244858b1d25ca5aa2ab9ce6d22b95b66b6c82112ae55b66b6c890d030e55cca8b891512125b644868f71019252d447c965f220220b448984c1043648fc442886b01425b12816d5032011553e273954eacbf597cab956d7987a5aaab2fc64f121611dc4875573aae6597cb6c8909122603fc08196d71e6e027ca38922b258a243ab62c4c1288e243c1da96aeadaf040ca5a96d70836106441680ff02063cdc4868187043613044db9447121e119c23a83b5268a202cb62958d07960cd47118207122a3ea4938961f245e3e7c72f952b1c7606bab6bcfd710f6245404f9248acbf2424b6c9573122624340c3821b098252d49dc90bf0456597c48584c1105a440447b88f5013e0284924891510f61d6446a8fd71f52563c4879447076a5b5caca8ee11d263cdc8ba93452b1a40b419a9330acbf5ac405094711e6e0a14915944707223f5c6ea888510f6597aab9d6d9121a061c484821b2b96244c9dc822b1216194432595731386217c42a809f01423d7c48689090436244c050809f030e4ee420c9249122a3ea43ac88d52b1e4b2c4878f9f09820ed479f8311293e0ce419b968503713d7eb5894711e6e48ac962890eaae75b644868b971212572c10d89132ae63d7ca759603030e4ee411396e11c822a5cb6a8909043624540648e27121a061c7b88fd319e213048058b091a42252404d809f014251c454192491e6e0a1484793932db656147a2922b183e4e44a318d4b07224b145b08cb11df230cc6388d011e555b56b6c890d1212572c10d8913030e4ee4115890b0c961304a5a8759103a23549b19595121e5b5e405856720721f1c4bf949eadb35b6423b890eadb35b6448594b511f25b5cb6a9100adaf5b64327890b08ee243ab6dc915019211842519158ab0b245424e842f22855a8eaf7900b1715545e47c94b5103a44043279516a0c34184b5156d992125b6408180ff2b0a5b6aa87d4b72a1d5b6e4898f37013e51c491592c5121d5616a5a89092db2572c08180ff01f2561448a9249013e244aac2c87b0eb2207446a8fd722021dcc3ba9447122623dc47a890f2b0a3efc79b8287076a5b6cad3809f2492563a8fecc9b193a0dd41bd891eadb3243cb6c89130142027c484821b23fa5b5cb6c9661122a2424064891308ee242c0508287076a4eccb3a89130ee6511c7df90272d0559d6b3a8cf104362e5c10291c1110a4514ae284132c1e3cda8e0c2051962244c04d809d08ee242cb6a93b308ea307c5848f6523ca58147af94eb2c062d945418909152e4e4c9c88b612b9e2e8cab894b723824724ab791cd1016553c6a580c91fa6086c64394b51a423f5c6fe8e4d1dc61d3496394711d221e2475895d52d6231c429b95ef22222e7c68084611ede507ca874dfd9f7e58847a75661921e5984b6b96d912262354050809f10f6242410d94b5050e11dc1da890b276637f43b994471f7e5614b414dfd9fae47f423b890b08ea242410d887b0eb2235440e95871c4e202c04e82051d22587ca30956b1cbe159c0d790f71e9e0fcc0df8dfd24724efc89c91931d6e37dc8fd51fda3fa4ee28fdd61923f608f2748c205076a11d414389090436389ca76931b0f1251c429b960f24b6444420f8dff08c23be2b41d6212b2a3b8479b95a6acc3243cb6b96d912262354965881d0eb2563c43d8fa92cc2471448495870136166c40580a1013e027410d94b5050e11dc48593b30e725a0c48593b311ea23dc3b9885f1f7e5614b6d56839fae192c79f91fd076a2354a7683111ce61e4476096831db6459c2ba856b266a4b143e3867d2d623a428fec18f258a5b2279fc80b0eb2587cab585671e7e3b5c30a923923fa1d6446a93311d863d02b30d6d72db2244c46a880b0eb221ec25a8193286e553c19096612c3e4cc496585671d165654a238ee1245651c2b6cd6d712265b6448a83cb079a51c277cc3111e160d9ab6cc87b12121d64416821b2dba2354ac396d91a963be41da890e9df3243c04d8a831612242404e9393152e4e447af94eb2c062d84a5a882d10f621b404f80a124923ea474a88d50eb2563c9658cef101634042038d11082e106423b890b0ca23be4188961f266249c42b38ec31e7e3b5c30a923923fa3d0277ccb9716123d948f291c12c0a2d948e4956f2b9e2e8cab88f5d19621d6443d8d2106ba0d9c77c88d50eb20cd499894612dbe3afa77cd16705423be416e8c1f24f61e449dc8c3518923b040e794252ce55b8658e814f163559ce5b59672adbf0b6416b9110adbb0f841ef9470adb3105c20c94b5121e11dcb6c96dd07960f34a3856dd8eb220b446a91c510be23d447b958f0ee61dd47df88d50eb25b6e485890f076a511c05087392c425654770861d1e6e45d41b3958d205a0cd499856d987c20f7ca3856d79292244ab6ad3b32da7) (ReplayFast.packedGroup 6 0x51dc10d88eb110a52d4a0b81950d8a1b0caca8fd71ee6194c7a788a11dc64b1c3a6875f0e7251c4b488e731db61604b07861b082645e48a48701094e599487b5417921255b4485971312262434b2693ab122a118c60f8b9716d62c247b291e528ee2d5c5b18b7916362c94a0b8a831ec646bcb0192d52d9652dc5af8b752d4659bc6139557237e47247b08c43239e58040648cf10436352c4758d21196243b49579065229210cc209890f186a30f49ec890f0322063c96280a12d914f66a20953d2d5642d48ed93d727b25074a448ca7192a31ec6388da12636594498d9470a82f026c48953ab921a51dc10d88eb296a20748e288d52a2e1d64276933f032a1b1436195952102194c7a794c11dc64aec3af880b0e72166ca3896912c1e1604784917927560fcc23190e324f61c0476d556daada3ff448697132ada244cb26890b121238cc48a83cb079a51c27fecf5d1ff95c56b8a94169c67086c41694b5238a2354a8b875909da4cfc0ca86c50d86565484086531e9e530495d875f1016027c05087390b365a4492493aba5964eac76d556d921255b47ae8e32aadb2424b89960b2ada5c4c484960b1226593448688eb267e1b0440e95bd1212086c36186c5032a52d44859595101621ec3ac90812b0e5a443298f4f1c4e53049dc93bf22723b8c95d8e411bfe51c43af919327da47eaab6d56d1016243499f890b27663efc963874d0fa63a22b6bc90f186a43c4b6b5081ab2a4202a01c2ad28055c563a993309ee721c47eb86511e45582e46a960aa073159c46a8759101640e4188875911aa42142b38eff2c3e3dcc3e35713ac9a5b62b88c4590192129c202570fa42e52f2b86d4251dca584aab5c80b2ad53dce1b9918e9fef15d47fb4fcb9f963dcab85d2e324155c260cf8f70aa1f468c60f950eae0f39a43c75705831a50dab6ad1a32daa469a75fc2890fa60d9ab2ac56d2ca94b369668ebf1d115c0e04e8912ae03394c9d553d199464f42b7fd05b1ced5bf61159294adf71c6c2dd5627a97231026fecca527a15616ac2951ea12f411484b52ab9dfe55da928d25125555556080960eab932dac4868b5716362c245418f63235e572448556918ad61fb43e355078202541a979c21b035d5726ae48f6b25e55be661a890f1852581c61e8c1f21e25aaa7abceff06c93d76b268f5c9ed33da47ab4e639cc6460aac8c4b92b2159862b390389ebb545c7ae543fa87e59ba735c90b1cd659827aec9091eba2434489890f12ea028404f92211b325be2b7ad33b1f013d760c989091eba5b64a5a96f512261604405875910f6086cb4895550f1214dc29480a1013e488445688b311aa3f5cac395cb227e3ac485f813b121637f4771962728e15be604f96b928e24b148b05555a88e243c050809f2442500ca388ee12b2a159c726569192125b64b7a89130b02028404f92212d22242c39c890f0542500ca3894491166589a979d5b325e64e74aaa8aad1556427c0558eeb2c255bde7ac91aea1ff315cb0256b9865651c2b48d2452d6d5a8eb5196911716403477596b8a00b33dc6828d1b215e40147b490ff1ead589e6cc96271e123e529c3c0f9270d5bd67ae94b51226202c40e936322021dd43b9890f08ee242c7a785672c3e0c6424d96dd28d237f448656f390421af430086192b115bc635795529e872db47b550ffa1fe3d0c68a8d171fa65bbe677920caddb307cb0356e99636242c58489092d56581cae396812dd15bae5ab8b5f1ece5a8a8ffcc95194d581e8599607186a47fab74d677234a56ca8ebcb57234a56ccafb93d4ac6f1674b1b4f5d89ce244aaaacb09121256cc9ea92cf21d743ac59755c1ab8234526ccc0ff2d61502668894091a255866597961916615946a24960eac4f589ca38540386564c4a6cdcd9f1b36500a726ce4d1c8a5942a74ce491c8a53a26d0cda11b3255528b7ce491c9e45ba91bc71f246d4fd69fa8912aa5f393c361952ea9770f340c794baa397472c7ae556faade3d728e6d1cb23993d86ab791cc9f973f2c7b04f699f963da2b00d60123ad42d6b008c80ac0b580463f4f0f9e1e58128f2d1e52c0955c65d29570ac072cecb01564b91f2592a855c9ad21554a9ea9092a6ad630624b58561fac3e2442893d12712115186a308910aa9f0f24aa755458c9a5512843ce45210d3a061b884c106220ed4037828706d148c69188910a577392495d53af832a4eba78ec3c701f61164996553f88ca54faaa8c6b12aa13c7e2b28f1ea4e349c4488516ba2d62452738ce711e39546e442951aa6370f2c98d53a3a746242a963c7ab258d489e1899226a3834704af754dfa9be4e3a6fdcde11bf5566eacd95ee9ccb39947405001a00242d2b73d39b183d5b967cf8f40a81b24342c0940cadc709d48b0511d901e44729ead3d5216959ce6208c56adbf018c8c2536da7ae329c9b64e8ba14e374c8975187858a461a7b7cb8b234547068e0959aa75739549d551a7a34e3dba7a0c91510f61d6481b4eb78f1e26dc3c3529584364a52758c21b03260852748c57722c9584682d961120b94b4e24c92d2ab8b40347b35001a356402c80056bb91ea23444625061a0c25aeaa75d4eb2c05581e62a9606a0c321ec32a86572b2a41828a2cc272dad4706b6a8b8aad5f130414383b52d5e0ab4ac95683ada652f2813c90b163a4b9485456c1ad82))))) (q (q (q (ReplayFast.packedGroup 6 0x5634409839b121e1dd44898d2126ae14a4a6693b3121611b4b9988850f123f8c0888e4721061604a45947101b25efc9d98d210eea3b7427490bf0e6a4e8c84390c912115efebdf93e51cc2556c6ff914b046a08149218f9f02363c849c189090d4e38babdfd4711a4253349d9890b0eea391c8418edd09d249548438f13121243241029244a7474f9485f93a328e15ca648783b51225384e12e948aa01f235c91d50c9a5824322717ce2f1222244c15884e9219614a4807905b29da3ae2807c9130bae16f42dc8ff11cbe52ccac694d5201e0e747098dc3123e5ca424f81b29f2b42fc1158f94af7b15a48b257bbaa5606d2bdcd0d51b723c92a75c06306e2454a794c90f08ee00ec794951cabd72074af552f1a5e253aaa77d4ef2d7e4542835d06b12195edea4a89c127315ed630788d722515ece485890d08ee037479280372e4240c47bcceff1ef146661419198af63243c1da8f349f5723e49d35431a8623eac88f57af84fa53eabd6cc9523be4f5c8f391ef1f9646dc8578d191a125074a449003194d5eae832849b11855ea60c3821b20a55e9e7288e53207d5e968c585bf0b72397c4099170af47027448957a1830e042c0609222af3f21ec833579dad7a4424a7556a99636242c4848b0722125aa2a9bd53708415e6e2718912a60f3e5c86a8db9260d5e66487846b050644628e0d1c12dd55e5ebb8966eaf2b32949e7515984c24562bc9d4b30e3e018492793beaf230bf4a9552f39f3e4bcaa0dc60f297d37666ec941aaf1f057406890d4af1b242c07d84732eb55e2e7849250a0972454064904aaf13050409f91189e5325e489652a5a54a1e547945787a966087c2db57859bb6373c1b15743921603e4ba1541b92223784a0d9780a5e346ec4858b1d164a4bc2bc1cb5f275a2dec96a57819bc237648aa577f8d3e05ac485577da7ca3cd2bbdc4c106d15de6442888322715dde7238e40aeeb0ed41438dd4acff59fc48a5773a88e5772a7fd3e9208e53fcaac57719ec646ec59296bd16c246848e0900caedf0a141ed9414aedb22147d4576b8a66222c338543392164354a19921eaed321f4434569190165a42bb3c913293e0ed4188833522cd5b568d296d4a7ab2db49ea55a3a20e568ab97cf0921a94bde2b990baa1372cbc598909b1212442448592f72e5d5d9648494b301924442bb1c6c111755d867cf8f9caebf43044395133a266244abaec17320bd5d6e0b08037202d3bd639088cf1de957de924901ea5df118497751a786325452806cf6323762c94b5e91af201a5bac5ab91a5234e57dc8d1575988be4d82babc45926c15bbe6808cf71a0a346c8dc8f69236e42dc97c96ef1a2d45ce2989172a54b4a943cb8f28aeab202c29985b4aea70ed401b80391e6e4fa28a1c0c70866450aba6c8d52e9940ce92996812065433648680dd21995c9e3ce9726aea31cdc92e574f8a66417aba6d21711794c0e1859302ae9722f4462819529595d267e488bcaadb0c7cab6568185e65a02ba3c88922395d1613e8422ae8753d486a5741a0620c0ca954f0581ae056ab40c27b22355be6b5596f92d023c14b0995b2ae7f4b9cb1a937ea8cb202ca32573d8b0224326ffc0d9274637fc8a5563d8e3e58f2b9dd03103615ce626082872ab9568e76a90572b455c3e46a970ea9c31c7ca705737922a222c30288271f5152563609494ae670444b995735ae363b5401c8f96ae6713a4228572f82d63b6270dce1b2e5d5cc621c8437123d5cbe7088422a6db309caab8c432c0a473c649960123be4db2b96c4bd046e4632b95ced91eea00dc17852f99a023f4c97c571b822a5c6ab94c1f703e63b62978d2f126d25af2ab0c4b52ac15c9e3d08920a8bb517468851f5a3ea0eb2b92d6a51dad5c8e7508eab22f15c869f2803b0ba15c7e48684b701ba429a9ddc90d096e4eeab8ece111c2e4102978cf6d2d7a4bc4b014d9b896a366a819d033006e0be4a14571b821a3b52b8cc533110656543c45717903a5042733ce671d2a4e928fdcb8b2ae1464e380953b2b995ad6b5a8ed49ba337448c753aba75611dc4874e418c321804a8554e38f5a538a713c52f0bbe16e2a0bcf63282d59462c0917aad9352cc2dc53d9916a22c443355979372565ab51cc572c0159965418a972cda4e4c8ded5b321de475a8d6d1ad23793dce8eb91ab21de56caa26c15d2899505e7b696bcac6f13a44894e338eb21e228eac7ab1f7d5c4e3ac8792aadb0ab4b345663a59e4b6e9ce90eaa40754f4773951ea7574eac901890d0f563efc9d9890a9ffb3b84a38520392164eaca5a9203122a3ff44168985082e1eb43d58f4f12261e9c48691012102229c770861d121e51c439c92db1b393ff6901891527561eac3d694b5121659347a78ffca407244c90183cb079a51c2901d3ab12261eaca6c87ad1216027c9d98ed71dc2480c4874ffd903a244ca6c87ad10f642047eb8ee1121e511cb349470a757242448694b52c9a4eac7fe9663121255b49d58f5d122a25447fe89132e26242c486809f01421ce448790c728063c2485e944923a9598e36286c3116e22ccaca9662a7575c4c489964d2756243448589091c6624541e583cd28e14eaeb89890d11d655b4442964d296a242c9d586c10c9e23e4b1b88bb10d61dd479153ab9226252440589092ada242cb898913121a59349d5891508c6) (ReplayFast.packedGroup 6 0x594489822b2e66442c38f86710c1624541e89470a5675bbc3d887af2c5a3c4c4898d21121e3eec7e485fd25663a74bab89150e3e5daa7f2c909110614cc7f256efa382242444187b10f5e58b4690890f12260ac43d3891129b213a49ab871f0a663f94b778f9d121234841588ee10c0a51c4a548914addf5f241da959eac5b3484b94890d0f621ebcb168ed72b2a5bbc484908727ca544ab77cd2112265ca4485890d02225bf2b16d4d90f4e2444489890f12165ca448687b10f5e58b27c6d7cb1216430429987271f1a19c4784816521a95f2e48490c111065f2ab16cee11a42044427482b12dfa58b4484947129664304441853322421814a548914a3db4f947cb5519873a0e5ca7a514984d245229d1cfe322e1541606484a72a0a574aa09c1e728255c461e38ed9208e09a4b88577faf3612dcb82514da9fa375a8e0d1c1229a242c690845f12260aa47204f17993a4b8c78b4e13922613741dc9166a29b5ca448691c1121608acb9491c1121a1e9ca6c914d122624441cd914f121634841548187121e11cc70951ab8bbe1762709d253076a0d541b683712e5545368a6890910fa1ebc3d890c11c263b5c8e0890b1226348415487a712220e6cb94890d29b2099412e8527121e11cc8d59729121a1e9c488825d0f5e1ec47098ed71dba453448490c10a4e4f9c82b91c112163484487847304ca21f4489822b0e3e3e6482f8f9f28e2044410180d72f724354bbf95aaa35713a4a388111045651bc865962d01ae5ee486a94b320be5dfc0ba8ed927f25202ac4d09b2401384e3d3891112263484a6c8ee128e20974154839b2b1a0d448a751c1a3823b844898d210f4e2444a6c94711c26243a8e0c7af0f624ecc76b538389d253349af514da9b2244c69082a90f4e244448a839b2b1a129c488891504d60e6c1a89150a1cb1adc46b88c2a60b4efc9824f959c3a453a720c11109d25334996572f8562243abe4ced72b2a420c2948eb920b616e28acc0371f11590e7848426a7cf242439393e6af97180c9c057c1a7ca4952b94d7292f825f2c85f890b1f761ec479187af1f7e3d3cb218f9f0c3a1e9c48890c712ce06fc8ac97c9094e07f40da57c9922a54bc484821b299545667dd890b0c3a1ec479187af1f7e244c69095511f1a2454484890f2eaf0f1c27482b12ead5f2ebe0890b2e523eec3d88f230f5e3efc7a796431f3e187477089130f4e24444de94d92f96027ca388739121e160486394a90de62454a3f952f1212456494a818703d6086cbe451599a42111408293b1089e2424a978915094e4562be5d7291f763b8448994391a415f06b948fbb1dc2244c69094391a4204443d897291e463eec3d78fbf122613a43d38911137a5364be08f4f0c3a590c7cf97cb12263b84a978915121e52a4a3857cb92123c7448a947f2f955f063d3891129b2244c69093572e523eec77087b11e461ebc7df8cb118e626f4051809d299a51c4be08913076a243abe0d58d10260e6cbe0809d0b023b84a388d21299a028c088846d1e463efcb978d2109d23c7448a94fd08da5ccc44281111e463efc30c8e410c023e5478990e50242059408d921f042a453472b8e530dee1c04aaf906528254396088846d26ee45f4755912b1fc6522c487572fae5e34842748f1d0736307c40994fd08da5ccc442812102c2046c90f8ee721ca4e0c03195cd035a0ceca45890ea1cb34842c0811121ca3a4c8be86f30e6a5bf2872c58129ca2e0c5418f63237647949788b65152e2c749c995e316c22dec87291bf2392473490f8ee72a3e4b94690846d2e6604945849699238255c4a5b91d11ff64b8c2748f1d19de221408895891e123c9468093e52356057408d816102421b94b08890f27460a0ca8c81cb2b5546ae5b5917b23561cd48d18b97184e5994aab96072c0a31ec8ed8c9527ae329ca44941d1a1247b4b7790c91bfd5bbe5cb951f1a4213a45ab8eb12152352c9038ca3279e5bbc9058c3523615626a728d21022245f4ac49294ae5f4ddcb978d2109d23c741cd8813299a3b84a3894fd08da5ccc442809d014638bc773938304363484088846d1dce018c0fc890f29160a0c7f1833b223606b40d9903f1f3e08143c890d510ca5492717cd212f324f944878037022211b476c90a5217e07f47ca96111c5e3a4c8644e2f921e5e64a45803706760cf47178ed8ae5f5394b9757c192124304be389090a6653f4690846d2e6622142c081112f8244dc7848e930dc251544428d2102225f0c09c9798a8ab452c9f29611121e3fb4a2a5137a00e489c48a57c1921253f4690811108da5394be097c322fa44dc7c690072a263e7c48a8db9030e40c4253826122865f149e057cb8436160439c8f95218e1bcc94a818703d65f2647c97ab03695f1e30c92b2af8b018c0d857c3921214cc690846d1e123a4cbdc8f210d5605ac76c8ee71db63fb44879455a9525154a4557c1a6ee5cbeb97917c9c5f573406181aca707245430388d72676557a6ffd33b1db5504e03181aca29b45f48a681cb038e214ca0954fd84b253f2864c8851a424e8c86490c11211556e4c8878caa03487c76c95011f1143269c093a39e3a24543aa94bea7f3244424f838527f15ca6489809d2e515d760b0975caa1b1dd4789950caf7f4d9c3c5572992263484b9482b1121d5ca648987a712221ec4a6c87af2e52)) (q (ReplayFast.packedGroup 6 0x1e9c40e9670a293245476c90472291437e78480dd21c14ace48495cb0c9e496c912890aa243202c299888b2e25492e484924b224144a62609592a4e71374939555baab61e42939c3b722255ec61439210a65b03ec996572fae5e5ec29c8c90d1b5a36940c39072ac4b3d8cb12537da6fa4e444845079a0f22034ac652cfa0164b3c48657718b3215ac40585dd0a661c7c2e052639dae14f49314f0f9e1e2cbc8f28f6516122c1c4af8b30a653244440683a8a06740cc48750398f5a40e2a71c6c129c55b56b6a900cae2b24444059714ae6b5cd448556b59e6e5ad2956d2ad26514af60c692bcaeff0f64bbf538385624e0abe3ce4b2f8d3d4e7a99770abeb1c74afa57979ea65e5a940d28112115be6b7c890eae7f5cfc48853c38d6e4f0abe5ce4f2f955436722950ca9d753ac48857b5af6a2452bb6c4592ed95d6ebad890aaee70ac4bb957658e3e5d9277ac8111de95ce623b9738ad035a044874e138b325d42b2ad655122155aeab58910ade31cd4b7852f1918626f445e544ba89624328ccc29f23315d1e3959746a3271c148c953cb91a64f2aa01c3df28053c5e78b8c9aaf3b5e7497852f3833a3d228f6cda91b4a426a777cdaf1b56426a845c63b2115445e48580f926ed54b6488826506da453ab7dc5e12df551662dd94b328b13e46a5a84c11f214c167c595a8a28345049829138aaf70ab415992c3055a4b14a248f709e17220c31d8fd69e5b2074bcf4db59c1e36d47964dbba23636ec88c52f78ac64bdaadfd5bf1e1537a66f4957aaaa73bfc8664ead9dd2406a7cccf99121d559e46795669e1b182c7904f99acce0a1c88d56a9a2323c947068de528e15896b1296a8ae533dd47d1557fa1aa5ee4abf5261a4c23c6a7d1c90f1f4624dc88d562d84ae558a8a3d1472c5a244c3d3891129b234849d98fbb1dc2243ca3882612915451e8a387af0f6258b47a789152e5224244418533224e244c4de809d2766028c7dd8ee10c0a51c47908f991e1a3ab43959553114a2324a9686730cee19d488b8eef2c21554eb948909122a181440e87a712225364690930f2aa53bbe49087f1102a3bbaaa9d48b121d451e3d787b12c5a3d3c48a97291212220c2999127103a244c457889f013a4ecc0518fbb0c0a54b475e8f210ce619d4b0853c391f24f0ab94c9131a42243c15887af0f6258b47a79729121a1e9c48894d927663eec7918ee109d204140c3821b2196451c3d7962d2f464ecc3d389112e5224347e488f90f623d3c39b9553137a3c8cbd5859929b2244c690890f056213a4865821b030e04147dd8ee128e2412c43d846b299a52a4141948b27063f8c22e84552dde47b448982b11f3e4bcc0da833d1c2654aa8f6d50b2256185c42883b523da58428a3d2951e9208bca38904b299a4e0c141948b08ba1154821952b093e12bc7c6930f114a54c27c6cf9f0c0e06d2bc7cdbf227d412e48a84a7122a098482551eda7ca5e62a39cf23103a3b74a398914ac6734546a59632addf10ac4ad8426ac5b5ca448687b10f5e3484485962d2dde03ec8f68d21122613a4b16978f137a3484485890f12260ac4b7794d92e5224343d887af1e263e348a38fbb24e63c7448a51ed9e46242c690950d045647b2939cee10d6e23e44898d210562242c43d88d728d6181c461979b24e63c249f2890b01f611cc89490371d7a3a847f192b312260ac486f913305c60f8c8b052b38b321c7482d822b1cee43542b481651db614bc713877f22b949ce1e79272a28f4f94a864f8d9a42242cb7780fb2e5224341158f96a383441c939578fae522434485822b2c5a5ca448596ef121a348407d87b10f5e5e3c7e4950d27ca3e5abc7d6ef2e5224344858d21121e11cc07d978f2c5a470447c891305621e9c48889bd04365eac7c691470f4e5ca448596ef121a244c69089111f1a26f4b1688f92f561ec43d78f130436243c23980fb2f1e5e34a6c92b30f4e24444de962d11f25eacb77821b2e5224344858d21121e11cc07d978f23823e7ca099501202e4d5c06e94f6a5674accad193e52a1a3eeca858ee11e12435482b81871bad568e690890b08e60374a7b5147922a032422c95052826540480b9139067a412c8a395a3087e387c70a80392a320ee417854c388ba530a82bcd2120ae0964a455057a0ae3b54030904f2a3212fc8c6501780c2062c0d74f8d8f4e24444de962d2dde5ca4486890b1a42243c23980fb2f1e5e34a6c8f8d00c6018476c9357202d3e3648888f92f56086c4858d2101f65e3c8b891531c32061c6eb50179216348406e94f6a6af58b4690890f12161e9c48887b129b21ebc9f280392a1a3eec7708ed504b2522a959c90b08e63b7401c950b1e1253da8e0d1c11f763b843d7962d1f924acc4418d21121e5ca448696ef2f1a242c07d88f908e6244c3d389110f6226f4a6c822b26ae5e3c2d1820f040651c438f8533202e180c7c65017af56375c775825920b65e928e0d2b32382220c690890f2e522434b77978d121603ec3d887af2c5a3c4c239891305621e9c48894d91c8e3b743ba852b0b423d349f2901702ca048c092811d02ba08ac9ab97332216083c04f94710e3e441c7048e0d0ce25f2448a8fdd1026183c7ca95aaa567220c690890f2e522434b77890b0f621ebcb168f1308e6244c15892b30eea14ac2d08f4d27ca242c07d9017024a) (ReplayFast.packedGroup 6 0x37dc9e05473a9d22444107890b28e6244cbaed75d28e151ce05f8fc6a25f53a44888211041e44bc489975d28e251ccbb894f30986084410794e912225d74a3895fb017e4f0c25390e31bda53a44888311076a08441018dc5268a24347c592372a0553cea5d890aaee30844107912f122653a4488975d28e257ec78480bf076a177c101977112161cdc9e184a721c6371448692370d82540c8c9917eaee3083ca7489112eba51c405f8fc69fb33c247ec5473817e57ec9fd8f0901b63f6648686c128195d76130956caf430ed49fa54af92220c4492c4dc58422083c98d930728e144be4849237121a1c7c47c94e91222084410785a31f3a3f942998f9f20b63bac897864511f253a44888211041e082410186b70d921b1caa59595094e3714a5781b5122640c4bd095950422083c2d192631dc64f24a3857a192165e8401b975d28e23ddc7ec8ee328e64a72897d3a71216488c489947104c255b2aa9c25b2dc53a462ee87ed1d2153a6a74954f1225462e911890ca9d3244ca748909246e24348c58211041e4c1ca388ee327663fd28c5d5f1122653a44849237121a1c7c2d196490c8a23e4108820f0412242c8c580dd2f4251c47718fc92aa620ac83684c3225e079c7f288832ee23b6c775957f08da4672aa9d3a51dae554ca79518babe253a448492370b4608441078209121e242438f8527231619147f2877524aa58f42e385c91dd65ecaa74c913013e0284108820f0b46080c064880b29d2489c47c94e90d82574440580c90426084410785a30406193c9e193b31f561c6c39093992eca1eac3b988290e9a4ab4a91906d2bfa4e5c7e081af121e3b1472f976720f55d969d994e92eca3b849d29724aecb57c4489809d29d257449d98c1f15063d8c8dd91e5152e4e4c780979d16ca48dc8748b612b9e4f0cb759571296e46fc8e491cd11f21b0404f80a11962084c108820f0b46080ca38976508b23cdc91583e92c164e944dd87ad10565b44aac9022ac1723e4b5296d32da24e5c81157658d823eac47c9237183e0324bb293bf213a00c48f8960b019248dc9df913927862d5c7038e0304b60984b099683206243dc8718f3b20ca376cba49564ad072dac7b591a3184e5a0c9e180c91a964b8ca20906507ee5d246788c8721f24d7c48756839db23cec6fb90f6ac17582cb4194d92455489e4858fc728e2489c32b877524aa243c9f2828308ee0ed488c52279dc623e436092371e6e48ac142922704b650f49d294e3137620ac38e95592bee0fa41f683f128a950f647c86c1246e5a0c90d96d322c641949cb94412bee0fa48a0539991f21e9cb699398a9d3574460f95f1019223e45418f632376244c04e8a9727263c04bce80a1196208441078209040624345b694e90c9e4f0c9d98b57287a402c7b894711e6e3b8c7fa8fc921d23dac8d19495274a20ac48682852456096c83993bf07d2546cb7754959ec646ec780979d23ca2d949d68b6d121a50f4ab894b7184e555c8df91c9239a310c8e796011612402c5ab80c911f2352c90d8cf11a023f4c9139391245631c412d960520e6426c9df8459292a348458d975126c953a6485890d221a243aba8d1a92c0d43e669090f918e24c6c48757c38a525262ab1c25b2ac55256260922b07d24aa2ae8c203041e084448980a1013e5744a4a97c32ea2032447c8ee12bf63f1c784890f076a53a448788f9296a215cbd8890d27da0a1c36094bd22365564a6c9666a9d353a49d296831ee22432ba8d08f28e1574623180c920ca235446d95d12882099c12f91411daa48dcafd80db1219525623180c91226027c0508211041e080ca4a906511aa236cae8944104ce097c8a08ed5246e57ec06d890ca92b1e9c06488f9122608441079495121a4f248479470af87118c06488f91226084410785a304065f0c489809f01420844107890f0d8224344899751260e3cdaba8d513260e3b52be1c90f2f863b847e3890b2ea24f0c88895b1276e4e9490d96b127be44dc48657498f4e23e47e497491e4615f4a7957c381423cdca899470af1f08442d193e328b21c3c22c8868aa07540c7d28dc32f1d5156a209140a26f5b4cafe55258ade4f8a983c0c12791578e58e890b15064e4caf1514987b24522b11c52f0a6e3b6cb1196e0a7fb4ff448a571b896a577abb7c90b01ba11b4bb7806f2e364c1a717c4c1278d4db64888c7320064db28d8d0472a8e563a6ffced9204209fc48a842b11aa2074aa3967ea19311ac1ec90daaa27097cb344f87896a3e1a74ed7851e7541f648a880b0eb21e9c46a8ea72efe586a7f6cea90f0e3fb483e4f9592263f7604d80a324d53e9e06c8fa6af930b3c720510baeaa026c4895755a4d61c9c2b7899f2ea94c86484853326413ee648590d5126e3ee2b06d2e92c1a426aa2bc6c128ad42f685e848ea433207490c518da0363b9478b504faafe034c76c514988be4522a8cc7550f0d4526151935eab734fbcadc574d8f565d3290cc8d725e1441e15d82b9220e48627d6cfad2291441e06c91069c2b0aa4b99541b9116506a883ced5220e57ea82bc3212a29547648783bf050e5472ad1c9150c1e21f475e54f78e2e1c549785357a0ca2354980831912215cf685f822b2e7a174298ec5692639405e488831129d5506ea0d8914aa034f3c8018ca2adbf01bcb6f5413903a4262899c8eb2ce3))) (q (q (ReplayFast.packedGroup 6 0x47248e5890b0c9e352c39b93a724ba22ec90d92f10e361c8458488e7122231cc9ba8a97272630a48d491011662223433d8e12a6eb239c4718d212e0232c46808c351882473c9ba8ffb2c0a30f4b4991012d56223463d8faf2f5a205493a937eaec353b44874e13aace49f2993c90f186a54f48e95673921e30d4a9e9672a28b307c9019144af1f178c40a85d69c0b1adc7024dbda7ca52d43448f24a4c7447c4d1912a9c0b3f6448988f9013e028448a9221243157f6972900ca5f739dc38585d49fb33f641e583cd28e2244a9dfc0c9277d37a66f49470aa6b031ca9a5071876a41c274ec5331f795ca648782a12e5147c626194399f16578683689109d73130ca84522faafe48ba6d9c64529c1383e7078db31da93e6e4058f9aa8b315a473b54e99116183c9c04fd991f2244c7ec8913013653a41c88393013e36cca238211041e08242d1820328b2244475c870d0e3e1c7448480c92a9e5784a1c888510f64efc8888537213a00c48f88e9d10524bea74ed06d09863a7487b81af2bfa1eb43d58e051dc23f1c9314e058722027c6d98211040651c49e38e051ba636f2a1cc09b041e1c7c48480c90e421c6c386870f101653a41c8809f1b66511c10485a3287214a42d685b12f1e20ac79193a5210a4c9c70954398406083c10894e9013e026caf0954f10160e446d994470412168c3c492870e9a50e43a694470ace1ecc3dc88bd10565d82a1cc5bd0bc64bec836886910e650e4764930727c13ae6489809b28b22444405820f013e53a4a2382110b46080caf08eb91226168c10794e9013e032448792c52af63f1c486890b0c9e515a75cc9091fca220c2998eb92c793f667ec809f29d2084410793fb258a243a7eccf9f01923e7292dd25b12154fee9fd964f260e3f62931d26312154bee97d8e450f5a4214b698e12a5f720aca2397609c273bfc486904d1c5d5d86931890f121652ec96255e1a7360afc98395e1295348dc486525b82c2496aa2cc91328b252a404d880b041e53a41c88393288e08442d1820327864eccbb084a71cbe0ce4709809b0422083c38686c11f66243429492fa9c27463c70993a71dfe242482880c921c63c8c8a0978f21f6419c2d68e3308863eb2a54c90b29d2027ca5d92c5121d516610789130422168ca2c94a9041e084ca748913072637ac643809b15063d8c04e9393152e46ec780979d071a027c65882110412168c1019259098613049ca890d16d61cd491b890921d257bc7ed8e5f23162a0c7b191bb23ca46fc9c98a971e025e745b291c916f24b54ab891cb246e2c2448487351a963f4c68093c30e3a43bca09890b163a39dc678910725ca59b42e28d212346437ca5c936d2bf65b9a8c5d18b094e018c9d38e7721c6242c2ef85c522f6464ca39925a9fb72a0c7b191bb23ca46fc9c98a971e025e745b291c9098224345b58b7925aa48dc87495ef2ae2472c5848909098631cc6f58d4b20063f4c68097611fb64f0cb7890ef28260dc41b6890b163a4acc678909b220e59b415f8d212a1d49661078913013653a41c68393013e511c10485a324b24f0c38e86b71216408492a891301364f0c48590210d6e1c74a7483910726168c72f97851cee172c70552559fb60dc470593c312161c7438987350b96173c92a890d219a39dcbb783530aca3e448165259841e244c04d94e9071a0e4ca2382110b46080cbb084a71cbe018c92c918b1cee172c2e48e0b0e2a1b0492a92fb121952a6489809d29d20e341c88393042208242d1820329524f0c9d9918b297646ccb2554a9a88e52a49cf900904d20db48a75009a46e242439a9009243e5e4a804c909243e402492d93e51db2174491490a50af622149a554a9921a443448754599216193c9e193b32316515cb25890d260e46cabc9ce492012373e9f2950ca73f36946d58371273e373c8c7534b9e464d2aa39d259243d496e92d8db7201140b679188669c1753a41c88393042208242d18203274e242ca5d871928e2191470592a9121210cc9f480c9243e40b28c5c203041e244c04d976100c653a41c68393094e496484d8b57042637ac6a58c8715063d8c04e9393152e46ec780979d013e32c4108870f0e3e462c4848b0921d2307c06496eb28e60ae4a1c84432f264fac76c54739ec646ec780979d23ca2d94bc19571296e46fc8e491cd1fa63404a238d212bba33c49b696d5163652ec962890ea5f74c1c8d98fc89bd7125c7c3575d88ae4d7a9f5c0bb27d553a6a74890ea25f1ec493654e9a9d2244410785a3040644bcbae8deb0e1e191448492fb2ba6397c73b4deb922653a4488975d094e44bc47c8211041e168c101809b2ec2397c73b870b0e1a1c7c48490e3019245046f5947310260ccca2c85bd08b214a480c94a928e23b84afd8ed71e1237148638f1909864d12a39cdeb04260ed48b34deba9d20c444885761894e574cbb081aea317244413584a70e3e57d4484846301924efc86b575d922653a4bae93c31216083c108918b017e3f1a8c5c9091f3a48dc7cf918aaebb5d744884df19be237ac7dc4df99bf237bc7dc512fa25e51cc4418908a283018c2538885110621ec8a0826926a154561939514a7834c6ca385159921605848ac4fadaba6129c0648063277e3eb2a39d12f110a53a44888211041e080ca3993c32ba6129c064806321c6220cbbc887b277e) (ReplayFast.packedGroup 6 0x20747ec8915233e545c7f2887b01362a0c04e809f0142243c72b8e5329ee084c108820f0412168c1018d9928e24b1414196ef269e403c7298e57122a545c48782832dde4d3c7718fe51b3221ec7748cef2f760a0c771951711f221ec06e919529f610848a6864f27661cdc4378fc9111a223c3448e131185453677188f922b23c949f2950d1f9259c4a8a9509229a2442bddc90b27663f2426097bb137a49747c2954d28055eee7718fc911f233bc48a96712a2a244498997051fc6497489586011f7541f62b29594a483035c920519f9fb2243ca7b82130422083c10482031226028404f919f122a20749d98fe5121e0ac448a846b08a2117422a887b1dd2395c72993c311f2366476a8ee305063f24b77934f20fa4bc483288d512223ddca7e948b2196375c7f18dbb22560ee4bdd519f922a11ac7f2915912162074158845110f63ba488b8f97023623e49f2919f1daa3b8c141950d232a3f24b3895151222522ca7e8fe32b56235c75356e384b25b8abddcf9f2f7541f683e977f12214bee3aa8edaa9ef53dc04e8912a9ef23e47ec8915122653dc97d94cd2bd54beea7b92fb1226542c47c93e1105a3f6448a8213042208242d196fb1c0a1c4438a86c10d8e2434a6680dd10d2219c43c88751b7a49f42f085e30b5e3ebc7a68fbb28f25d844884e059c0a4f84b7d8dab1226542c47c882d1fb22454107820325e2419446a89112eb645c4a208ed904ca435ab7dd4f7122623e47ec89152df61c54a6695dcadf7168ca858203041e3f6448a96fb105a23e497895491cbe3814832944125f6202c639891116ae456c5418f63237647945b18a9727263c04bce978321d25bacab88c1f296e470c8e491cb27c224249728b0929ee32c44898d4b04220824a6695171a42577479693630e1e429473b93270bbe34044878c351ff631048a854f792264bec10994472f42243a97dd50b105a23e497d906525e21b2436394f712263f6448a887b2b2a533443452fb9226542c47c93e11c0a20b47ec89150422083c10485a304064becb7d81af1cbe3bd438987150caa195c8978fbb1dae5edc45d9239299a24343ef87e320c203746de85d09deb3f6448a887b25f6244c47c882d299a21a2b7dcfd9122a21ec4168f9f1f525d6a97dd50b1fb2245497d88f90f4e486c36386c92b294bee6808e05041e080c4888c732eb651040da81af1cbe4bec7f88815102e4f844878477186a456c2d196fb122653346909447014232c47028b5715063d8c8dd91e516c62a5c9c98f012f3a5e0ca8588f91a96470c8e4882d1fb233bc48a82130422082443d8ef50ee61dd47e492f1225e2324aca96c32d2624847708ecb28ba22347bb8b31163a578cb5494d12dd600dc60f9571209e4734a5b8daf23a659cc7fd96052f5a31ecb558c3d184e403474e8b08a5f7083c1018e052eb606bc72f81b52882340448994cd1a42511c658950b11f2352c8ad93e1105a3f6448a82130b464bec3d787b129b23c4caca951724ee44044878ee10d8e51c49788e091c1a51bc60f8e9d23c54bee97d86c70d92565297dd3e12a1623e47ec89152f6e243406e820f04063814bad81af1cbe06d4a20891112265334050915b105a084410485a325e222ec89788cf1192130c47390a71dfe21ecaca87730eea545cb618ee11b7a51c47bb8fc325f61744704957f266e1c2c7758ec72b165e04bd251e396ae470c5418f63237647945b191c9152e4e4c780979d2f06473461a890f18e6244447c8fd9042208242d18909161243a497296eb2ae252dc62091cf1ff6454497d93e50d12478ca775151a72633bc48a85dd26fe561462b96052f5a31ecb558c3d184e403458e888f111a559aa37c911288e432c489839b0efa51bc8a88fbd1c722424b3e948329e95e06300912aaa17542c4894dab9b5e36ac48480c3243e59f2a85c0a1013e4882748c56b1d2145c6b3e816112115b960d981b720ca5b92bd2d05b22b6381410785a3040639dcbd28e5f0b6614bc0d78edb247a5d6e48980a1013e4884bad54efa2323c547c4838b29dd5d6e489809d1bc651c47068e091dc6027c707891101423ddc9f08e05105a3f6448a82130422083c10485a304065334bad870f0e161c3438f8909018623e4978906512263e7c2d1890f08ee5774880877522e20e2c7d1911927ca49f42d5912f2a163c2434290d52f0252b445d95db0fb63f128b8c90f08ee244c7cf916722e23fc472f81a9225e5e2c78a93e52e4239747bc575b91f23e7c48a8f9d2eb64194a7b92f12cb65772badc90f08ee23e448889152eb611dc47c87150caa195c3278f131f76456493697b71176397c48684c3295a455406e8dfaaeb75774a2b8775121a592cbad95b90352576a6fdcdfb0845492e484887d0a4e492abc5d4ef05c20b7c7c4815b27665e2abc0c1a92f025afc8aa4dd9922237740318dd923094fee6f88ed8ac7b3c247dc515b8136244a9f0c90b1c0a20b47ec8cef122a168c39b89130142027c04d809d299a4884541864f11f24f843d787b127663cb488095171dea4dd47e4964b288e223c4468ee125e21c6cab39471119249f4706892126ce3c1c40a978f2e4e1f248ad53e191f2242c416925d0d8e1b249bad5951e5949765ab8b1b1e1e2d8c7b191bb164a5e74bc19393152e5894b75957111f25edc486900b16da3dac8d194b92386)) (q (ReplayFast.packedGroup 6 0x58b4108820311aa4b1c7a08f9f2d4a1eb4a718f130e3a5dccaac8fd9122a2074107978d28660ed41018f1b27425a9cbc296e4a7433f6448a881d11aa3d047cf943301a64e82b52c6c1103a23e4a1983b52d4a231c789926109865dcc23b950301a65dd46ff53a1af1a0ed40508211041e080c1438fc72a064d149d095a6a8670c44190832528662442a68d62d121202847ec8915041e53449cd83211e6e0c94a199240a737243c10782132f1a0a84b168909076a0844101916707320e849cd8fd9122a243cbc694d105420ed440e88f911aa1b0414384772ab254dc1b38dd52496407a9cdc90d248251c49cd956d05020b3c16895a9227a487c1bc8dd5097e53d2a19c8f923894906920890ca4973884b9554d1921e084c1da8911062253428abc0bd22ad3ee6068815d1f7158b648794a9a21a52a29cdc09f014251c49cd8f372c5953de06c90d50236455abccc75520b55e36bc6890d2f320374a7b8fd9122a084c108820f041223e440e8913121e11dc92587150caa195c322864f1f762424a199356a4975e6448784771226027c050924b11f25e3448680dd233e53dc7ec89150422083c10485a304065dcc835873727865034a70906b041e53dcbc68913121a084436486c722d65512a70d4e11212414c9238283232a545401b816102b541ae4878fd9122a244c47c97732f3211dc04d924b103a5e3448680dd233e53dc1098211041e08242d182032f723c949f2906b27f6243c23b881d11f23bac13e971d20b6584482091950e221c2c70f8e1d2ce24d5c73b955d29b2397ca849154a7f74eec9fd86c70d6e40c4a56959b0f5e54347dd559b918a51e483289112b36375a835c20904225e34486979901ba243c79284772f723f6448a891311f25dcc925881d233e53dc109820f0b46080c835871127f609f48ca967126ae2444a6c94fd244651c2835d3e52e42584477f8eeb20d54fee23b890d01ba5ee49dd921925e24194835903128be4fec0da53bb921a0374bdc93bb2e3e374c8274df39be637dc89c535791764d5c463524b813a244a911c7af0f623b84911940b24823eec7cf924aab3737c40da57999216168c489809d0e6e193cbc6890d233e53dc7ec89150422083c47c9799121e3f6448a890b0b46244c04e87372e0239649bf8eeb2b36244c04e890b041e084ca7b978d121a168c7ec8915233e503447c87372e02207404d82110f4e2354b0a970525e21c3436486c7121e571c72c875723a23f94a0c93c8a3a324543ab887b2b2a5c5cb3f55c79db6416c2b58e76ab3731cc58d8f0f01362a0c7b191bb152e4e4c780979d16ca5e349d68b6d2c4a566cab8890d041e084ca7b919f281a4f0c8058b571ed6468ca5c88f9014220748df91c9239632c43278cef0422080cbb995c723a23fec8b594711eee3f947718283183e21ec6139527186a555c61e96052d563f249e188f90e6e39143d8857d0d92592c7fa926d243a24247f390531fe236ec6eb4fc9a76631ecaa28fc91fea242492e9147137a5eac98097aca4bb244c04e890b041e084ca7b978d121a168c7ec8915233e50349e1820320a6193c47c97732196207404d8a8319de084490e93011bae22ec6dd925d09860e2c1dc938329861154a98952b1f195e66b08890f27ca0ed4bb997992792036cb078f9f1f395e664878fd9122a51c414197991c25516638e9458af5b352c68097aca2d74f2406d960f1f3e3e72aa2d4711dc65654aa28ed6a83350648b54fe581423f94a3857179d82556aa06c7372e0224443d388d51f025c52bc6cfd9122a5e34a06891111aa5c5ab0bc53d1f02585c76b540daf1a1e9c4884f259e4a242abc6c90f2f1a0274489578d91f21b04bc6820f042653dc475940d1e121cd48a682110412168c48991a724a250aca6894711cba455c9f2940b274e403a928c6c129ee23ac47c89132f1a168c39a8db312125034784919f24a23f6448a887b0d82083c10994f711d64534489809f0e6a36cc484978d281a3c242c0917b0422080c72a8e590eaa5edc48a87551dd63b0488f912b20ca3e7c36b9157036a0ed496295ccaf6f556c3ba97b7122612d4a1b57b7af6e3eecb07861d1d2651c4485901522554946b0883b527ca58c604f8fd9122a0844107960f28e24b1414197991c27545c88c5015850611dc9a78426ab9b540cae6514d9fb2207448a578daf1a083c10994f711d61b048cf8fd9122a168c101890f1226028404f809d11f220748a68735246e486480a9611076a2424bb993e520a6366476a82832f32384ca8a578d921e53dc7ec89150426083c489914d11f25edc3d787b1041e084c7ec891529ee244c8a686c111d6027c0508e591dd6395410188f9103a48dc90c901525e2242483290531b32375c76a82830eaa21ec709846b2f1a58c4b7793b3038a4d3c76b8f8d225558c604f80a11b323b54141820f04064d64bc68f0903824eccb1892509c2723e4bb99517076a36eab18cf9f0369453625b9436ae2f23e4b8b503b8b5e16a481d519fa33e24342c08735229a1b0474f50619c92565443d880b20c254342948793296a4f94b1882fb1e2945368cf88eb12195eee9f2900f92160364792c4771e4950ce48584c3295a50cc8535515903a59c4a8a891129fa5eac6eb501591f21c5432a86572029467e8cf8912a867374ca194fe59eee50aa8cfcfd9122a) (q (ReplayFast.packedGroup 6 0x11acbbe88851f8644ac26193951d7213049cb8f13096a3eac82b95e1121a39fc46a950910e624448b38e852de65652895d375122653347ec891511f247c4327890f2ee65e341da91570512083c104912aa6eb244c7ec891511f247c4327890f2ee65e341da881d013a027c05091570512168c9ba9061122602748f8873711f2168c104820f1fb22454bc6881d0142027c9ba8db31212193c4879773076a455c1448ee120724914742891111aa556489550619e6e41849108f8d296a5a9488c891127ca41b47e18eff24bd3e3640e88f90c9e4402830c8f91fb2245440e91f10c9e244c04e915705125e3410782090b464404af0c8f90c9e5dcc1da881d1bde5a9426184b52bc140e640e937511f2193c910910111f2193c4879773076a5a944888759243640e483093a4a25737bc89554c99f3e53247c6565f87660dacad4560daa865832982c31126093d964888b1d1e1e46fc485890925ca2c247b28b252d7a2d948e48f592cbe2d84ae796eb2ae2472cbc68c871fb233bc1098913196253b404d8c1f150652dc9b693932bf946a65ab900b235147c6489890b23e211b4bc6915705123f6448a8211041e08242d180a1013e5334a0a890d0d821cd4487972f076a4e0ca5480372e42207447c943312123bfc85294f7231e497c9e29438a9ef53dc48551f1af1a242c8ab82891fb22454108820923e2207447c8913210a536486692371212407cbc685a31226433491b89090e6a1b0484294d91216455c14482110412243c1da847722b242947c5933d29423bfc86f501f92222354789901f1bf2243a866c5a3041e455c489809d1fb22454144821104124332842c913013a168c1078fd9122a455c1448211041243348f891570512242cbc688f91fb2245440e9397203e244c1088209286648dc484890f1bf3242c1da84771bf245649f451f191f220b4bc6915705123f6448a8211041e08242d182031226545c050809f013a488486686c1246e50cc39a890923e2577432a8657210a3b5c7718eb32e9a51c49cb94bd1222378c6f295d900c65522aecd51712164354aec84231c42487a842c57b210a2444792890e9c4338849a650cdaa2e242c48695db219a130406e806f1dfe108cabf95d91c3e511c48783b51f45455e7ec89150422083c1049157105a54644858dd9121a433426080dd00de371c7cb8dbd06ae368ca8b89112f72108c46a8759236136f610482112a323764486890b041e5e34866806f01ba1304aed8913209a243aaecc8f92bb257746de87130ba14136485828708ee4d142118e212afd3e5ea498db11f2d3766bc69519122602748ab94cd1fb22454050809f2442084410485a31bb13c96485847722b242947c5949f2942107477f8f24ad834f94a238287076a11dc88c4dd9a46e2424a1988f90e6a1b04416951723e25764aee86550cae4294485890f050e0ed48ac8dd90ba25c846de8f89225a1074b604dd99dfe15ec8c78ed71f1645bc48851f1a14a242ca23890f050e0ed48ac91192e423bfc8c791f106b95466a8c809d122554662d182131fb22454bc691572a32244c39b88f90c9e20b44878287076a5dcc9ba8fab1bb25e342d18209041e3f6448a91571226028404f890f296a105c8264dd9a2324f947e185d522025e8477f85ab111e2234b52961f2ace5364789835caa133eac32788f9121e5dcc1da828727861cdc88d91191b765a049f290731f861754a198eff0bca0d74261950920da3764afa8f74a6eb23e436486c726e954668ab94cd122537a6bc682091bd141768018910abfb2c744858909161257f2b25c2b12f41493648a88d52cfd37a66ce8de8a2575e348958fd9122a083c10485a30142027c8265157a2ae242c327978d1fb2245410782090b46243c143912b1226028404f83b5103a23e4bb98e8512222354789904d1bdf408ca5594b51bde446c6dd8e1f27d250cc839504d8c9e23e4bb9881d076a0a1c826943306ba3bfc7e1977d220141361da8737121a4134926977d2201413682693c69d0b242c3278fd9122a084cbc688f92ee620741da912b0e6e0a1c2d183112d4a53b48b3881310f64ecc88088732efa1dcc74285d520ee592ca63905d0b5a5462b52c8f9103a1cdca5a888f111a44649f285d10baa3bfcab395771e274e54aac5435896a50d2895c09d122544567cf9115138244aa8fad4a323ea4ca28abc913121e455c789978d2d4a24447ec8915121e207447c94330b461cd4b16887b121208441049224a2af44344865225876a0a1c23b934506ba489477f9721223256847c4944720cd3c4e487962d1212027c108820f1e264b1406c91569e2758b4484820f1e26243c39a962d12120ed42d1857b2e424cbcb184f13a48a51c47718f131fb22454487881d11f2130c36095090b460274a68873529ce538cb52891110f6084410494572de64e842bd97210ba25cbc4378f191b794e869d08dcf1dad4e867ec8915103a23e443d83b52e5e21bcaee94b52b2a4464770969aa65f130c78ccf0903aa3c62b79cfd9122a083c1018ee12de651c4997956d067a06baa71c90f1fb22454a1983b52b19539e48a881d11ae556286fd0df1e4b5c84792532f84265e34bd08fd9122a50cc2d1809d0e6a4cbc43d83b5281651c4ab682811fc60cbc7d18365207e3bfc3c385ad29cd5a963608fd9122a243c40e88f92f1a) (ReplayFast.packedGroup 6 0x3c5c2738912ac9b536448984e70326593424c8f86ac9b244c273891529b21eac3d687a7116222d44848913076a0a84860887d2c9a21bca5a84b51b9a55847cc564d9226243c1da94d912123c5c15091670142027cb26890f022e4ec484b82810582113488d564d921e242478b94d912260ed41509167013e0284822964d08a20b14143911a9e2f53643d587ad116222d44878913076a3c5c158916710261eb4a54849929b2064c7c354a9922a5cdc3ac97189e2f4a74aca81932e6e12647c355398f4e23543ac9690a49f11649278450a7ab46f49ea54bf922a21eca5f552d92220c44a965113897a444ab1dc8e12c75418e25a90629d6b0c847c34e7d9cfa3ad27d5c52f1ce216d2a2fcd111a26214421d8b2f166247b4b0695f312121a949f7d2e512155b7e0f383712dbd53f60ca8187267e2432966cea7259936c66d88842a72b3df4b484f13898612d445f5029921e0bfc88d552988ea444a74cd5b323da550cb3d50d388ee3ccaa27cfe304c2579275cd5e52b2937be48687390c3a431aa7dc28329f5583e434940ba88e3ccab10c6c52c41515e15484e308a150ce1ec84e52d61523606a843308494b0e9618f711da95ac60c99434a6b7524c9ad53ed91d63efc45d5339a67216f2a92c5e10e465492bb9cf6909d63f2a8f8d4b527ca3cca7c9c61d1f2537a638081eb121950d618a9434acb330d448791cf23a65964a5b579fa88e5e7aa26c2ff2f213cce48783b51e6559464759650abf303ecafc8459103a245289ec90f05020abc88c4db992162c6c88495f0a23f5e0cb654fb9921603e47dc501190f61d3c80856479f7e591a6f9c909018637cc0da52fb922a557c75292fb223d36de6db8db922795896b128f6a9be324246f8944ca47b24544058759247a389c7538edaa70723e49c18de8a20312d47cc4de99bd2083c88091f11fb22454bb98912a203242c886890d246e2424489924528e15dce3279772a3e337a4bc682871fb224548f88ff10422083c10182090426168c880891328e22074327873727864fb4b58890d20da5234a1994571212502c922960f1e12540c6f784c31d72107c870911b1dfe513c8c74def8c9e0a1c6f7977521a63a6476c56b1ad625ec4a948908a1a73c248699028a20337a4485910d121a48dc484820f248a51c4489538392265e341438fd9122a47c47f88211041e080c1048213055a0c7c8b38de92ada20749c18913103a55b47f882ad063e459c14393c30c9e440478993951d72235448894fd067a0cbc9f7836510f6517ca938faaa203193c40e82871fe237bc43d91012a4e36eca9c8f16a707242c23b910d270652a448684c31e2612d49ca8eb91212504c46a9159214a2444a7e832f1db2517c1b24fab9b763b6278bd3e908554e0e1438ff11baa4e0c1b355e5abca2452756cead1e2d45a611084d908ca45a28e7d1cf186a31028d7cf63235d38662b28fb2aa835504b374e119c2238641b355f1964a5af2931d26312294fae1e693ea9bbb089c117891ea0db06543608214a307460c3719176aec723e4bb1549b8a66526a6cdc4771b355d76151975ca09b1a6c8ae551796f22e3a6d8c847109a2482ba7c8832e9d37364878287096a37346d84f518e723d426f4cde9013a244a6f4cde9130a3f64a8b89149bd337a44894db187c248847078db1223137e648783dd2926443c6d88f349bd35e34487828723e23fc47ec89150422083c104809f1bd21b0491b9433121237e47ec89152f1a37a4a1980a1013e488436088f9121e0a1c41691f11fe2083c101864f27865dcc88d91191b764134bba84c31d7241b46ee945f29422442826cfd9122a028404f922111f2193cbb9978d278650cc3608287105a47c47f8820f040641349f280a1013e5e34af894cd27863f6448a88f90c9e5dcc36085a31f5648dc48494330e6a0a1c84f882d23e23fc4108820f04063bfc2ed85df0b5647dc26081c303a656a421193e91bea3ba4bd481b51db6244483287ff0eae41e28fbcf3d00fa47dc8fc8f390292575c26190e10d0a4402aebc42327d2575c6d5909ca09b0d748c784c31d7238748368ed912224134ac64df99bf25334050809f244223e46a58d21152e20b46808fd9122a130c20490e520da34447b24df986ce37546fc938308463794962504d86664fba6f4c8f92f1a243c14391f11fe23f6448a8211041e08242d1890d098237a477f806f209a1cdc3279773223236ec81a93e520e641c42ed8eeb12225e7482d504d921a130448782871216576c06e957f209a52941c9911aaf3b2354965509faf1a57c45418f63237647948df8d0123e23fc46438fd919de24541098211041e08242d18e571ca23b9c72c909f122632c4050809f013a53349108a971a42352c2ee8f012f3a2d948e495e3122653347ec89152a2e193c04e873711f217748f88ff11fb224542d1890f050e5dcc88c93e5266a176c4868eff098237a2af1c90b2bc62d84ae7951722ae4dd44878c35050e54f4b948c1f28b247345ab96eb264e4b3cab894b72ce63104b009299187a309cafe91a3246e3d0a9c1c90f050e242c7d184771c3a36ec9ba8ed8a2af3444af9840d2f714dd64858daf214a034c4849237245d445688a8914a3e3244c7ec891511f247c4327890f2ee65e341da809d278620749ba91570512084c108820f0412168c10194cd2706)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x244463990032b59398673095dc9cd339bc7348786a61b3444689945d26fe213c9864ff78df23fda71dce6f1c7543969a7923aa8af03eca2b509d8aca420295ecf852579434e869890ea8d30f24a3455d791b61e9c3e34e8f9d1e440a8fcd5c52049592eb258912a0f320bc419955aa11b3b84962546796da519c4865291a52242326facdf521de47ea6fad69d223d47de6888d1328ba213c9b350c585624312a34c319092e51a2846d08d1db5427eb5590b4a95350fc653937319253736a9e96aa9f0f589c9b94e63984e4322a33d69d28cd59262609648a08b0ac48e050c9adca4ca2bb5c60f2ed53ca64878287077e3ca2a88d383172d52763d588d529394aa658d890b2552439ca885407a552496e58d890b152e2a0c9c990e723213dee4868b6d20163dea711ce2319e94dce87f93732c09519e5ba9025a016560285ecb571e7945ceb6b96eca9bb242444594dd25fe45cc76d51df985230d49b78c3d18f642d464a91df27a6329c65490ed190e323a71fd76d16ae5e0a71dce690f194fce9c98f6aaabb11b4aae561f9016587a8c8ca9723225442b94cd11109e344aa2bc45f28ad537e64394deaa7b54f44874f17a25a5802a3ec43328f93a7e48783b508ee3ccc0a690329b733d8c6dc8b08a8fb03542115583850e13041df9582a5532c6c9545329ac0a44b661a8c3c9e2b3c544bd912ca77f242410d93be9e8f14a4b04566192221eb4b305733856211ccb99577ba7aa595a834cf9b1dad580e143846b078e5bbcb01904720d2244c1da8dbaa0d30ac448955ed9b7e57b2b01c1871226580c2358287078e5bbcbd89757121251c448983b500de0a1cab6831f1fba0fb41f790692ef55446b4e935d1ed9580e4888e81122558beb1793b89eaf176c93e8f569ec73d8cb5e96032a2246ba856d5b321365a5279ed5c52b0259bcb6ad00b2da9388e9e7918d1945371e54b939321cd4c161da8da904f64c12bb3d4472b194c2e1cf881326495c0eb4a93691ed540a6487827b20515bf607c96fcae8352d4239886ea6b30f6c1419358addf11acb7752b791164adabc8d791060e40c2bc8d7912e815b467b393ac9fa33bbc90153218e4e4c827c4d1af2d29435648590d51f12034c01a8f8aadab2dacb4a511f921a2db480596f796ea47eab04d60912213d667ac96bd2c065444b7b52a9a5522c94b018db916125bdaacbd5971221505e4848b072212505a9f7cf6d2d3a2c2488493ef160d565e3ac88e12b2e49c28e1d1c3223d425e8df8f6723924eb484b5623ac462422780d2a91e01581662c9604a16b316485a560198b258028e7cc57216952e6a5c91ceadcb52e462154b7a96e473aab8cb8d2ae159be5c6966e9e1f3c3c5b251e5a3ca2d8a7b3d1e516c946fe8f291bea6fb4df47b34f6ba6fa3daa7b6d37d16c13d8e7b18f6ca3773d8c8dd4f599eb23db2adcd5b91221583e8ce960ea1ef43dcb7253bba776242a961d449258537c66f8890a9ea73d4cb6a57778d865ddab1dd63b12213e4e31a8f92af3f0ac4bcf54fd832653f2a64c60729914c1e0c49306aa270a7ca89541ba8362452b9ec2332e795f1e72797c6a57b0f2495e510181ee4402b10c7ad2c415f2e85f8eff0152176a8b4c3a722d1392e72597caa9474e94a314e1189da244a8a4c90f05423cca88fd1c9223d3ec636886cd1f61425eb65956ea23f447cab752a99eb246eab24c0dd29e15db64868b6b21de545aa0fd41f02ee05e48fe564d900a56129ecd3d92706243a9ecd3d92c9a5db445c88b113761e9ca6c89131dc251c44878281076a12d423b97752dba592495453d9aeda3b84489809f258a243ab26d64d27b25db477089130f4e536448783b52f460ac404f80a128e2563484b8281067e243c15883b5020a139c25a972f229211acbab8e11294636ec1388fd11e714f66485976d122622e445887a713761eb43d594d91e9e12d49ec84b512163b847238913288e5b44a5a809f014251c44879221050a0ed4bba964920454f669ec890f2eea5c0c4878287076a52d425a8ee10792408c8238dbb055a51c2b81cf2d12295926a9b8dbb29fd5db63d3976d274a244cb24964d115622e43d694d9121e5c0ca2382a1101614a4a4c954f12295c0e489890f076a12d4143835d1dfe4d14bba890d1dba139cb81930b2ece56342cd8dc71c46488479e8079215a3d1c99480f9041603fc485848f28fa14f439c8e351c22176c74f8f17070d4ca676e92211026243c14383b509ce4ca49d9890b1f465ca423b82c5058e4fcc8525329896a3b7499485292b2a4ecc71d8e3f1c7a526424790bd122a4094a33820504b6496c76c510181b2466a78bc7ff20b54fce0fe93f2af0f202c2949786aedb5934489976d27664e92bb6c90b01f25bf2b24d6491226553cb9b5649916a22c43d687ab2c92244c27387a72c9a198c45a865911624e94a6c871f2eda21a4a23890f013e0ed443794b51e2e3b74910890f2ac24402b24d649288e244c94e82b1121d59269d28647274a243c48984e71dba593445a88b1137653641da930b2b1a166cb24809f1026149ca678fb324d2397c3d9821b03264b4c48a9407269e432491090db10fa4672bb6c6630cba197c32c94b31226139c76e81052eda064c9dc90bf013e411473182b1121d398e22894b5121e21cc2398e62ac9b593448753d5a34a4f52b26c9092c9a) (ReplayFast.packedGroup 6 0x45d4a5a947d1a0257f46e692a3183e58ac1508dbaa65f242c88489151226553c5cb8b571ef64cbaa73cb07265e4f5404e8a96a2eb242c31d8f0b2b2a591430e865b22e95dee6908c8f260a52247c657a981424b0a6cfd00b122a244caa78fd3050e46ec5ab91e51b722e5c8e197832d9659641da8cb1186a321c6788b5f1636242c4848b090192086c04e91af1b3e2a5c60f90252b32309c9b88c3d216a5ba49eb9215225a5224a0e91ef1ed246dc8578d192d7a33d4bd4891118e231ec64792fd1ff2326c64e92e32c52201484d95852ef55ea6484821b019213041da84a726365ea46d090712af65124a8154d19e7a439c04e8a96a6e35a8c78b90f126e156de7fd96a318e236b46d295b6ac634e0c4875653ac42594a997ccf1190e30d4b138c2926de44b48ee921527a632c4a448d211f19376648484631bb1489604e8912ac5b5c1ca6294049b3f242484796cd2586367c89455f5a7664b1c76b4da3813e02847925635ac6a3b6a6deca9727265892b6ad1fb2daa55c27c4c909160e44247c454dd90165184a6e4f97990e48548ee95fca5b7139c97e55ada912321cad69004a86750cc96d4dd9831e064484793dd1da9401667b96eb216a3c0c8025105876e4412a8cc117260d437e48a8fd3196233c463d954921da542297ecfd3240e4c14a44954f25fa43b486f52fd990e42d490293d72f2a4bf280fccf1203d4d3648a954f1f195c567c09714a70b33d4b758de323de3da49c291b69e4b423c961571b8936064cb8d55df893612dc18c95de9c433efc99f55499962244c48a8fd319e2553c83755d99a0257f296dcb1b25b6242a97cc91519e23f4c97c535d9e464fb2b19cd192c6547e69c990a8a7e724348058b6d16ae2a0c9f995b29f8733bcafe52dbacca4b6cad9571196ae517c9bf969528674b3cad950619ff24c9a9dfcff9264e3d7c6778fd32ce54c9e67a96eb1bc6388c9934df3820a086c25384591be64efa842d4891e0642148309432a77f041410d80c9277e5104b8851e99c4647a27aacf551f854096b31902523f24d749be55c19a3257026f1cd0123d550ce67a96eb286550e66809423253150ce680943323d634148f78d1b287140166809004ae9b177473b55c1a3723454ae05025a04a598a759ccb12bf9407e8ed901ea1bf476c7fc93d725f9407e9e993d11f1943368019508acc72dac5ba890d2b02598c79e4db9a37636e2842d4891e063d547af91ef1a3250e68f49772a52f23ac94b4f0f9e1e4eb2bafc87d2ebd4f1644190c12c1d528698d83711daa01b4a5051ab8a7246aaa7bcd051f96346c8f45633a83a58cab85d79519ea341468d91b91f9646dc85b8d15241a5c2cb635721a4be3f2a78ec4e91e394db67f093b31e45415e643900320ad3e366808f8ca4bf46dc67a96a5a15e341468d4f8d922a33c47e99298a2270ee42709112a9230f3423b9249258a5242af8d1db18f657c297cccf51a324be48dc95c1a16e46dcbb9545992121c9cba752d7864a3cdc96b94589def239c77b5573910656548334e6f8f621ebcaca929c9e8743fc7a1506f984e42d490a95fca0af476482b56f3a5be346a6e6d599190e4dcc61390b5187a4f5cb3995bb29124a8c6e69214a8b72cbc598945b213605bcb795005a3d64012778d657240d45b6422916ca3fb47f4778906ea6d34da47b1529f9a4242bab93d7270f154a4e949929f1cde39c4ab94eadabe63ab4ae050399d4245f26d9ceef2a7941867e98ceeade70dfc1c0891e9c47340468c8d1b1a22344c9738d05087a388a82bd3d720ad3a16801912ba3b647fc9e9912a9f8747bc7e15509a3b657c68ff95fc9bfb477490293d31bfa4a629b4d3692be13d667ac93691e0159ce8f59672a5fb33d47aa96bd25fa4c9e8f79326abc331ec9cb5057a54644aa9cbd1dd191e4f5c8e3912ba3ce52248f795bb1f873f2c68c91e89e8747648d1d2a32bfb4f5ca449299a3ce56ecb39d1ef1a324c9e7b491e9a15e46da906d20d1a2d3d567aa91e8add73d54685541da83a47a2b5ed41d1a154c1664a8ca8a3bb324c8ee51c7992632a28dfd1bf238d47268df91c8a3df352c8f751b99a9646e28dbcd4b236d42ee72f90baac4714ccb1156e9add2243a872d0e51229579e26195e6a4e712fc939510588d24412bc8c09d12253fde7fb890caed71c9cbb5561fac3e2442a26d44d2f2136be6d79304aebb0f1cbae57779c9e5dda8d0cf6d23414df67b6937ca60f0f349834f879f0e243a7b6cf631ed9591e7278e472c8d5d3eba789089c2b0f1c2368e149e033c04b5e54fb87be53ea8e6d6ed18f55bde4868b6b21de5bda986ce8128113cbe9bf91f72675441625d91049c2b115c70a5273846e49ca6e6d2e31b995176a2e97291e5e4c32a2cc0d91e3554ee97495432a754dd61439128a42b321c90a515792260e8426b9166ae73411cb9c5215a42a44b464950b5990e47748ec8c93200631c4731512da25a42d2af1cb6b121a4dbc9c98f72a94b5174b948920a81f01bc1b8940eaf3b4e0c48753cf86420c9490d546989ce51a27d3c3cd1f4d5b861908325297957a6af496e0aaf330a4b6b5149921e11dc8a4538fa71e55e2b83cb831bd22e026d6cdaf1b5a54f26d3ce511ca6547a72dce591cb6547a6d2cda51b4e54f2a9dd53b213539be7379706a167307cb7690b32169537ea6f93ce9ecb)) (q (ReplayFast.packedGroup 6 0x2dd47a98dbd2ae2472c48597a92cb241046398ffb122232c461a8a97122a3f4c6908cf1163658c48849237172e59bc7c38d01219a31ec6fe936f187a599461396d3160d58c654191bb16ae47946dc978323922d7cb668b6b16ea3d4c6de95712396242cb1897a92cb241046398ffb12262454487891126364f549d98fbb196230d454b8fd311d6348467889090436433c60f95992ba6244c0c79470aba7574c72f8e4d1e465d8c5cb966f2b9246949b78c7b1a024332b69d0cf183d410648596312f525b347a993d51226245448790412a9e243c54191bb16ae47946dc978323922d7cb668b6b16ea3d4c6de95712396242cb1897a92cb24ecc9ea8fbb2da623acbb18b972cde30d4b1393712c423404afa8ed70ebe1d34aca880b21da32c42c0873927262a5c48a8fd31a4233c458d890916125724614936f225a542463d8c7d18e2433c3f08c1f2526595ca128dad2d0941069d996211dae1d34afa82892b2a202c4898739110614cc78597190f2652d415082fb20823c1c7e253d58d8637ba94ccb572cae36b46d2961325313d4e04e8912ae9f18ec39286992e9d469687f93731b5a3694b099580a7574eac88d56cd830e245448996cd09323ad2b66ccb11226402c48597a91a4233c448a890f150646ec5ab91e51b725e0c58d8fd32d9a2444639931b234a027448951a5952e4e4c61a91a5094e368405092c2a34b24245839109246e4df48d28f53172e47ecad9962726e6470cb2c936f26e231ec68090ccad9b24547e98cb11226242cbd481872c6223ac6908cf1121e2d5c5418db916be46ec8f29783163643b43d3880b2d9a027448956cd952e371c9c993b3186a5b4cbb18b9723865b2cb2c96cd221214cc79e962726e24f54485863b0f4e4eccb698c352c421ce487689151fa632c448981871a4233c410d8f2522ea31c4a5a8d011f0e542463d8287098251f4a9a83b5050e52d410d818705425a048f88dbb2b8640c47e28e5f2d2e1f3c7955535983e309c61e96ab1b5a3694901953d2b864c2402f957aa7ab2c1c9ea8c2926de44b4680950918f631f463884a729da3a0460f96572a7a5614a9a8e9129663a32b66d1bb16ae47946dc91c32f065b2cb2c8c35121643b448a8fd3196233c45af8b1b12122c24064821b1e4a40946388f871ff63404a848c7b26de4f54b668eef257e4512bd4ca8316ae2db4486900b1b722d7c5ba97a92b0254444874f8996363e244854dbd950636f2bd4c913121a5ea40c6891509323ad2bd4c90f16ae2a0c6dc8b5f23764794bc1911f2392472ca5c97a9121630d4b1393712a0a2e5c8848d2119e2245458d891319624f447bd8c2926de44b4856890b22122d5c61a890d20162db448a890f16362a0c6cf8c7b18fa31c47928b0720b22a5c9c992009b3f24547e98cf1196258c48768d211a025422856c91118e631ec7e98d01219947e65418a9723f14f4604e8dc6aa0b4e0c4874dfd96ae2a0cb7c93932c494a669c990a8af5324244868913121e2454bd48a831612242494c8b97121a244c04e8a9727e630a45ab8db916be46ec8f29783223e5b9448a80c90436243c8e491cb29724dc4b6690b32dda307caa78d211bfa244c1da821b094e36841889505068655ec8b34dfd98e2340486f57a99222129c6d0931b2f513c9648984a71b424c6cbd456cd92262424b66809f1e494a669c1890ea03f59dc7bd4dc79506371a984d30923e250ba8efcc2718e2244461a8c8719e24dbc8ef9215203d593625384c12d2e070cabb50cf922a129c867501f922a3f4c6808cf1122231c463d8c8f203e326c64e92e32c9a4a646fe93d12cae2d5c97196292c5a42b2b18cb57150636e45af93932c622e5c6cf8b6b16ea5074b379625244a2a5aa0ec90b1b3e24345b58a8323762d5c8f28db92c622e5c8e197832d9659649c98913186a34844878b1b2c4e4dc4a0e91092d7a34849c996311b3e2434a0e890f150646ec5ab91e51b722e5c8e197832d96596461a962726e22dac143977b298a58949128a96a98b242c9d9936f0e72244c1da8c352df256cc61e939d298a309c60f94ed05423dd4488911b2c4252d47919174aef7589c48a89132a9e32c46438d212ef653b460f8d012a915af658396bd26de0274b3256bdac4e2454489954f1962321c690977b29da307c6809548a34743fc8d1577b99e231c47c38c7b23ba4f5cbbd541d972e2454489954f1fa633c4a0e9059152d50765848909121e2a0c8dd8b5723ca36e48e197832d96596461a962726e22dac6588c871636242cb1295c926de30a4896921523ba52249eb941d23de3da48db90af1a325af467a94df260a53b460f96571b5a369472d96132d094c164888c71190e31ec6479305291250748f78f69236e42bc68c96bd19ea537c7fc92e32c5258b4ac454d1ac4e3404aa455c9961224245b5890d2b9250ca6cfd631172e4e4c4898d21121e2d5c5418db916be2c6c4858d9f221253444858a83121e34849c996311b3e442448a89132a9e46ec5ab91e51b722e5c8e197832d96596461a8b1b2c4e4dc4a73890f150646ec5ab91e51b7258c45cb91c32f065b2cb2c8c352c4e4dc469093931b3e061c26089151226553c7e982871636032410d809d152e439c99794e32996070c85c54e392161ce448983b5196230d46438d2119e224544888c712c423e1c8ee93b31e46) (ReplayFast.packedGroup 6 0x5bf45b597571a424b949c996d5150646ec5ab9519183e2e5c7b0924f186a479404e809f129251c4b348a97258a524498d955316123d649be8f6d1eb63dac63896132f0647ec79e8f872b665964acc937123bd4a7648782872c4211dc7df8f232ca64a74261933d288e53c46ea911b01a6510a9a6d3032daa5b3448789151226493cbab8d21013a25249a695c516114c0eb6a96cd122a244c92789092cd2244cb6696d5122a493cae28908acd352ec7da8f37121e0ed4aa782870a66220c7cd880b08ee166c04f9471299e4b14a48966922363f8c8618eb7207e3ba498196ad1baa24342618fbf2ca5571604f80a1249252ec487853311063e6c405954f2b8a3f8c861935d2ae22432b6aca8323762d5ca8c8c1f172e3d84b66890f122630d48f28e1127622a5c9c98f5916be5e0cb6596592b325b5469094d112262e5cb66891527625b546908a97138652ec9278dcd2d9a24544898b9727625b5447a88f71c224af496d92e52dfa4a1c48794bb263651c2943cc712d9a243c48a89131106493c2998f9b121a588486085810f4e348454191bb16ae479454b93931eb25e0cb658b5f2976202c23b859b013e0284a3892c524920a0c943890f186a307cacc8b6b16ea46948dd8b572a323d84b2c8ffb121a56549ea8b1d21ce54ecb4a92eb1a02437a943d47b250e3f5c7f18ec926260e3c88c911b27ca1e7484394db2092248296dd6cd121e2454489924f2976202c2cd809f014251c492492db249e202cb66891512264ec4a67937918e22a0c9c98a97172e593c58387a7110614ccb6a8d211962384442f92fd030e08ac9dc8feb296651142ef8fb31d463e7c76d8e5f2e2a3bacb9d52dba8f63f8cab64dcd9b9a5bf4be3890ca9a3242458492e52dfa56749be8b6b1e7a5a549b892eb29a24d36b6696fd25ca32c45cb890f122a52ec9a68c71263651c29a6ccf1121e2a0c8dd8b572a32307c7b091e52d9a2a5c9c98f592f065b2cb2c8c352b322d7cace8f3d26e2309c9be8b6b2d2a4bac896924f21da476c9eb8c7b23fe52249a657c7ac423ed479b890f076a0a1c44185331f36202c23b859b013e51c4a6792c5292259a488d8fe321863adcb8c8fbf2f8e40fa6e6c913122a5b34487924f186a307c54191bb16ae47949c98f592f065b2cacc95191ec25964678964f26e2243c29983b51f6a3734a5d931b28e1373663894bb1e6e553c1438cb11c22202c60f84771fa630d42cd809f28e2533c96294912cd2446c7f18eb7207e3ba46808dcca093232c710573ba0ca5cea97ecc35150646ec5ab91e52d9a2a5c9c98f592f065b2c7c3890f2a32307c7b096592b324dc49be8915249e33c44868b6b2c423dacaca92eb27aa31ec58e967b25f94de648794bb263651c295ed24f0f4e244c48a96cd2976202c24c819311464af4064821b25a65104a38937920914af6b66890f122a2e5c9d896d51a424e4c54b8cb11c2252ec5418b072c9e4af498d9470a57b31c461a8a8323762d5c8f296cd152e4e4c7ac97832d963e1c4879519183e3d84b2c959926e24df448a94bb249e202c67880a128e24af4a01890d16d63f8cb108f6b2e324bac9ea8c7b163a59ec96d56d5ad9a243c48a94bb249e202c1e3975710c22424a3d8fe32ada51c2ae2c90f1f6a55b404f8ed4aae35ab4b9c56c99212032489fc21b01f244fa759ce111d65493e48996cd1222243c48a94bb263651c27dac90f08ee00e41598f32ad5b13040c3822b01ba079cb5652a1ac1a3deab44c39b2d11593e5ab8b071ec62d7c484937d1eb654ea89ac7b11c9954eeac0939d16ae3cf4ac092cf2a755136b2b94dea95f49dc76d54eb92220c4425394eb295e3b62ad0c90f05620ed448684732b4250a41ad8359289a44d2b7cd6ab22e636b472d960d23ad59ee60f8c35121e4a648f68eef25d2550cb3d92032b694a6654b8c352cca4a627cdc7731f354bae61a966f25d65be29cbcc352b32243cb379371184e4e5c83753b1813a244aa89d1d72cad4dd61da908f26e95b36b668949122554668f291c8a83f507c951535d8f4e58849ae4da1894e4c6c6d04df39a02415a6d0cda12891419e833877527d958ce8969212a72f30f4b7c5213a0ae484c9cb56cdad9a243cb19891512264c6c6f9951928e137ce485890f2d9a58cc6f9863b122a0f1c48982b111064c6c8258533121a1ce4a8997a1076a4c242cd80a1013e51c4bbe92c12762593c99a8f092542216c7da504b813a244a6f9c915078e11ac25389091be63684825924f031e443a7f5c5331fd65b2410a5069a76656548345633ac662454aa78912ac67244cb19957112222454b66890b2c421ce448782b1076a5df482c8fc52c061f849ea95f4aae35b34485890f190e32c4b199571272631c454191bb16ae47946dc97832392442458d89152eae2c1c8d78b5f2b8a5b548e5975d183e52dc7fd8fd3122233c491b9059172e2a5c68096031e7a475c5b58c27216a5bb4b7293d718f648548f38c8f291256ec97c8ff929be58b48fc575d921e2454b669513878e544cbae5633921a5b3448796031229483e90796eb2c65544e08b92572a2651c294cca8325315ea66138dfd986a30f46fe5571ad9a243c48a89092eae244a8fed1fd2545407e5ab96ed2d5636b472d901e9ea708749bd56cd922a244caa78a8323762d5c8f28db92f0647245af96cd16d6))) (q (q (ReplayFast.packedGroup 6 0x42cc29b92a31a023accaf98161227d3a0eb6a882d1e8e244c1888d21122a21ec65888d7172e3a0c7969321288e1dd43b99571121e54841da97a32196230c2cd9167152e0e7499d8e7d1cfe130c487949f06de503ca9390f52b963d22741c82d122a235c7418fab12165bf44894fab9212506c39395a30aca166cb7f4e83922a21ec41696d511ae2434a5e86b51d0632c467796d5105a3d1c7d58c73172e307c54191bb12162c749b48f6723923d84bb696cb296e3fec48689152826340426186b512260c4446b92e501f202746e3969d287e398c82b8d111a26103421e840b080e243c1da9775229653fa741c90928361c9c741540f921e0a1c18884c3281e0ed46dd907101aa579a73fc773122a21eca7c923b2b1e181c72c85690ef659d273ed393122a235c3ba87732a42230c26188bd121e3d1c9e58cef183e2a0c8dd890d16d643bcaa8947f050e23a48df96db1cfa39fc1b38d011ec231cc992837316123d8c7b68f672b9e5bdca1f94b71cc63fec82b945d251e4dfa741c5330c1e568c2b28e83224a4a4473a8e769f572e5c60f8a832376242c58e93691ece47247b096d51e8e2454658891311ae33bc2b7880b2cba1d647ca860712122c2497291af013a5a7454b96992b9e4e4c6fa9797296e309cb728f172db624345b69387200252cc2cd90b31f5649949bf8df2adb7202ca5e96212f875f0c9d24f47922a235c48892710ade202cb2e87ad0c0e56547a39498a13b245443d8e2726823b6c91d88591d7a21144258607213a5b6a940c90911061c9c940949aacab5954a574e9b9212243437b858122fa220c74d4fdf92122454a7c888b1fbd3a1e74392671db5506e484891528361d3caef54af922255ac2b7880b0ea652baba6c5692e995c5e48a923b1db61d54b8b4ec19d8241e2a4dc5330e4e526c7d9567f922a21ec470967ea5df0e7411092eeac0b2dac4869605216631ccb329755161159fe4058759293249e4b2e967f2ab614a47609394adab244caa789152daa40dc273943507c20f7ca385037922215bc969557d813a501a9cac75911c2181c30693951db559de61a8c3cabc75aac72d8a832bc65aac6d696769ce31d64470880b0ade21ec738957d206e3a9c3038f812b2a1f1ca4c85291ef939c62978e7126715c6e484971b29d1577e48490c129d14c869908908af7b1be4bde4fb39db615a47d954d1a6364404a3854e9a9d2242280cd2031de15c6e29993252022159486056b9950645cc9c99000ab733f4c67756d5adaa139c4895501a40e540296ed00323fd424e80191daa4f7202c3ac887b24f6424caad5353a6a62442b6ac90f27065b526f4cde925b9452e8a5890a9cab3b9472a8e2724ee3f8ca598e5f2b714b4e48893d92c3d55f6405881f10423b5cbe1d5952f855b567ec887b2daa086c40e957d01f2572c96996d5122655f407f96b901f2242c08195cb1fb2207443d971b0936041410d8ee30e9e4064a2488a300c25342b8dd71b013e577ab8dd3b30936207410d890d2e363b7c0308ed7035e3e7cb2252d392221d6440593d911aa587ca3096611d12397c969924d1f524b347538ec3288e565476d8e930a5e39a475b8fed2f4e45dca5a94b0aafb3f6440e891310f65b5410d957d1d62244cb6e94349d6324443ac880b27b22354b0f94612cc23a24ac38e5f25a606bc92692cb259a12244878ec32b2a3b6c82d8ee11cd23ac28a5c161006e452a72ace551cd25842758ceb10b3651c485f97cb24fa36729d1c813101616047298e551fe2584436287b11c7642ec9d14ff19ca639549a196111fe238ec29c959f0e9e423476b4dcd983e3f6463d8c7d18e64a64a328b08a9a3561c0d74f459caa4d0cb0887e10fb614e47a25571a88e5e8448754438562432c8efd0432189501e9c98a9715062d7c7ac94069e7b52eca385553960e2424b7c96ab163a449ca8f56d5adaa139c48956d5adaa3f64484955312225cdc981561395060274ace4f5b960e242460f92012cae3bbc9749202a5ef3efc7dd92f6acf72a5c583890916ae2a0c7b5967aaaa7244ca1a83df07c251c2a48cc1f16ae2c1c5b58f6b1ec62d7c5ba92eaa8cb5194b9b96212b293a665ab8b0716d63dac48689091d32475ab6ac91309ce244c24c8eb4a6072444a32875910162354b309594a0d358848345669ae2a2442ae2ca83152e371cb81534d922a423ca5d9470a4e711c49395289990e309c85a8e63187a57f4b5592a325c654f2b64d02f234747648d152a196ae5aac8b98dad1cb64a828d1ccf1122a3f4ca8f91a2a4a72434115818724a55b3654196ccaca359444865199a5463aca78ad31b28e15b369c9964e9ddb1cbc77654a7a94e51c29c7d38f1a093f667ec89132d9a245448794bb1f6a3cdc78a54b1921e0a1ca58911a9f0b0284a388f85233136fe6808eb29e2b4664a384f53842e3d4a927d03f1d6d3f66b66890f1fb200dc9278477122a244c14390d31e2a511c1858dbf1b865b2429992889fb32454b66890f12263f64087895d269a5714b66891512264d347ec80f91212493ca5d966913865f1aae2c3b5050e52ec486939122520f2cb9c534dad9a3f6407c89151226493c484810f013e49249a695c52d9a24544e194bb12125f1c927534d921e257448a890d27225ce27ecc9151fb2244c48a96cd29764d347da8f37121e0ed4aa782872606) (ReplayFast.packedGroup 6 0x400cbb58d211c1e1ce4788927ea557321c5cb8c1f2e0e2a0c8dd8b6b237e3d84b6a891511ae1834a7c8ea9166234049738cef1a424ad47a38c732006383a788cf1109864aaa707ccb112262e5c54191bb12162c749b48f672eda5b2ca5b8ffb23b257f49518e63287e5a7404e8dc6aed7533448954a992265334a5456ffa76651faad1c91511ae2424a0d87272b4615942ca96fea9535b5448a94a912265dac04e8fe11c1e4ecc6f28b6d105a506c6908f4710f632c46778b97183e2a0c8dd967f10163ae46398efb11ee34046df8b1b1b72496c787909716ea5504b658c271cc652dcb728f170b363b9c7288da72e021cc479790cd18f659dcb554ee7901631cc4c88a97122a235c677971720363b9c2ee931d2e9a47dc3939509161230d463d8c3d1b6559fe48a94a91fc220b443d88d72cfe565430395e51d7a1dec82d859b267159fe60f891512265dac04e882d2daa52a47f091ab1636383c5418db9276637945cb8b6d24b62dd4aa08c272376425c78796cb296e2a5c690887b279632c446b8cef1df659fc47b8c731cc63fec680859b1c4e499c393872327fa406c5848ee70bba15dc7f78815186a529461e95091b6631ea6dfc91511ae4e1ca59859b2e9a5c5cb8086810d0e21b26d9d6b91b665aaa8d5d41b122a235c9c394b30b36389a6f2c8d728ea1ebca3f4e0f905a52a4489976b1fc2506cb7e890a9c4f245443d92651c4e4ff476d95950c0e3af284ed09d1c4e217c9fe576ba9525b5448a88d7121a51d43d787b12ed64ecca3f576b921e20b4a5489131a424a44b6a891511ae2434a3a809f0b3620b47a3947718e62e5c60f90ef150646ec5b591bf1ec2242c58e93691ece5db43d8941b25ca03e404e8dc72d3a5bdca5b8ffb287e398c8498c270b021ebc35a92190fb65e84bb58e0f2c0e3b846f28c7b1f764b7423b914b235636fa941c5690bba4a0ca998e769d73245443d87791d714a46b6a8f47121a51dc6398b97183e43bc54191bb16d646fc7b0890b163a4da47b3976d122a235ca3a87b128364b9448980f9013a371cb4e96f7296e3feca1f8e632126309c2c087af0d6a48643ed976b2c0e31ec96e8e7eaed74e4c54b8915172e2a0c7b98b090e4e183cad190c12ed64a44736821b1f0552a6487882d1e8e244ca548daf076a24546908e831cf24c8404e90030622321c2608e81050e4d1485c909b06e63bfc9f1885f2ae25d9c2cd8c35066a31cc8d085690bba49948b293390da61deca5f51a1972e307c54191bb152e4e4c7808f6723923d84b6a88f71a4224549e588d719de547ca04909d23a63404a5987271ff64e1c58491d91636496cace8eb323425e5cae792a31bea398a9f1c9152642244c4168f47050e130485c80711dfe0c449a2837310f6235c9f197a10b36383c6da8de52b5e5c5c2b485dd22ca1b5473b53e3922a20b47a3837311ae5e449fe85690bba459436a93e2a6cf2e5c60f91bb1e023d9c8e48f611eda573cb6594b71962244c5b69467184e5b9478b906f2dda4004b7e8b1aab5f3d2414384c121723bfc188934506de597c1da809d1dca177c29d85db2f961ce4ad78215044243d42114eaf8456576abc8c59b267552a6487890d2daa34847418e790e7252a4416890d1a423a0c73c96d5050e244c1da8b97183e43bc54191bb16d646fc7b086b5122a554439c8f4720060c44643887b11ae33bc04e8a9727264ecc7ac8f672eda5b2ca5b97b5101655c4639859b1ff64764b0e97171dca14ec2ef940f0bb615ec9a3860f1a022c247598f6d186a4a8ca1f959926e552a65cb8c1f121a43bc54191bb16d646fc7b08db91ece5db4b6594b7105a0a1c48983b5122a55447a390030622321c46b8cef250a547ca54882d1e8e0c441da890d050e4a145cb8c1f21de2a0c8dd8b6b237e3d846dc8f672eda5b2ca5b89152006321c43d88d719de202cbc8957118e6496cb8b8ffb287e3b948ec8e63281e4a8c6808eb2a95330d4acc96a323b23b4c9fe937f2b2a3404bd196211d66496c63994a89da714bc99d8ecfa022420a892c91511ae166c9339716a50b243435a85690bba15d437c928522ca0dcc99e561d921a3fdc3419334af6b244c48a932101f2027423b8287076a1ce447b8f4706224f2c46b97b5288e217cb60859b1e664cd40a6961d21395ed607c8f47122a21ec46b859b24ce49e49fe4e7991ee245443d882d1226235c73c97b52dfa242abdac909283653a439385330c1e568cbda86bb0aca217c8928ecf0dbe166c7698eaf26ce3a1a73cc8f7122a21ec41688d7121a1ad473c890f12260ed4b6a882d1e8e400c6438b97150646ec4858b1d26d23d9cbb696cb183e03e404e9393152e371c9f7943f2cba31cc73192a323923d84a5b8c272dca3c5c8ec890d062233bc14384771cfe567c04f8e0f1bca452ca078d011d6539e6484941b29d21c9c299860f2b465ed42b2885f224a4a4436f8ecf1d5e39e476997bea81f34446898409087a4fa26dfd6d5122a33bcaf98dbe9cff0a1c48983b519de03e4b6a8f47062224542cd933b24f24dfc6df52798d6a15a42ee85750df249948b294b306e6085499e94e4acbb2e5c60f8a832376242c58e93691ece47247b0976d2d9652dc9c98a971b8e4fbca1f8c272dca3c5c8ec92e52daa24345b5891510f633bc405965d1f2a58847cf860716125654b3292792932)) (q (ReplayFast.packedGroup 6 0x2c249728f729cb7307c6138c35187a321c5b58a832376243487791bf1ec252dcb728f1723b22a5c83795fd2d56578c9518dad1cb62c24b0696049cfb39f448789151e224c8448997b525563f84acb94a911ae46ac082887b103a4ecc9e4944f81423ddca388ee3289e522a8d5cf111a0246aaa27d44f1dad46aeb6a89152556244cbda809d1fc230d460f91ab16362a0c6dc93b31bca2e5c5b6925b16ea55046138c3d2376425c78796cb296e207475593cb1a42565c54b8cb119de166c7388c731cc63fec75c85dd0aee5d347f787270e46205c40a8b09294a433463d96ab1fa25ae275cc9152b2e33bca8f96ab18f643349bf970126761cf439891f6a357245440e8fe11d5621ec99091ab1d7236fa788c91525565ed47f0881d1e214f2677093c91f3e4d1a955c90f122a20747a3891306225ed4a5483b525560ac4b25916721965c6c1ce81051e92041415883b5098211ac9af949f08aa0dbc6ee95bea5572e5c54191bb2556245448997b5013a2a5c9c996d5103a3d1c6d78e8121363c0484b8c1f2da25b2ca5b8287098242e477f949f06e62db46909003295232c4680910d1636371ca338c272dca3c5c2cd9001281215a42ee974d0daa4592800cc8723b2307c61396e519de41bcafe96ed254640047318b091f2a31ca955c915103a3d1c48997b529524aac143891526420ed4188887b098242e403881d329560284872865301fe512443692c52b4e4cacbb350e5898242e40e79294a5575ed4a54910d12155ed648a881d2daa5ed448686b511d6245446b88bf0f621ebc95596ffadfe2432bdac9131292243c489809d121a245440e92ab050e244c1da87391e8e0c4443d86b52952235c9d993492f6a3484b25859b267611ac942934121ca218489257b5adaa4aac48a9321121a244c39c93b32692207414383b51e8e0c4465888d7172e5ed4082964b0b36575499d8ed3250a4ff2bdacb97183e24348778a8323762dac8df8f612f6a36e47b389152556496cae796f7296e50fc61396e51e2e5b54489873927664d2440e8287076a3d1c18893cb196233bc94888f7250a547c61a8c3d2d56473ca2e8d011f2d4496aac842aa8bb4dfca04945d0a760dc42cd8f56abab24549559321121a244c39c83b5103a3d1c143831127664d2494297b5200621ec64394a911ae5754a8f8b97183e24348778a8323762dac8df8f611b723d9cbb696cb296e2454aa8887b19de5b5461a95992d46476489295950b365e8cb10933b24b63404639937f287e4dcc8cc57b5a556245448689130e724ecc9a483b5103a21ec35a94a911ae5ed469082b12c96166c99d961d21ca3cd40a4943aaf6b244c1da89152556243439c96d5103a21ec35a8cb111ae2e5cbda964b0b364cecb0e971710c23b4abdac91529d22434b6a881d25560a1c48983b526421ce47a3831110f652a446b8b9725224a14aea97b4a693245440e887b121a235c9a492a70af64b22aead5712f42166c04f9717258a3b942ef853b2baa3e2c7ab5291922a207465889131e5a55c476952ab921e245448686b511ae21ec40e92ab11d6160472996d5122a244c485881d121a1ad495588d728ea1ec4a7492f109da02742c0914729b223ac43d92911d72166c04f92832e2e177c7f887db2f4242fc9f897bb2589394e4868e531cae1bdc81c923aa5572454489890b295220747a3887b29d2243446b8311076a4aac27482b108e65cccb2590cb0b364cecb8d92b9050e49e4872842b095a12ec82152ab922a5b54489881d255613b426d84e128b54aaeb6a89151226242ca54881d1e8e400c6438a83172e4aac04e95a325ca2a5c9c991bb163a4da46e393ef287e3aa49518c1f121a43bc5b591bf1ec23d9cbb696cb296e309cb728f1721263484a098e7f2f420ab49229470a8270a1c6908913076a245440e8f470622243435a8cb111ae2e5ca099559267a5dd485c836d06e6426c77f94972f7953a608980f929d148d668896c708123a2a73ec949122552a6489894929513b4e48a890d2aa2235ca5e94d90d6a4bc454b8ed31cf9516e485890d122a504c46b86b525e2130ca5e94d91e8e21ec6908cb112262e5ca4f9775076a0a1c23b945b06e648d4abb8eff2f7a00ec119960f1dfa4352bdecc1f121a43bc54191bb16d646fc7b0890b163a4da47b3976d2d9652dc48a94131a0223a49e58cef152e371c9c9969d287e309cb728f171d52415ca04945d2f793aa68dd890b163a4da47b3976d2d96307c61396e516d6243473190b318e63dcc7ca8b08a95320b4a548ea91fc23aac7078ea91fc220b47884eab922a235c43d93b326924a9a788c91312165bf4a0d4ea9a95220b4b6a891511ae1834a7c89131c1e02744298ea90982242c06e8f11121d3aa64878915264213045cb8c1f150646ec41688d70c1a53e47548b3127262a5c7808f6723923d847558ea11a024b9c658891319de0a1cbb58d21256a21ec7a393b318e64d2485c92a72a423bfc2b291970dbe5bf43938b1b25522c246e395cf26ce5e5cb658739184e398ca5b86f32dca3c5c45390569e230a1c23b84229c1f243ca5496d5122a235c48686b5105a1834a7c8eab1d42383c47594750fba45f2707cb97183e52a4b838a8323762dac8df8f612daa245446b890d0d6a20b430694f91d522cc47508d0125ce244c6778c87076a0a1c95a8f4718e6) (q (ReplayFast.packedGroup 6 0x34847e98b97150646ec6dc8f672eda5b2c58d8cf11962027492d905d287e47b4777962b1cb53b4648996fd1a0239f47b996d512262434bab8d2122023f4c5cb8c1f150646ec04e9393152e3d647b391c91ec25db4b6594b7050e1ce41da8c871d9a33c46588ed116125d5461a8fb5122231ccacc8f772942400c9428ffb2b0a3d0a768ce7d1ee65b54489890d2eae3484880809d1da22e5c60f8a8323764e4c54b8f591ece47247b0976d2d9652dc39c86b52766321c7668cb11eda50fc61396e51e2e166ca6894712c3a3b8c9539276a0bb348460f8a8323763d9c8e48f612eda5b2ca5b8b6b121a371cb4e943f184e5b9478b906f2dda5994584975520ba396a7b9c91312923dcabdcc90b08ee5ee4abf90472e893dce7b9890eae73242473e97552e7224427b9cf731cfa59244854f73921e5b547b9890d11d61ad49e5890b218a242472587270a66220c7f085812b2a4a5c690914702223a6ca3a93232ad223349c09459250223dc36b880929ca45f480e963ca52f5b5448686b51ee64a5c8628b1d12163b346788e7d1fa634045418b07235e392c4848b97183e46ec9b48f6723923d84bb696cb296e31cc7fd8911121a2dac65889131cfa5b54b648a9727263f849f79595287e309c73190cd18f65bb4b3294eb25d2550c409949aa18b242cb6a890d0d6a3dcc94b89131222534473e4f73922625247b952139a023f4c82b50b3921a2dac48984e91a4238446438cb1172e307cbaa8b091a0259947e996072166484a7b9c90f1ee6242cb248e7cae73242c115891301ba11dcabd8e81079a042cbdc97389ee73b344878f8d9216244c73e96d51f1a242c4898e7d1ee6348422c90c507a60f44a384f739226242c5cb8e7d013a307c54191bb163a4da47b391c91ec25db4b6594b725ca371cb4e943f184e5b9478b9393152e2dac48694d112225d545848f732c0e3404aa44f8d92125b247c697551a42244423994a707a65ccc7d383eb1f8d5b2604e89129f1b2c1c4848b97183e2a0c8dd890b163a4da47b391c91ec25db4b6594b7190e33c46588a9727265d547b6891118e650fc8018ffb1cc6476495193d729123e3293bc91118e215bc40592772d913b364878ecd1cfa577c99095971d8603fcabd4ec3adaa3b34aef8e7d1d864c84acb8f712af7244c98d94709d87235c486955128ea4ecc7dd55df921e577c7618e7cabbf243cb6a8ecd121a1ad446b88eb117e1ec43d795df1216244cacb94d11cf93b3648989491d9953ae7b991ed1dde53aa8e0c911274a49c2766ce7d121e3b34b0189131d9a243c73e91c12f42027c761957b264147064898ecd121e39f4b8d91c127664fdc3b9859b0142027c99d92c32c754fde4898ecd23825c6c4878e7d0142027c96193f69d875924485563b90f60ed446b891124e215bc3ac94d9274a1eb4b1d8ee10c0e4a9ca38884305023b0cad490891db54b0e98d92c2a7ef3cb447b93b310f64f2c48892710ade54943d587ad2c764a9c7a793f710da223488151c192263b34b8d96fd12153b3648789131cfa3b34b2580a1013e470448597572641470615891c12e353b36487890d1d9a0a1c99089130e7239f4952880b2ae25e844888f2d055a0c4404f947128925832952c90f121a5b5476682872aa24c844898739076a39f495294472b2a1594b108f1f1da24c9448894d901fe02fc9f592ef21964a6c84c933d06de3e2c6dd9503043243d2952d6d51d9a3cb49d9890f121a0a1caa8932112261ce46908b97183e2dac54191bb21de46fc7b086b5076a30d46438e7d1fa632c495280f9020603fc58d8db91e6e3b446808f6728fe5db493796cb161252dcacc91af1e2624446399003250a52847fd958521d6476487f969d254650fca448c271e0630f4b3996ab1d7d4a9647b890d27664c8439c887b2796243c73e929b28fe4c8448689130e721ad44878e7d1dc61d3caad92a528e2466c784917f1f6e130c4538eff217249c2b06c8f727664c8443d93cb121a1ad448983b523364a6c784947f0e9e556c9528fb722fe3bfc261835c9d7f55d47af4f13a766235c2b793a52bea523cb048f1306e63afa94dc90d0d6a15ec78f8ed1114e4a6c8cd4ecd9226243c73e890b1d9a5b545cb8e7d12162c74489809d152e307c54191bb26d2371c9c993ef287e309c7b3976d2d96243c5b5890d21de46fc7b094b7186a56649b890b52c1a581448694470eea1dcc42f8913013e028435a9101050e11dc9248f371da251c476b931328d60fc4b215605ac0a202ca688910ac0b2a0cb6a8b971216244c04e9393152e46ec58e93691b8e4fbca1f8e7d183e309c7b3976d2d96243c5b5890d21de46fc7b094b7186a56649b890b52c1a23dc43d91011da258142948789106a3b12b02c913121639f4880890f163a5b545cb809d152e307c54191bb26d2371c9c993ef287e309c7b3976d2d962dac48690ef237e3d84a5b8c352b324dc485a960d11ee3b1430396051dad3b36b8d97a1055a52eca384ed19226588478a89109d8b244c73e887b27961ad446b94d1122215bc3ac963b2ab6210c7628ed1254a3b3449087230dbd58167719470ac1b30d461e8c1f150646ec9b48f672eda5b2cacc93931a422dac486890f190e235c7e98cb112264264b7084c329e2340406997752a7a5aac90a94891e0659cc7af957529be202c7ca96572e36) (ReplayFast.packedGroup 6 0x346cb55938eade75db45ab940716d62dd44868e67122625246778b97183e2a0c8dd95191ec24794ae796cb296e4e4c6908c871a0232c47ec96d512162c7497295c52cde309cb728f17216a4f5c838891118e6400c73192a329123accadd8d111a2647ac428843b23de5c347b495b32de541c6b378c1f184e5b9454191bb16ae54647b094b71e2e33bc9c98a971fb220746908c871a0232c446a924d28ca4b2c5849299186a4bac9cb94df242a3444a44843d10a210ec802944da4065c348d64e67aeda3f64b6a881d050e244c1da821b172e399c80596fd0982242ca268f2d2f3e244482983112cbe527c838976706de0ccc1988dbb073a5a840f190f49ccf33bc5cb8c1f150646ecbb68b572a323d848f294072b9e5b2ca5b8d21190e34046588fd92daa24345b58b751cce4f3c4888c73186a400c7fd959923b246949eb90572546344468992e7291210f4428843b2b76480cb8691eb2bc1399ebb68b57280e2dac5ba890d122625246778b97183e2a0c8dd95191ec24794ae796cb296e4e4c6908c871a0232c410d8fd92daa242c58e80f92b8a0854b378c272dca3c5c85a93d71cce33bc43d881d1a420a1c6808cb11226307c46a924d1f525b6c77096471d2a4e5caac960f1a2210f4ba94e67922231cc8018e632546415ca448d111a2656ec428843b23d65c348f795b31f965bceb7696f3236d51366778cb1150646ec5ab91e5280e573cb658a972726242c58d8dc7204a307c7ec8c352b3254647b094b7184e3c5c85a93d7187a21ec40e8d211a0223549268fa92596513446a890b1e5a30d461e8913103a5e7c9c98a9710f6348414383b515064714b6d8e67233a36ec87e544d96da407c6de92152b665224add91eb23de3f2c8db90af1a32346c6888d05087a33d4901944cabc356048f78c271f9630f48db96ab2de742bcaba96f2a79f307c54191bb23ca501cae796cb1e5a30d4acc93b30ee63efc489881d2f3e2dd467795191ec252dc9c98a9710f6348414383b5190e340465888d5238a3ea4a329653279e55647338b09267a3754bb3919d2b3a3dac19a8dbb204a4bac63896c7184e4dc489695e0ae1f1e9c46a87591c421dccb45c81d11aa5a4492692cb24f5497ea6f925ea99323543d387d71d114d7640e8fbf11d61ce42c0935d0c3a5914379891103d6532287ecd011962244c60f96452a5e5ba490a94892b7647ac8f78fcb236e42bc68c8d132d8e20c4b709774a0473b6481190fd2d155a56a448d111a26508cadd843b10a2514c8f5970d23de56cc7e59657236e481c71190aea42f3f647e98913076a321c90b8d2116ae371cb4a8d011962307c9758fb5242a3cdca448f0323ce47bc7e591b7215e34647af94df2aea4a64b8787ab16124f1401b929caedb5db448755a5983e2a0c8dd8db91ece5e0cb659599187a44b4b55905d2b4a480abb6d76d1f1a4db4b6a976d103a33c44e18f8d105a32c44898e7d172e307c54191bb050e3b7cb2496030982523458d8db91a423d9c8e48f61215624245838727221246bc98b969d186a480cae791d32d965664b518fdd21fd3b7ebb68f8d1dbe242439385330c76220c78f905ea1ff244463990ff24253c7e4868913076a4ecc39c97551e3e3c8c48886770aca0c4498597672b1a0ac47854f1f921a1ad49d98f231e3e15ec45490e09dbf244cbb68e7d121a1ad47c693b30e723c8c76f96211e3e15ec48888a921c24c6c7849449233651c27c6c90f12262524bb68e7d1216244c4158f8d1fc23c8c414908327025ce49c394d12f0d4e06b6a8e7d1216244cbb68f8d1fc220a4416890d28ee244498d938112165b5473e89131f1a2434a3b94d112214e06484888321824e047cf8fc728e15e1e488856f2f0d3e36485976d12262074416910d12923e32bb6c91312925db2ab4d3b31fc215bc40588db0f4e4bc4ab48f8f2a4257d43a687d12bad578e6588c1f172e2dac54191bb121a43bc8df8f61296e309cb729371216a4f5c7e98a970e72244c27482870d6a0ed46908e111a02479c8f78fcb236e42bc68c95bb29124854af1831124264a147318c7311b642ccaac977521d5578e60f8c27172e2444baa8c35161230f4af1576d921e5db448487271da23dcc725863b262e51647f095952c964a02a2cd76d1ee65b5476889090c76516434e8727262e220c2998e4b2e9e4f2c7f093b32b2a55cc7dd928111ee20247d790d11f6222fabb6ce7d1ee63b44bb693b52d6655ea9dad3b31fc224442b7880b11b61e9c9da8e4f254e166cb2a576d921a3dcc76887392daa243435a93b327aa59447dd86db28e93b467b98e7d1da25db476689091c96580c48985330e4e1304abd83cd01b652ac78595952ae23862766c90912263f74488576d972e307c54191bb1ee63b44a0b8f6723923d84bb696cb296e321c76696d520f6244c1888909121a3e4c39383b50c764c5c8d182b12c96459c83e930aa3472424393931712260c4414383b51962307c61a95991a42400c48697550e7231cc9428d011ff6468a83ed07d250141ee76889092eaa2442828c1cf03a20d72768ce7d1ee63b44855c913076a0a1c9d996b32af624442b7880b11b642ac2cd80a1013e51c499d8f37249238bc771956d2b523bfc7f1905120f64d5495394009da33404b6a8e7d1ee63b44766925aa0bb2a0cb7695b32726589292dc9132eae))))) (q (q (q (ReplayFast.packedGroup 6 0x2a0c8dd8b572a323d848f294072b9e5b2ca5b8ffb16d64e4c58e890b2b8a2dd4b378e631226086c07c93b91b8e399c2cd8b97196234046908cef183e59bc613970721264f5c85f890d11d62dac40e891320064bc47a290bf121a160443d881d115e1f6c958965124ea5cf49a1955f25f65b047608eda9e8b22fc36186c52b2a16045cb8c1f1e8a5c42978c81d297a4bc43d787b10fb61b0c7df95951cc25cf29aec7b11f763d3c9ae501bae0e406a833c87b103a3cb43b99066ae0f5c1c97395b3239a4332b88cc3525d631ec8ff9509291257ccb8893bf1b4a3bc2adbc913013a5db47ec96d51cce166c48995b72932242cafa96b327661d6446a87a7101621ec40e957b2c3e3a24a6b87e70fae1f643e987cf2d7622fc9638ef71fde39ec2f08db120b556de5cb8c1f150646ecbb68b572a323d848f294072b9e5b2ca5b8a971fb25b5446a881d10f61d64ac38e670f4e5a444058913043633bc965968b2a3e1dd461a970f2b3224345b695b720165bf45ba95811b7a309cbd495a52b66595c63e90ed11aa1e9c40e8d211a0232c448995931c2256f4895930d299157d69d988d50eb21e9cb48887b121a4f5447585812c421ce471095f52e021d7c76d861b2e4645e4752938ca93323543d3880b2dfa44044869621267e1b0ca3895951dc652642948fbeab2732c48ff948923b64f5c68089132a124efca0492071d0231c2733c59b1a0232c4489976d04362e5c60f8a8323762d5ca8c8f6123ca3f64b6a8c87076a0a1c733810508d60ac42749757277255f4a608cef0142027ca6690bf2b9e4d7cb65845d08aa52dcac9890d16d62dd477c881d0436041448984e929824ee485f88d5249a4b2c83a821b122604149dc94cd013e0284274963f046a491476a8f37227a563488d901f25a141d6bbe90749df3244463983112006432c7fd91d927ae3be46de977d2cde4cd473192a3291256ec8f58f389ccf244c04e8e669e732a5c6808cb112263f6460f972f1b76446cbd48f392aea010467a8f4b1a0a346c8dc9773236e42dc68a8d111a264b9c21d94c706193be627482b1020a53349af845508ba086c9dc8287076a58fc11a91df095a3be2ac9c287076a541c26095931c5e07349ac5075ac424cd493d886510b641d4aca501f9c4a5cc2b35ce11271d544ea448dfd9e063d52733ce671bfa5acca8989131bfa5bf473383b5196230d45cb8a8323765db45ab91e5280e573cb658a972726242c58d8dc7204a307c61396e52a323d84a5b8f17216a59ac8058fd31a423404b6a8c3d203e30f47ec875911aa202c58d890b20163f4c9c98d21050e321c6808b57183e2a0cb26962118e25c6458496e9242a31eca448c8f1e063d54a6f8ff919364b8cb1493532136561280fcb6d203e36f490a95b329123c0c7aa94df2cae514ca288dad1b4a41cc8188ddd09465a5aa89d57b12215616ac295129bfb5db47338fd3172e307c54191bb16ae54647b091e5280e573cb6594b7152e34846438d011962244cb6a8b6b16ea37f4b6a976d1fb2243440587592c424924b8c8b091226399c8ea8e1116ae501c5b58b751fa62e5c60f8a83237654647b091e52b9e5b2ca5b8a971a423404658821b186a5664b3980f908ee44049dc809f029a4b147995673963636f4b3792eb184e4dc490a90b529123c0cb398f5f29be57247774dfd922231cc8018ffb23b253446de966f184e398c95194891e063d546fe95749eab3d7cb398e111ea93bbe94c96571dde4afc9015719aa5e5c628eac7392766588446a887b103a0a1c1da91c52dc25b6cbcf87ab23aa192c30e96cf2ca655648ce8dbb22364cf41ae8dd5208e387477f9022a4935db473380c9050e244c1da821b1fb2242c07c84772202028404f94711e6e492496292f52ac645841fb83f528823b6490f95ed0269391e60f939316ae5714b378c272c423f6446a881d2db6391c90b4e67972e307c54191bb2eda2d5ca8c8f6123ca501cae796cb296e4e4c54b8d21190e166c6808cb11226086cb6a8cef1292399c80596fd12162c6c6e39025184e5b9478b90b527ae5d9c6778cb1150646ec5ab91e5280e573cb658a972726242c58d8dc7204a307c61396e52a323d84a5b8f17216a4f5c7ec887b103a348468088d5249a3ea48548fd911aa4b2c40e924d19de32c460f8c272dca2a0c8dd8b572a323d84a5b8f17216a4f5c58d9393152e34846809465161230d461e96e920de4854688945f291210f48eb95bb2406595c8f596a4a1532db482e906f242a3444a2f948910a256ec91e91eb0cbe47bc5848f692152497abb3c91118e6414c74090031cc654f495194892b7647ac8f78f69236e42bc68d8d0519ea55d4b558c351879399eb6a8e67122625246778b97183e2a0c8dd976d16ae54647b091e5280e573cb6594b7190e32c47ec890d16d62dd4bb3890d12265bccbb68b57280e2dac5ba894919de2e5c60f8a83237654647b091e52b9e5b2ca5b9393152e3f6443d96d5103a34846808cb10436202c46a8759249a51949658b091ed64e5c688945f10a210ec8388b1b01f211dc10a9623029a502ca4c5767922231cc8018ffb23b230d49c756a5a9be47bc67a8f692d4a46da9c7d3d71222400c6398d21190e340460f9599234a4a8ca448eb32b76344468992e723d610f4428843b23de480cb868f692b0246dc61390af187a) (ReplayFast.packedGroup 6 0x3b3c708912b1fa659245b5967b18fa4b74a448f031eaa54048e28c729d9f307c5cb8b0715062a5cb668c2723762d5c8f28f632f065b2cb729393186a30f448496f9225a3f6499f9003122654647b094b71e2e32c480c931b297651c28fbd4a523ee3b3cbc751c58f4e4712895cfd9267e424c6808d212726307c5418cef28ca4f5c6398c7b25ba44aca448d111a26517c97395bb087a475c8f592032cae47bc90391e91f9540667ec933f212634046909393183e2a0c677946527ae31cc63d92dd2a1252246888d1328be4b9c9df843d23ae406299fc91126061e9c46a86c3267d37f6489809d1bfa243ab90c91329764c6ca384dfd9bfa244c274964b05625db473383b512123f64235972f050e446c9f29721122637f4274976d1cce2e5c54b8b072d9a24247ec8b572daa0444b1f881d26fa52eca5397c712214df69c98c1f150633bca3291bb23ca3d8cbc196cb184e5b94a8c8f61296e3c5c85a8cb127ae244c1588287076a11ac6dd8d0109d24df4643891118e60c448018e63299a390486591672546443471e948916d656ec7b591eb25d655d467a8d051a3646e4bb991b7216e3454b63942309765dd2b90c90b2a5e5e62826c5df2f4e4132bccc7391212222c29990110c764ecc84191271dae4cd42bd903f0bb65e643c34dfdaeda399c5cb8cb12daa59ae6908c1f152e2c1c54196cd184e30d461e91bb16ae47947b197832d965b94a8c8f61296e3c5c85a939326fa321c7ec8909111614cc680966b1fa637f46808d21150646ec5ab91e5160e3d8cbc196cb152e5b3460f8c272dca54647b094b71e2e42d49c98c8712123f647e9964916d6524490a94891e063d54aba94df10161d64b10967b2e322c726fec90b163654bcb7c9069242a37f2b35cc1f184e30f485a8cef28ca59ac82bcd011a42307c85a8c8719de51949eb891118e6400c73192a320ae52246888d1325ce56ec21e920323d65aac8f795752e413bbe58d890b183e30d47774dfda91255d46fe5327aa02481c993549f86e6527a828c1d1076a06fc0e7905121725364488961f1cbe43da733c90f12265db410d8fd92daa166c73395b7020a0ac42749757277221eca6080a1299a42fc9af845d08aa55f4b8095f52a0e3d24117947105065bbc9a789111eee432ca45952b2e623f8c88a94caaafb2e5c60f8a8323765db45ab95191ec2479448995b709d255f4ae796cb296e0ac408294cd26be117410d94c127262a5c050975719de4ee42358e671a0232c47ec96d512162c7497296fd2c7e08d49228dc7121a2daca3890bd2e060a0c61396e51e2e5c3c4888c731eee398ca2190cb2126428ca1193d72b66479cb768c7b25ba5224add8d1923725dcc8db90b71a2a341467a9501204e2c2409394cb1c6238dc215534f903a1e9c46a87592d224d3c92655f5ae0253349d9846b05622434afa93d50b0224447dd8fbf121a23ac10d8ee30ee64aeca38875f2aaa02f47848de929953efe7df8ed71c420ed4b2890bb20ca5a848c982871b7537a66f49178a037307cb378c2721264f5c80d9710ae1f1e9c3ac970f0eea5a2aadbc913013a56dc4888e670b36244cbb6821b1fb24bc498d8da1277242fca6897012a965acca38554ba766086c9dc90bf0192552c72f94cb121a4f542c091351f76565476b92bb0ebe37a4a388dc11f6d534648995b712224bc4a68890aa5e356dc6398b97183e2a0c8dd976d16ae54647b091e5280e573cb6594b71ff64e4c54b89111a42399c2cd8d011962244c10d8fd92daa33bc978900b2dfa414c4858b1b1b8e40946138e6321264f5c82e93b32eda3f645cb96d51d02384479690670ee64d72740cc1f184e30d461e8c73150646ec5ab95191ec252dc7fd89111cc6160439c978f2e0230d4658909327ae4e4c54b8d211a02244c7ec8c1f15063a04801953d2d5631ec96e90cd29125ca4a2f937f277e49d42ee9207102e1f6cb2b906723ae23d458494a51faa1c94776505d96da41746de8c7b2b664b74a4495bb23d647bcb838e111d0a3f2c97391b7186a480c8579657240e388ab83d2dd291256cc84993d71a42307cb83918d24064efc9038c352cad4bc667795b718e62e5c60f8a8323765db45ab95191ec24794a0395cf2d9652dc7fd89111a42399c2cd8d011962086c7ec96d5121a2dac5ba92f127664f5439c8fbb186a5c04acc91a521264f5c8338e112d2a244c07c93b9029a11dc9d9890d27aa3eec39c887b103a3ccca23979f247e228486386850cfe21b291fd3b30b0221ec40e8e2125761d3c3af87e11d4e48fab4acb1b1b7a371cb379711184e406a978d76d16ae501c5b58b75121a33bcadb8c73172e307c54191bb2a323d848f295cf2d9652dc7fd939312223f64b6a8d211cce340465889130436242c58e80f92b8a4ee4b3782350452398c84993d725e2384426d8c3525d631ec96e96951d094bc6adb8c73183e2e5c54191bb2eda2d5c8f294072b9e5b2c5b58b7527262c7448595c52cde398c10d891301f24ee485f8dc71cce243467795191ec252dc7fd8d210b36340404f92f120ca5b545cb976d1fb232c44888c73183e59bc613970721264f5c43d89130622400c9d195711caa5c429d1c91120065b545cb976d1fb232c46398c1f2cde309cb83909327ae244cb88891106223f649d18e54a5e35b545cb976d1fb256dc4888c73183e)) (q (ReplayFast.packedGroup 6 0x24348998c73183e59bc73188eb103a22ec3d891470f5e2444658891312162dacbaf890d226633bc475881d11762dac6808c73183e59bc7319147122232c4489901b0bbe1f6c8f893f0aebf5d7c680901b0fb65b047335613950646ec5ab9519183e2e5c7b091e512162c749b497832d9652dc9818195030e24340c98fd9226631cc7fd891116d62d7c5ba8913013a4e4c6e38a972e0659bc7319093184e23ac40e88bb228e32c474c960718f64b74b09967b2a01584e6588d012e9d399e2ef93f0a6074c0c487574fa912544c7818fd319de47ba981d383260553dea04937f06e2177c7ab51ef99ea5bac6f191ef1a0253dab8ac9110f4e2354b8a4fc3a5463f0abb6c9c11181560e18b948aa607243c98189132b06400c1da8c1f2eda5d3c486900b172e2d5c5418e67160e3d8c5af8b6d16ea560461391bb23ca5e0cb6596e52c26242461a8c3d254244b49c4890b22122c6c82591f918fa4b74a8c8f61296e3c5c8498cb129123c0c9c98a971eb60ac47ec888b0a665b5431d912724123fe4b0153039eb65db473393031fb14e26bb695832e9e243448984e9271208742cd81112c7e399c484822b121e11cc7ad82b11fb2592c1da927324a63facad085e5006e4c0c1888f8b2dbe432c76c827b20523e8ca95891f1c3e12c424f8fa09eb75db4ba78b97183e24348058b571506399c5838f6316be2db45ba9581184e244cac19613121230d461e92a1121e0ac48dd91e52f065b2cb7295191ec252dc78b8cb11fb214ccb6a90b5242a5e8c1da9489152e3c0c9c98f6b2b663d6cac1974f121a244c274890f076a592c1588e6712125db47ec811108e6166c11592531fd61794a308daf2dbe3b6401b913d285251c46e18f049eb7242c58d8f5b29be580e4878d012c0611acbbe82871ebe33bc6dd911b23d633d48268d052be65702ac1c91312925db4ba7890d20162e5c5ab8a831cce2c1c7b18b5f16da2dd460f96d51fb2560c98195db1f124bac484890b0c7614cc445912722122c6c6908cb11226340404e8a831ec62d7c5ba958123764794bc196cb183e309cb7295191ec252dc78b912d212630d454b91f9272631f496e94891e06482480193bea413307c5419207241231cca9c951ea97752ec9e055dbadaa5db47ec8e672b064c0c60f974f121a402c5cb8b5715062c1c7b18b5f16da2dd4ac08c27186a30f469091bb23ca5e0cb6596e52a323d84a5b8f1712262424801809d152e56749c98f6b254244b4849890d201656cc929822b186a243c5b68cb11a0259249c895db19de54f40f593d72cae31f4ac98e511d2231ccb8852b7922652ec78a5303903a2424445853312224c0c40587a711aa1d64b4886050c824adc7f68f20ab07243cba7890d1226399cbb68fd928c2560cbb68fd91cce244cba7890d121e51848018c87183e402c5cb8b5715062c1c7b18b5f16da2dd4ac08c27186a30f469091bb23ca5e0cb6596e52a323d84a5b8f17196224244458533152e56749c98f6b254256cc90a9489235a307cbb6974f121a402c5cb8b571506399c5838f6316be2db45ba9581184e46ec8f297832d965b9461a8c3d1212567495092152a323d84a5b8f17216a32c4a448f031226243cb6a8fd928c2348404f9072a35b242c58d91090c76449c7ad94df200a56b48d68c732a3e202c2cd94cea0e724341158311121e36bc1da910d2c9211dcaed9113050e41cc67781e32cbe36eca1c8db5043a0852a30c3b5103a2424445853312224c0c40588d50eb23b843028641256e3c847f6946126a65364b4d95a8ae9f244c04e974ea1e7244446a90f29d9f243c1da9083056216044458533050e5cbc7d193e51d9e536c7dd93eca1bb244c1da82b109d231c46398311299a51c48b3833f21b95d3ebb68e6712265d3c2748fd9121237f4a97890f08d60ac41da82872c965df4bcc4dfdaeda399c5cb96d51bfa5d3c7cdcb0715062a5cb668c1f23762d5c8f28f632f065b2c7ec89091f3631cc731933f2726309c61a8c3d163a5be463d92dd12165b94a8c8f61296e3c5c849881d1a02244c48782b109d21604658888b0a660ed4143964b2e5e3e8c2cd9011299a4f9488694db16d659eca809085228e3b3c9f6d3ed1c4223dc43088f511925c9a767c775210d5d3e4878dfd0b024e4c54b976d1fb2399c484888b0a662c1c5cb96d515065d3cbb696d51bfa399c767574f92162c6ca9791090e724eccba7863b23ae3eec89390671c2223dc47a91f7160e2a0c54b96cd183e46ec5ab91e51ec65e0cb658fd912123e6c6398e63267e4e4c6138c35187a5be463d92dd2dca54647b094b71e2e424c65894891e06400c6908d0120323d54a80967b2cae2dac90184c12af64b846f393069f37222c299880b0f4e23543ac8f9b21863882bccd79922354bde97b8ed69d9f307c5cb8b0715062a5cb668c27186a30f47ec8909267e34848dd8b5723ca3d8cbc196cb2dca54647b094b71e2e16049c98cb1111614cc6808ecf163a54bc39c93b32e9e18ec8348fbb18e6419c7318e1111ee23d4b908477050e23ac484888b2d565244aa98da5279a5a4cb5684c101ba3f3446487030846551c779572198f647dc866972119dd3b3e6808fd912124cfc8018c1f172e2c1c5418a972d9a309c61a8c3d1a4246ec5ab91e51ec65e0cb6596e52a323d84a5b8f17272632c4b7c912d2126) (ReplayFast.packedGroup 6 0x4b0479b91050b36522c720958d1c2e0fd471e8e2d1c4a47d4995832f098612b48c78f57123e3bfc2f285df2896464c898551d92164f04981818f1226064448792c52a3a59ac9728b97150646ec5ab91e5163a4da4bc196cb030e2dac5af8b7527265714b378c1f2a323d84a5b8c352b324dc485a8c27187a4bac90a967b09d234840c98e11121a32c46438fd91a025d3ca6f95752532391c82b8b08acd7244cb3d84e9121e4c0c0c3890d03262e5c65893c12cd559ee68093c11226243c1da890b08ee4c0c0c78191258a0a1c6dd967b01f23ed410290a52c563cdcac692c11db234849728c1f172e2a0c8dd8b5723ca2c749b497832d9630d4acc818716d62d7c5ba97a327265714b378c2725d64854a8c8f61296e4dc485a8cb129123c0c48681931fb25b1cbe38b092532537cad68f5518e2503c19f9312ad8f56646139215216a32c4a448f03190e31ccaba95ad2d8e3d52be3cfd9260620740c3890d031e5f1ca324ed9acf64f04981890b121e11cc07c8913076a063c0c892c512ca0a1c7da911b1b764b0479b949329160814720958d1c2e4414852845d1c4a3b64bba84ad23be53d40f891311bbe3742b3dd303030e2e5c9e0890f2f4624340c98cb12cd632c45cb8c1f2606061c5b58b5712162a0c8dd8b1d26d22d7c5ba93c1121e5e8c9c995c525d62434b3d94df12124794bc196cb186a5664b378c27242a54647b094b726e242d4a448f031fb2243c239853310f6063c4898191258a5e841da8187121a064c65882871f6a446c6dd92c11e6e522c7208fe307ea1e2475b8cef28ca2184bd38cf51eca57cc9074f65990e3d928dccd051a3646e4bb991b7216e345490692e72416400c81789109b97244c1da8dcb1bf14f06981820f27815db6bb688baa783243c9e08fd910f64c0c0c9881d031e244c0c892c52e1e061c48688eb16d62a0c8dd8b572a32307c5cb8f6123ca065454b93930e724ecc2c093d5186a4ac48708fbb29fa22ec46a8e1111ee24446399567163636e4b1292a91b8e5e0c5ba96cb2cde52dcacc93711cc6567c690859b20354f0604e8912a037340448687391962244c5b5970120364f04677559f9c224ecc48693d50e724ac448988610b360ed423580a128e23ddc77182832b06567c97b911b207e4c42ab3c5810e721a0c34286790b36176cb0895670f2e45b2b87c90f26063f64b8793031226063c78a8b97150646ec5ab91e512162c749b497832d964c0c0c38b6b16be2dd4489818f03224b140c996131c2202749c98dc7152e5c0cb378c1f184e5b94975912d29761e9c6398c7b25ba54647b094b71e2e424c65894891e0611dc61a8f9b1a423f646779003076a0a1c8308dbb240e5b1c68090ccae1f24443d388d529f952ee4859303122653f4a5d8b97150646ec5ab91e512162c749b497832d964c0c0c38b6b16be2dd4489818f03224b140c996131c2202749c98dc7152e5c0cb378c1f184e5b94975912d1fb223546398c7b25ba54647b094b71e2e424c65894891e0611dc61a8f9b1a4233bc80183b5050e41846dd92072d8e34048664f9b950646ec5ab9519183e2e5c7b091e512162c749b497832d9652dc981818716d62d7c5ba89130326584c708809d2726371c54b97032cde309cb728f1725d644b48498f9b25ca218c4e18cb1121a3f640ca975719de5c3c6e693d718e64b74a449065228e4c9c8a3966f183e309cb7292eb225a4b74bab970f18e6424c6778c35121611cc088964b200e340478490cd22965b1ca809084ac971ebcb25532796124a6499350658b363e6c489975719de3f6465893030326061c486970f18e62e5c5b5818f03224b14b098e11013a242c9728c1f27262d5c5418b1d1b8e2a5cb8191bb26d22d7c5ba92eb1b9a21848328b092532481ca8091e52f065b2cb378c272dca44b496e948919ea5bac71195191ec252dc78b909327ae378c8dc8f69236e42dca7e88c910f623dc47a8d0112265d5c677890b08e604442c08cb1040a0284a66947122b23ddc9898ead1fc638ecaad94db1e4d4196a7e90650326061c48689132eae5c3c48584730222063c0c892c512ca081405094cd1c8251c485291591eee4c4cb7181271fc63b64a3d8063102606b46f091529f37244c04e8f9aac97592c7674f9ba606064c0c3890d172e3e6ab09c90f12260274b09930312262a0c8dd8b572a32307c5cb8f6123ca242c58e93692f065b2ca5b8195030e24340c98fd9226631cc7fd88eb103a22ec3d891470f5e244443d8cb116d62d7c5ba8a971b8e4e4cb81966f1cc6424cb0390c11cde5d048038c3525d634047848c7b25ba5d3ca80967b01f2452cb638e85297633bab03ca8323762d5ca8c8c1f172e3d848f2890b163a4da4bc196cb296e4c0c0ca8187121a3f648998c731ff624445b58b5f16ea4e4c6e38a972e0659bc7319093184e32c44848b0925ca5994b038c7b25ba522478192992a02064c0c3890d11d6065440e88bb228e47bc67791331222244c485931b1f6a4b02b63d5f32d8e369c9ce95b4ac2732c49818195030e24340c98fd9226631cc60f8b97150646ec5ab91e512162c749b497832d962dac5af8b75122602749c98dc7152e5c0cb378e6312222074475818f03224b1427492eb18f64b74a4495191ec252dc7fd90931176451cb0992e52eae33bc9eb91ef2a024a64584859b19de))) (q (q (ReplayFast.packedGroup 6 0x4dc0a497792c1d46fe9818195266a432c931890d076a55446788f472eae02745cb8c1f16d62a0c8dd9335121a43bc8df8f6121965d545848f631ece38fcb6594b724c632c46909303032a3d1c7e99191287e309cb728f1720de069495b918918e230d4944525b963646bc92d8e1128c6528caac96e10f563b8430e835d2eea5b3c7fb8dc921d652d4962969d1e6650fc05395e2a4b74c0c0ca93352196498c48683b52aa2496c7a35551ac424ecc79195511e260c448e05263a4c6061c9815263a606064c4898d01013a2e5c4858a8323762c749b48f671c7e5b2c93190cb266a2434a3b92e51f2a2c248d7969d287e307c61396e523923d84a5b8f17216a11dcbe18fd3260632c46438b6b1a4203e4b3296ed242a544c0d292b7231231c463d8205191e456479f57c3a6064cd4865890d032a064c7a3c91510f61d644709477103a244caf28f472f864abca4784c3293d5f0e40587ad2f85498e98192630336443c489890b09d20284822510fa4c6244c86593352606236c485819b0332443c27495f901f23c747a35263a4c65b6c4895263aeae244ab6dd6db21964cd448584eb056257e448a887b0eb2498c46d8ea71f52202c430927b0b3638aab6dd33521962434b6d819326055b6e48596db2eae244ab6dc913122a1d6446d82b109d257e443d95e52db5432e865820d2605432e865820f2605432e981819321954cae246848b062a0684489928d076a51c4ac6932b2ad9432e8658912a3232a0c7b1959d2321432e48890cb2606063c78a50cba66a245440e88d72196242429987270c1e3f7cad150cb8b36244c98190cb05660ab496050cb9226432c5cb9303013a4ecc0c389132f424cd499d8915076a244418888d72e36207443d93cb1a424c0c0ca890d2522554439c828711ee4a149a4909d2e2e3b6c4cb95951d7a15ec72686d3114e512a865c9132606432c15982ad2581432e86581872605432e48592e52196166c6398b97183e2a0c8dd890b163a4da47b391c91ec2244c488809d1b8e5a74ae796cb296e3fec99a943f1cc6424c48a88d72e362074981819510f6243447585811ca6309c5b58cb11a425e842c09335122a235ca3a8fe1103a4cec7138727132e2c24b3296ed18f64b749bf85dd0df21f2c8b250cba606061c2cd89132606432c15982ad2581432e65889112006321c6398b97183e2a0c8dd890b163a4da47b391c91ec238fcb6594b71ff6476499a890d12260ed418892e52e36348498190cb013a5e84ac68dc7073a5e44b4e943f1cc6529c9bf85690df217742ba93252672459429b8373268a12ec25694f5034e44fa9bfccef122a4dfcaec571bae36064c981571bae36244aa53cc8720064a8ab8dd71b12224c0c48a818f294d3c761588f1d09d211cc4b393772e5a06640cd93192e6a057ca498f770506560ca2190cb1fc6390c257958f2e625572b8dd71b121624449818187121a13a41588739031e4cd499088d7032a5d5cbb5932110f65d5c486873911ae3f846f796510db24d1c72496feaed75dac18883b5050e4fd4a38916722c24a14bc8881d262a4cac9fe88612ab15c6e15884e92e3657e499a887b2606063c46b8911032a3c7498782b12e3613a4afc9303266a21ec0c78911032a48647f0886110c60ed479a859b2f82513a987c311076a4fd42cd947122ce5e44ac19315261e4cac36e955924ca21849a0571b89d24cd415897a12e3550cea198f6b95062a5c9c98f6aab8b2c7448593932b89593e85e92e52c9d566626081c906b94cd699a820f26054cd6981820d266a027448953359a02307c61a8b97150646ec5ab91e5266a36e4bc196cb2b3254647b094b72606061c5b58b5f16ea2c6ca458d2112264f04487818f03224b14bd0951d121a064c6588c871fb22a5c6de93932cde4bac6139371242a42d4a44974f0eb25884b8c8b092b923bbca6f90052a263444689945f25ce10ec21e885128995d3e6808d211962244c64389112aea3c54ba78cef271d4cd6a458d2112264f044879303031e064496297a1186a54740c38b6b121a064c54191bb16ae546460f8b971ec2321c8f28fd92f46434c7da8a9727261ce49f28f371eb2166c5af9783266a2dd4b6594b72b3253dc9818fb525823b8c0c793b30322243c96290d3028a0a1c1da8fa32f123f6440e8187121a25943ac88d52c425f1caf48f4f1dae14dcbbb924ea9ef34041438913076a32c44888c7320064adca7b8ffb234a476c7e1548ba9163404981818f2782243c86e8a8323762d5ca8c8c1f172e3d848f291051b725e0cb6594b71ff6321c61a818716d62d7c5ba9599234a477448983b5050e0644962846b1b763f6443d97a12a3a24340c98cb1152e36f4b3792eb184e485463d9489191e3c0c6e587592c425c644848b092b925d5c7778cef29be4814add8cf523d65c2c8dc88611ce5372e60f8c35172e2a0c8dd8b5723ca44146dc97832d9656649e09303030e2dac5af8b751b7a59bc61392eb242a063c48790dd2a323d84a5b8ffb190e46948ee8cb129123c0c486951d0e723404143891303224b141da846b22365cbc9f28193122255d41888dcb21963c547af859b19de082c05091eb266a11447168f38a91702744895105a782244c48783b5050e4c0c0c78191258a11ac6dd911b2e5e4f94a8e8187121a25947ec81952f463ed4bc4814d0e72) (ReplayFast.packedGroup 6 0x321c68090f1050e11dca968cb129da31c499491dd284e344468992e710a210eca02552d876a0a8411a8dab12220e6c188952d2e56405c9fc8371094a48c49bd969f02720bc2a02d4052e1a42c2a0ac90f282a3484658953b172e2a0c8dd890b163a4da47b3910b16ae5e0cb6591c316be2a5c6e393932c9e52e46808f47050e11dc15083b529da31c47fd925312163d1c98c95992c42242c8858f47076a0a841438fd91f460becb9b95952241494e4868b6d24a60374115964920165ab488695c519de5cacad98da9185248d4b7290c9284d5056487890b050e5054486910b1fb2242c43e83b5050e3d1c40e82a908da566446a953b2c423b844858f47076a5494a9d81112c7e0e64154809f01425f247208ed520aa0364256935a9dc3563418f96e128e23b849218f9f12263d1c4308e1529aa4e2aa0ad4cd282956667a3891129da243a8dec2a908be3902a9dc913121e54ec7a3910b1bb233bc4848a8312162e5c8dd8b1d26d22d5c5af8a971b8e4e4cb2792e5030e2dacae2890d161246f46148f672f065b2c8e194b92dca3c5c0c78fd91a02432c6388cb12b32429c864939d259e3484a049426aa772c746e38b97150646ec48593691ece442c5ab97832d96470c5af8f47030e2dac5ba953b2972400c7fd8c7129da243a801d0031226063c7a3908f28e1400e489890f1962400c8858f4725da2e5c54191bb12162c749b48f6716ae5e0cb658dc716be061c5b58b752a762a5c9c991591d3230a4b728cef1fb2321c68090cb076a31c499491dd23b20c7c8b3859b1026533cbe48d21284e502497192a322e64282a13d1731f2d5f2618f97c9284d47660c79470a007442c7a38b97150646ec4858b1d26d23d9c5ab97832d96371c5af818716d62dd4a9d8a972726456474c8c292dca33bc0c78c87122231cc801932923b2529c9e98cb1291251c4abc922d2aea34849c251599226242c8858b1d1b8e2a0c8dd936916ae2d7c5cb818716d62dd4a9d91591e8e4bb422f8e40a2b33484487910b19623d1c976890b01f233bc0c78b97150646ec58e93691ece2d5cbc196cb190e3404143847721960ed40508c712a4a3cdc8b3820507320e848ac90a52c5647649a692a32bfa3444689843927d21054ba1534d986a3e1a885c90b1e8e442c9a68912a217242c885890d2762592448753b1a216243448593b11d5e52c42b78f291386235c9b5910b121a242cb7e8912a6d72424393860f10fa4dac7bf952128db191ca3653b1a216061c486510ba962244c4858f47221624249d8922f19de423c8809470a45f48bc6388b97150646ec4858b1d26d23d9c79494b122162c248d7890925ca5a74ae796cb239255bc8778e1101f2244c9d8809d2d325604a5c8ffb2cf24ae44878c8718e230a4b72932923ba242c4898e111e8e0a841da90a71a425494a1194d924e1508e708942322cd549611a84bb2a51508e48988f711ea321c6808f4707320e8440994232a4a47f475953b1a962442c4898f472762376467753b1a7622e5c54191bb12162c749b48f6723923ca4a58922f22162c248d7890925ca5a74ae796cb2ade43bc6388cb1122638446438f472cf25a64ac094b918523fecb72932923ba4f5cabc921518f6522464789091962244c6d5821b034e064497691712c563fe49c28d2108be4cb49ed9492ab333d1c4858909214e348448980a1076a11dc14390f1172e2a0c8dd8b1d26d23d9c58491af25ca5a74ae796cb239255bcb4c958129723fec643967918525b9499491dd27262a5c07c8cb11a023cdc10281ff2b3245646f88b6b2c5642c685892a32d5642868509512a14f244c15090a6a9ab5354843522f9e5238447a394ed121d53a66779319a11e3cf2a58cf291c223d1c48894ed121d511ea2394b0a14f117c7204f299e52243a8b1c91110163d1c16982bd22c65364ac64f2992163d1c14384771e5206544d686b90d761ad4aca890d2c92130406e822b221a245474590a708464c6441694e9245e01c4a0d914b0876524c8d894f92bba1e043c2874f0d961b3c73285b69e533d1c8788b97150646ec4858b1d26d23d9c8e48d01186a3ca454b8dc727264fbcae796cb2ade59649818d21246624546788fd32c9250fcb1396a32c663d1c8788b97150646ec4858b1d26d23d9c8e48f29152e371c9c993ef2b9e5b2cab79659186a48cc48a9649287e589cb518cf12606348487f90cf1e8d43fe48490ff1e8e0a841da9688a1ff5d5487f56339222244cbaa967926de30a46589632a1ff32bc87f5233921611dc1438f47103a48cca6c891305420ed4935911aa6073d1c48593031e8e0a8c485881d246653644899637076a459c16b8e40a607245470a8912a4d70b24ac653359226432e4a494ecaa27522478193852b72544a7a3cf47121d59e6484890b25ca2c745848b972dfa59e27a3cf4721964cd4484859b24d53d1e7a3820f26053d1e9818187266a24349818f472196064ca3b4f4792263d1c98184b5050e432c405933511b64f6424683b506424a340d0932b26660284ad34f479e8e244ab19cc872c653d1e6809303032a4cd4865890d1e8e5d5c1da88db050e498c5cb8a8323764eccbaa87392c423c8c5848f631ece38fcb65955119e2496c865890d2c42498c9d98f231a024c0c0ca93351e8e5d5c46d80f9237e080470894a32ab2192cb2294f11f3e)) (q (ReplayFast.packedGroup 6 0x235447587a7255e384448981950d861b14b4f8ee3299a1ce44e182a11f8a23543d3885f22de3d3a7e2cfc523e242027e2d4d71f8a49f4b0887cf20ee4cc481d88590ea24edc76b4ee3a66a3d1ab4fc9090e72086c15084772d3e03e47718283042a3b5c0a6853d1cba4462bd1c59b12260274bd191e52f3a18ec84588d511d61e9c95786c50d864c2639c97011e8e244c15090cb2612535cb0b9610af475e7484588d511d61e9c95791e50e7255a47088f4712260a8486597a321a64e94a6b93e5028a41b4a59821b0b365904b0851e5972e2a0c8dd908b2f3a51dc5ab91e512162c749b497832d9651e458491af16be242497290bd122655a4708809d2cf230a4b728f4721e20a8446a88eb0f4e4abc07c81950436085485f936f239e16042cd978f238652e478b94cd1a4223dc47a8cb121da34048658f3d21a631c467793e518f6536ca529508a8f35e7484588d511d61e9c95786c30d8a51e44858f4712260a8486993e52b2a23543d390871dae45be3a8916f0fa64cc2a3cd3351e8d422e7a39335122155a6489890f2ad2422c7ec979d28f24cd47a34f41903a23543d38f4710163cb49658f410eb24ecc3be87731d2e39ec3e387e92ce951e63d3947910161d64a6454cd854213a422f94cd26c13cc6484872711b61e9c4058f311ffe55acb1c5569a11655a4baa8908aad355a448a8f4721165e74a3b8da3121955a6487908b2ad25e743d3921b0d7615bc484979d0f4e5db44868727030e183cba388db290e486ca3c887d11ce238ca36938b2a42585431d90952c82448c7c08fd5100e5272b0ad76d121a2074b0a8909121608ac06e974b1d165ee4089853327cd51b6484872728d955a64878f472f3a422c3d388db2eda486c40e956905422434b0a8195121608ac06e847701f25d2c8898fb91d16445c9d7957f1c023dd40b18121023e386c13e903d29a60b6abb6c8eb0d6a5db2845cf47121e4cd4488579d92265e74484908b1fb25d54b66579daf3a3d1c84589151b462432ab5cf470f0655aabced08b1fb25e74b6688db0ade5884a5e8f47121e384448a908f29da4ecc7fe9608a97b5b34b10979d121e52f4b7093b31e455b8648783b51e8e0a84143908b1fb22454b6688db2dc24cd4ac6916308c637649ee9374a2c73d1c8b182c9275552f61da8f4705425b34b10908b1fb21ad4bce88db0ade18eca5e882d105220ac79190831dba149c29e942124d24c7c42b8813100e203cac694d925ae23048c1869d1f8152f6b1088db297a5b847c987ab2b1a3b5c84188130a4e49a29bad6b326e9422e8458912aed318ec43e9769233a511a845c09d21164e0c487508b9292422a7accf591b71422e487908b121a13045b68b9727262a5c9af8d212f3a321c6808f47150646ec87882a1076a30d4a0b8c3521162db44868b9727262a5c9af8d212d9a321c6808f47150646eca038f4721162434b66979d266a368c46a95e4a80f2d5c80596fd23ca501cb1295172b6636e45ba911f2cde30a49b790972cb2589c78b9215225a47746d18cef19624cd4a898f9718e2344468992e718f610f48f9541792122c1ca0b91092b3a3db4b68909728ce5b2c8e9962726e24c845ab900b030e3dec614936f242a44b48ee8cb12a26537c9008b1b08ee08ac81955e58eb2202cb30856f103a23543ac887b27665794b04508b921e422c61a8f472d9a4d7c99a8c71076a0a8414395512242061c2608a8323762d5c8f28cb1172e4e4c54b881d11aa3484bce8c871a02086ca0396fd2b9e2c6c6dc96cb1b8e470cb2c90251ff63e1c8ee8da319de4144a9796212b2a4242828c759101621ec8289587252a54a408180ff1e6e56a48b3977526a60e8416c82d7281244eca0f95fca1172424bce82872d9a4d7cb10908aa243243cb66935f2c425e7414391211e8e5b349af83b505420a1cb10979d0436598c84784630192495c8459111059a0b549d55663aaa22d5ca038f47266a31c41da82a1050e43c45b58b972f3a2a0c67796631e8e0a84b66935f2c425e74a9795952121598e584959d2cc6546407c969f2f123e8c18f918722cd4486484908baa5e56541da8f470542207484594b522360bec89053a5829a45228f9cc8f23e5424643e952f0c760ed414396210e72207446a908b28424244a5a888d111e47c49d28ed72716446c3a8865b0cbe198482693311d1e50c279ed08f1e79546654191bb23ca501cae796cb2a32472ca5c8ffb2d9a4d7c6589393152e34846438d01163650cc61496e52192509c8ee8d111a26517c973843d08762144a02569f81f2086cb4f962eaaa35544487569f827a5a7aaa8c6b52f3a5b341da9550a4af027ca245129850e0ed4894535f9226243ca668f47055211ac14383b522364d7c08b92572d6d4d7e7a382a9076a11ac143911b09d20b2c9af56b7ad6e0b04ac6572f855211ac14383b522365cbc27481112a4a3ed40a68149013e5334720935b058612b4ab68f532c5d5d661519758ad9b243c489891121963d1aa33cb6d16ea2434a3395812d9a47b496c93a8ad9b2d5c9c98a9715064094b66579daf3a244c04e89131292244c4858f4729d2243c541890b172e442c8dd8b1d26d22d5c5af8a971b8e4e4cb2794152cf230a47b397832d96470ca5c96e51e2e3d1ca9d8909237a3484b7e8b6b121a03e410d82152c7e4b946d58b091fb2) (q (ReplayFast.packedGroup 6 0x4bcc87a53e79fb2235c4878913076a3d1c150908b0642166cbd7890927ce1c9c865958d0a5a5904809891110263b6c2b793d91d753f668459597121e0a1c86d890d12260ed4ac88f4705423f64190958d014248846cc82d32d693f6684595971226553c67783211fb2207454191bb2d8a4e4c54b8f591ece436c9d691c916da2d5c945890d201647ec8e58b071ed63dbca5c97af121244240ce8c87096e34047a3890f186a3ed487883b5268a589c58d91a92d1e427cb519437122231c49ec88d52d0e558464791c727a63ba4b33976911f22e5c658920129124814add91eb2116243c1da859b1e8e0a84190890910fa5ebc6808cb12b1a5e5440991dd299e482c77292fe9dd3422c86d890d096e565c1da8321050e0d742cd97af033a3ba481a905b2f9614ecbba8eda9dcb3b94b155437a86e50b41f09470ab2f422cacb891512265ebc86d890d1e8e243cbc6863b0ca62424b848f84af1b422c86d890d1226565c48a8f47121e5e34b598f84af1b436cbd7978d1226422c4869597122a51a47988910ab2f243cbc695971226432c7a3578da116244c273978d21b62434489908b031a560424c8eb4ab0330d486d890d20162db454196c527262a5c7ac8b5725162e5cac08e9f2c4a56ccb478f47121e43c48dd8f67275a47ecb13909f2392472ca5c908b12265c1448890ed2c0231c4b4391ff196252247818fd911aa4f64a6b8b1b2f5e3bdc40e8d0119de56ec8f592d311ea4ecca9f91130eb25a44b0c92011612028cb9b53b392225ebc77b8fd9103a24242cd9736a5a7436c4868f472116244cb8289111fb223549ec94d72f5e3bdc40e92d310f64ecc796880b25964934b3487730a5e43cc3bb8f410b4e159c88e8e2920b63b1c8154f419222235484593d929ae2074bd796c525a63d0443d880b259659a491e90f30b5659c429d87cd0faa1762889cf472116436c48682a12e0a24448768c711962444c7ec8d01240e3fe496f929f1e3634546888d1320fe0c841da84392b1a57fc409822727225022815c53b2056457274fd0db121a3d1c489890f0542422c0c697af096e3a7ab82c4b72e0a5e8ca424fb5921e3ed4a7d8d9b22515ebe489890f2116436c486890b29f65ebc1f09470af5f027c486890b0456067423b94fb2f5e4ef49dd50dba1b6244a8eed1dd253e46d47b48ff31a2a56e490650dba116436c1f083df28e1436e84590db09ce5ac286dc91321b6422caa78914a1b7244c488908b21b65e6c1ec8f472822515c4879759121248dc31d972f2a5d4bfe48492ff1e1a3b6aa97d52f2d8a243c46a962121164f642cd9308ae5f3d1cb97890ea8af422c7a390db07b2242c2369457121248dc4878fb52a5150467a390db0552422c1ec84b50642243c2358287076a54da86dc9132116436c1ef83e128e1436e48996c521b6422ca08890f12222354b1093d91c6a166cb80952f0c764c22b80c59b12125b1439c97011222235484593d929ae139c7a3890f054258841438321076a3ccc72b958d27ca3b6c4098f510c361f3c74493ff1fc63d3ca018f5d2302495c88d86a1230d38d6845819321b6139c7a3890f05425b14a088739122223549ec84b5050e166c19083b5268a123c1ae8e351dfe5584ac6839910265a34a9b94b508ce11d4a4096d90c7650bc73556d9a11612d4487828706420ed41ae8eff268a139c2cd90db1e8e0a84b6294110e72244446a93d92b1a54dc79994b52db24f947f182cf0bb64cc42ef91e10ffe36dc82d865320ed39ae7358edaaac355844885411a822244a78dd1b51fe63da2a08c90b21b73d1c845890f1222436ca0880a12a53064c2739529054211dc25a8287076a366c78d914922ce436488d81431ea64ee28b3c4b51e36051c8a45529846a12cc1dc9528aeeb3d1c15094cf076a5dd2799c2a1076a3ccc8b38fa505823d7272bc9111cae39641da96352eeb20348b3568dad1a244286dc32121b555863ab87ff2661436e23b83b5050e12d486d956108ee0a849a297752495444e23a822f22254a7e68d929ea3bb33dc6824ff39a423fca8dacd2123695a8eb5191dcac0358048ed5201a402243a92bd25712255ace0cc96b29def205c77b4f5389223d4aa9bd5371f3158d6b1a8910a85f242c31d8739285d50469ec881d11aa23e4a085409a8123944b9f508ba1165e34bce508b921e422c4868f4720b224544898da3266a4164baa8fd89b47368c48453359e8e4cd448850598b364164bce94770f4e2354b2496d1121218ecb6594d7101643ccb0f94dd0fb21f3c7f456cba66a3d1ab68d08b122624347a38da3172e422c54191bb152e4e4c7ac96d12d96425c8f28b091eda5924ace9467297251dcab48cb1122623dc47a8e111e8e4ad49f98c29299a5b9478b90c9266a3d1a864cc71219231c46908cef11aa5e743d390ed1a023d1c40592cb21e6586c3f397010e625b5ca5295f0a56b51dcbce87a7256a202cb7a948ea3cb422c489890d1e8e368ca3b979d2ad2270c47b88f52e6e4cd47a35649a1162434485964923ca5bf4484979d28ee55a44e188f711ea5cde3d388d529ae21f440587592e6e14cc96590f32e2a48f4b3095952e261fac3928f26a3cb4cd47a356fda116243448596fd122551de7a3933512215e8e04f8912a1175e7484597a328ee3f62bd1c59b12260274bce908b1e8e5e8c8f289092ad2) (ReplayFast.packedGroup 3 0xbd7809b12255ebe48997af2116436c4868f47121e11ac15483d906420a1c1da97b12d6e446abd7c91321b6243484597af2a9e193c0ce863b1212194cacb84b71e8e0c8427396dd2a7e4a547e78f491b32243c1178491013e028415083b5278e57fc0e6846720c5553e845954f09ce244aaa7d08b1226553c8459597121e0a1c86d890d12260ed4ac884b706424d147a382a12f5e3f649e188d727ce50b4488856f27b256348ab83991026457c050933306f64884b57953701fe4bcaaa7d54f122950b614383b52b2212dc1909345285a45a4b2f947106de51241f0921125e7)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808400400600000000000a000000000000080008000000820000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808400400600000000000a000000000000080008000000820000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808400400600000000000a000000000000080008000000820000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 53, 59, 87, 103, 157, 159, 205, 206, 218, 230, 235, 243] 0x808400400600000000000a000000000000080008000000820000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

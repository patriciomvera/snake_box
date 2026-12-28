import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xee1cc33837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd159b244)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xea1941a825)) (.fork (leaf 0x17a2844e895) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x103e003fe)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14224446889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1298a2)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xb155b2b4)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11c63126e)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63dc79873)) (.fork (leaf 0x19224444809) (leaf 0x145683286))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12689c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3345688d)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x110619268)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf8dea25a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x11e88c)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12be50278)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd85a9248)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2844f89b) (leaf 0x2bf))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10a60d418)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2744c895) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf05d9256)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb956b236)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13a8c4)) (leaf 0x1f636c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2744680d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe3dc024e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1722dc5a8b3)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11562326a)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b62744d893) (leaf 0x152874))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfedf63ea)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x120890)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x133e6027c)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 37 5 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d239454869)) (.fork (leaf 0x1021e43b875) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd4da2246)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0xea1cc1a833)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x107607262)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x13625449883) (leaf 0x14a864))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xecdd2254)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xb5563234)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x139842)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f63cc59873)) (.fork (leaf 0x15a2744688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe0dba24c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x14227c4e89b)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1358ba)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x14620c11803)) (.fork (leaf 0x1b22644a889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xfbdf03de)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11f88e)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12fe5827a)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 17 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x12622c41803) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdbdb035e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x20238440861)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10d613424)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x4e01c)) (.fork (leaf 0x13e2644b893) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf45e1258)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13b8c6)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19e27c4788b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe65c5388)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1a233c668cb)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11862926c)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xee15c1b817)) (.fork (leaf 0x1b627c4d88b) (leaf 0x154878))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x101dfc260)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xcd593242)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x13666527e)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 38 3 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23a4728c9)) (.fork (leaf 0xee19c2b837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xd2d9e33a)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x13a2544681d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x105e04262)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a228448889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xeadce252)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb355f2bc)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x11e635270)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x11e23445883) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xdfdb824c)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba3544e895)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x11161b268)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722644b889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfadee25c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xc3d802fe)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x12de54278)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x1021fc3b83f) (leaf 0x142854))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12581a)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233c2884f)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10c611266)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x5)) (.fork (leaf 0x1aa2744a815) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xf25dd256)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xbc5712e0)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x10a16d) (leaf 0x125e44274)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x128820)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba354668c5)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x116e2626c)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62744d81b) (leaf 0x153876))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xffdf83ee)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcb58f240)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x134e6227c)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(bitC h 53 0 4 (by decide)),(inc h 33 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfa1ec3583b) (leaf 0x141852))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd65a5348)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xda19426845)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x2b7))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10960b414)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x110a1f)) (.fork (leaf 0x1aa2644a893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xae15429813) (leaf 0xee5d53a8)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x11b806)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12263d272)) (leaf 0x1be36c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x17a2d4568a5)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11462126a)) (leaf 0x1e636c69853)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x15222414809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x12f82e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc758730c)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13e84c)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1f63d4798b3)) (.fork (leaf 0x18624c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023f44087d)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x10e615428)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x6a054)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12d8aa)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xc05792f0)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x108a0f) (leaf 0x129e4c276)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19e27c4780f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe75c738c)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11a62d26e)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15587a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x102dfe3fa)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xcf597242)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x108175) (leaf 0x1376674cc)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(prev h 38 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1dc33857) (leaf 0x1408d0))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd1d9c336)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2844e81d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1318b2)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a224446889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe9dcc252)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb255d2b8)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x102169) (leaf 0x1388c0)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19226444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xdf5b724c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de33c5788f)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xd219422825) (leaf 0x110e1a268)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x2402803004003004)) (.fork (leaf 0x13225c4a889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12e82c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc357f23c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x12ce52278)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(bitC h 51 0 0 (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021f43a86d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd95ab248)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xda1ac2684b)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xd619431823) (leaf 0x10ae0e41a)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023e478881)) (.fork (leaf 0x1aa2d44c895) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf15db256)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xba56d236)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x125643274)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19a2b44680d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe45c124e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3cc5b8b3)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13683c)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62744d88b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xff5f73ec)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xca58d240)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x13466127c)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 33 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021e43a869) (leaf 0x13be70280))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd5da4246)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x2b3))) (.fork (.fork (leaf 0x10aa13) (leaf 0x108e0a264)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x13a2644a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xae15429843) (leaf 0xeddd4254)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xb6565234)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12163b272)) (leaf 0x1f63746d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x12781e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1be36c4f89b)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x113e2026a)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x12222408809)) (.fork (leaf 0x1b22844c889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xfcdf225c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc6d8623e)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x130e5a27a)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x18622c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdc5b1360)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023c440871)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10de14426)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x5702e)) (.fork (leaf 0x16e27c4c897) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xf55e3258)) (leaf 0x38c3986b0ce19031c43046))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xbf57723a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x128e4a276)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1478de))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe6dc638a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be36c678cb)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13783e)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1025fd3f8)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xce595242)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x136e664ca)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(prev h 38 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23a472869)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x123896)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2744681d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x106605262)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x340580a012223846010) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12a824)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xb4561234)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x11f637270)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f63cc71873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x144858))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xe05b924c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be35c4f897)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x111e1c268)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x11620c05803)) (.fork (leaf 0x1422644a889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xfb5ef3dc)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc4d82302)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13d8ca)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023c4778e9)) (.fork (leaf 0x2022043f87d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdb5af24a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xea1cc2a853)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10ce12422)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x7)) (.fork (leaf 0x10e195) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x12c8a8)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x126e46274)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe5dc4250)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3946a8c5)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11762744c)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b627c4d893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x130830)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x121812)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x13f84e)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 33 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3946686d)) (.fork (leaf 0xf61cc3583b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x124898)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbe15c27847)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x2bb))) (.fork (.fork (leaf 0xce19431843) (leaf 0x109e0c416)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2744a893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12b826)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb8569236)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x12363f272)) (leaf 0x1f636c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x14585a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe35bf24e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x17e2dc578a7)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x114e2226a)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4e89b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfe5f525e)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc8589310)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x13365f27c)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x13224444809) (leaf 0x1438d6))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xdd5b3364)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x17a2b44e88d)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1348b8)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x72064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf7de825a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xc157b2f4)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x13c848)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14224447889) (leaf 0x148860))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3cc728e3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11b62f26e)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x14227c1081f)) (.fork (leaf 0x13a26c4681d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1035ff3fc)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x122894)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x137e684ce)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e23a4728c9)) (.fork (leaf 0xee1cc2b837) (leaf 0x140850))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd1d9c244)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xde19c17827)) (.fork (leaf 0x1422744a81d) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x131832)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16224446889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe95cb252)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xb1d5c2b6)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x138840)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x15226444809) (leaf 0x145683504))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdedb624c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x17e2bc4f88f)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x110619430)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x610a212422843084)) (.fork (leaf 0x16e27c4b817) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf95eb25a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc2d7e23c)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x12c651278)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 16 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23bc678af)) (.fork (leaf 0x102a03) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd8daa248)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xa213c2684b)) (.fork (leaf 0x14227c4d81f) (leaf 0x63e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10ae0e264)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023f478881)) (.fork (leaf 0x1aa2744c895) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xf0dda256)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb9d6c236)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x124e42274)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19a2744680d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe3dc037e)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc5a8b3)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x115623444)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762744d88b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xff5f725e)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0x10813f) (leaf 0xc9d8c240)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x133e604be)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 3 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 3 (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 37 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021e43b839) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd55a3246)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1328b4)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x107151) (leaf 0xed5d3254)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xb5d64234)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1398c2)) (leaf 0x1f637c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e638c69873)) (.fork (leaf 0x19a2744688b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe0dba372)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba36c4e89b)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11361f26a)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x18620c21803)) (.fork (leaf 0x1722844c889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xfc5f13e0)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc658523e)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13065927a)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 10 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x14622c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xd219c32863)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10de14266)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x5602c)) (.fork (leaf 0x16e2644b893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf4de2258)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0x11d88a)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x128649276)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe6dc6250)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba36c668cb)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x118e2a26c)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xcdd94242)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x136e6627e)) (leaf 0x1ea394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 4 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x105145) (leaf 0x123816)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17a2744a81d) (leaf 0x15787e))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x105e04406)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1a22c448889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc214426811) (leaf 0xeb5cf252)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x11a804)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x11ee36270)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f63cc718b3)) (.fork (leaf 0x13623445883) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdfdb836e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x17e2dc4f897)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x11161b434)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b22644b889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xfb5ef25c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc4581300)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13d84a)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1161ef)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12589a)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb215c2a853)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10ce12266)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x85)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14c868))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x12c828)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xbcd722e2)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x126645274)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19e27c4888f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1288a0)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da394668c5)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11762726c)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xea1541a815)) (.fork (leaf 0x17627c4d893) (leaf 0x1538f6))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1005f93f0)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xcbd9031e)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x134e624c2)) (leaf 0x1da394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 33 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x124818)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xea1942a845)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x2b9))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x109e0c264)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2744a893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xeedd63aa)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb7d68236)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x122e3e272)) (leaf 0x1f637c6d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2744888d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da394568a5)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x114621440)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19222424809)) (.fork (leaf 0x13e2744d893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12f8ae)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc7d8830e)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x132e5e27c)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 37 3 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f63d479873)) (.fork (leaf 0x18628c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xdd5b324a)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc4087f)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x134838)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x6d05a)) (.fork (leaf 0x16e27c4b893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf75e725a)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc0d7a2f2)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x12a64d276)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe7dc8250)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63cc6d8d3)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1422741081d)) (.fork (leaf 0x1422744d895) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1035ff260)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x122814)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x137e6827e)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 20 3 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1dc33837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd259d338)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x10215d) (leaf 0x105603262)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16228448889) (leaf 0x149862))) (.fork (.fork (leaf 0xe214426849) (leaf 0xea5cd252)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xb2d5e2ba)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x11de34270)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1922a444809) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xdf5b736c)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x17a2d44e895)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x110e1a432)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x640a813024043084)) (.fork (leaf 0x1422644b889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12e8ac)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc357f2fc)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x12d653278)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1de33c5786f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd9dac248)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xde1ac2784b)) (leaf 0x14227c4b81f)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x133836)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023c460881)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xf1ddc256)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xbbd702de)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x10616d) (leaf 0x125643484)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e2444788b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe45c1380)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f63cc5d8b3)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1368bc)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xffdf825e)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xcad8e240)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x1346614c0)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(prev h 33 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd5da4346)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x20230440841)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x2b5))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10960b264)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x10ea1b)) (.fork (leaf 0x16a2644a893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xee5d5254)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb6d66234)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x121e3c272)) (leaf 0x1f63746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2344580d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe25bd24e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f636c5d89b)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x113e2043e)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1322240c809)) (.fork (leaf 0x1b22e44c889) (leaf 0x151872))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xfcdf23e2)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc758723e)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13165b27a)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ee3d479873)) (.fork (leaf 0x14624c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdcdb224a)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023e440879)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x10e615266)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x6704e)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xf5de4258)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xbfd782ee)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x12964b276)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15e27c4780f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe75c7250)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ba36c6a8d3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1378be)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x102dfe260)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xced96242)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x13766727e)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 19 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 38 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d239464869)) (.fork (leaf 0x106a0b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd45a1246)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ba2744681d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x12e25449883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12a8a4)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xb4d62234)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x11fe38270)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f63cc69873)) (.fork (leaf 0x15a2444688b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe05b9370)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee35c5b897)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x111e1c436)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x12620c09803)) (.fork (leaf 0x1722644a889) (leaf 0x150870))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xfbdf025c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x11f80e)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f65727a)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 1 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2022043f861) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdbdb024a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xee1cc2b853)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10d613266)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x87)) (.fork (leaf 0x10f195) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xf3de0258)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xbdd742e6)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13b846)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15e27c4788b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe65c5250)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be35c678c7)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x117e2826c)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x13e25c0f817)) (.fork (leaf 0x17627c4d88b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1308b0)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x121892)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13f8ce)) (leaf 0x1ca38c628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3945686d)) (.fork (leaf 0x1f61ec3983b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd7da8248)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4d897) (leaf 0x2bd))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10a60d264)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023fc78881)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12b8a6)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb8d6a236)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13a844)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe35bf37c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1622bc568ab)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x114e22442)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfedf625e)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x120810)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13365f4bc)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 37 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x15224444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x12681c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba3344e88d)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x10fe18268)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x79072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf85e925a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x13c8c8)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1a224447889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe214427811) (leaf 0x129822)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb0d5a2b2)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11be3026e)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x15a29416825)) (.fork (leaf 0x17a2744d81d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x103e00260)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd0d9a244)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x13866927e)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 38 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x144a1edc8bb0da60eea1ecc63712ca18ba1e5c8bb09be0f263eb87a6878b16f44af85be87871c6438d88ca878322cc1df856b0ae207940f486d70d261bd21dfc8b30b5e257c2d641a39676068c59e43bd8eae180c270849286cf0d944908366877722ec3a787d10f590eb63aa81e484cb099445b43a78bfe22fa080c1010af222f21cac8b703d20ddc3578712869308d41a44393911218b21c3c8b1038e01a405d438585d60ba40f34383911a21ac410889a8703198433388ca86ff22fc42e897b10b10de64588075038e02ea1bbc71d0e2e07a21acc45d0e3a1be21aac31b07ad0d4628b88b0869f0c9c20083cc869b146c45843498466078a19cc0d901b6079a19bc3cd053f0a8414f81e286631c4445b431f91620bf403580b684d709ac13881e6862f344c6914285850a2e72189c28517350c461428b98860f0a145cb4305850a2e52111c223156d0c0e1118ab485f7088c55942f584462ac2178c223155d08ae1158aa885df08ac55342e784562a9216cc22b15450b561158aa0847f08fc54542d3847e2a22165c23f150d0af611f8a84857708fc54142b9801629ea15ac25314490ace1298a228563094c51042a984a6287a153c1171405092e12589f2854b092c4f8424d849a279212ac24d13c508a64ea82550452271a14ec255138502264568088808b22b40224037915200da149c8bb0f4a25d43d44291845e0e42147c8bb0e9e1f443d1428d916a171c4a285c4851713cc4498654851322dc1d8821d04b90a1e2a88553119501ee03d81e2850b2e440008b9284df18ec31e863f0c8207a4136c7310e6a232a134c1ed0eb222e40358060849f22cc2da893d0b65090e14a82e9041e0b8a03cc9fb13fa01e445c423f94fe07bc540422b953a2a7c086c57f021a22d2113ca8d11fe2a3a112cab9026304c409c88b30b2e22d2111caab03e62ab208cca6b14d228fc47d8a408187030c52a400b8016299452a8221001608c41298a65023228545128a370016094c08b8a650232299c5268a4f147e29045198a2304d2284a110ca2911f228aa08cca55141623bc506400b84da04641298a27046228641278a09049627e41128223044e08ac11f82210016348468f89888017002c4cb42218442269211fc23f135d08ae11589bc844f089c4e6422384462772112c24313d504661298231022e092c1268a3b147a28ac5128a15142e283450289f313ca09bc1148225138a271c4e089b5023226ca137c9d50a562742136c2530462045c5288a53147e290412b8a37144a285c134ca0313f623a44fe4257948228fc51488f71455095612a89b103d626ca12ac2251369094e50d81f1143908c608b824f140d045e1298255046208a411289d713b227444e289c7138226d408b89b284ab09344f34253849627d2127c24f049a090c4f4424f849627da126c9df00062782125c9ed03da27ba121c2230462276a111c2270446272a113c22b044e26ea115c23f045626b211fc23f0486347c68e89868487002c4ca423f8442268a118c22304522722111c227044626e2113c22b044e26aa115c22b0462347468d89848463002c4c9422b84422682114c223044a26da111c227044626a2113c2270452346c68c89828453002c4c842278442267a112c223134e08941138d171a2a25fa113c00b13190896110899a8447088c1128d191a2e2602112c00b131d088e4ce8221915a2662005c8a913150026004893b0015082e0048939001508260048937001508060048935001507ee00489310015001e00489170015001600288db000d07ce00288d9000d07c600288d7000d000e00288d5000d000600088d3000507be00088d1000507b600088cf000507ae00088cd000507a645788ab118d079e45688a91189079645588af1185078e45488ad1181078600588a10011072e445800a83871b3c00341b58d9a001a0d9c6c9000d06c63628006834f1b0c00341978d7a001a0c5c689000506263438002830f1a14001417f8d02002a0bdc67f001505e62c6800682df162c00341678b12001a0b2c587000d05662c2800682af160c003414d8ac6000a09ac4cf000d04b62638006824b13140034123891e000a090c48b000d047e2428006823b11fc003411b88fa001a08cc44b0005045e2248002822b001c22380048227001c22280048223001c2218004821f001c220800481e7001c21f800481e3001c21e800481df000c21d800081d7000c21c800081d3000c21b800081cb000c219800081c7000c218800081bf109400440dd8822002206bc3bd001103561dd8008819b08ac00240bd84520012058c2270009029611280048147088c002409f8442001204ec1f10001026e0f78000813307b40004097824a001204ac1210009024e08f800481230474002408f82360012046c117000901ee079800080ef03bc0004065813e001202fc09d0009017604d800480b702640024059812e001202bc09500090156049800480a702440024051811e0012027c08d0009013602e800080970164000404780ae0012020c053000900a60288004804f013c0024025809a0012011c04b000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x1ac14c80608883062c220441783da105a1dec1ed0779162e45f886f0fca215a1a7c34f117d108e0d981b5049a108a263c2e112420b8a02fc0af03da020c14c8151098d0146028805f05bd162617288ed05bd161e45d87a512aa1eb22c2c909037d002633e8009104a1f6c44e43fb87f622da050c1f10141160e2e088b48b03171c45a43d387a622fa1e6c3cd117d15fe003868285830b0445c457980021a42100c201105d15a63fc88bc884f082c21340bb817622c228ac51511610226261808883eb00040fa448d800612322b3c715116d159638988b68ac71c3c45b45618f5a22ea2afc7a5117515763d388ba86a70d4c45e42bf857e22e2161c2c311710b1616288b885930b2445c42c7858e22e22a9c1f30b1d15460f68060816b02d445840bf817e22c205bc0b7116102e605c88b08a631eac45d435b86b622f21abc357117914be0f785668a5b1e8c45d425f84be22da295c7fb117914a63fe88bc8a4b16cc45945218b5e22ca28fc7ff1179099e13388b684bb097445b451d90b222fa28dc85d117d146642a88be8a2f1fd445e450990be22fa249c85b117d119642b88be879f0f3c45f42cb83da124a158c63d07b109364b986f8806b00d423288b281530b2c0548a7314ea29ac5348119049a02a45398a690a9229aa126c8b101c2295452c8a45049a08865148a2b09ea22ea054c5090562295411082b114aa145c28480a9049a291c51682a9099601e4152825509ee0a744df88e11381145e1588a550a1222c45208a4501520932110ca3f148a088412640a9945202a45154513846e08e40f1451191761e8c4b9847088572bb42e88aee864b0c940f1441b8012106c215444d83d61b54239844c89ef13dc4e942b185622972203c40719cd143e2038ce48a130ac452f407980f227fa265c4cb141d13f60b8890102e909ce6018273180913ee59d86431679127e59d864916790ae637e86fb1036118c459803511610ace2ee814903d200140f342a796ee19ec5ba428396922cec48a8b3c84c7300c38f8c0484af22c405b88f30169094e0008295095508fe10e8368846322fc1f488cb10ce216a115c8b1017e237c05d416389820e4a0b0c16302c2078a113c4c10a65088e23a8477022f098c45b4101876e127a07fc1eb0899030e07f8101116502ce60182831809002e11384fd044608ac1258a9b047e0acc153800b022e08c41298a7b14d229f45148257018628ac5148a6b14d227ec4fe80b309f622c2061ca03142e030c5158a6b0a3e2832061ca251426288c51c8a4d01862982153c2a714660ae408c8a4885670ae408c82b3149a298c0058a7c89fb0894561422795ae2b5427e8ac5044e2b1a27ec24b152e0bbc18182d3844a2b02125c2d309fa0ac4531824b0566293a27eca790562297452a8a7714d623f453442b18496292c5248257049b08a4517424b84520a9c51a4229856213f4284824b049a13dc114450980f2280227ec4cb142113de27b89cf08f2274227bc8b709ee274423b89ce89ef22d44e88043139d136e5c18007170913665de8005177d135e45d8bcb04762f3226acc73061e31d2269c4d3117a330440e8cbe89a732fc1ce8cc0880f101c67183e719c1101e45e840689a3340c1058d04856b342c0048d0c85670a9c51c82b5099608c450a42a78566134403c82a689a3132c50944cf9762087c5d744cd91760eb40f286db0f4506be59d81af1679132e50584c3141913265348a6b0aba156c0f444c780da0182262c8b9052a07e416444af917e217442f875507c50d7619181fd06b912b63df845f0dae1bd2255c217046e07d20cbc8bd034e065c3fa44a98dee1bf422e819703d1129e31f863d06ed129604081e685230ec414844a387ce22f224fc21d06bd127645b830d007b00f412e43e790e20f9c45f44998a6e04b424ac54303d1124628c88b0891f23ac0b9448b833603e40ba44898672079c01880c0833f0fac0cf8170890f22f41cd832306a512161b8837303cd0cd605580ad03c50cce19a833303c5120e45b830f04cd1206397873903d108ee36f823b116d04b629b812d0a6511fe047809706c911f61ef832107ad11ee3fb88bc88e31ea445d419d833a079a233c075016d113e2de88b4889708541b8844986d2240c1b143d1852e0f42223c8bb11261d5c27b87a2834b2cec0d28b3c875b1d5c1d644458dae0792221c8bb0eaa1b5c3d24407880e22e2220c701030e1be221fc64f1195098613088b6887b2bcc58441a19676068459e43d5896a18ca18dc31b07a90fa644183e8887712541de416582ca22ca21cc56d0acd10de667820119a10f2e45d87bf079510d636987aa85db31341768c4e8867220c44383c28863309c61c41fb98fa07ec63f442999da10a2217c327079910b649683d2879722ec26f86d30f5625ec1e54209841233da214c20919e9104e20988b8861f1f7418788b6884b137c28a43d587be0f52103c2070a71108e0d981b50de5107e45985b90b7616c2103c9430a7505be10386a9117905960b781650b59105e26d849287a30f7c1e844159176139c44987a888270b1448d82c68823172c2e788ca881f32ac1ba8cac880f33841f98ce287f71c544a2871287f31bd44b886f2841333c41048cf287ef181c30281e487db14cc4a8853483970f6431681cb07d3221c46543e38c0618040f243dd89c2)) (q (ReplayFast.packedGroup 6 0x1afe10c81f48a9b13041f643c5878a22d2031c07d00c5152e2a6854b11950a3645a85c90af60a322eccc23186e31142ec46bd86ee07a435086fc8d231a4437e46bb876a158a35cc27903cd1ade2e481e88b07172c2c1469d881e32ba253c0750d390516576814515dd0f5659d864d167909566188c4118a108a61bb84a707a90466114811904a91ad601a845f016d1abe18b803500f1178e5f08bf680a32bb42f18aee805302ec05b80510052079a355ccab102232b2354c0bb005202da0a0caed02822bba17bcc4d05ee313a353cc9519411a9632881e88d472bb42ee8aee8d3f2c4c58d469d81fa05b234ccb3b0ca22cf20abc63302ae18b20aec21b06bd056e0ad815d03c51a560a7815103c50cc645b856312de0cc2349cb9f02de2e82345cc69060231aa31dc8890982058c0ab86328bb317641fe85db18c2177c183868a8b0318ec2c0469192821bea347ca6b14d2039e07380ed03cd190629781e48b0319044654121988a315208ec121023a1602031c0630aa1159e45b837703d21abc2b3468d90360d62345c5e5191a1a2c64b8ca3195d1a2e26a83130412143c169842906051a262c8859503c91a1e58d8b2e8d0b18fc31946838fb2130423a853282cf11ec0b3851e8d0315ec31e86348cff14f44a68536823f1bd408f86fc8923116c2a184908cfb150425b85388cf3117c40d86f48c9712f416544a38cba192a1fac3f5094519ae0f2864901fd15d62ba88110a2d199e26180830a65196632c864b8b2619522ebc3770c96175a331c4b50a8214fa32dc45301fd19262cf859d03c904ae09581e28c8b130c04385328c871a5c35585788b37166c2cc81e48c73115407f402b8056119a0d9c529036611ea312c69b0af1187e1968319064e22f430ec86f08c9185e47582c687cf0f941f38464864b0c8c192446791620734233461583f207d2309c21b03e90c6e18d88be8c2307f40fa43f380ea0b021f3c3e707e622f2180c3011171182649f88b1006a1f0405b80751171181e3f287e703c9175e1e1864506ed16c63f286b10af10ff662a8c5705da31046148c30870706b40b5429187320c64148436f86de0ff41b4420b8f7a082c3338382817322c405f88e7017116ae204810906bd16a66168c428b4f302460f42a5854a2fca2d1cbdd17e5135e5ee8bf8860b0c1426b44f796822d5226dcb4116b513661dc8b2a89a72c5c59544d1962e2cc2178c2f1161108961128ae4899f2b2c57244cb844a2b7a259cacb15bd0b6615384db18150a9e15284d917e90a9625982a505b20a9c5d344b3899e2f7a152c4b3054a16ac5b644b3887616a45ab443b886e169c5a144378772168c59643b9877213dc58c43b985e2134c58542f185aa0bc457a42d5844a0b54570422585760894566406183da02ac035815d00c10ace2eb814705650c560f684b3087500e618a803880930ee40244229845216c212ac22914b209542688a70857708a415d84cb14b5101e21b84068b5b10dc2d644d589aa16b22f9cca9196917ae6538cb48bcf32a465945e5994e32ca2f0cc8f1939177e6478c9a8bb7319418845d99896316a2eacc4918b5174e6258c588ba3312462c45c7984e30ea2e2cbff1829170e6008c148b83300460b45bf85f62fa2142cb61050916f65b182848b772ce45a645b9966e2d322dbcb39169d16d65888b228017002c58045b380162bfa2d8ca59057508a62d88229146116c65168a46856b33ec15a430399f20ad2177ccfb19fd0b4e67c8cfe815302a4574429d81522b9a005c0a900162baa125c29d159d02a62d882d306060bbc054824b153116c614e8ad28b5f0a7456842b599fa0ad2104ccef0411101e66f84068b5b3374203450f99b6143a21bccbd086d135665d8436862732e4189431198e20c42183cc6f060d07ee63681fb09aa31da0fdc1fb1901136e5f884d9899e2f6a17dcbad05f50bd65d582f485cf2ea417344d7974a0b62267c2a709ae13645d184cf1765136626c8bc089af135c5e7428596e60a1215ecb7105790aa65b782a8860b2dac15242a78b560c1426d8b69054e2de226dc4db170d16ae5a985a9967e169e59485a3962a13de58384d395e20bc656e82d5844a2b2215dca6f04a90896268822505e20b545488a6d057508961128aba89a3295c265ca2d148501e64e08078862f26fc03c42b5862e0ad42688d08856b0ad46884317862e132c2688d0689970ad46874437886e33342698cc4886f10dc66a43138626332c2698cc2862710dc66943118622135463d431183f63212183c30709aa31e2183c1fb19050bee17d8307099e2eea183c4d917910bee26b8bd685eb0bd417d84cf17710bee26c8bc685eb135c5ea42e785ce0bd42678bb685eb13645e242e789ae2f4a16cc2d905ce133c5da42e789b22f0a16cc4d717a10a1614282d9054e2e0216cc4db171d0af618982bd054e2dfa15ec4db17190aa618882a9054e2df2154c4db17150a9618382a5054e2dea152c4db17110a7614e82fb01522a54173429d844a2afa12ac25505ea0b6415e8a9284ab089455e40798552132c03c82a504aa0a7427b446188c200d445845a1998e0ed466445978fce15bc2fb852e866f22fc1ff83368b1f22fc201833680f722541c8813d00f512ae0f6806900c1123e00084aa8917066c07c848f09150f461e888be887307bc21c458d83da) (q (ReplayFast.packedGroup 6 0x11ea349c29b0a21178645f846512ca142221dcc030e6e3012188c43b0bc10b9e18885e085530aa4173429d853a2bea334c0a915f9178639c85e085f71ce464c42f585ea1a4c17d8bea8c730bd45f3430785ea2f920e9cc63060d073e0e788b303a619a44584187830e1d1202cc33b067e0162290c51303c60c943b244e9815a13a21f9c8b907e20fca1d1c3a30a4117662ec88ba8c23165431c449981e6126222bc82706320e42229c4531162115422b8701116516c63a985b0863b0c7410d86108e4308cc19487208a771d4429d47438eaa1d0a226c45508990c8e191829503fa123a267c317099d0ef625f83bc8efb2224249432b86520cac0f144e789ce19c42ff84a2889f318418341c988ea113a0e0c1c9038223223bdc1c702e1177e21d85de8ee700d405f427d84fa1dcc464447785aa0bc421e814115b1010e02184771169013e027805302e11de6458806f04551cee62881fb8e76317c0fd405d900e32b202dc05b00ca05c202bc05700ba05c235bc5cd0d6d17f633986548bf717f42fd81e48eeb007c00e868f0e2622c2387c70f06251dce6018281180909f66028c0304fa1c7e13188b6888b300c4948c0485031c7c14088b685a30b4461e43d38db211121e7c8bf079e24bc1e94563916e1f5c23a85628a671f5c29946318c66257431844e989d222c23b6c4e1093617bc3b640b18162079a02cc48502da01640b9470d964e13ec5978b448d6722cc22f870c82ef0fc403a81768bb722c452085da80fb300c60280b304b209e40f3838500fa131a0d2c1a5117513a645d84e90d650eee45d828f12a60eea0d2c56112a614b20d1c1a5034623220cec19b03391dc645880a706f11dbe1f283d6872712fc30183928e9b1d343a881e48edb1d4425f82ca8ed72cec59e849f0ca6232a3b4c8bb09e61d9a141cb4b05062c9c597411d8dee06c408e81e888fb0a5c201847c8ecf22ec3a787d30a21098645b8117123a09823b2c217052a1842057c8b10cca02ba309c3290c2515462ca845101fd14561ea869903d111362ca844c815f22c43df845f0a29020e0578082899b22ec266852c816b010402380b48107020c2a847638e72325a3b0c07511711d7e45c82030eb11d7606185168eb70b8448e82de8eb322e416488e70585147e28f88bc86a70e6c1a9474b8dc2000c0f3451f8ad2256c28f4749820e0d7a3a3c0f702d91d162d883b1116d133636e84cc8e871f9431246c9839a05b2359c7bf0abd189636b862484ff09fc464466f8d660da2325c8bd03ca181c36446178f820b022c1c8b704c6303229dc4ed0c95052645a866f0b05051e5768aef028e05240f344c5852a07e430b84c4892b150424a45378a6e252c29d409382da024c0b84741821a0d8a39fc4750a6d1c8614a821b0c29196606681e68a4322cc1cc88bd0aee207c29044798cea1962021c04308f222da2edc11905761b2c52a42bf9172176c15f468b917201d439083f10bb724ac16045d98fae13cc29645af8f820c3c2b045a1916e208c38d833088c7168434584631826309460685d888771a2c2ed41fb8d1607ea18bc3170b5d0c16349830485cf1a4c1734079862e01e421d8b5a85eb1a4c17a45bf8d2616fa14ec3170539092e18b824a844b01e418b822481530c5c05442a7862e1a4c03c82a6854b01e418b86930549136618b807909b110de18b8079086d0b6603c83170d260b6460f44cb80f20c5c265473d80f20c5c21d8b5485e30c5c03c82f085ab0c5c03c82d485770c5c03c82ba82330c5c03c811887730c5c03c83b9166116d600585b489ab168426a44078b42101a2d6c5a10b590c4e2d083128bc3118c2f045df88c6177a183c68b060d0c463458c6706211cee2318c8a8e73118c646416f82de22e239ac8bb09da1d5c2964731827604f40f1472992160e4224cc10f08d21262393c30f0fae1f4c45b821d05b5028e05181e6805b00b405b4725967606b459e4721917201d41f882be8e2f22fc2ff88890a311c560e385848e2729ac2a48a6884ab22e461582ed04a91c46061857702e911c621084708e1f32c464f8ca08e1b1994290470b99561b8465641d983b2029c0df470980f20c5c16a843d05e210ac56d47078f8214c2380c1cd016d119e458803305fa119a253c3f1094d1bc61398bf717b22f822f9c4630d16324c45e8bef116e2f8c5fb8c13184a30d46228c5518c20c1c6468c970be6325464581fb18be31446208c3118461bbe6068c0f04e62f642d145f38b42329434e85f30b5a0c4c104850f08521bc22d9c62f12c218b2005c3170b661c0456c86af0dde002a380c29d00151abe0a08ac488c7321c1968c88862f2a340618a8e80f301e435788b108c60c5a349c69311711a2e6358c690d161f2445846f19a020ad2377c24b01511ba627684bb059518e6278846f0c711b9e2158ac68dcb0874371c3b106bd0c6e45f83ff06351b86408880f03d10be617c82ff11911b7e3e08586805722c401586948dab130c26082de8d9f0c3c3e982e48aeb15d445e46cd89e211bc07f46cb94d6038453446c98d3611ea29cc4ed09e2079208dc539023614ca363c88908160b92248c8b10a86116c24889470a291a1625a868489231244458446b83d211ac24c46c58a8212d429c46c38976105a1cec81d07391b06459881b0aee0efa1cec39d117906c637b81b10de9) (ReplayFast.packedGroup 6 0xb4c181470d8e1a1fb241bc57b03d11ffe535852914d11f5608c84b28f8b2fec3bfcc110fc11d4e1f2807502e11d2e23a86770efd0b765ec85bc819b033410882dc8d872c4c58d84d10fa9171e6238c548b7b135c41287eb04c62fbc2d14305962610dc27b87df06090ace59d8b3d035e1f120c5c2b315d9038e655874b195901b607580e30d850036009800d00d9061e0c58753030d0396077860101c90bd62de82f4850b0a1417a45bf8b7a16fa177c2850b7d082610482ee85a7082416943e187c2171a3f1c3e1186d1f861f08c34853b0a743f140a981521f8a15ecb5f05791cf657c87e081631f4c05845a78b4e22ca1a8c351117503b6458802f01da02fa334c669117d138e2cf84e288f313cc23c44c5898a22e2231c49b08c506b60d688b08cb71b6432d41f583ee07d218ec295063917ce2ef85f289cb29ac53488370d1d0c1639e830489c32d1426d41cf97ee2d1c3ff407980f2073a135c4e109ca0792106c8b704d6079c1068264908f10f426847eb981e1faa36ac4fb16890fb62c482e50daa0c3c1f6484588d214f2032c06505b921062618726907f11b4246483b83e61ae241bc0050a510a9626482a4906712640f4482f85f6328a2c1c0bd03cd11163f584450b0520b65fb88248fab1f540d08b44879f0f3c45f482b96ba0af23c6ccab0f1a32b2414caf70fc1209e351851485670acc5774825981a1faa410c06f02d5201e5a28806903f12cc21e481d80a601943ad423b847622ea2f7c5ef0dd1201e5fb87ff96b2073c5f047fd887a2c723fdca550e260ee23fcc43d09a50b861c282e08877300c602843b0e66232a3fbcbe317ed1fd662087f3981a1fac6184279980609e4602450f8a1e1faa3f7c48f000a14523eacb1d164e1c3459787d4894b310439d42e185ca0b8410884a48fdb2d640e74659887a2c74597405585ca015432c47dd947e22c452a871309b10116021804488b7116c37b45c999561f7465645a78b9215cc29244298852078a152c2a5054e169c377c27317b11b162d185a68bdb17b42f781e48d870f8c361452f8afa14ba1abc35711790bde56c88b509961b12179c2f703ce31341798c4e8d8b10f437382208a1f2fbc45b8be317ee1bba235c6c508d5103620684010a11123e59d81ab167911de0f881e888c717bc3614429853e123a1adc50f08510d4626f87d30a6108861ad822108ed0a6e14d835108c517ce1a8829b0be51c261ad82210e11169e14d85a680f308841ad80788b8f0a6c2e34431853610c2112c22104490a96110835b05491366110835b09b110de110835b086d132e11084ca8e7b08841ad873c85e308841ad82f085ab088416a41198442046221ec35b08790ee61ad8221077116d61ad85b480170d6c0058b11164908261a8820888530d4421447eb8536308a3f1c35b161d1f861ad8b0c87c30a6c61242d987ea0f8423242a786b60a6c11082a70b4e195416c47df83422c9a3eec78d03e21b823edc3f50f8e0afa3eacb471626134a3c7c7c70f1d1f261c288b88f8f01d445c47c58352232226dc4db039d1f0e18787d305b903de07b87948cd3124c4be86688f771f5c39f47b981fa1e5232acbed088a2fba1a8cce9081633aa141cb3505050d3632486750ca906b61a8893f069906ae0d681ab03cd0f3e0a983ce86b72c0c0aa8b0486af0d6c48083568dbb1d8c65146db8db61b740f2412b826604aa27bc4f706090186042829900c11ede17188f105c91ebe17e87ae8e9b29ac53485590aae232a2bcc1e50e9a15e22edc22114aa1c4c16a42bb84420aec2ed47b5860e2fea3d8c2ab05c90aee38982ba8c231b6430847af91720814345465b89ca196a263c2eb00fe131a043c08705b51eb60e78b4516b11eae14a81e285b70b6c49582dc8f4f1e9c28c42a984aa07ea0e7c1cf05510c160e78304857b073c15e45bd839e16f2142c1cf05090a9e0e782a6854b073c15242d9839e0b623d4c21d07f51e9e4b185088f4b0fd428446bb8812020416f420f87621aea0fac295041e07d23d1c2fd117102c618786cf00aa02c23b4c76911751e7e049838480ab0b9402a82da8f3b15744bd8530879722ec3eb83ca80db03f40e2869500da05b234fcb49050613ec34f479587e205b23c7c3f510de05b23c6c37b06fa079a271c46f09c517a657685e915dd1d2e1be874a8d0719dc34146b99806301405986b88cbf22ec29c81e50db214c232bc6570cbe232a2fac00503d111e644985f508f11d2e1bd874a8ef3015c3bc478b8092022a371c6e307621e26048836881cb039407485910ada15f42b4476991261da23c3c8bb0fa210d208bc8b704ce238c08b463d8bee17e40f245719806120460245538ae218f42e485528cd31e0428c41cf96ce073c5b240a98cd202a437e8ae2815302a457d46fd95da2bbc56d890f15b10a6e60d8c19053622e2271c4e30cb515a630386408a53153c2aa81e889df1be430486fc8237130408d40a5819a0294163403391620bf4019825689d722f42b4896b0a51028627584ef03c9013e0f3819d00e6015c02d804f01411e1608083b7043a24cc1b0478389ba19523c0c29b11711dfe3ec854c8ecb05cc3a2c8eb02e91ce645d874f0fa614b22ddcb3b03562cf2164c8b9058e23ac164442787de109a1e7c8bf07c20f3a2dbc5bb0b6e2cec59e8b33122a2c9a380c8bd10de)))) (q (q (ReplayFast.packedGroup 6 0x50445a444590321114412447d883a11f23f5c40b07fe14723cac0750f2915ae0f2856b0a5d0f5e20e832707ad168e41287eb0caa168a44dc4f7113321d42f487ee840b22e417e820482c719dc2be816290b70004398465d89da12ec31b42278fa6089a2b6c8bd0ada147c34d81e4886b22ec3eb8434805b22c403a82fd038e00b21b9c327083a1d721b1c32710b50416082837306c5181630286750cb91d760a9875c912f0cac372419f80ea067a43dc2d3084208223aec2970eb921565f788b70b821714377830689571a5425547a588d21232331c88910a9138e36c84e28c5b19dc3314589916e085c3d242e385c61624261840b0c591e9611b825c8cc711d43eb86628e3322d456c842b05bd185e34f882a8a17142c16545d78fae1cd224bc757092d013e00b801f009d0f1e1fb842c85ef0bdc2694337878e0b6a0b9c3f510de22e40ce804f011a05ca197c015001e22fc19783368b87009c0f3409d80aa0da204cc09d0132185a109c21306e20d922e0c5c10b8619545fd44b382de1bca21fc2bb0965051e38d8719028e10fc2eb43d58f7e1b4c1ea869908b70ddc22d86bc8ea7008400d84db11710ae643d82b885bf2b8c414409f813e0b7a334c4df1481125603a81710ea61e921e3c40b0f020f1c33444259162125421241d583aa076c46446ad8796290234bc2fd0fb507261da83b1039222da2bcc6ad0d2e15e22d9c677098216ca416cb331691202e01380548edf201440588ca8aa715ec2a94745916e2fb4131882c863722fc14b831a880322fc0af84008b37091c5ec42278cee089a295c52b1179109e0618745084d157e2cd855e88ef17a423b475d87fe1dba217c42f117d14ae061875d12fa14aa1e6c8bf07fe0f3230ac2170c291b3636c86cc912b22ec3df8786880322fc20083cc911f22dc5f786b90b8907260e488b48d67206c2bb86b286ab0f7c1aa43c991761b4c1e4488b80ea03dc290487f9036145a43ec67509e618da43dc96b0ded14be344852e90f30c3452a43ab87560db41b243a185fe0e820d5c2e903560e123d7c7af11710d561ff8354885f0ffc21748779166117c360447780a211dc0a145fd8bfe17f23e6c21505bf0ba416f451b8a3622fa3e4c29708c9146e303886f0a351bee37b896b0df51cce39982c48f53087c3d4450985da31421f2c07502da1e3c1f285088963242c0ec43cf917e0c8420e83ce894f0eb445f41cd839a129a24bc49709620b2a384c21d0b550bde15d82f684431c2411088b28d87007400b87810f921d6a335c11302221ffa333c4df0fa6081a26ec1e508de19aa14ec29d15da02a41258ac7158a243457743a5873a0e9201bc03711650996132807885e30bc436141e185e21f32059c0b3116d01ce03988b8828f07840a344a38cce22da216c4dd09450f3645f842d0799146e45f851b12f21192374c7570dd1215e328885690eb006c00b814290e7008400e8142859322e40ff82e9059121c601a80b6804f099c013825c8f130e6439441f983f222e2127c573049d0bde17b8788890f00ec0a24427818615bc0b943f3917a0fc445e81fd090d0d961b4890506c90e861d08426840b22e410283f283f307e4160486d916615ac35941ab835603e40b5407380e60bac162408380d6020a3bec30f0a2106ce45e857710de06ca38bc8bf11261d3c3be897d0e2d21ae30388be90d321bc28e4867912622ea163c8b9052a07e4163481f87ea0f9428d448b82960714245478995b222d44598ac50856207a1afc78906bd1ba630186e8892322c43df8490907722dc1d8821904b919ce33981e68fbf087437147cd8d861fb23d8c72502851d6645d86db0bb11cce35483848e2b21bc30388608d931f342ae4487917a03f4243426f8d921cac137469f96362cd434f42a385461ec236ac04308ea0a22361c2bb062e2b8c4148b1d07721b5403c4265886e20ea0a3c6470bad051645b825f124e09920a1caed15de051c459842b116a05140a144db870a1d6221ec1510e2907660e3814b03b101e615d831715c620a4259843d0d862c4c21b80790fbe136a396c5bb09c91b262c0872d04dd19ce242821306d1199e186828882f31ccc0bc44a38cea128a2dec0fd0d9109d6159827503510e0e03783828abf19cc2ff865c84ff199c2c6427b8862174213cc3d30abd06be09981e283532cec59e81af091e06a413d827e816720942de82790166123c27b486589021bda42fca6b0aae29a23c1c5cd0a49197632e87828efb22fc2ff877c8287050c0f3485d866a02da39bc09502d518be1ce839088c332dc18941798e6e232a02ec05d195500de230803682b305640bc862e90b70ffc3724859968a0af242bc64d0bea06aa3e2c3070f890d2e1a58c9288770aec21d4855898218ca429cc1107c11f7651f88b114aa1f74389885189ee13ec18244d9860a136427d84f68877133c41440078876001c13e418b8d321c940c541f18d7207c42b84819916e2fbc139882c87d320641f4484f8c86079231bc4750a650c0e18188ba88071454001848e856b12d431b420984120ad214fc403053e0f5a424c2b309ed20ee27d84da83a731440e948138c722fea214c83b0ae10fa640983e886670ccc214456789860b6a198c8b706ee159c23683308c83192432045bd97de22dc5f185bd17ee2f641398824860713d43eb853085a7) (ReplayFast.packedGroup 6 0x135465782d30bcf0c4c1ad42fb85f6179a3b1c2fb19491d163b185e68e671d8c65245d5988a17522dccc4518ad134626885b88017002c2dc45b58b6a16e22dbc4d10b6d16b600585b68a5f16d42db44d599ae1352259ccd70b590d6e66b835a875f224c45f43558e6622e20bbc01902ed03be1d7835481d303a4077852e8773133c1dc4221899e088224bc5f9092d08b611684b28dfb1bf412a44cf8576133a358c06303c5089611288288c7f10c42e945658d6215920a1cbd90285159645b87d90ac9116e5f087451861106e3df845a880b02541b34355880a106a0b0c16106a90f262fa84e485371f041e4405d80ba0a6c143863e8bd32f6445b8bed04c61f1204ec1e7042a0272042c08509ed050e5f0874480a301442f4814287fb22ec3e787b30ab9019e61e83fd00ce3112302cc3d0baa174462282ed185201e2033c60500ce18b212acbed116e204c12a47e181020bac3ad47c98f021f22222cbe317ee11122facb3d0c9a2cea14fc021003e084a078c0f101e615c208ac113022a15c200bc0170032084a12ac2630efd08061008805053d050e2fa814283f709540fd463f995632b402e870b101a152a15ac63f05691ede32181e88f5721cc272479d89e61df20adc8b3158a01440ad4789908e068239bc5a318611c7e57188a48e13209431646fd902617ca264c051099101e65f080788da31ff442346b996361f8203cc5ed00f118e60de8b508ac31f042b042c38da20b0a095c12b11650d5e45e848506ad187656c88b50216132c37e45f38efe1bc431c41a183421eb2284c50903f5175e45b83b1113d16c62ac8b130d3d163e5f085d689d721fc45e44d79176137c3b3447197c6135a20ac2990f550e7611d855c86df025c39b433d8c3a22fa168c90b037d0b0e34d85b0853f200c0f4429b995620346564255987a0952109c6b90e3d0756429806707c1070609b88b5085a04bc45941b785761c645634087843a10241868086834710ac0adc7d50ff1042e56c87b6810b11dc3fc40798efe18e4033c65517ed012e025821d076222fc0af813d0b1d012e62e88bb010a0c64204821d020a019c35c83b10426050c450848502162b6400588b50756056c4588a3f0e260f2c18b8bef004e2b8c187830906160c34414873d14aa15e436c86d7196e0afc39484cb0b6e2f641cd839d072e0d043fe88b3158a068c64982830ff616fc42c888f0f6a214c025874f12f61d5c1d688b9185630f434484eb10da0bb423e85d116a201e41828cd70be5012e18c8409043a041403386b902b622c41e5810b15b2002c1d88213028628fc18b8ae3105215e42db88bb09be1efc04288a1090a009c18782bf17b21c4c1868a5509961ff414185bf111e2fbc18583ab06121ca41cb81a307362b143fd88590f6a214c1a08c9306de075419e833f06760e7465b873d18ba1c242078c9f082a11c45a8813103c204f45f08bf702960a7c66b829b03820b440db86bf03c607b402583d310da05b20e0c1c1037d056e45c832300c21cc2042c319043a0ec4384823b046e08e4289815b0b1e0214187873d1162018445c4085881208741d883190e1208dc2898085047222ec11d82c300c222e2161c8b10f7e0b0c45c473d9176137c3df879c8d871efc1a843d190561ed2161c8bb05b60f441a84067802e102410e83191142041436188b906460e1419e833b0e62019c14c82c288fb057c23e46c3881222ec040821d06320ec43848729047608dc11c851302b6163c361873d00c222e239ec8b109be1efc1a88531061e0b6c45c42bf86320ec4117878880e301c415f46fd8ffa1b9c26743d18e9e22fc0b083d08b1f22fc193841d0b56163a1abc8bd06320d5a15dc2bb10521cf437e843e915b211c3d68599115706843f148a98496049c56248a794aa1c4c26548a590521abc08c48a38ff21abc26948a187620d9244fc21d061a00f243bc82b10a900f645b8513007a078a200c8bf083a1002428c66510ed1fb621f87f88ea31f443a88776866322dc3e883308fc72c9c3fc47e1965e216208cc11910521cf437e87d48f6f1e14571873d0e322b1c3ea443b91662b14215843a8283133c3fe8ac70856050456246178b6a185a112c785044918e660987e08c5b304c3f143e198260f82302cc110fc5170631c85c08bdb18e45fe4307860e17022ebc30717f90af65a382bc8b332d1c3f6429d853a2c7a2bcc29d1641002e14e800a815302a458f456d81522c82268c0a90015088611084d089a7088426944cf84422c7215dc2bb099d0c5e15d83168233046426742e38f6e0b8a2b5c57903c913ae2cc860489bb17b42b542f18ada13aa050c0a109b90996178826489cf224c273456f89be18b2213c56f084d013e00e804e892f13b424b43a18bae22ea0e4c3b303910d5614b835483a307441d040838532020a361c74f0d851e9e3d388be8cff11a433f46178b6e185c142478582320c5a30ac8b905fa07fc15f410b82161e122accb2709f620b206cc0d900e20302259c2950c29084e18c8212886f10dc428419d890212ca09aca6b0ab229a205dc8b1060202ea092c125026a18ca037c01f002e071c0ce806f029613f244ec8bb0f7a22342ae44db91720a5c26d417781f606740bb4509985622e42d48508866322dc36983308bbb32ac656880f06f62bb4577887508ee172445985dd0283)) (q (ReplayFast.packedGroup 6 0x30f4176812083a715f421c41cb917e0bec28c419d85da074a089c2ad05561e7a057c44f024e0b9c2078c91015d00f6097803c816710241d8821d004e0b8201ec8b1022622fc01e80b31176139c45940b3826e22d2057cc950ec6179c26a8c9f114901b6204808105d61aec033c7c30d2500f608988bf11620674097803d187a22c40578b5117b228fc18b8b1306260bbc0548ac505761a7c41583071636044c45f8c5d07962fbc3da806700da00f404388b880cf2c9c5978c9f117204dc65b86e718561664059843117c2019c1548605080d06761e588b680db22e45ec80af025e2d4452a88b1158a28fc2ed805117c200f418b8b1301520aec34f882b0bda22cc036842b0e2604dc56c830506260bbc18381d518ba044c65b8bd917c217b416e80670c0a327c20381fa80db04dc45a403d822622c4057806d025e22ec1e088b9077a072c45b805f007a08dc398403d916e087418688bf11720ec445983510f7e206c22f84a304ce1274021832b027604c401e85a70cb6094c18a819c878304dc45a43bd839622dc1d88113117e22ec3a788b1015e01b409788b306a21efc40d845f09be1b0c3e9821d047604dc45a84c1044e039433382230cbe0ef428084250d421cbc379435190361a6c25642fb92fa124a0e5c8bb0da6044c45f874f11621efc1a841ad802e03c42e4414d843a009a093c44f05ce20bc3e2842105f502be45888bb024e22dc08988bf015e1d3c44a88b109be22ea093c14d0096049a0a6c113117e02bc45d88b10eda04dc41488b4815f02bc45b88b102260f2c45f40af815e012c09340af82261cac09788b3024e22e417680af084232dc5a88bd9164e28fc18b84fb09a20bbc21d856d0ab220ac18388b10936324c2158ac5187a327c2078c5d185610c42e887d9024201e438687fd087e04dc56c40af815e22dc4588113079622fa057c11311761cac0978127117e32dc5a888b10936324c56284cf11621efc459866508be0f7410585f109be124433b8611035a110c05783c103ca13742a285270a8e205c0a681ca899f317445f88b114aa0f2c5f78c2b11722f645938a3f062e13ec26882ef11620aec2b6855910560c1c3da84310d66133c2ad472b826e22d2359c8b918561dfc2adcc9f081e19b2267c0790ab6133c386467d881208e42898109112d049e45888bd024e04bc24d4127917a22c409388b4827322fc1bf87c90d8d049e09c81270cf90d8610e83b706c106b60d688b089431b0c45d41ad894206b2352c5c7089d126e42888b287bb22c424d83dc8cfb1acc4594653881e3242317c5150e561daa2e3c2ed0b8d150632686a489a71f4c33e441f8e4a107a264cb13158a2c9c26988b311360c12212c8b3084a15cc1df411386e622e2028ca3f04421dd45898a3f158a0aec58d88b3115a1324089805089932c4c51f8ac505762c6c45988b104421324456406d826e01b2110cb13158a0aec58d88b304420b543d68725162622b43d6841f8d320142059cbef0b32178c059439396762cf424f85150ca609b218dc5430b9a1e92189c0a90b6d0a9602b81e680db242c45d8541117a22e4152804b00d90a9618d88bc80db22f42a082bf162628fc0db8b1b116a22e4461842b1162139c5a88ad911821fec4568bd917c22c9c18c812f158a1f7416e831701521a7c41586170b8217b40ea8cb714aa117c1d88c5d07962fbc1528c3300da31745f085ed117a08ec11c82370e7a1f4c0b0831280db18bc09e806d06260c8c0b0406d8cee137c3a784c11052089c333839300da140420f48c18a8222e446088bc918704bc45948c18646017c398482991761efc3a7816307a60d42290c05f0a4112de25b8206854b2c4c51f88b10d8a20a408a81f30b760a92243c48703cd22be27b847091572fbc3da41638c02058a414cb130d8a0a7c00b8213091e20a2453c77f0be60a7c00b848f0f591b9e56c86e711691e2651f8789116120a63ba82a68ff728fc45388b08ab729ac53487750ab610a222bc2ed11710e661cc84568fdb2c4c2ee87f909c21a6439280e28f13295438982f68e1f216445582bc8dcf22cc562842b0fd9050e0a18c308d3b32543b185e709aa0b4c387835a8013221c0044541917215041b988be8a8322c41e588b6880f113c17388af1052150217dc2fb0ff5062e0c584070f121b9c11045e7993e17aa2a0cc950ec6327c1b985eb1942135465885e6835b15040d6431581ca0c52327c64f0c610c4e5f08c93187a181403382ed1882177c227873b0625101e0d0818a8627324c45e8c950ec61a74189835b080e21ea18ac31503c92096176882483172c9c59787ad031622b20dbc317036d22be22782e705f620bc26a8caf0bcf179c43d458b917e1d542c548a59942082465885e6913f1ab415d487f985217a2439c6ad087d19b661e82ed0cd921b63568316900b080c345444586b621ea0a1c445028519b62e888048c6f19dc31b446b8fae137c235411b8fa6046a2bfc66d0afd16962d28ac4850f0a1c0f446af8d5e0aea337c80106ea19ba423c5390a2120a62078c90900b177c40247fb89aa1fea412c5d30b8e1f62357c6af05bd089608c86af04491f162f587c4900b04844024407880e103c3a24733992a1cca406cbed116e098c2e2445b97b2116a402c5e5089e135436e87fb841232bc2f347d98bbe113c2f286dd0f8b) (q (ReplayFast.packedGroup 6 0xdcc45c428d916a19dc14644358d4a17e21e7c43511750c8619081b6843730f438483c10bf2113c0ea85b918521fd2082c3b10cee04142b881f10d0a102c37141058d02154c205837506d101ae45c88bd117601ac082889308fa22fa082c8bd117201ac2d9813700d60f3c2d488b5116e0f2c52081b715b20414215812f1165041620488b900c222f42078319193e22dc1318bed17b22d4426e82ef0b8a12cc6158c9318ba04bc3988ac5063a086c21f838d06ca0414141837110561a3c2f487b50b4e159a2d9c47d117d129661e82ed094916a645e847d1171169e2f1856d8c0a07821e7c06b117a22e419180610e610dfe19180610e6101ae45e806b079d0c862508a4080d7108403588bd06421d7445c42cf95b222d44598ac5085621cc3fc4161864604f40b0406b826e13ec45d889316a2324c45e806b193e103c09788b704c62f6456c8b2700160bbc5f685c510da30ac45c8c5d116a22cc562842b0e3221cc2b685b10cb220ac3d685a68313042c56c88b511662b1421587d50cb101ae45e88b9064604dc56c84fb164e22ec4498b511122223445a812f0632103c4598ac5085604f409d8731082a07b4035818904960b7c32c87d50a4229520c4c7ad1172327c562824b15b222d4459842b05be15b42d8882b192630ac62e8bd909f62c9c00582ef060e0bb429388890be222f445d86770c22058c2d9866307a60794086826f0c1e1b941bf82cf031216a4209460f916a19dc5ec8ad909f62c9c00582ef158a092c459842b05be15b42d8882b060e17c461588b918ba149c30786628c0b12c452a45fb889e17e62ef84068bdb22fc437876709e213b428d85f70c95177633b865d05f5176e2d883d08bab03941d042fb917a206c07286110c95049e45f874f024d056e52a8ac50faa056c17d4527987a09ec03c85268ba711c418245d18b1e22bc22245ad8ae2111217dca550ff21eac17d45a78bd2169a2d4c7c10d2110ee5f688b709aa0a7462e82ed187a22fc5ec826310da0bbc2e282df04f61a7c2ef882b080e17a421d433d917e21bc2bb861110360eb419e864a891b1adc22e848c85bb22fc44482dc8b4f178c3da856687431b4c1d0861103c9168e62e8bed116e22fc5ec8263113e1ed43438807088910d629c84348acf0c4c2ef87f30d4a101e36e8745080d11161768c3d0e12075422782e70fe6111219ec5f90679021614f811508c202122adc44f0fe6156a1e3c893078d149e2ef85e503aa0f74227852710f51116620873b0ab210842a344078072101c2224547905e17ac1ee85470411156e620873b05ce156641785eb07ba0b4c2a3c35b0a8b00e420d86530d4d149e287835a8a331eb444c84988a1f1b7401c4501861e159a26ec4b30b59135614e85ac899f15e42d644b3886215e2256c4250af1126636881a10fc61662230c29f002e123a0cec5a90b8e067222cc5c708c10c6e22c831a8923137c33b84991082118a235c4710e6d050e5f6814288c7150c422446198561fca189c2ed062500f601e83731171093e33b84df0236134c45986b7049e07a2228c6d10e1d074e2fd81d282832c4c0a08220887707542274431862e1abc0db442582161e1438f441b99621182203ccaf096500e66578460806f00e401b43e197c617b21eeccb709a90f0642985d4877b10c42ea43bb90a617421d1c3e10ba10c4e1f085d285071ff414143058b4618b20c5c871116105060a0818a82ef00840bb42fb91460bda0a0c0af02810b8630b880c84db218c4408860844b127c13687ee83a7074c0f24051883a10ba01ec8bb117e00f44588137025e22d427388b2807b22c401e88b7079622fa01ec03d00a20afc45e4051917200f4028806d80be1c843984051947e0c5c01e88bf044a108445d812f158a0aec2b685b711660afc6488cb71122223462e8c2b11722d440368c9f116229542ed87130982137c0a0828310560bd4189874b0856089c333885508de017421882e100a20bec4128c310a1e0c1409b8ad8862704dc45a42e1917e22242f8876d05590b7645f85f110d10aa609788b2844b22c445f84d700d9070645d86db0775049e45f88890be2072a057c225036d01b645c806d007a1c8402f873080db01b445f8867116217fc0e0406d916222fc03683cb116d01b603688bd057e00f2036ca3f062e04dc0db856d14aa22c4389861d050616dc5a8882b05ea2b643fd88b905da30ac16e8c3d193e22fc65b8c5d00da108405788b105ba04bc24d40af8626170417d812f086207544598ac50ba2049c215830505c20aa2036c8b100da22fc1e588b680db317465b8a3f062e04dc0db856d14aa22c4389861d050616dc5a8882b05ea2b643fd88b905da30ac16e8c3d193e22fc01e821d057e324403688bb074604bc459406d8626170417d843103aa19b42e880af055232ac656837b101e1aac2ee8a5511621c4c51f861d15b21fec1898b131176137c33b846b0806143c3df8443060a13dc56387890c222c9c18a806d01c50b865f182e0874722fc2f8858b10de00f411783b105ba22c433280e5074622fc30883ac87471784231861f0c0e1a24394845107450c4e58988b10e26295451f818b00a10bee37e83cb17dd0b8601e88b10796206216ec1371169049e22782e7024d0ab645f886f0c0e0dfa093c69d0ca6049a155c6d3083507ee31284dc83ab) (ReplayFast.packedGroup 6 0x44414185b70b7e17140018c9f117622dc1768c3d18ba11e46158b5104f620ac2f481d5089e0414028858b0ba9057e097815e82ef14443be8483017a170a0afc1370016048c0308003117622d4459861102ee012c45e83b1043a048c20488bb02be0a5c193836307ae04f409887310b56043419980010b2e0abc29c83ad0d9e14420cbcc3d0f6a0bb42f183a3192222f429381ad088905de02588bd0aee1844437821d0812039417d833d075a13b4196877d0dca064c16d4123917e0c9c200405182aa17c445f829700a1044635684b2820b22f4649840f0bf103ce03f8337098d002e097800a80e3300c00b825900a9002e09b88b5117622cc038847900e22f6409b8ad909f62c9c0058ac5049622d4459842b05be15e42d885bf00062d444158307193e03cc24d8a41087e19643d6858f06e604441b9813715b22b1412588b5116610ac16f85790b622d444158bd909f62c9c079849b148210fc32c87ad0b1e002c2df830700e2000c08241118be222ec2c580e510de15dc1768c3d18ba184413785d518560eb45f7827b0222178c2d64105863217c445d858b193e0bb461e8c5d0baa22dc5f7821d0bc630ac08283a3088903ce5ec813715b213ec593800b158a092c45a88b308560b7c2bc85b10b7e2d44415830700e222f4649837301e62b64562824b116a22cc21582df0312196452a887300be22dc191873081e71eb42078c9f05da31742938c2a80e30dcc45f4003800604bc459406b88e211ac1898434800701c40358003103615dc45d8137116a03cc449886f0246000c0388137009622dc098828c824722e40bb840900c2048c09e832a82ef22dc45d84b10bb9048e08785750e6205bc12940f380e2108445f815f069e0a84197873080e304dc00188bb00e201ac437897b116a15dc088813710de17c445a855311760c643f487eb01e504462bd867705f60ac409185ee821f0ec411f40f3916a039407981110aa61b842bd86110cee0ac425d83d303f6087c1b483b50762158c1e28703116d01c645c8373117d000e45d824d026e22d4035857710de01c4137800280e322ec03581b5049a000c038897b117204dc45a8611092e181c23e82dc80e301c445d824d00d621bc0018577026e09bc45a40719176093403580031172224c0da8421026e11f464f804b116e2fb4097826317b22d4456c886d0e32133c17785c50af222e41768c3d0cd622d42158ac5093621cc520828310561ed41dd81d904c622e445a842b17b2317456c8a5503c2178c2228c2a800701ac001810f041d000e45d806b036a093400188b900e221bc40d857703d21a840d981970a2e0cb441e87e70dc2070c21184550c9612f43a888b7043a2282038c071025e04dc45a806b0b9a117440d857702621492038c071193e000c64888bb049a224c035886f112222340da881b0aee2f6462e81e90e161a8428b84231012200c22f8a41185605dc0978ac482ef2d4409b8ad909ba0bbc25981b705da22d4215843f050620ac18385270e9a15b2038c421064e1d72001c8b9117604dc45a817700d606d418c881b06fe22dc19886d30fa20ddc1da894507f61ea41ca84a906ca000c3e08347068601c4242417791720bb40da847d187a15c445d824d11262d44035881b026e22d42158bd918ba2b6464f804b116e2fb4436812f05561c646158ac5148215e4267887305de0a0c2e2882b04f61ed422285e30342071c258814b02ee295427283b8849b06d4210824c855b11743c1424d917e057c1a7832f05421cc2107c137116a07a435b845d0b5106d62d381b5117604dc45a806b0aee21bc137806b117604dc45a8319049906d645d85a700d622e41ef81b5041e117409b88b50be221bc2bb88bb05f619dc29d86630c1604bc360426f892e0bea126c0e50be221bc40d85770c2219dc24b81e5056a1a1430387430d36102c10f880106ea1d02107c137116a173422e88890be22244446897b103615dc09785250b2a093440d88b9026e083c45a424d85ba0ab43f884bf0c6209bc12686f2836b169c45d806b103625ec4378137116a039445c83df111217c4448888d0aee07a435083ff00d6169c45d897b10de04dc45a88b907be15dc165881b03690b2e16e87e5117625ec2f8806b026e22d407286110cee130429c81e50cc6183416543ff832e145c21188030386115432584bf0c621ddc3e5858087bf04dc45a85b900d6173422e881b0aee04bc098852486b30ec410e8116841f0c6422e800308420ffc1ef8161116e1b4c1bb835908da1bdc0b7879309b61ea4107835e8b7322ec03585a7026e22d407285f110de25ec40d857703d21a842dc88bb00d6169c64f82ed187a15c45ec813715b213ec593800b11262d44177886f103615dc45a842b18ba06d43028137116a22ec03585771036169c43781b5193e0bb461e857117b22b6427d8b270016224c5a882ef085604bc562849b0496290438c84b3087e16c432c882b0f5a0c1c2c783bb064607a4350857117b2317445d8c2b088a178c5f786d306ee071c27780ab0e61181645b8bed10da171438c8c2b0af216c413d882b0f6a11142f187ad0cb221cc0978ac48b731c0428b883d0846115432586770bde12ec30686328b67054439841b583d21a84210884d02c2200445b81b5034e1b4c35e879307f516a640d8577025e04c429245a7917e))))) (q (q (q (ReplayFast.packedGroup 6 0x7c010801b043a0514133809d019a033c11c804d032602243c58044807f210c41e832d006622dc10e803d08160edc2248101089602f408388bd0fce1f9445d803f0476120c29c8510807f22dc1db821d117602f445b8761044a22e401f84150dbe0292112c25f0a721df210ac0a90d3e20b43d882de83ff22e417e81ff05921f6c3e44209805a1aa434a877903cd080634a86b0806700cc09788b283a3222420582db009a1b1a0d9c029042a02941b441ad88320742019c1370065068e1d9803d015602b419a832b0e91058e52a8b1309321eb426581498bea1cb2036c5f50d321fbc1bb845d0b9a20fa019c8b508ea19dc45d87d7007a04445898ad9053a10ac45c807518ba071c1188889193e2594131886d0da60f2c308871902921ebc39088bd103603941d6829700da290445d86d315b200f403a81c7110e220c21f8ac50066119c52a84f509962274100406d82c601b41d6881b05fa1b4c27a84ed0a7202dc35a86070c4a1a6c12887050d2e1bfc3cb846480db14c429686ed106220f409d806d02ce0cd432e853704560794321852882c72d440888b1309321a7c41587af192222f423a86770fae22e403a82ed1856071c61e8bed05c209ec12a88130242111422787f70bf232ac65686ab06f6203c20184f70ff22c9c31584b10c6e14d427a8529045505261e58a4110da1c6445a842b15b230ac45c8c5d117600f40888b130462327c44388831112102c0d6803d02222c4c56c829d10da1c6434f84d517b216fc1e58a4111761b4c13188b508ea19dc3eb842b111222e41768c2b18ba08c461e8c9f110e220c0a481bd09ea029c5a88533113a2954136862b0c3608042658307164e2cf424c87f904f617420a4c8b51176184407283ad103600f40888b1315b20a7443687190d3e0f2c36984750fae22e403a888905da30ac0e38231187a327c4438883029222d445d861101ca0eb401e811116262b6414e886d0e321a7c26a8bd90b7e0f2c369826308ea19dc44488b905da30ac62e81c7046230f444388831126223441e8b51036620ac59383070d0e09ec0b18b3d0bea1a6424f8619028e09341e286a1104614540d1848c82c72d44520803d022222e46158b13193e1eb42c7844508e213dc09786e68293161c39a86df0baa17643de87b30c1202ec30386a90c4a1a6c5a884110df21104382824d1056051c112816302920b842ab8b2704f615fc2d285a2835b22f4649840f04ca06b421d8b511126164c27985fd0412195a14bc8bb0fae224c223875884cb00f408888b9117a0c642078c9316262b6414e869f17b2327c1d8804b021e1f7c1918b2706e21a1c34785b30222071c45c8075050e2c4c56c84d50b7e0bb461581cd0f2a2b14373833f057a1ca418385130a4e017c52a8264850f053c07b41b3896218a43158623036604c414641b3916a18dc0da87d708ea1e8432183c5036614d2100c8b514d629a4335867708ea1d342aa88230b9e0804391883707890806411881504010a0e5898859083e1c3a137cb130f0a02a4085869f15b222d44598ac508561f54228426d94aa1e1405488b502161a7c4158b5110fa18ac30d8b27167a1ae209acbed0269096626885b709f62c4c05441b39046068a09acbd90b8a06ca093c85f026a1d343b788030ffd00e645e840f1926327c5ec830704f6177c2f283dd03c20d6c01c86dd089e04842f480790096049a126c433103613ba11fc67b0ce20b42118c3731171087e3fb821e84531bf432a877e843f1c243778304841f0eec37883a282c32b640b088b4841713e422642098da61ecc36441fb83aa22e20f0c2d3084208220e1c7f708d61bbc3f941b58a7218da0d9c5e3116e098c13d85e90242156a0d6c8b70da6208c38d8562833b22e461587f30339068e2a58286834314a41bc4127824e1eb20c3c05d096e1c2a088c187025e22e445d8111117a21bc4598577026e22d400187210e6207b417d418780061eba041c0830e61058e45a86770c520f12082cc9f020905864598ac50345049e59386588247106c64f86a6822322fc20e811102a622fa088c42f065e0a843984003800622e2005c7d50931000e00581230ed2000a004c4f50ecd000e09788bb0016048c3a78003026e22d4459820b0ece135c27a812702c61b4c1ed84750dbe1ecc004800b000622ec0918137116a044445981270c22058402588bc80131684004858106f2061c2f88230830f19842e585570afd058e09b88b50006002c09181111166049c45d861102c222f402588b682c322ec3b384ed0e9e21bc2bb881b0c0e146c2f6840d0c7a0c643a1869b030e19ba093c1230006002c09b88b5022211f445d876709da22cc308874f117a21bc2bb881b0c0e192c23d85f70e2a09b44428127116e1b4c1ed84750f661bac2d083810d81049e2fb8591087204341b14111825e049c20781230be204dc45a800b111222ec3a7800309f62c9c64f8b5115b222cc562842b04960b7c3b384d702c6044433b863b0c2213b452083d30e2a10fc64986590f5a06840d6841d02c106b624982ed0c1d068633b88b708ea08a42b241958646175a093c00b000622f445d8373024d057e15688b2824722fc20e832702a60f32088c8bb0fa6211a028c19503261d6a005c12f026e22d44598bd90016057c5f688b704c60dcc215812310da1c6456c8ac510e6) (ReplayFast.packedGroup 6 0x2d4456c829d04961c6430b869f1056215445b83b10006317445d888917de08c461e840b084200a40a8814b164e1a1c02c806505220c643988bd9021e0c743da83411852229c1de810500c6113a032c8bb000600cc45b83b10052054402c840b00ca00f4088802902a200cc5898b5115b20a7412587190c2e1a7c4158855116a000c444840b00e222dc1d8813b043a0c3424e88970122202c20a88b880e3295400587d5085600f40888b1302962c9c3fc803317de000c62e82311112327c45c80710b36065c6154071987a2fbc45b881305da083c06a83b116a20874601826706160c246158813032e11145ec87f7073e2122032c389021d018e22b812080b310841c8832900f501563fb821f0436300c45c8c2b0b3601aa014c0030066108401e8b51038e00a402a80a70946034c0df40559112327c118803318ba000c01e8111038e108445b840b0652043c1d8872900b2015439088b880ab00cc01e81110462327c44480548053000c01988b7076200f408881c708161cc403480290632043c0328728805322e445a88bd01ca00f40888003006622dc1d8813b0e6201a40f6813d038e0cd411f812f117622344188b1316a22b6414e824b0e32185c34f882b10aa31740108889043a2fbc1188c9f110e220c20584150b1a020c030806314aa2c9c0058161102601c45ec86110052079417887f70e86049c26484f7034e2904248851480e300cc5f78c5d111208c464f8197185501665898ad9053a092c38c86170d3e20ac42a88b7076208745f7840f05220d0402c8bd91926005c01387b504360c342f18a550015019619d833f02d900a664881c7116e09cc17e821b0f1a009c3548271059a088c1f640039176222401988b7043a08c401e8c9f0816000c210889316a204441178239046e1a540e38029006622dc45d8003081622242108893007a04441c787df045e2f645a88c5d0462327c097804b158a2c9c125825905de071c45b8239046e1a545898bef187a22e461582ed00ea03dc27e8513066a148420a881d00fa10f452a888f04f60192014c8b9025e22cc5628029010601565ec824b162602a42db82ef117231745f78a5502321a7c41588550016065c615402983461612005c119116a2b64215800a800700f408881c70052000c45e823b006622dc2058239046e0c64372805503c601dc3ca88b880ab00cc45b840b0632043c01e8111038e00844b2806900aa0b640b683450b0e0c043454055807a04440e388b905521e540618055026e22d202ac8bb0042259430880e9075900a60a8814f0066144c45b4003806622dc11c823700521a540014029822200f2001c003081600cc45b838f0dc9000e01e81c7000606f401088bb046222e403a8137116a19c401988b7045e08dc11c823b12ca043401488b900be1cc2014c0a509e617843aa87570c9200a4187839d0e7a0c0430486a90d9a02842b481ef084e144c0c0858d04fe130c234885707b100a645d8021046217843aa84f3116a25943ab834d0c920ff444488b90f92043401e81c7037a01d43388033116e087420582db0272130c0c982e907b205ec1f480290186023432083850c22138c23788b301da14f2014c10d00ea05b40ba82a3011e194432680290f7e143408e40038816222401988b7007a08bc0018055046e08e434a81c7117208ec10e80a500e20c3405382db01a20b42038c021046222e4615813714aa25942f087c911120bb461e8033116e08bc5ec8b5115b200f40018b1309aa0bbc14e84250d3e20ac42a827b17de1ed42058055046e08e434a81c700ea22d462e88bb043a08c464f838f0fbe043c038877f03aa113c173806503de03dc08483ad164e18443438ac70faa0272052c695038e22e403a88bb07ea20d43c780930b0e1b7c03b87bf082a0cd41aa409d9922065c3f6840680cb08bc5ec8b5115b20a74212869f10561ed42898061025e2c9c0b08189039e111202ac38f0dc9014e3ea84cb158e157c520404d9042014c032403f8dbe22ea01cc7bf0175008620588890066008445d803d0222071c58988b7065a1f7c347810f0762210c41e8bef04620134186830b06121df43ce8a5518ba13c427684df16a21e143038a41015222f4057836d0d3e185c415885500721ca411d8239046e16bc01f404d8816222401e8033107a210c01088b7065a1b943ef810f11760154118804c807322f415f8bd9007a0444589878501521a3c057869f10561ed430b840f192630f464f839707360acc4598ac504420b542f1821b002e04541798477185600e2026c8b70dca087445c82db0326033c5938a550f0a096409e88b7043a22e416d803d0222071c08787df0dca0ec45f7804d007a044458980cf14aa1e140548b27117201d46158c5d038e1f7c34786e50762087464f823b045e08dc12d85870dbe2f6434a8c030f7e290405785b10d0e16fc2e2809d020e01dc07b88b515b20bdc3b284cb057a014c0cb81e7028218e4354404d804e202c0f3841500a6053c026409d807a22e403a81c7066a10540d940558222071c45b83b1043a0a2412f8589047608e434a85870f7e0c0445c82db00ea02d40f3805500a61054026c0770ec900fe34a88b90d160d143ca4021865a00cc45b840b021e00fc4448843107a0cb4019840b06e222f43f387e500421df429c88ba804322dc37283b1017a)) (q (ReplayFast.packedGroup 6 0x2c9c589815b03fd002e00588b284032c9c56c88b50b6220b441382de83ff295427b814909910166589849900b107ce03c863e801b003445c41c3889e0c440e141e38e1211620cfc0030052067a0e1cc93117a327c20781c283c330ac45c82ed0c7d074e34381ce83832b1445982bb087e07020e8c4ff0a15073e27080890ff107163c082050079070e2f2850f02ed07063438518837f1dfc057856680b7016c16040138156004c25540b1816222c20bbc177015e0f720d9c8bb0f7e09e20d4c1110411068e3d383e5117d058e21881628343164c0e9406f80de00f2035c67700d5022e001808b117d015608880548013002445f419f800612ba006c00d0079065e0888286832704443bd41438386050a0c5c1110915032e0658a548313044458980a9053a22a456c4049962601220bfc69f0c2e21da021c04308e620ea037c06f06c905ee2b9881109d5002e562800a82ef05dc0f04111822200f20bbc35b015d009601288be805300a445f4003800622fa0bac2cf117d05b61e388be82d7070445f415389ae22fa0a6c873117d050618a88be827321b445f412b858622fa093c73d117d048627388be823b14ac45f41198dd222fa08bc78f117d044e3b488be821f0f2c45f40e581ca22fa086c739117d04263a188be820f18ec45f4103888622fa080c3db117d03e61f188be81ef1d5445f40f38fca22fa076c28b117d03a614788be81ab1d5c45f40d1909622fa067c839117d033630088be817b180c45f40bb8fce22fa05bc891117d02d644688be8163071c03480ab016d02be1b988b880b7024c02d40a5916a11d433b865d078a15f436d406f822201bc24240a387ee22fa016c4f509be00b2050c8b3116a10ac562824b0e322b6424c8669087d01662f18058813b22dc1d8814c812f03042a480b68123075445c408f916e098c5f68bd9187a1ed41dd83c105da21fa046c19f05f102160a98085117d003608888b3117a0fcc1f8800d0255022e30384ae811304dc45a842b025e22ca004c009117502160aa8003039501fe43188be80fb1d3c45f4077900a22e2038c335082a080202ccb1300b101ae3e98469098214fa032c4d31065016e16286a900b6028a031c0790efe118427040598fe602140e1404f8af6193431a40498da20a0a023c5d300d5011661e81d505da09ec2fd403b811e02343b24033898214d42a681a0804b22ec09b88b5004a0cb40dd8033038a03e40dd8025065a00f408883b100ea05d404b808f06cd00ce45984e7116204440e383b1043a11fc3b2808d080900a630387570395009601e8893000617fc40f80750222071c0dd80928047023c046816a8043044401e4003917200940108965117600a4449803d0222008c1f38075027a071c0018889006622dc10e840b0f3a0b6c01d8019003a01c40498151029602240458049008a0a2201dc8bb0052224c01988b7004622243ce803d022201d409e81c700060874205803b117600a4449802309e6144401988b70f3a0084118896508ca04f401e81c70006087420583b1004e099c1c280b103a2105444b814f00ee1e3a01dc8bd050e105417283850762009a012c13d0006222401988b7043a102c186805f00760b6c03f83b10656013c08b402380521e0401e811100ea04f40de81c7000600cc45b840b00460ec402c8025004222ec01480470eaa1d5c32486d903a604bc4594025807a008445d80291126011c3aa87570c92009427981bd038e157430486cd03a604bc4594059917a0a1c18e831904021f7c33940258052011c33888bb0eaa1d5c32489650516102c4448033116e08743c0872700060c3c3cc83b104ba033c279804300b205fc03180230d9e0e141af81f304ce1e443e7803d022201d409e81bd038e0cac18c8151117a044c1f48387016e062c2a7824910c9008e0018033007600cc45b83b1117600a427980470ce200f403a8889037a071c0018033116e08742058023117600a4023803d037a224c0e38965008210b409788b2804709841118023004a016403280be807722dc01d84a280e300f408881c706de040c1b04047826e22d2020c041008e02e2032c8bb09e6224c3df844300c722ec2798893007a259428185050dd20d3202cc5370a0214f202ac6950e8e078a027c7df0b06043a014c1370051013613a8277035100a60268029025e2b12026c12f116500a601e811116262b6414e8b51000631740198bef0462222461e8c9f0816092c38c869f0c2e20ac42a804d192222e461582ed04f6015400586fd00b2102c4448231006631740018b51009a324401088bb005222f445c82ed187a00f40888b1315b20a7412587190c2e1a7c4158855185609ec2ef88b501ca10ac45b83b1038e08745f78c9f12ca204c0cb86fd17b2048413981ff089e111420387f7195a203c1be84030d1e13dc0278ad9116a22ec45b821d087e1f545208a5509be184418680f3075a05da027c7f9164e12c40a58a550c2210dc1d68a4107ce137c027817680b3048465585fa80ab22dc10e8a55061a128c06782da809b00f40888b1315b20a7412587190c2e1a7c4158855116e0ec40e3821d17de327c207804b06320afc59387df021e1ca45ec868706e20cec1a0833f0f6a324c02c85e300aa086c04282130faa21e40264059962622dc00587ad14aa123c1868026805300cc01e81111626) (q (ReplayFast.packedGroup 6 0x22d445c807d00b607540128b5102222c4c56c84d5050a0bb46158c3d015e22ec09b88b5038a22f40728027049902be5ec830704f6012462e81c2813f00f445d802516a2044458984d5050a022442a85c1010f043c043405b813e22ec02d81c5117a04dc02488b4813f04bc45940879482058a024c6110091016e01e813715b222ec615802516a204445898089164e2f6403c8087007a22ec6158bd900f217a409b8ad9116a044445c8075004a2d4411c80f71626071c59380670d0e084c3d6859908c21dfc3da8bef029a05d4563813300b622f4072825e810f295408586870f5a058c2308a410efe043c4554067807a04dc56c88b5117622e403a81c701120b7c1258ac5158e04cc308805b049a039445e40639922048a029c5df0241014601e84f702921362020c3f1103e094445e402b807a071c03a805f03fa0152014c8bd01fa0d4a013c611025e22ca012c025005622f409b88b5025e082c4594025916e22e40128249005622f409b88b5046e009c2ce859f049a000c0e54027807a04dc45a88b9049200ac45e8237037a01d400181cb01aa03dc0138bd905fa019c01481a1025e22ca013c03d026e08dc0138111162609240448041164e00ac45e8003039603dc52a8ad901aa014c11b813715b2009c124808902222c4c0208a55084a2c9c343802b117a000c0e580d501ee014462e825d185622e4256869f099e2fbc648801b003e0a7c0ec878d17b216fc44787b50efe327c02240538d1e014c3fc8c9118ba30ac45c82ed04ba30f421284cf095a1a7c343805105ea215413d85df17de1ed403181d5089e048c2528087005622f412e8c5d1172324461587250d32038c64f8044810f073c2f187f3002e03c42e48c9f0089019e22986cc80a300f452a8425095a1a7c38788590792014a020c03d046e044412481c7117222dc01588bd0296000c12e81cb0f020104174805100ce207c204832d0dc9010601e88b900c2052c0888075038e22dc09e8087007a00ac45e8249046e000c0e5878104ba13cc09b88b5038e06f41fa819f0812010436c86cd0e4e18242ae408782e206140c0889680cf00f403a81710ea6060c0c2809e808300f411b8027026e22d412481c7116e19d40de80ed09e622e4033806103ce19f401e88b7043a0ec4261809d061e191410382230a0a0102013c8b9116e04dc45a80af004a017c01381eb0656044c09486111165009e01e802b117a097445c8137116a092411b8003039603dc06a88b7061a0874338805f0222071c03a8781010e0ec40f2808b005206840f7857d07ea22cc289863505c6009c0d54121889e048a089c8b7043a0c341d885d70a2607d42e140af917222dc124802b117a08dc186800304ba072c3c084c6814722dc1d8821d0905023e61e85c104f6204c3fb826080b7065c290402b80b600f462e8137116a19d427988b907e201d46158ad9046e044458981c709aa0a740898c3d04420bb45ec861100561f0414d80af116e2fbc0b680a3148210c4025869f164e16fc00180250d0e06ec2de81710dce013c15e81f1060e1ed413d877f03aa070c02481ca805706ec01e8237117213cc03a802b08261a4c3eb88b7053204440e3813d1115016e09788b280930394126402b917224ac01e88b900ea04dc45a8111038e0fc4089822100ee1a2c0fe802b037a048402d402b807a2f6409b8ad9116a08dc0888b1309aa071c2158c5d117201d40aa814b085a2c9c0de802b14821aa41aa8ac5062e0aec21f848f004a085402481d3116e2fb42df8307011e1ed40f1820b0385020604982a480cf087420482eb0fc20204033420b8492000c11b81cb01ca082c12641d9807a1e8c3c082c8833b00f4210823703b1050e3628c2b02861fdc0e08509033a087a138c70903c1040e16b86d4815f02bc081419f815e067a012c0af004901160578044805302bc014408b815e022a029c0af00a622fa004c0af0011000e0578002826b02bc09a4105815e0412023c0af008d09be05782fb117d09b605785f884d302bc2a34267815e1562132c0af080d086e057821a84c302bc2224175815e05d212fc0af11760e8445f416d815e05b20b5c0af02d5072e05781ca82a702bc0a9414d815e05320a0c0af028104e60578138825702bc0954127815e049a090c0af02410476057811c82e702bc0b988be84bb02bc38b41a3815e068a08cc0af0231045e0578116822702bc089410f815e043a072c0af01c90436057810c84b702bc2f04259815e133445f4109815e0422083c0af020d0946057886a849b02bc2534101815e040207cc0af01f1028e05780a281ef02bc07b40f3815e03ca076c0af01d903a605780e880fb02bc03e40d5815e0352068c0af01a1033e05780ce819b02bc0664249815e0e9a05ec0af017901fe057807e817702bc05d407b815e01ec45f423f815e147205bc0af016d02d605780b4847302bc4bd88be846f02bc1d74231815e124a112c0af04d222fa110c7af0079087e173817680d7150c0354187830e017433f4177905e17ac2a2817684272c4c34381cf09322cec59e88750d46215a107cb1315b2135461e826f05ea215413d845684131c64125812f1589078e5f688b717b2098c2f181e2840b0f4445341fb8f6a2c4c36888a703f5048e39985e7024605da0ffc359116d07062e388b88043008458981c082b7) (ReplayFast.packedGroup 6 0x22e401482ff00be005445d802516a200c40888b13026e2b6445a800d067230ac59388bd025e22cc56280e504960854415800f04d6006c00f80370db2010c2a84037807a22dc10b88b308be039440d8001038e22e403a800d0672029c45d80390062009c00180f903ca050425f863103a20efc0b280c30c2600f445b81c7022205bc15b86f307061204243400f807a029c45d88bd025e22cc40d800f038e01d401c80bf006a184c194816f0de60fe445b809d03fe0ec401b82810e520ea41d2402f9172017c398402b804a2d445ec8111162604dc56c84d505de04bc0508066804300f400088b71172029c45d81c700ea00e40138021019a0f3a010c03d185622e405388bb004a2d44088813715b22c4c59388b70272085441585e901120b7c34381c700ea00e402d8053038200ac22d8a410f5a0084017848e80b700f445c80a7038e00ac05c4053917222ec05b80b5116e098c0128b5117b20444589813715b213541778bed0b8a0bb46158b270272085441585e90c7e1ed404482df0d0e31742278105007a00d445b826317da22d45ec800305721c7438d81470c5e18c43d685e3193e1304130402b821e22da014c053001e00ac648803d1172003c014803d000222e405388bb004a2d440188111162604dc56c8b27001a071c19c8075018204bc562824b042a20ac4598771116a30ac45e80e504d6006c45b800f117202740ff83290762079c01b872900e60ea406b83ef0749014e45c805f0e61013607c81ca805700f445c802987e200ac345401f9172131c1948112803722cc40d802516a22f640888b1315b213541778307158a3174176802704c622541ea80c700d60754252863f00a5003602d803d18ba013400a801f003600343c688b9117600945a8803117b20444589813715b2135417788b5016e02d414f800500ea30ac5938029007a22e417483f10ebe0a5402f873080533244014882b00da0c1c09c86d3018a1c6434387ad0b1e032402f8513027a1cc420a81f70c2503265f685e3193e06fa036c8b900be22dc09e813b0e62105428981f70c25016e09788b280b32f645f685e3193e06fa00ac03d117200540a78082805304445898ad9053a22d4593869f105a06dc3f7839306362902006c03d117222ec0128b5100622f640888b13026e2b6426a82ef053a22d4174805f05da0a7c002801b00ea30ac01381c7117a00341f8819700ee080c3af87c1052a02bc09c820101c220ac183863f063200a402c81d503821e1c063852300d9016662e81c2809b00f445d802701da00f445c80a7117600945a8829f000a006c0188bd9022201d461580271626071c001808503960b440c480cd017a07741e98c5d00b2113c026803d03ba2b6445a80270006072c06680bd07a600940c48b5117b2044403a8b1301122c9c09c820105be20ac34380db018a2b1c0a6821300f20754074812b0a71013645b8bef042201343bf87b510561a7c08580cb0072161a026c03d116e0c345f780a7117600940e38027010a0b440ee8ad90006072c06680bd07a6077c5a8811116262c9c0ea81c106421fcc34385e30f5a016c0d6804d01a6051202cc03d014e22ec0128027010a06240e382d103ba000c0e580cd017a0f4c06c8c5d062203c40188059004e021406440f1993e09a2076c8bd00ee02bc369803e81c3044458980a917b22b64100882b00d606bc56240db807a07740128b510d96009c0888b13164e1eb403c81d503821f440b5846b0ac229043b884f701960bda06cc03d117222ec0128b5100622f640888b130a5e0bbc56c88b505da0a7c002801f003601d46158089164e036409c820105be20ac343830703e6084c3d6814d018a2b1a06cc111162614bc177802717de223c13d863f187a1dfc19085da819300f445c8111039a324400f801b0f1a327c1324059807a009c0428c5d1172029c45d8025038e0b440ee8ad9116a000c0e580cd017a0f4c5a8801b17b2044403a8c2b0d962c4c0448b2711662b1402c80c5018e129428487d102d61584520877101960a9a02cc03d116622e405388bb004a071c013808505a20774562824b0e322b6400181cb017a03345a8829f185604445898089164e22dc5f78c5d00b200f4615829f1172029c45d802516a2071c013808505a207740028189158a092c100882b11662b640888b130a5e0bbc1838bef0f6a317459387190d0e007c00d878d00b6178c64f80af192206fa02cc4a50fe601642f1843f014206cc52040c7964e044458988b3158a092c38c86870f5a2f64235817509ed031601e80a7038e17d434c87ef00da0ddc22e80e100721bea057c03d116e22e402f8075038e065c0ca406b964e0444589808904960b7c34388bb004a2d443bf80790f6a14640a68bee80cf327c09a4031807a22e417e80670062017c1c284c50e61019e01e80af007a019c0ee88b5038e22e417e8075014e030406280c70192036c06c848904ae22ec013806b01da0004119820d025e225445980e504d503b601e88b9027a1a5404140af8f5e22f2035c24300be1cc2033c03d11720bf40e38075014e0364244813d11760094168869505d20b1a02dc8b5004a2d440888b13164e1eb401080a10fde01ac5204027826e04445898ad9053a22ec0128b51004e20ac34f810b14aa022416f813900ce22da013c027025e22ca013c8bb026e)))) (q (q (ReplayFast.packedGroup 6 0x2a42d8882b013e078407280190b1e0074079823f00fe0fd434d86d70002006c520881b00ea19dc62e81c70c66055c64f801f0d3219ac328864705ee064c27b814f066a13bc1e1817917de300c0a1401f8d3603cc45d86d710362f6462e80270ae2007c34d80f311761b5c07580070ad607a408d8797023d007e13085e317de1a343db401d800e19dc62e88bb000614e40f281ed0976046432e8157024a22dc5f78c9f0ae2178c3f9826103821f4c227818704da32441918730803700f40728007117618445ec867718ba009c0018351021e05040f28bef0976105c2f181570a06327c2b8866704c1006601e88b501ca206c00480071176184459381111626295408586870cee2b640128b51004e02243d6816314820d4422f87bf09be03e40f284bb082e118c2818515040e1e6c0d84015800e22ec0888b1314aa00945a88015025e002a00ac007003229040878bef1176137c45a8611002a03e4615800f11722f6433b85e3003607040ea87f30fa6041c08a80648037001c45d811115b22c9c5898a5502161a1c0128b510f0a02a42d8882b013e30ac00781e118ba070a00cc0071176044456c8b27162629540858687004a2d443c280a90b6220ac04f8c2b001e078462e81c3007a02240038b2702222c4c52a810b0d0e2b6445d802516a2058c615800f17b20704235812f02b5005601e88b902222b645938b13000e29540858687117600945a88785015216c4415809f1856003c0f08bd9004e022436b8015038207542508a4102c611ac097815a802b31740e1400f807a2f6445d802516a20444589800714aa1e14054810b0b6220ac593868715b20224007808700f1002601e8007117622d43088bd915b22c9c0888b1314aa042c343802516a21e1405485b11056027c62e8027011200640aa80cd017a03e41e98001117230ac2c3803f0f7e29040b1807903c200745628161002a07042278105007a317422782e71176009c2c387bf117200fc08880750002071c0018251034612540b4801b007a01d462e8027038e13a400480ab094a0154031401b80721aa402b808100ee006a00cc12f18562b640038a55158a1f54013800303962f6445d802516a2044458987850152042c2d8882b18ba022400c8a41021e054c45b8bef041e07ec0e1401b98ba324400d401d807a044403a8027038e000c3dc88bd04a2068c09f80f510b900665ec800714aa044458988bb004a2d4400587850152042c2d8882b00f22c9c0b08ac515b21a1c04f8c5d002a07040f081c2802b00f40038a5502220224593816300a211aa007cbef116e0444589800714aa1e140548b270d0e16c4102400d82b61fda003c8bb18ba22e401e800d0032007400a811107e21e341f58025014e071c00382d103ae077c1f7827d1922003c5ec8b27162616ec2da8b5105de0624416882b060e077409788b3003e327c10486870f5a163c0df8c2a800f2c9c0888b13001a16ec2da802516a2003c5ec82ef002a007400c8089026e2b6414e882d10560c1c00388b717da098c3da8c5d02720b7c34387ad0bc622e41f88c910f1a327c0df8c2a8037327c0104007804a2d44088800d0b762c9c5898003004e00541fa8155046204dc56c829d105a20ac0a8814f001e2f64289812f11662b1412587190d0e1eb400d81b90e6230ac03c8c5d003e0054011802707ea000c11f832d1856003410c86e301ba037c64f800f17b22c9c0888b130b7616d40128b5105de08c409b8ad9053a20b44158307116a02d405b801d0032078418680ef0f1a09b422781c101221fcc21480070972193a011c34b1921007e5938111162622cc562824b0e321a1c3d685e308e2007c5f74021889e1e34136401f82ea13da007c8b9027a003c3908694802b007c010803d004a2d44088800d0b762c9c5898015026e2b6414e882d105616d417a8089038e22e403a812f158a092c16f86870f5a1704648836f195630ac011803d001a071c08888b900ea024c09e82fd0d2a0a540fc402397b2163c62e817509ee327c0234021807a00340e38111117201d40498151029e008c1b783b10bae0ca41b3401f807a00340e38111117201d40498151003e1c84398401f807a0094088800d002a04dc0e388b900ea32441b7801f007a00945a88111001a16ec5938b13002a04dc56c829d105a20ac2da82f5101a30ac5f68bd90f6a22dc3698263038e22e403a802719220dbc6558c5d06421a1c3d68058803f2d44088800d0b762c9c5898ad9053a20b441585b505ea203461585e9195622e462e8c9f0089006e1d8807b06521ca200ac8b9007a00340e3811100ea024c1b780fb02a21cc41ae838b0639003e01e87210105003601e800d067222e403a80a7004e071c45d8039001e108400a80cd017a0f4c2c34015801e10840138003039622f4057803d004e003c21088b9014e22ec0e38075001a0ce401c86d30b0d003e45c805f001e0a54398400f807a029c45c805f002a317445d802516a200c40888b13026e2b640e38075001a0ce401c82ed1856009c593800f0476144c45b826302720854415801b00420a4c0808c3d0055006e45c805f0e61003e01e88b900be003419c8031001e1cc401e830d116e22e405388bb0da6071c03a8039025e22cc18e8613117a05bc40d86790ee61bd2007c8b9005e003c18e8c90801f22e418e803d0002) (ReplayFast.packedGroup 6 0x3c1c68025029604441c7823b0002071c03a84fd03320fc43eb82390136026409383ab00de0c0c35482d103b60232009c0610e61003e002803d0002018418e8730801b001401e806106461cc2000c005007a00945a881111626000c09b8ad9053a067452a84250d3e20ac30b812f001617044598131192222f445a84750fae02d405b80e50cee327c45c8c2b00c2000439f8637044e017431381c9001a02b462e832b008a095403c8731045a2f62006c03d000a1024012814b038e0b44398818d06520572000c53900021cc2001c0031171002601e80050222052c0e3819b00761d9404a836a800f0a540fb8612800700f400280070222052c0e38003001a13d405680ab021a003c296830f0fae22dc00a8009000a00540c0889680131d9424a8019007a001400488bd001e004c00181cb017a044403a814b038e05c438883f504dd006619688b30cfa1f7c07a8415016500562048004802704dc45a400f801e04dc45a400f801222f4024812f11650036002803d004a002445e84b1022201d4003814b038e0b4409b867b02fa06440c788b502e20fd4006878100fa035404584f108de003c01e8005004a071c0888009117a052c03a82d102fa05c41fa800d01aa022c0f5818f044a06440c68896801f22dc3eb829b0f76025c01a80ff0f9a1654459855d0316039c01c400d807a001401281110296071c00488bd05a205f409b88b5032206342588003092a072c19680bb01e618840da86e5116d002601e8005022201d40a581c709fa05f4002803d004a071c03a819702960b4427a80ad01560cd419281fd04a622dc14d868a800f001401e8003000e052c45c807500c2035407b86d90da603e445b8041032606140c0813d112d001e3698005000e22f402588b6800f1b6436b80030099001609b88bb116a002409788b3003622f4072800d0a7200140008695005a22e2002c00d116a22ec09788b3003622f4072801509ea14e442d88b9007a04440348013116e04c400388bb001204bc459828d116a19dc32e87d708ea009c0e382fd04fe163427884df098608ac35485350a52001404083f1003222f2006c03d0036324445e801500262fb445d802516a20444589800714aa1e14054810b0b6220ac00788b7026204bc005881311660a3464f87d7116a11d405a80b715b22c9c343809f0cee3174013812d0a6e1a0c29885710a0e0174520800d0435006e01e80090f5d005645d800f0012108400988b7000e005409788b3116a19dc32e86db014a03941cc88bc802b04bc459803d001222ec09d834900d208cc19a82350d2a249411d8013116e001c09888b50cee19743eb8475004e071c146801509e2137c11588b905fa01c42c6831f0d52130c11e853506ae14a400cc0e504a2213a00ac03d002622dc00388bb001204ec1a4823b0fae22d423a80270a6e1c1c2988507048202c2009c00f0842002400982911179004e45c803d001204443d78c9105da22ec007822f0026005406780bd02aa30ac17e8273000e22d433b802516a229545898b27025e04ec39088b302c2002c19a826f027a1cc42b9841500e216341648c9f080613dc00c87d3020600ca00cc03d117600945a881111626001c52a87850152042c2d8882b07c208a400482fd00ea2b645938687013e185c45a8c5d038e011404780e30f1a2fbc2b786a8802b00f400780cf01a202f406688bb001222d435087af025e22cc308851f03ca069c0844013807a002417e8075117622d401381c700060afc097813b1166206c009800101e6042434d8335047e1ad41fa8131027a1a5408b819301860474292815f034e150435b84b50c61004e45a88bb001204bc45980e50c22079439081ed0e61003e00d88b7007a00540138003001e072c05e80cd010a002445d81c70222004c27a84f10a72022c00088b907ea1f1c17e8018802700f4004822f004e000c00781cb017a033400988b90a220ec40518245048e1a5c394832d04b5006e01e80270006003c0e580bd019a021400488bb038e04443eb86db04b2161c0d284f509e214e43e0808b000222e41fa87c70033024c30a81a8802b009c001800f039602f406688bb09be06ca009c8bb004e1f5c12c400f917a00f43d78009801204bc4594009800e22ec45a861117b22b645938111162629540858687004a2d443c280a90b6220ac04f8c5d011230ac00781e1002a006400d80f906a2290400486990cd60bdc27b846b0382113c1738c9f02ee1424153812f1589002600388b50cee002445c80151036006c06880cf1176184407c80010d36004c072802516a204445898a550f0a02a408585b110562f6400c858f15b22c9c343809f1856003c0f0801e802700f403a81c7000615cc0b38801032e0564261813d0e621054009401b807a22ec0128b5102222c4c0038a550f0a02a408585b110562f6400a80190b1e22d40728ad9164e1a1c04f8c2b001e078445c8075001202d405b86110cee009c001801d000203cc11f83f50036013c0c981510e61006e003801b096a22ec00a88b517b2184400480b7016a22e4615800f15b22c9c0888b1314aa042c343802516a21e1405485b11056027c0f080e50032163c00e8677003f327c00f401b807a00540138003116a2f6400388bb0c22002405b80b5117230ac0078ad9164e04445898a5502161a1c0128b510f0a)) (q (ReplayFast.packedGroup 3 0x20ac5f78bd90f6a05fc09787311166002c10b82950bc6327c1d884090652001c35f836502ba00240b7800f04e20054002803d001a04bc45988b900c21cc40038001116e085c19483b106ca10240ae8009052a1afc0b7800f0d1e04c464f88bd103631741768bd9185600140008bef004a0444001819d14aa04dc5898b510016178c56c8ac5192222f414e84250d3e20ac3da817f116e22d4210808903e617cc2ef81bf0fe632b40e0880f089e099c28480130d8900561308c2a802710dc1278a40801f00f400288bd000222dc0a581c7002e07c40b9817a801b000445b800d1171000645c803d000a004c01e80050006) (q (ReplayFast.packedGroup 1 0x19f40014007807a001400088b7000622e40308512800700f400280250006000445b88b918ba0184088800d16a22c4c09b8ad9053a067452a84250d3e) (ReplayFast.packedGroup 0 0x8bb117200f4002806100021c843984001800a001c0088001116e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000102000008000008000000000000880048000000820080000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000102000008000008000000000000880048000000820080000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000102000008000008000000000000880048000000820080000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [43, 53, 59, 87, 90, 103, 107, 159, 183, 205, 212, 230, 234] 0x44000102000008000008000000000000880048000000820080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
    exact (j6.mp hpred)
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

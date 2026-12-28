import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x13a66d4d8)) (leaf 0x16e2d459833)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1f61ec3983b) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1508f0)) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61b43584b) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10760740c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x15269d28e)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1ca1b432863) (leaf 0x2023f478881))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1a224447889) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3746684d)) (.fork (leaf 0x1e61d439863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1d62b4558a3) (leaf 0x11ee36270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x145683504)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x10aa13) (leaf 0x2023e47b8d9))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1b235c64859)) (.fork (leaf 0x19224444809) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x185703604)) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21bc3382f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1d239c64869)) (.fork (leaf 0x10f1a5) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x161ebc296)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee1a433827) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023846e8d1)) (.fork (leaf 0x110197) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1dc39857) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1de33c5786f)) (.fork (leaf 0x1da2f45682d) (leaf 0x13d84a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 39 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 46 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 42 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(conC h 4 (by decide)),(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 60 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 50 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x142854)) (leaf 0x17a2d459895)) (.fork (leaf 0xc21742681d) (leaf 0x1f23dc6b8b7))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1b235c63857)) (.fork (leaf 0x2022043f879) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x17aeee2a4)) (leaf 0x10d1c7)) (.fork (leaf 0xda1ac3282d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1c629c51883) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x15a6ad292)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1d436865) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1151dd)) (.fork (leaf 0x16a2644a893) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de33c6588f)) (.fork (leaf 0xf21d439865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1e23bc758af)) (.fork (leaf 0x15a2ac5282d) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14b68f28a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xd619431823) (leaf 0x1f63cc7587b))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63746d89b)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2bf)) (leaf 0x1da374668cb)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15229c52889) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x168eca29a)) (leaf 0x1c631461883)) (.fork (leaf 0xf21a433865) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e42c839) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x10c159) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1e22c4578ad) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 57 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 48 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 44 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(start h 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 52 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1418d2)) (leaf 0x1762dc598a3)) (.fork (leaf 0xba16c2a84d) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x176ee62a2)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x14227c48821) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1566a5290)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xea1a432845) (leaf 0x4f01e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x12e25449883) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61cc29833) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1d62ec578ab) (leaf 0x122e3e272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x148689510)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f23646a859)) (.fork (leaf 0x15623c45883) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x18c7112ae)) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x109151) (leaf 0x1da3ac7186b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1656c3298)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xda19416825))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1722844c889) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13e8cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 56 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 47 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 43 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 62 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 51 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14267d4f8)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee35c63857)) (.fork (leaf 0x12622c41803) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x180efa2a8)) (leaf 0x1a232462889)) (.fork (leaf 0xda1942682d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x15e6b5568)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ea1d432855) (leaf 0x11d88a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1da2c45688d) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1468dc)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1c61cc33863) (leaf 0x2023f47d8bd))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f636c6985b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3446688d)) (.fork (leaf 0x1021c434831) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1d22c454889) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x16c6d129c)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d21c434865) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ca38c62865)) (.fork (leaf 0x13e26c4b88f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1622bc48831) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 41 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 59 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 49 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 53 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x13b66f4dc)) (leaf 0x1762d459833)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1b235462895)) (.fork (leaf 0x102a03) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x173ee02a0)) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1c22844f899) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1546a128e)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca19431825) (leaf 0x85))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16228448889) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61dc39833) (leaf 0x11a804))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1d62b45588b) (leaf 0x1398c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x146685508)) (leaf 0x1ee2dc59897)) (.fork (leaf 0x1021842e851) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1c23646a859)) (.fork (leaf 0x11e23445883) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x188f0a2ac)) (leaf 0x1d636c668cb)) (.fork (leaf 0xde1ac3382f) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1d239464869)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x14c868)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce1bc33863) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1b22644b889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e234467891)) (.fork (leaf 0x1ee1dc39867) (leaf 0xc4581300))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023c4748d1)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13065927a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 39 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 55 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 46 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(prev h 42 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 61 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14167b4f4)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ae34c63857)) (.fork (leaf 0x2022043e841) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x17def42a6)) (leaf 0x19231c62889)) (.fork (leaf 0xe21b43282d) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15a2a4528a3) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x15ceb2294)) (leaf 0x17a2d45683d)) (.fork (leaf 0x1ca1d432825) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1cc32855) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1622b45282d) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x14ce92522)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619c31843) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1be36c6985b)) (.fork (leaf 0x13e2444788b) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1a23346284d)) (.fork (leaf 0x10a16f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1d638c5586b)) (.fork (leaf 0x1622a452889) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x14e86c)) (leaf 0x1c634c61883)) (.fork (leaf 0xe21a433829) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x10114b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14227c4d897) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e635469893)) (.fork (leaf 0xfa1ec3585b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622bc54831) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 41 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 58 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 49 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 44 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13e675282)) (leaf 0x1e62dc59893)) (.fork (leaf 0xba16c2681d) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x152874)) (leaf 0x1ae31c61847)) (.fork (leaf 0xe21b435865) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ee39c53867)) (.fork (leaf 0x15629451883) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x149862)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1a432845) (leaf 0x6604c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ba3546685d)) (.fork (leaf 0x16626c49883) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1a233c6384f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1161ed)) (.fork (leaf 0x1d62bc5582b) (leaf 0x124e42274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x14968b514)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xce19431823) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ba36c6989b)) (.fork (leaf 0x15a2444688b) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x2b7)) (leaf 0x1d633c6584b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16e2bc53827) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x14d86a)) (leaf 0x2023045e8b9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e6394718c3)) (.fork (leaf 0x17627c4d893) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ae354698c3)) (.fork (leaf 0x106a0b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1f63dc79873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 40 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 43 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(start h 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x144681286)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xc217c2b84f) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18624c41803) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1558fa)) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc35867) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1e23a473869)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x14b8e6)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x15222414809))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21dc33857) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1de39c678af)) (.fork (leaf 0x15a2944682d) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x15069928c)) (leaf 0x1722d454839)) (.fork (leaf 0xea1a432863) (leaf 0x2023fc7b8ef))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1762bc568ab) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x16f6d729e)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21a432829) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e636c69853)) (.fork (leaf 0xf61cc3585b) (leaf 0x122814))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 42 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(inc h 45 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 54 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x13ae6e4da)) (leaf 0x1762d459893)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1f61ec3583b) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x172ede2a0)) (leaf 0x1151c5)) (.fork (leaf 0x1d61bc35863) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1d239c638a7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x15369f28e)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca1d432863) (leaf 0x2023c460881))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x16224446889) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61d439833) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d62ec568ab) (leaf 0x11fe38270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x145e84506)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1021842f851) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19226444809) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1568fc)) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1626bd296)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xde19c31847) (leaf 0x420740c815))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x202384688a1)) (.fork (leaf 0x1422644b889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c234467891)) (.fork (leaf 0xee1cc33857) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x2023c4768d1)) (.fork (leaf 0x15e2ac5388f) (leaf 0x12f65727a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 39 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 55 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 46 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(prev h 42 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 50 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x140e7a284)) (leaf 0x17a2e45a895)) (.fork (leaf 0xba1542681d) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3646b857)) (.fork (leaf 0x2022043f841) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1538f6)) (leaf 0x1111c7)) (.fork (leaf 0xda1ac2682d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c62cc51883) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x15b6af292)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xea19422825) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a25449815) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1d439865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1e23bc738af)) (.fork (leaf 0x1622b45288d) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x14c69128a)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe619431823) (leaf 0x1f63cc6d87b))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x10f18d) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba344668c5)) (.fork (leaf 0x10716f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1722a453889) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1696cb29a)) (leaf 0x1c631c61883)) (.fork (leaf 0xd219c32829) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1b635469853)) (.fork (leaf 0xfa1ec3985b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1822c4578a9) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 41 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 58 1 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 48 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 44 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 52 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13de74282)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3d85f) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1776e72a2)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1c22844f821) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1576a7290)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ca1d434865) (leaf 0x5b036))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13625c49883) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be344678c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13a844)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x148e8a512)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe619c32863) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1be3746d8d3)) (.fork (leaf 0x15626c45883) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2b3)) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x165ec4298)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e234466891)) (.fork (leaf 0x1ee1dc33857) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 40 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 56 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 47 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 43 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(start h 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 51 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x142e7e4fa)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xc217c2d857) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x18622c41803) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x181efc2a8)) (leaf 0x1d232462889)) (.fork (leaf 0xfa1b42682d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a29451825) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x15eeb656a)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12222408809))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1be35c6789f)) (.fork (leaf 0x16e27c4b893) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21dc39857) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17a2b45288d) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x14f69752c)) (leaf 0x1822e45a839)) (.fork (leaf 0xe61ac31823) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f636c6585b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1a23344684d)) (.fork (leaf 0xf61dc3a873) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x14f8ee)) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21e434865) (leaf 0xda19426845))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1d239462865)) (.fork (leaf 0x1be27c4d897) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xced96242))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622b454831) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 41 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 59 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 49 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 45 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x13be704de)) (leaf 0x16a2cc51833)) (.fork (leaf 0xc21742d84d) (leaf 0x1ea3cc5a875))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021f43d875) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1518f2)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d61ec35863) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ce38c63867)) (.fork (leaf 0x1822844f891) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1488e0)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xda1a432845) (leaf 0x87))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61ec39853) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x121e3c272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1448d8)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1021842c821) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1b235464859)) (.fork (leaf 0x15623445883) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1578fe)) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1646c1580)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ce1bc33847) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ce394718c3)) (.fork (leaf 0x1722644a889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1a233c48851)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13165b27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 39 7 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(pinD h 47 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 51 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x141e7c4f6)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xfa1742681d) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ae34c4b857)) (.fork (leaf 0x2022043c841) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x154878)) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43284d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x15deb4294)) (leaf 0x10e1bd)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x109147) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e2644b893) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21d432855) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1de3ac738af)) (.fork (leaf 0x1da2f4588ad) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x14d693524)) (leaf 0x1722dc54839)) (.fork (leaf 0xe619c31843) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e27c4888f) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3446688d)) (.fork (leaf 0x1021c437851) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1d22a452889) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x16b6cf29c)) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1e63ac71863)) (.fork (leaf 0x1be2844f897) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x121892))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1e638c69873)) (.fork (leaf 0x1822c457831) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 41 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 49 5 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 44 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(inc h 53 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x13f677282)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x179eec2a4)) (leaf 0x1ce33c63847)) (.fork (leaf 0xfa1b435865) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1c629451883) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1596ab292)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xea1b432845) (leaf 0x73066))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x10e1dd)) (.fork (leaf 0x1a62cc49883) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3446788f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x125643484)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x149e8c516)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe61ac32863) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19a2b44688b) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2bb)) (leaf 0x1d636c6588b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1de3ac7186b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1686c929a)) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x17627c4d88b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e43b839) (leaf 0x120810))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822c4578ad) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 40 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 57 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 48 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 43 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(start h 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 52 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x144e82502)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xfe17c2d857) (leaf 0x1101f7))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1b235c6a899)) (.fork (leaf 0x13224444809) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x184f02602)) (leaf 0x19e334658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x160eba572)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1a433847) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xb214424809) (leaf 0x116a2b)) (.fork (leaf 0x16e27c4b817) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1a233c66851)) (.fork (leaf 0xf21dc2b837) (leaf 0x11e80c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1de39c5786f)) (.fork (leaf 0x1da2f45688d) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x14785e)) (leaf 0x1722d44c839)) (.fork (leaf 0xd219431825) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x14224447889) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da3346284d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1d62bc568ab) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1706d929e)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61b435863) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1d239c718a7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1b235469855)) (.fork (leaf 0xf61cc2d83b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2d459893) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 42 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(bitC h 58 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 60 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 50 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 54 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x13ae6e280)) (leaf 0x1762d4598a3)) (.fork (leaf 0xf616c2581b) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ea35469855)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1726dd2a0)) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1d61b43582b) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3a473867)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x132834))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x152e9e28e)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xea19431825) (leaf 0x2023e478881))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x14224446889) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da3344684d)) (.fork (leaf 0xea1cc29833) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762b45588b) (leaf 0x11f637270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x145e84286)) (leaf 0x1722dc53837)) (.fork (leaf 0x1021842f859) (leaf 0x2023e47b8b9))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1b235c4c859)) (.fork (leaf 0x15226444809) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x15687c)) (leaf 0x19e3346588b)) (.fork (leaf 0xe21bc2782f) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1d239c54869)) (.fork (leaf 0x1171a5) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x161ebc576)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1bc33863) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023846c8d1)) (.fork (leaf 0x13225c4a889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1dc39837) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1da2b44682d) (leaf 0x13d8ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 39 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 55 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 46 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 42 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(prev h 50 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1428d4)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xfa1742a84d) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3646b897)) (.fork (leaf 0x2022043f861) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x153876)) (leaf 0x1101c7)) (.fork (leaf 0xfa1b43584d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1662ac51883) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x15aeae292)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xda19422825) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21d439855) (leaf 0xba56d236))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2b45582d) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14be9051e)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe619431843) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63746d85b)) (.fork (leaf 0x10e18d) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x63e)) (leaf 0x1ba3346584d)) (.fork (leaf 0x10416f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1622a453889) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x168eca592)) (leaf 0x1a631c61883)) (.fork (leaf 0xd219c32849) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d639c71863)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b635469893)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xca58d240))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1622bc56831) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 58 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 48 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 44 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(finish h)⟩,(up h 102 [101, 110, 38] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 52 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x13d673282)) (leaf 0x1762dc59893)) (.fork (leaf 0xfa1742d855) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3d86f) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x176ee65ca)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x20238440861))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1822844f821) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x156ea6290)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xea1a432825) (leaf 0x5a034))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16625449883) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb6565234))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da394668ad)) (.fork (leaf 0x1762bc5582b) (leaf 0x12363f272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x148e8a288)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd619c32863) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x10813f) (leaf 0x1b23544c859)) (.fork (leaf 0x19623c45883) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x18ff1862e)) (leaf 0x1d636c678cb)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1656c3584)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b22844c889) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c234466891)) (.fork (leaf 0xee19c2b837) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 40 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 56 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 47 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 43 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 63 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 51 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x142e7e284)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x10215d) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x14622c41803) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1816fb2a8)) (leaf 0x1b232462889)) (.fork (leaf 0x1da1b43284d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1d239c72869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x15eeb6294)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x390360680ca18822024) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21dc39867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1de3ac678af)) (.fork (leaf 0x1da2c45682d) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x14ee9628c)) (leaf 0x1822e45a899)) (.fork (leaf 0xe61ac31843) (leaf 0x2023f4768dd))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1da3446684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1d22e454889) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x16ced229c)) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21a432849) (leaf 0x20230440841))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ea3a472865)) (.fork (leaf 0x17e27c4d897) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3585b) (leaf 0xce595242))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e22c457831) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 41 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 59 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 49 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 45 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 53 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13be70280)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ba35462895)) (.fork (leaf 0x104a07) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x151872)) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ee39c71867)) (.fork (leaf 0x14227c4c821) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x148860)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xea1b434865) (leaf 0x7))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a228448889) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e61ec39863) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1762bc558a3) (leaf 0x12163b272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x144858)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1021842c851) (leaf 0x1fa3ec798db))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x13623445883) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x15787e)) (leaf 0x1b63346588b)) (.fork (leaf 0x1de1bc35867) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1d239454869)) (.fork (leaf 0x16e2bc548a7) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x14c8e8)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xee1bc33827) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1422644a889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1e234467851)) (.fork (leaf 0xee1cc2b837) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023c4688b1)) (.fork (leaf 0x1de2bc4782f) (leaf 0x130e5a27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 39 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x141e7c284)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee35c69857)) (.fork (leaf 0x2022043c861) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x17e6f52a6)) (leaf 0x1a232463889)) (.fork (leaf 0xe21b42682d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x15d6b3564)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0x1ca19422825) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13e2644b893) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d439865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17a2c45688d) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14d69328a)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xd619c31823) (leaf 0x1f636c5d87b))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da374688cd)) (.fork (leaf 0x10c16f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1722a452889) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x14e8ec)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21a433829) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x10314b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x17e2844f89b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x121812))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1e638c698b3)) (.fork (leaf 0x1822c457891) (leaf 0x136e664ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 41 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 58 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 49 4 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 44 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x13ee76282)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xfa1742d81d) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021fc2f83f) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1528f4)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21b43584d) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1ce31c53867)) (.fork (leaf 0x16629451883) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1498e2)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1a432825) (leaf 0x6a054))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1a626c49883) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be3446788f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1181ed)) (.fork (leaf 0x1d62ec558a3) (leaf 0x125643274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x149e8c288)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1c619c32863) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2444688b) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2b9)) (leaf 0x1d636c658c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x167ec829a)) (leaf 0x2023045e8b1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b627c4d893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1622bc568a9) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 40 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 43 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(start h 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 52 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x144e82286)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xbe16c2b84f) (leaf 0x3ec3f87c0f71cc3585b076))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18628c41803) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x184f022aa)) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc3584f) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1606b9296)) (leaf 0x1822fc5789f)) (.fork (leaf 0xee1bc34867) (leaf 0x19222424809))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1a233c66891)) (.fork (leaf 0xf21dc33837) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1de39c6786f)) (.fork (leaf 0x1da2b45282d) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x150e9a28c)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd219431845) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x12223c46889) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3346288d)) (.fork (leaf 0xf61d439863) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15e2b45588b) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x16fed829e)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1d239c718c7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1b235469895)) (.fork (leaf 0xf61cc3583b) (leaf 0x122894))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 42 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 60 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 50 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(inc h 45 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 54 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x13b66f280)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba3646a895)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1736df2a0)) (leaf 0x19e324638c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1822844f899) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x153ea028e)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xca18c22825) (leaf 0x5))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224446889) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1762b45582b) (leaf 0x139842)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x146685286)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x1021842e859) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1c23646a899)) (.fork (leaf 0x1922a444809) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1887092ac)) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1626bd578)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xde19c31827) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722644b889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c234467851)) (.fork (leaf 0xee1cc33837) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023c4768b1)) (.fork (leaf 0x15e2ac4782f) (leaf 0x12fe5827a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 39 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 55 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 46 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(inc h 42 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 61 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 50 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14167b284)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1b235c4b857)) (.fork (leaf 0x2022043e879) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x17d6f32a6)) (leaf 0x1151c7)) (.fork (leaf 0xe21b43284d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x14a8e4)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1d432845) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1c237c6789f)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d439855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1e23bc678af)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x14ce9228a)) (leaf 0x1722dc5a839)) (.fork (leaf 0xe61ac33863) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x11518d) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da344668c5)) (.fork (leaf 0x108a0f) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1d638c6586b)) (.fork (leaf 0x1d22a453889) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1696cb594)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21a433865) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1f63cc69873)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 41 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 58 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 44 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 52 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x13de744e6)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021fc3b86f) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1776e75cc)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee39c63867)) (.fork (leaf 0x14e29451883) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x157ea8290)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xd219422825) (leaf 0x5d03a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a625c49883) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1a233c6388f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11b806))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x15e2ac4582b) (leaf 0x13a8c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x14968b288)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xce19431843) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f637c6e8db)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x2b5)) (leaf 0x1d633c6588b)) (.fork (leaf 0xde19c2782f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x165ec4586)) (leaf 0x118a2f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1d639471863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xc758730c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 40 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 56 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 47 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 43 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(start h 2 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 51 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1438d6)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14624c41803) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x15587a)) (leaf 0x1b234464889)) (.fork (leaf 0x1da1b42682d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x14b866)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21dc39837) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1da2b45288d) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x14fe9828c)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xda1a432863) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da374668c5)) (.fork (leaf 0xee1d439833) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15e2b4558a3) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x16eed629e)) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a432849) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1be27c4b88f) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622b448831) (leaf 0x1386694d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(inc h 45 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(inc h 54 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x141852)) (leaf 0x1e62d459893)) (.fork (leaf 0xc21742d81d) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021f43a85d) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1766e55c8)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1c22844f891) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x155ea4290)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0x4e01c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61cc31833) (leaf 0xb5563234))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1762bc5588b) (leaf 0x12263d272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x147e88288)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x10218428821) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f23646a899)) (.fork (leaf 0x13623c45883) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x18bf102ae)) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x164ec2298)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b22644a889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1dc33857) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13e84c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 56 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(inc h 47 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 43 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 62 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 51 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14267d284)) (leaf 0x1ea2f45a895)) (.fork (leaf 0x1ba1f42e81d) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x20220438861) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1548f8)) (leaf 0x1d232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x15e6b5294)) (leaf 0x1161bd)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16e27c4c897) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1d432855) (leaf 0x11d80a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17a2c45682d) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x14685c)) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619c31823) (leaf 0x110a1f))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f636c6989b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba3446684d)) (.fork (leaf 0x1021c437831) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1d632c5586b)) (.fork (leaf 0x1722c454889) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x16bed029c)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21a433829) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1da39471865)) (.fork (leaf 0x17e2844f88f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1ec3985b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1e634c59873)) (.fork (leaf 0x1e22c457891) (leaf 0x1376674cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 41 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 49 6 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 53 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13f6774ec)) (leaf 0x1722d459895)) (.fork (leaf 0xc21742a81d) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x2022043f87d) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x17a6ed2a4)) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xda1ac3284d) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16629c51883) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x159eac556)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xea1b432825) (leaf 0x79072))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1121dd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1d62ec5582b) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x14585a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xd619431843) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19a2b44888d) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2bd)) (leaf 0x1d636c6584b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1161a7) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1686c9590)) (leaf 0x18e31461883)) (.fork (leaf 0xe21a433865) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e43a859) (leaf 0x120890))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1622bc56891) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 40 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 57 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 48 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(start h 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 52 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x145683286)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xfe17c2b84f) (leaf 0x112a23))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1b235c6a859)) (.fork (leaf 0x15224444809) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1857032aa)) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21bc3384f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23a473869)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1616bb296)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023846f8d1)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1dc39867) (leaf 0x11e88c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17a2b44682d) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1478de)) (leaf 0x1f22e45a839)) (.fork (leaf 0xda19431845) (leaf 0x2023fc78881))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16224447889) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3746688d)) (.fork (leaf 0xea1cc31833) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1762b4558a3) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x150870)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ec3686b) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea354698c5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 42 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 60 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(inc h 50 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1342225c80b089330245f94447838e06f40e281c9192a0a8c61a885100021d5415244458ea61f32221c2b30e5e1e043934437845633b4112443387860efc1554431886232a40d681950f9d10c60cc81b30f9d10be0048c55176a308c63e4427980230641ff4417992626dc4dc88331076300c6008cab10e6103643883ea881326ac6ad89ae88073024606839087ff2fe46b88bf487ef2b9457382a487d726ec4da82ac87c311542cf43d994720f621efc26d142e0f6651e82ac87af0b3c151437186e20dbc151426d9936284c1368a1686c30d841ae82a2879f323c21283cb80e2033a1d6cc8f084a01d406743ab86660ce415543a9a2a6458a182c3051f250e9e1828f90874b0c147c743a3860a3e321d0c3051f150b061608ea6873f0b04752439d85823a8a1cdc2c11d410e261608e9e85d30ba474c438385d23a5a1bfc2e91d290df61748e9286f70ba474842eb85d639ea1bcc2eb1cf10dce1758e7686db0bac73a436585d639ca1b1c3031c450d461818e20869f0c0c70f434d860638721a5c2f51c010bee17d8df086930bec6f742fd85fa378a183c2fd1bc10bb66e9830705da37121a3c3071b810d06646891e867732343ae40879916021a023cc8b008d0c9e53e8d6315010c964f68aa914f50c7e3708c6311350c761b582a286331c343878caa86273e9448e8fa6860b3e1c0008f8885ff217c430886310ca0ab44e989d519550be615889e113f2326c038806a85ef2ba457582a485e331745b840858d7a021464a42eb9cde0acc73842e99d1a3a3c08dc7590eb6325408d8c9c85cf39f46698e7e82833aa40a08eaa85833a6c15b8e9c8017002c7258e5a80170c4c17483031c4a0c0470b82ff1c0e0bec6fb82f905ce0bac17882f70582002c8b0915f1b0d002e0058d9485830b046d142f785ee36b2178c2f11b750bae1758dca85cf0b9c6ed42f985f237a2174c30306020bd417d82fd1c6e38e47148e231c2638547058e031be2378c18282ed05d2370c6e28dbf1b66069c6d843059ba60c146e743139c763922183c3071b5e0abc6d8430785d236ca182c6f119210c0e70c82b51c350c0617a82ff1c090bd6180830305ea0bb41748dd51bae373c6e18dc51b7e36cc0d18db086070bf46f2430185f637ca17fc2ff05fa0be46f342ff85f637d217ecddd0006377a17dcdeb056237b217cc2e705ea3762173c2eb05ce3722175c2f105d636e2178c2f705e236aa17bc2f705f2457c8ae8d8485f3002c6c942f78582368217ac2e705da371a173c2eb05ce36da175c2f105d636a2178c2f105ea45748ad8d8285eb002c6c842f18582367a176c2e705d236d2173c2eb05ce369a175c2eb05da456c8ac8d8085db002c6c742eb85823672174c2e71b4a0ba4175915722aa35f2175c00b1b150ba61608d9885cf0b9c174915922ae35fa174c00b1b190b9e6cd82c19916365a005cc871b1100260048d2700150afe0048d2500150af60048d2300150aee0048d2100150ae60048d130015001e0048cf3001500160028cbb000d0ade0028cb9000d0ad60028cb7000d000e0028cb5000d00060008cb300050ace0008cb100050ac60008caf00050abe0008cad00050ab66468c89194d0aae6458c8719490a966448c8d19450a8e6438c8b19410a3663d800a851731d400542779882002a139cbcb001509c649c800684df24dc003426d9266001a135c92f000d09a6495800684cf238c001426591be000a130c8d90015097e3b9800684bb1dc4003425b8ed6001a129c767000d09463b28006849b1d8c00342438ec2001a117c71b0005087638b800284331b4c00342178da2001a108c6cf000d083e3668006841b1b2c00342078d92001a102c6c7000d080e362800683fb1b0c00341f98d1a001a0fac68b000d07c6344800683db1a1c00341eb8d06001a0f2c681000d078e33f800683b719f400341cf8cf6001a0dbc653000506d63268002834f192c00141a38c92000a0d0c0070c8e00120cfc0070c8a00120cec0070c8600120c4c0070c8200120c3c0070c7e00120c2c0070c7a00120c1c0030c7600020afc0030c7200020acc0030c6e00020aac0030c6a00020a7c0030c6600020a3c0030c620002095c0090c5a002a094c0090c56002a093c0090c52002a092c0090c4e002a091c0090c4a002a090c0090c42002a08fc6190011047630b8008821b185400441098c1a002207cc5df001103de2ee800881eb15bc00440f3889a0022078c2c1000903be15e800481db0aec00240eb856a0012065c26d0001031e13380008183099400040a384c20022050c25f0011027e12e8008813b04ac002409b8252001204cc1270009025e0928004812b048c002409382420012048c11f0009023e08e8004811703dc000408981e2000203dc0a3000901e6050800480ef027c0024069813a0012033c0990009019604b800480c70254002405f8126001202ec0910009016e034800080b3019c000405780ca000202ac05f0009014e02e800480a3016c002404f80ae0012026c055000901160288004807b013c002403b809a0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x413235fc2db05c20a8a35ecc9d0ba6327408c834a8d7329ec6af8a808d5b3b6c3f18edc88c311841514657855e250c33a86568d572eb4354cb791ac22dc2327c64f1ba10d3e1a78e548d4b146c89046a18a36447a320c6411bf918de31b8e0c85ab0b4416a8bb316e11a7664d88ff1532284a34dc5530a7e32a234ccc9b083a23fc50d46979e5e219c7984695a09628fc82646938fe206c4156800505551a467b682491ed51a3e79e8f3f1e5e3cc47918cef1e351a367fc89bd1ff51a2e5248caa8d13214464a46879186223a342c6e1111d152e5dd854b19391a0e15384da8d030a2464d467f882a10ac24583268cfb300c6008caa8cf71a8c3528c9b191e105406746679812303464d8289095d19962748cab18022fda331cbb30bfe2dc2330ca3b146e32aa22dcc950d76116a2a8c551026a145a32fc65d130d19663c08789054909264638c97049232544688c908cab325c119857a8447325c11982230ca7071c0e282a28ca31aec37d460f8eae1f3227dc79b0f3a0a9226ac45d0a3e12ba1a8c4d519390d2e2ab860e86070abc32b43018f2a1e3415242f5992a1d3c430885485d713ec64a42e993c6277c15242e787820ef465442c194fe35a453d400b85ce194416082e905f63a2c17583510696002c17a8301060639ac7368e3b0ca6389c72e8df9016e323a329ce011c2a194c7148e5f1c161ba464846539c4638447108e351c8a392c72b434b869638c471d8e4286a338ec1a88e451cb2002c736465182823ad2173cec71d8a19441738eb68ca30bec7438383073e0de60a08eb285f70de4328834f1cb20bec1a88e468ca339a41a78e4b1ca90d3e17d8e3b1c850bf61768e2c85f70bb41a58e3285db0d3c328865305f60bf432782ec8ca719046ff46518c6e383a327cdcd0cf2373a326cf79000e3dea325cfb3000a3ed2324cfc112be3f0a323cc9120fa2aec83f4645a1d22e348754643a2860afc8a24363a29600248a64351869638d41b186370602384a1a5c3510c8619041a546438c6e3842320cdf9192637ec03a8c8e82833aa40a08c970f3e3aaa189cfa7062632741548fa48c7f122c152894f14f518f664a8757117a216231dc4cf0c73122c5f846379c12021470546359fe6401c8048ff91ff63fb46828fe4892b32543ab88bd092918ce60387ff17f118c614e82db04e918be431886107d518b600082cd04fe09d2315c839192518a64e282ac8c4f1d7c55e89268c4b25045c18b7689cf327422a84e709a9085e64a8c910d5e1bf410b8856888b2ecc2228627122a1892313c5ff134d189622282a484a3324c60488348487324c1288243106907e63e8824d03f20ab210ccc91040e086437e46238c4221cc25c424d8f9a09343e8462190ee21ec1f5461f91961d443e6461d81020aaa30dd04b209a15bc5288c9a8c332fc46b58bf8863b0d9c18e41e983d2325230bcb731a962dea30acc910dc2230c37d461398522b745f8460f854e1342306c13f0a4a059a305cad315aa0a92304c8a3191e00dc06841df822e077a2ffc95112ae0a922f9c4e309ca0aaa2f7c0a701560a8a101cc910dfe080c37d45e99426326a2f1c5a908ba167a2f0c3d90762293452982ac8bbf2a0c69d8a848bbb040c25045db89ca040c25944b589ca040c25a45d9826210da2e6cc9d0536138c2e4c4db19ae13522e1c2b709ca040c0d4812c8b832a8c5578caa8b7f318c4fb86e514f5122e4fb848a805300a464745bb928a0a922d9c9f50b6516d689185d7224916ce4a28a7c8a37446488d851b1816326a2d5c7571939169e5218a41055908be5d5822e8b472b8456f82a48b3b3b8477b459b8d5e215a2cccd2d0e09165e4798a18843b087464a45959436326a2c9c91b1772127a2bfcc9511961ad440c84ee89d33074274457b8446325a2bbc1fd041a1c022bad0ff057644022b8cce9044515be82583c5209915b615688f9143515a660e8c27097112ae2558c948acb259c4d944ab993a1d5c2554085810a32422b1d01d206515863be8bb3128214aa2aed08b057242322adcbb316f91536894854c8aab216c64a454f8a2a44d22a6c515226514b62968c9a8a7b308c60c8caa839332540e48c9310c2216a29ac9a1133a2622299cc571846232463e44ef89de3252296c39519ee0e5a295cb771af62dd2291c2bb0a45149e86484e72195148e28c84df0a7215ca28dd1190b62446a28ad12d057a44ba282c757163913ee46584ee845f2e2c4a0822e89eb25844b589aa89e7207440d82a489e30fdc5f844ef98561d5c42844ed98ba252453f44c993e61322275cc5318f913a66138caa899f206440b82a4845f318456e8b7a843b08bc10e885a899b1df45be44c993e20a92262cc9510b6355442944bf956229fa12dc21704b60ab225ec7cd1a8e1f3a25cc9b7137232aa255cc95193a30ac5dc88511032205c1fb82a5122a2c72253c91d1939129660d8c251955128e48989a6894312cc67b84b4893f26a46ae89a6844b089464b43df87be326a110c221192d127626b8cfd09b112664f68aa91509125664a881518562142245c9f505491226301860708ff2e2c3be8bb308fb25045ba447b98d225245ba4479857a178a115c22b192d11de16582c5054501d603a86a9193511c625784b70132138c15543d785ae0f5a22dcc95185a2142227c2b310161cbc393444d8232) (ReplayFast.packedGroup 6 0x331c0684767993a174c08b84d08ecb327415585f30216135a3b1cc8f01be1d8603980d28d4b409c8204693a04e40ea348cfff202919367ea8fe88c973f547f746498c9a1922323cf351e95190e79a8f50874b3c2478f43a19e123c921bdc37b1ded0dfe75d8ed282830504766434d9d763b32189c313219a1e9485d431386261e9485e4313869a0c4c3cf909e869b191c855431386260e943cb907486270c4c3c3906286270c4c3ba905086270c4c3b9903c86270c4c3b8902886270c4c3b7901686270c4c348900086270c4c3258fea86270c4c1a6837f07423e72189c3131fad0d36321834d0eda3d8a321c5670ed63d322b3c4410ed23cda220c3890ece3c821c4c3890eca3c2a1c4c37b0ec63be21bdc36507123b8a1b2c14106f63b3a0a0c36502823af2035c2b1014e01c40dd806a868f1fa40d4869284b3325c3c788c30dba223a12bc25904ad012e220804a8093159c02442ed85da39441a387611cc90d9617683650c86394a345c68b0d491eb63d686a48f671a2c3d948118f5a1eca406d0c521ad201686390d48fef431486a47f5a14a42d23f9d0a521651fbe83586368fd7412482d47e7a08e416a3f2d01d20691f8e80f90328fbf3fd480547db9fee402a3ebcff720191f261d18fe0860b3d5c18247c79eb20c123e2cf2d1e811f067958f408f7f3cb47a147bd9dfe3c523ddcf011e2d002e0058eee8f73002c77642ed8f720bb471747b99c5639023dad1390f690e7e89b87b4870744e489f4379a26e44fa17dc2fb1dad0d2617d8ed480170bec0058ed885fb0d2475f42fb8f720de41cf838305fa0bec74447b986923b0a3dbc3491d811ed689d83628a9f44ac2a746a5a22e1a923d9d1150d491a8688986a08f634444350468ba1ce1a2a3d6d0e50d15193e871864e8f5743843274641a1be19023d3d0dd0c811e9685486478f3e427231bd07b0c6d0e9e83c83a68abb41dc2ae8647210915762ae90928f3f1e5c3cf90730c8e42023cfc55d211d1e5e8308787a09e1dd681c8773a04a1dc6809876f9ffa1a467f3864b86263f4a1d1cfa307450e767d0839c87373e7c1cd46499f360dfa189c3a10c92192c7cc83131f51192e3258fb68c9319247e243059ed20c121becf6706f90db67b2836c8c9b3d841a643a18eda0e843268f5f0d223dba326c64d1ef91db67a4876b9e661da678e87679e0e1d9677a87639dbe0e26765837b82823ae21b2ce63068d05063b0814107120dec7408e6106c905060a08eac8ec3393c321ce2b1c790c1e6df8306875336f4183436387520d8c321914886c70d8c8a843a987521d8432191468ec30d8c8a7468b8d1643f432290f28d1715d4884464f8c9e43ec32290f08c9f15d488346418c8243e432290ee8c8315d488246378c6e191c84446378aba425a1d3c3a70c8e421a1d3c55d21290e961d2864721050e962ae909087470e8c1d283131f610e963258fbe874719247e6439d873a0e8c1898fae8747192c7de439d8c923f2a1cdc39b073a0c4c7d6439d8c963eea1cdc6491f910dfe1bf839b06263eaa1cdc64b1f710dfe3248fc6860b0c141bf86911eed0dfe3268f8486fb0e9c1be86911ee90df63268f8286db0e941b686911ee50db63268f80869b0e8c1a686911ee10d363268f7e86930d241ce82fd1d0a0dfa1a4c1411d610d1e1a3839b06fa0db4741434782823aba183c34d0c6e19041a48307068e193a313cadb0e66202c13143419576324219dc11b16360aa419d86270681186e825904d0c361a2a3afc001129e2454475475d992e04fc32a4699882a1a623adcb8b08f91a1664b88c30d091a066038c0d18121a0425b4759993a17143414631800218c207dc2b308b2040407d4667980e199a3a1c2b1010601aa2eec4e50bb909d6000827f08ae09d23a0c2b100e20d6403544eb801213aa299c0090a6507260de81c8849f0924127473f980e2b645f9473d8fd206a472f8e5d0e161a4c06f8c8e8e730ed467e83b68e6f017c03c83b28e6b29f469c8a84844f325c2bd8cdf044d1cc6649883b1a6220e2096c2b709ca043c0c9810302591c9e4698009177e2ae463e45778aee3242052c2b5014913462688c9c8e4b216464a472390aa3252390c83719251c7e41a8c928e3b20ec649471b90ae325238cc85319290e461c88c9a8e2f0004475470f964e3272386c2bd188d1c1658e8c9c8c232c9464e42bf857e1842069c0d3191d1c0e44a8c968e03224464b46d7856a1b5a37fca1919351bf650a8c9a885f2abc2174087810a021a37dc00104e91be650b8c9a8def0acc07d438f871e326a1c9c39319350e561ca8c9a87330e6464d4451857211421cbc39719351bd6158806a819b033464740d781ae323a067c0cf191d03460688c8e81ab03546474027855e009a161c0050585134e2698c9c89b7136c64e44d989b2327226bc4d719391bc615b812c8ae70aec2b9406180060182131c2b30e4d07860f08c94800f001c13141e783ce3252377c2bf18ed1bae0048c7c8dd3225c64b46d59066324a369c227192d08a61148c96886f10dc64b46d18e02324234fc2b10d3d1b3e3828c908d9b1bec64846cb8e063242364c6fd19211b1e44c8c968d8b1bfc64846c39126325a1b9c88f192d0d3e64a886109890bf61b9834f1cce38ec6488e4b1ca238fc17e86c19c4e1b8c714434f9c960d3a2d3d04b0b4e))) (q (ReplayFast.packedGroup 6 0x249464d4787991e1e1a535d1410f69299e36d86b50d3d017602f805d01a505d664b8149046605d44954a6398562b741ff4a61827e297e2a3851694bb2ac45064a598dbe19c44384a57991e02ac119802b019d29463568eb6949f32741538a4b8a8e1342524cc5d0e6900fe09e8a14805300fc014802686970d2c64e45598ab215245ba4a47883e10a46544833832620ca522c4350815290e54a84150e6929064cb8889055528fe04286bb076528ee6158add17f928e61528301146928de1a08aad077128d636f86710605242e2ac854916f523b6476890b0e2d27f64fe8610945b2ac46484a2b882a102a058c0b1015e29f2513c2a708760ee2511cc9114371b6c36f82a482eb2854015817502d923c662c88f088870a942d187550885235646a8c94943331745688bfc942f27b45084a158056009a509ca95082a2a0a0d3c1a703461b32508cc2d123d283e61685d50771236664a86af11b128365d98677060221ea505c5490a2d25466138950940b324c430873b0c55280e5c584cc94030a041ef4745976619dc4d341f9854a0c043a281f887bf0a7c37d42439926325412183de93ff17cc24e406d80fe01b24fec26b0e091c262d0859e8e0f1c243838caa921307f448449fb992e08cc09f822491f70fac15688fb131d27e664a8c2b0e9d08362e3859e80fb01f403641fd841a07f436449d9a17e433a4eacc9d021e139424e49d391de16e426e49cb91de27262d68478938f16bc15f49c5a056270681f9052937f324c38f8d3d0e41166e64a83eb0c5e166a4d7c6b50d110bb671d82ec875301cc40e4307875200e418349a99fb23fb24d2c1311329267606980cf0e6e0134155499b81a601340674997993601cc1e1852c83373b6c0cd8edc87ab412c1ea904c932b0aac40e803102d923864dd88e08fab174c15383af1a220eea0fcc2f703f11d363a6861104ba1f524c9cc9d06a233ec26c4991a15a42fa0f1c60f0eae078a4bacedb0fe23b724b4c5d50b8a247a4b0cf051e1925665ee8bd916e10d3e1a78c9492af00ac0b6493595d224d2103c20703fa1be24a8cbaf09d524ee35786c89273165410885e8926f0a84268434f8e960d3a49ac8f30e2d138664e85b909c20d42499c2df05b20a8a498c1b903760a8a497c9ab1ab226b2496c66d135524ae64b8233026208922b0cb8b0ac124a676d87e91db9249e64e90b90a4e1fdc86090d111e924967ca828f1f2d1e1e837878720e1248e7ca89011f2d23be27088ee92433cbc43c8f308e531ca4131491f97ee35ec5fa491d8eae2eb430781e383c61f520f2c85f03c91cae3958c9c92330d044d589118cee3242484c2190df11d3e64a88610e9d241603a80ce81bf397c72e80df01ca0aaa481c26305491cae15085c883f30a94395826283cb21946554189a086415a036c06d0de906160c4818503ca07e20f5c0431071073e0f581cf0d9123fe1f582ad121a26c247ec65916e523de85790c121a123d640887ab0a9e1ec41bc854d073d23c65d886ea91df137c65448eb837a32542b68d35115523a643182ac8a83150464e48e7849632a2472c2df05b2194a471cf0d1e45238646f8d590cde2ecc4d648df8cde2ecc4d548dd8d461a7a46dc7030cf5164e33b859291b3218c38d48d78d4e28722a0c4df0a82136246ac8630d661c6a468cc91156a324435d86770d99231e64b822119ba1b4a462c65b060515b664a874b07bf2184392425f84be094c39241ed930e07b44c743d999360f7c1ec86a70ad922ae0de88ab192915462908550916f1adc34f453b8a76145a457c7990ca908c664b8231048210da456cc97046208fc36948ab8e96072243fcc950eae1aec61a86888b63305c2d88c9a841f1b54107862a90d71024435485790ae325234ecc9b182a1a72056c0a9015a0a8a43ac89f10e6226a314c62910f221f4455462990ea21f443f88790c5232aa455c9c9055922a615288870605070e0e181c10ee9229664a87250e361d2c35783ea914717142ea8bf08e9f1d3c392489989a20ebc08d80850989225e1548a31075d22565cf889396fe2dea448c89f111f1de444d488d991e00c407280d0908f16a4423416d82ce33440b6488999360a1c1df839881d3021436640e781d2039c65447938f2604fc1b948878f1e1e2c152488582760a8a441c0850d991f865d387e10fa121ee4d389ab04d207e2439c7830efe0a92438c65d060521be22c8457054521b63c88bb316e121ae64e81190ba61af44d789ab055215642684869855a0fac48789b090b718bc1f5873b0e3d216644f87851135215e35788630aaa351438d485591e61d7a429c5b10b522fda428c5cb0bae2fc2427cc0717e507a62c0884683cf32540f38cc903d1211e2d88bf288c3117c23048439936208440e80730a5920fe01885f2907b021435b83b2907709f437d4839805602b40998026906f0a8437d4835904210cc419c10302d520c60e181c10545209614086fa9043064c0cb8432826f04c409b83728e0708cc11e87028227044c37b481f88de11b4151416382c6336c0b2481d8326065c155481b88ca1e962d4859e8f3f09141198131045917262e48c9c8f2f1b6434f478788562a6464d477585c60b94151477395b22b6c152477192ba29ea3b7d05720b215bc81f902120551db664d8a8d0bd11dae64e84e10b72136a3b4cc8f01ae) (q (ReplayFast.packedGroup 6 0xe7449183a31fc52f2e1ce8fde96470e747ee43a7a0d20e9a059c0b3179508f611e8c8e8c17182c5f24a5982aa051c4ae8b6494072eb456e8a0294031afc151846116811d363a68c9c91d706fc475480193ae1a8c400435d85b20d7450044eb976213aa09dc5b1164503f607e813a8ef71dec52c4935928e24d248cc43b123122be3c888ae912f175444b485593be215261ec45705422092221c183088518c64f7880088bf117c1aa82810c612d165a28c968df31be464d403f815600fa3a1c1bb01660dac3a14a7994f23252316c45706ce0a84316477f90061cbc3bf826286ff1edc1bf4c3b849222fc21b4c3986a610ec15383b68ec31d846474c2f98ba2fca611c353144d308600f801908652a265448c94983325744ad82a4982f30a45fd4c1398122fda607cc2d17ed3036234846b0545302e4038bf2980b1cbc36a4bff88ce32725fad067074d112e575844a97df19dc3e64be98086009a5f2c2a506021d443fd8bc697c7007c00c843297bf22f443d4bd793b630245e9c7ff14212ca64ed8b28979b21bc50082a2979702d41514bc9815e03625e3c73304c52f164fe82ac941b1d144898a0c8ddf304c377491d84922472594c2f716512f0e0de820c965330243ff8b28977b110c1524bbb88c611941514bb7991e02bc069444382b2053c3fd84428fdf1fbc3f94baf86ca0dec2ce819b1d912b6e829855d95b641942ae4ba5917e226a5cdc021003e037c6474b9992a62ac453d4b97917e32425cacff91a0a3fea5c8c9e517212e4e1608b9186ae326a2ddc94b0b752e3e5588b818cee26aa300c60118d6325a5bccc9115621b325bbc941171a2dea391c71b1a821c8a2d8c5b119252dbe64e84e50222264a5b5c139027a0a8a069c0d3191d2d965d68b6386022dc25adcc6b192d2d6647780dd01c617ca077c0ef05552d5e64a8f190d2e2d567918f3891ef240447b4b5380ae14b25a8cab119212d3e17b895b0e2d13ae46984ea81d7134407584d89697054c00682d7005a2cf25a4c6e116851a3e79f868f1e323c8a5a3c3570b96178a5a2c229199608825a1c9ed155a1ae25a0c29d06aa209254dc9e115352cfe2348836967b0a8c2f7802683bf32542e981de96771ffc2784b399e5e21e479844798466059a1e9c3d308f106be0d581af195110862108ca8964730245914b37920242ba59ac8a117221bba595c07516552cce64e854909a12cc664e854909b11b9e37386e505492cbe64d828707252cb654a8a8d07292cae042869e965330b45fe4b27876a33e41d9439399360e646638392964b0a1c1554b2399360a2464d842507312c5658a82aa80eb01d46474b1d8a4a2c72590c80718122ff258fc81518562ff258ec03702c92c6e08a84d08b2f326c5468596962b000c1564b11922e1c5a587c1ab035e0b9a586cbad161725245014b0997162df2583ca95151a0e42582c2a507ee245c4a2871696071b84648498f959630a45fe413b821604ec37b46e38dc63242137d0030d1907b64c781ed04de0ab2400c6db116d06fe40081bf19292c066158bf080cf033c03380d08a77325c30180af13f5146628c853a95ff0d4c057843b145506a676d8edd035206c41554afd82ca02540b346cb99221b1469986ca95f7046c3ab835095f319dc3624af786aa0a8441d4af581e20aaa579c8c311212bc64a98ae294d7020c3a04927a1721fdc408854f124e430486887ab0f6215346308a6a8bbf04f40b244f1985613c2215c4150856177c49f4aef9c960bb23c1c6dd0f062b9e339887095cb326c1c78d0707212b8e55886e114f50f9654a834107ca2a12493c925124d23d649288f48f5b24943d647ef8f0e1fba3d3c9250f4d15763c3855c8f6f29bc3db4649924619221cdc9230735159e53783070ace3d421cec92307391f2649187c8869329bc1a442fd94de0bf217dca6f05f511065378307088105061838a6f02812b861838a6f0ace3d2a1bdca6f060e0dea1b2ca6f060e0d92176ca6f060e0bb21c4ca6f060e0e2479247bd80161ef23ddc00b0f75204649288108d17249434547b3924a1eca327c9250c9d1eae49287aa8feb29c43fa47f394e21fca1d3c787074d18de3c3906d0c6d2b6e53890a0920329c4851428f92020a3c64d4ad9822e1bda281c503171a14aa56bc6db13ee29ea567c2a3063a0a841d74acd992e09644618791054a1b641b94ac782ca013c0b54149828a052415146878d0e325a562cc970452333c1154ac199360a9456088f30bd105460a881530545198e3cc866295871a3c7818f0c90f321f443c82ac894f08cc09f81648553230c3c8889a81ab0aa425340d381aa32f406946f98dfa355c37c4ac193ce27a41524abf99360d4c55ec4330a590f4633b8bb9134d0f261e483d1195101d603a8c9295770b3416982a2955f20546168bf0954f205464a4aa3992a30ac3ab87249543317c43649c59936408c2b789c4953f09141144a9d95a231745fd4337992e08cc09f822a866b0cd419b8ca895372a3453e4a998ffe201c64a81bf048a08aa54bc54f0f6215345354a898e32353c3444a79917e204c4d748019002324a47ecb8b11f9186630385fd0c3121265f9884917f529d621d8353075d1ee65c18b7a801729bc3dc800b03363b22005c349001529c684c8aed213529be73e81051cfd24965d990f4860f0c1c64749239246) (ReplayFast.packedGroup 6 0x2e0c0428b8d192e27d4574800118ba02345f28ca5126a1b8c67d865507f217f4200889717f63024649408d8466021464d8a4319de029c1ac80710e8201ac29681bf0ca63254219883517e21abc4658103109602340b5417587f210041d740c58baa17145fd8c09192502361a387ce810f354c5fd404982be31740c18ae90cc62ecc5b88c731542185c06281d70cee2ac45c68c9713ea2ba4000815518ba2a541f28a8507e20fb41f783e9191e08cc20c8c6b115e08940df8249126a23cc25580d5122626344cc88a3075e019402c8087011a012467e802b142a05d423c8045008d03164fa8c5d193603145218c8e818b2ac462e8bb315d231cc0af81830cc62a8430b89f519fe077c0628cf5191d031638b8c9b0cee2ac430b8b8d1766325c0008915120e32746788c9b0cee2ac430b8bb3192e323c0628bb699e3323c5db8a5700622e0c6778abf0e860adc64a8c7d11961b220efcc9b0cee2ac45c68c9713ea2ba4000815503062ecc62e873518c2323c119803100562e0c4b5897709ea26cc3af8907193a33c43b1805d132e0d6436482a30492232c0ef4cf1993a035464b8c8f0466326c2f98cef06b201c4069852d08660adc04785dd18fa115467881bf00b22fc445188970656134a67fcc9b0cee2ac462e8ae90c2e2e345d98c731542325c0af81830cc627d4000815519fe33a464d4cff8e6a3184647823308f2033c033816515fa1da4028807119ce0aac64e84f5053204042f98287054610cc161831b061e009a0ebc9f5194a323c5588c5d15d2185c5508c9702be060c33189f500021c5c48a8cff005633ec64e8c8f192e02bc119857b04560fe42fe84011926112460487ff17f6325444b81d7010603ec1514cff93ea3174574861715621c5c1328c8f1542325c057823319d2033c03a8cff0ed933ee0df865319f533fe6048c9299fb088c67dc44919251c5e33b8ae9176626cc38b896699f3326c155843305060e5a67ac01f0032326c0398abe99e726cc4b3871683bf077c0dc8c9499e308ac12486c899df0a8c0808ce099d7174c04083b299d319dc5588c5d15d2185c5c68bb318e62a8464b815f0306198c4fa8c8f176e08cc05780cf00ce33a40388c8f046627d40aa815f176605940b38afd00a20aac08085f3050e33ac4b389bd169e03541df82c299d700045c7829912662cf418d8433058533a633b8ab113ea32743af89151366259a673c75f122a26cc4b34bb7991e02bc119800119862edc068876100e200ac1518b77170604046708c9d0acb1d7c48a856499c321bc2f984a099bf01d434f880f192521e60ac8aeb16c5079e66f887910c2079a66fc2ad10f2218c0f34cdd86aa336e14986fa99af2ecc1808b7c99ab2a544a98a49191e27842128c9a99a72b745d58b7a999f19e40218a2d1355023e048808f02d5088664b824504410ea61cc839505060ea2049cc9d054e1d6404984d0999b2ac443d4ccb806206c423c4cc7992a232c3ab86af1511331606a82a1053a0f4464e4cc3991e00c43b44cc18ea2189a5b1cbb316c50d6e1ad89e5193532fe64b878b0d09137608c84dc91ef19cc49f8ab118c101961dc8065075d23d62e285d517f11046208835308151f8e24582b3140118d67ec8ff30c6a1f5c80d87e3205e1f9c82187ef20ae1fdc5fa88f711e911264f08448978f318c4f68bf095ab00dc2534a098306056433b8c56940f2b545e349619e7a1a3c34b8960842308445048a0703d932ee43c8c929243248464949cd9ff227347fd4cb99e763c0c1d248d191a2232c6484cb794362d0a65aca1b054a252c5414cb399261a8c40786d49963318c579c80715e5292e64e8a4b0a8e32be04984da89ab135428f8099813212da35bc6b70d99183e338860e9497292c64e4cad993a046c5254b1f98c62c7a653cc9d02322cca643cc5d12ba321a652c949151a2922459c89d11661ba2651cb7f17422df2650c80b101e0a92216c89d1166226a210c42d0841327e3aa8262993331744a48a9a991b2e344a48b7299171ffc51d4c8998ba254c24c4c878dbe3102642cc4317e1320e2d885a917f124067ae823d1eb50bee48082fb19023b4217dc2fb1dd1320676d8edd19ce3b2263fd011201e0d6c4f28c9a8ee71dcc4814c7d8e161c441564c7b8b6215e45fc4c798ce60a9263bc40b0836103c6544a819ace2a021e5cc8f054602b41e54295852a1bea226cc9d0b8e1132404c94915922eb45c18b7c8dbb202464946d98db21b741524c75833206546544c7396f635245b84c71993a0d2c2ab82a71a2a134a637c65317761bda636ceb706fe3b94773819b1d920d32635cc97015e08cc2b8cc970ae20892618cc310dd5286661587ff180e2862634c8f305d21c5a632cc9518561ffc3a788e90e492cee000815f0ca624c459d8c9498c31b8c2458a7a98af0c043e64c558cee183a629c249048a1c6a34ad05320aa1a5481b8692988f2ecc2664c45993a1d5c5d6870498870d6c4f08c9a8c1f232c3074c4193da2ab453d47c586822ab421987388f7f1f143df8f2f1e623c9c78d8cef1e3130fe1ad83530d712f9654689e1150d216e5f98d5517f51fd636c86dd05ed1b066488e4b0d820bb2027c4b302d6059402785f28fe7216c64946378c6e1fd21cdc6370fe50db61b6839a86930d24774490185f63baa3fac9010fe90e8e48090b0873b)))) (q (q (ReplayFast.packedGroup 6 0x231664a88bf14c617342ea88f512d223641218aeb118a122a0d8c8c30f2206c42ea85d311b20d1c47b41b18f22230c0b681b112920efc27182c307722ecc4de830b171d06c65f181b111ed1aae56e86aa91ef19dc5d987d0907b20f434f48c5855a19a633488c48bb702bc37185db19261b8c10d81ff1922077c05e80af18ce32c4080816512922d2429080488bb717bc1408c991935077e0ef80af0dc632620efc0af0bb6319c05c8c9103fe1b8c64d82810bde0acc4a48ab115e223dc2df81df13ea033427d80390605176e05580a710de02bc6488c6303fe02e467f8af113c2326c4f68953019a00c421985db0a420122683c3a51a0b190c1b64d0195ba2c9458982f0809f04040274cff992202bc6338d010dc602bc6338cff19213406296835b15e133d601b8cf499ff2ac44a982c099fb2e345b94cfb86822ab41d84cf5820233ce298816499e30d6c4f0839699d32e0c5688b728177252454d40b9992202e405d80b7015e1b8c4a98c6315622b8c160835b0a59339e15083b295f332445588af8817302e464886e3192632c242cc8bf0ff221625f5c6b512a902e605c80af03fe086c3718bea9993252430b4bfb840633325f5c07902da01445f183bf193632625f1c2ab15fa14845c68791176625242954bb793c2304a553c5d3154d2e565ca8fe48b6b16d45db8c9d224630dc89245b58b6a32525dbd1230baa44923ddcb1b1dfa1eea347cf290d1d2c6608d85d51632264a592cc5f15ba2fe2390c5a90b62211c6bc8bf683ef219c0fb8c9484b71b5412d8720822704040894b1b9de206fc7794ac3992a3c6c7938ac295df01441554acf8c0e17f45fd4999966e43024aac94f12aa0a924bdcc67110b1e443554033884a00ca0a1c1431109191e32383f892a3020c1ac806a806700cc184494d876e33241dc41f39e5e07cc7984947900e325c057813104662a62483c1f71e063cc47868b5491e3040c0b448839cbe397438a8713195521fe55988f090f32bbc42ace270dc638a236ecf0f1e4632e20dfc1bf0dba325a428cb231fe121264a3894d054920d61518083075d207e64d8a8d0b291dee4a5877a8fdb327440f82a716351f1e64a88cb10fd177e01585de8e83174c4b484cf19291c5e01c803713191bce155828708e1014e0298cc28cc72c9421986f3055501266488c5d1766012433189f706022dd43718879091619d4181864917d62ac43428c8f015e29fc4bf46f38be60b0a331cc5d009221e46478c5d1922198c64b8acd100e324a33fc36d1e723d3a324cc5d009221e45508b63192e27dc3248663191d192662e804916c6192436d8c908cc702bc379458d8b2216342bd4649976631745b887950092192464a8b630f3231cc550861710f21d0464b8c8f0466133c5c68c5d0cfe324c4fb88a3192e08cc15886a311ba3024224808517fa211438f810502ca00ac5f28a9b068217f43318ace8cff326c33f8c9b13ee31744518c8f05622e345c188470e2e040c08087c7193600c4015873714811f1e06880cf02ce019c66f8051055602142198a41053630fc1a083b08e8332742bf8c908e6f0d5415147179936323c56381650056338400f8073157e1bce2f48c908cc7005c1114649809231745b189f717662dc43ca87991542185c43c8c91156219dc50d85e9192632844fb8851150e2a5464b8c8f046631ac2fe844917e6326c2d8896b136603540ba80851106337c1248ae514ae2b1414089308bd3286c5cc45658aca0eba024c0491921159668383b0810f021c5f844c18206139425644ab820212ba034c39100d20e62200c11701f50db6480836c87f32404324437d92020df21f8c9010f8d0c16480830484cb16a422a84b683af32746158c44839f24cc59e40c5985a1ffc5f8408d84ca326a024cc5d15d2185c5d98aa1192e057c0c1866316e227d455886770092023464e897f19e625ec5428a87191e035448389130dc600e41198c9307e2325c1198c5d150e1b8c54283ef082a075c6358225193602141248c09069e073c06243f199d2033c64d807504cb30242f440c592720ab2046c677156227d45748bb30ac9012633b8ab118ba2ba430b8bb313ea0fc45748aa1192e31745d98c730c2e2dc40af81830cc601246478233171a031457e816508f219dc55889f5000204042f78cf301aa02345d98ae913ea317430b8ab10cee33cc132891301aa2a846398b7102be060c3318049191e000464b8233171a03140b281010bde324c04281d7019e33a403a8c9b18121db2046c735194a2a5427a8c9b01a2019c02882ab0be60234219828705860c3c18d8a1487e332742b241df815e31820ebc3e507de0fa41d788af037e228a062cc8f0cee2ac44fa8ae9176600c401581d7191e2e0c5bf802b192e08cc042867715622e344fa8ae9000205540c18bb318ba077c647802b192e27d4574800118ba02bc0628c8f015e08cc33b8ab113ea2ba45d98c5d14861c5c3b08ce701aa244c5f18c9d06a61cdc1db88a307f206fc45740c59936215449a8c9d01aa244c0628175115e06fc67e41df8e6a2e646528c61152a2a2c4b584f50de6326c3b08ce7136601cc03c8c9d01aa244c296835906ae0a8c4378101094205ac0ef88a3098206fc37b41df993a01e40428bb307620cac3b384d1192a046c08a8c9312a221243e787ed0cf9075e2b28c9d011b) (q (ReplayFast.packedGroup 6 0x367e57684551b2933d6119813919e934663c88d189abf364479c410988320c2207cc10901f232a26aac5d3054e10ec6aa82d91069088664b81311abe08826cec2330262366e2e689949b330eac18449278fce410c4934d9795621d126a4c3eb171d33464a08c5d0c922ba45758d6d192128264658a08920f329c258459d8b3a001448381a88f4f2b443dc473d8b3a1cf476e46a19cbe39746a480de8a9b1a2c3d3854f0d420e0c2a687b4949b0bdc32448f991f2293440f44b7886a32a2258c4b719a212c2529c6a714a61be22d2c52f0b4a106c11d82be822704bc0894d8791ca20e46c340f5992e08cc09e802b02da03d41124d9598be302a699c8570e9e0ab2303c6070bfa2fcc60442f59a660bd26c9c7bb0e49364634b8f1a8e7b3adc39e4d8f800a31f2387cc97168a10dc055865284d73274487826b0e1d15ee5b5857a8c533cbc3148f30838304bc0e041779e363ce465c81771671363602b80ce9b17254c6ac4239832a08e2506c43b058e28326c3c1c7038a194c5dd8d869a133fe47fd89cd1a113626180891507a1361e1b88bc482ef25d42ce40f582ee03d26c2c23319e5360e64b85ef0ca909be5f1826e9b03325c05786549aff3fb46a64b97972e1b8c05783729afb31d40b64d7580560a8a6b9ca8d129229f2504c751141135b65588a1b17c935ae1a982e70e7133ce01b8cf284e30d4c17383b884d709c41354d6981c22d6239ec59d175e1cf476d4d6595f61f32493d0570fde2fd459b89269ac73d4c1be4d5f880202ca6aecafd075503be02a80ee9ab73b9456c4d5996ea35d45b84837957620da6abc139080120d618e88349aab0a9c18e83df1069353e1a38edc8c17182c6a0c6a31a8135368018be29a9700dc23c4c998dc632626a4c2b718f9351e031807b164d351654687349a8700e401b89869a831ff45334d3f86660b0a69ec4f7219534ee2ce8f0e9a7316741d2461d86a610cc30e4d2f8f4e344e350854c8ad7400c5f1902a8abf19ac3e744f983c613e207ac11f178203d212bcedb1dba06a415a8d1281eb03d404f855f049e095c2b5461d87720ed414b861c9a5b3d3c1b64d2b8b3a3c3c7914d298772019457a4d2799421122324c9530c912f1614e86fa959301fc1db474d95921ee227cc74d178913de27b84f9055533fe1b78b3e8d2b40b481f869519fe414a285c50b1922348e63386e115621a6211cc23902cd348636c82a50ce60c0a310cadd18be1e1458441c18382044a206c6210819322e6048c8a941b0da420c80af08151a665468949150d084620c8b83182a1a7434c86a310920842343c8c30d0e354436146b79922283433b8ab50d6d1a4632686909a1b23cc5884a51815e1b8c5cc8c908a17325c6918c9d18ba34846868c8f192e142c2838655015e324454686e314a1348664b8c8f0a16141c0df8655015e32445468d211491348e64e8add1a46317c6058c929a472b7469181bf1a4a324a691cc8f192e2b7428585070caa02bc6488c5d151a29246908d229a4b31742244d239a222fca690c95b12ba32846494c0b9812302a68fc94916f934762ff883c83ef3cbc0fb8f3095e7317c5794b0992822c2268dc75104c5346663388bd11350506764814094a3254c5588a8291bf1ffc6494185830a237a503c78d0ea2281a0a0c14114a11b0632786c09a2b2e0c4a08b7c94a316745288bae84d709ac4d64d138fd21fc41564a0d8bfe28320f8cf2f1e71076e0ed81f10fa134466048c92941b19dc55a8203141934360de8c93192a302451d46d18da20ab22dbc5b70e11342e08084a6935b26b469689b09a13270c1564d0196da333267fc56f20411ec63d8854c994f16842d28ca8975f2c6c42a8bae924f16d4493464198fe2c6c42a8901124a29bc538878712460c1c18986408d2331fc348456790aa2c6c2b347e598fe1f922b1cc7f0ac5110642a8b1b0881050642a814095c3215458d8ae086f7215458d837a86cb21541b242ed90aa0bb22cecb1b0b390e2658d885507111ef658d87bc80172c6c0058eff1e2d153e2da854e8a9b16d42a64be398fe40625a4cb1b1df92b6658d8efa952f31fc80d48e98f222e0c62f8ad11282156a368c90f10d234b44d645998b321b42382c7550e0923161f5892e907b2ad433989a68c47246c387440d8c46103425c481b918619c462b47bb90c223a237bc1010ded1d0655a87448d8316d43d98a968c870d5c64246358866326a027c04f170602bc6338c9115e227dc4fa8953009e2b4466b45db8ba6329a178c677040621ea0efcbc10a920bc2027cc91015e1b8c0278a9518ce06c6558895314fd02e62e78c74809f215458d85b518fe176c0578c6703be38ec05380ab10de149c85380b91cba1b043db82fb1dfa1eec7258c9120be085410f81ff04361b8c0d88c9912922d2464d9023206e15bc0398c931e063c443df8cb11d6e31b467a804f02022ebc77d8fcf171a148456c8f0f21b2325478c868f16ae185c34b83a507e23d5456e86430f920df485c836d164618d488585c506ae206a0d8c5db015e077c05e80a7015632440ff821b0dc617bc1508c6700ea21bc64c8b49193601cc1aa8c930df6201c658816d0362324c4038c9b06aa0a84000881d104222242d885a9118a1e743cd84fb09161d0441e48c589c6001464988071292319c46285d3023213741a885491a01) (ReplayFast.packedGroup 6 0x19c238432986521b4c132824909763244430874b0d76131225dc54b01ea2a3464b80af0466009c6498bc119a21a7460483d9065222bc36982491922076c5224251804e152c07a8c9519a22a344a48aa904a21a9c64a8c930a96334402387fe865311541ef853f0aa6325c05785a5038e194c5b5803f13f20ca4483812918ed099622a826509761e92522c6bb155a19ac36446a791963242128c8e1178211546498c0907b219bc2d486a710c612bc08287ff04a127e664b80af046608945fd809f12ad1a562a58cd11922165e63386e115c1152e02585490a1514ee4fc86948097142c62d8a8d0d3a24fc29d804b191d14ee647853b06d20d5c2a38c93192a316c49f836f192e04fc546854b0d3a08cc38782491922282455886770bca291465a86a70432165a522c6771a021cd229dc93f0a762a345248c908a77316c2858c97027e009c34e853b05c60b945fd8c8e8a77151429c8c97027e148422e8b3f191e14ec2d280af17f600ac23c809f120e103c5224c5b9a4632424c6cc91118624fc64886e115622e3c33b898c982b20cc4ca4bfb992e194c6c04bdf805611e22c9cab50b252a0e48d8ab507a128f62928108940b34146c8818c927319dc1014109806e0422440c3eb0da11f360d282aa8c1708640fe86f883db24e40f68594804f182c01385490a151a5642b83a787d621a4336840884ab414c1d3424f8d2a0e9a013c60b004e142a0f8cc9111862ac45fd411f91861f3206bcc97027e31aa050cbcb1fe1009e0138c8f151a182c2a5869d0a8e24fc6498c150096201c64886e111862e3c33b8ab1150e26d44dd820310f6316c62882ad110207c2025cc97027e08cc2b88c6b1505009e305850b192a324c01387f9117a3054546860b0a96151c49f8c910dc219dc5588b8f04062f7c54383eb11022812023cc950e9621846344027947a324c647860b0d3a142c64b813f1b02071c0e287750a76047c05782330a8e33fc111802b004e035c050803d049e011c0258254947b324465248d7947a235a337c3eb11fe19bc4974903910e240a5a8cc5b156630c2541c6e316a22a0a637c3a106d91b1e11e82330d8d2fae57e82aa8e771d5c4fe4623993a30a4311437986f20e7a363cc970ff222f4363462b99222fac5bc41f18e761034315417782ee07c2634c5551a6a15b261ecb571a5930de72f8c7d1cb92b4e176834c8af73fc41bad00715b102ce64b837506ee02cc2bd460b8c16317254fcc9702622a7a3dcca1b11a1182e3058bc10f2225246ac460b8d3a33446478bc1186e30f46498c6b192a25246ac87b90f2a2b4c3058c90987b1e644a08d58986f2a344a48aa91509273672f80e71cb9207e6a68be3139a193459c86468d3b141c40f40d781ae03443b480750d391b9637286e7110e330261ac91312692d3e8229056903f2d3c6918c90835b3b6c0d68edc8a9b433c2a646ff951a207c69886fe8b3b2ab43708a8082ef3c6c64a81770b3a32e25a7cc970bfa33443008aa912a62a145464b4b9a9e3b6a1efc37507bd0ea664d842507511fb6009800f0fd92d2600b801318dd206e0aa8147103525164a2818318d12cee0aa815f169d0fc6008800f16950e761f8839c860b0c141ce47c987e21f2254bc3050f910e0e2a7838286f3153c1bc47e5952e1f9256fca9720612b6654b902e86930d245a442fb85f62d221becf5506f9175e7738ad88bab175464e8c370bae3252567c93f1ad9294e0aa8b3a9473306451c41f9994207e2503ca53193523e647c8c9a8d0f1a1c64b4621975618822edc5db1939278e3708cb087770f0c2e983530876020415383ba938b114c09a8521141507a657681e88bcb278c6a041c188ca07022d2c5e50b491fee3fd8a0690ff234c43f494384f233721aec45706b9127624e8c9c8f07250c3c140fd88d603f249ac9e712691f1e1aa8c3c808f19e402346958d2a27121fcc7c707f1263610183ea91bb13ec4248b748dbb397c72e8d8f01bd0a4614886fa81eb03d464e8adc8d1304cc09782a28c3334f486440f581ea2f043c88c6712a62dc22b3cf451a59133e3fc889a888f3ce4682436d9abe1b720c6c56706d903d664e8cd1192e133c0988c8f046603d41228c2915ba18646528c9081eb334464a80f517ae324a07acc9d19a2325461a8c97191e08cc267813119221aec07a818d0bfa02bc6c08c3b037e1a243aa84471922327456f8a1a888f25246868a22831b325435d8c35151a252436f86e30db61cd42d18c3b0c022b3c1138755037e1a2207accd1192a323c2678c910d76325c098898d0bfa324c6c081bf11ba327461a8233015e30ec5448755125606345e080f5088e361c68e498d951a2ab45404985931a35844c2461998d62b140df86189a3b246c68e4ae1955a1a62313c7530c4d2b3e4248d0d05491f1e7818ae0899f33446478c9d15ba2f046488ca5099e2b3c6488ca5193a30a43e34acf98d61e6462e86a8922f317454689491509133e64e8c95099e1d5c46587950f9b19c43e647c795ba325c5678c091925133e64e8c950f8e245c2674c4592a6369248bcc9d186a245c56f8c4495032a045414da592361d0265ecc95186a1aec4658757151127064e083a682d305ac65e81689b47319c3424c6d98da2b625f1d00517c5182664780370c12034411986e8941b17f45064da185ee3652483c8ef120d))) (q (q (ReplayFast.packedGroup 6 0x88663387910d5632744368bb315d22bac0ed86e7044227b45548a8709ea19dc64842218dce174c11080d51b2e32421b9c89b06e608f45b58ac684430ebc0428c9111862de2035c95f0562088463387910af6088463383fd0f221aac64e85d301060fd415383af00d6201c649457b90da2ecc5748aeb05ee15ec373865712e22e3c648422181060fd420283fd080e325c110895f01aa35446cb8c908443356464e85d3075e27b411087d50e86323a110cd5f18ba00540068c9712622ecc35488c704422ba45758c910492286c35b47438e8625445028c9b1812324a6afc015001a325c49888af191d356662e8015001a325c49886ab115e323a6a8cc5d192e00540068931080a101c1538c9d0d5622bc6474d4f98ce257c576886c80d7020c3c88c671922165c3428c8f00d6326a6a5c885193918ee615863a99b32ecc5844bcd95ba0bdc64e82af17991b06867910b0d81135e64e84db19b2135a06bcc970c06035a0aecb5902b9352622e855095eb0a1c2584493892e040c249839300d22bd25accb591ad2036c2f9415d99861d842f9415b82ba056c0674aab88a6180c16e8aaa918b2ecc4624d4197f218cc2d886f28b2f275c2cb4d1195ba344269ec6e11a6f2ac416046c38d8635441b949d193a22dd213ac2a104e934d62928d4a9a630d0421d86b881df01a407783989a4722fc5da8b509a430a7c13a4d1d98be0aa2688cc5d1756254c6394d0d9706185a685cd5b0d5a31b2680c93f1a9132be23984750b1e360a533ccaf09a1206640c8a669237035448d83b287ff1ffc61583fe8847326c21185af05120e6267fcbad15ba2c2a14ccc9d05320aaa623c2f71716311a66ec34115520ed2466cc9d055617cc46644a39552128a660d0550ab92c163aa8b0489ab0a2426a4cbf933610ca65ccaa519552cc64f08c9b050e2cc212ccc93192217e42fd8c97100e180465f825909162bc2217c8c9085d1e6e578879b0f3a122a65ac3f7054a122c3af4b0593da2c12658c41f11dd0ea641083a89433122c50c4c7780e2034a075c0eb055531be03882a2931f301c4f6898e9183230421749038ea6240a634c93f17c9316e07386ca989b10a429749d19aee2dca4e7c5211a1509f613e8c4c85ff27444e782fe989b11dc5e240cd991e01cc20f80dd019930ce647842500cd176664b82330bb1304e151847717d305245f44c0f929229fc6478073165925867868ac31e522582438c2a5143621c25bcc67716f130165c68b8b02d52fee2ff8d2081eb053c07a4389854e01921b6c8790f6e3b446ad8f0f07120db46494be7970a2dca502c07500e21be2220c44114092f1e7e7820496f7317c5014343868615ca20ec41d191d2d5e2458c5d17e504de3fc8136960320545804b5586b60d4c39a4aef82da2bf4577461398ba27b43094b49837e201c32a4b3f98522f1a598cc43077e0e4a4e3c433072510b63c88ca3085a32aa478c433104223c2297c52f138d2c964a08b8d0a42334a386c67d0e192c462928a60955714845304a4581aa13424e8c1e513a20bfa257c6e1099d0a662f9829909b5026604c84ae899f22fc26748598dc22162277c36709dd239e2b187e68483090447349fd98120f624fcc6bb192927664038c630891261e403874798121d1a4a5c815181d245e15782f68cbf201c60941079296197a07fc0ff020e2d22488c2ab0756241e020833091bf2ab437086b891bb327485c852713b11c363868caa9007200c60244918922136a049cc9d0b8a024a466c10f1661218664e85c5149d216e7868b551a5921061bf86ad1ab5194645f8650906f0fdc58847ed993a17143f64749993a043c27289928e531d24394440b8876102a3d3c807113e1c023b9cf031e1a31bc649474797ee35e45f947018e0234dc374472d9e720df2375c83705451a9e5768b708af7317c5748aeb11b9152e591857a81eb1d1c3968772804f009c375854b178203d44f489e709f61a9a39ec6bb0e351bae07a8d231921152e01389e10a95009e64a8c930dd632546498c0901ea009c2a48c9d0d2320546158b24831f318c5db40f5992a324c07a869113c103d601380f50a9233445468c89031e18ac64746eb97ae3342353cbed17ce1aa234ec01b003200744ca4695a00e1f9207ac9e101e9142e4a087a681eb142c07a46918a0e1a745eb8cd08c57325c057892a836b06d44c341e3993a2b740f144ef85b22f12102cfe50d1a1a420f1cc95193a30ac3ab84ef1546078c102825e8c3f22f464886e10cee187c31581f08ceb19d432b89711355160e20788ee804f009c4f044bb9e1a2d5a025c9130e81009e02585830976323c0138b8d12922f0464a8c5d098a20646498801192118465558c33119a1baa2c1cc9509762f5c649404b8976325402588df1a22285a2a9cb8d098b2dec295879505ed097e30889fd04be0ab225dccd1009634446498c9518ba216c2258ae9159e32421efc91116f10e0e420871e86ef1c2c36b4329989a228437442659922392c39e425187061ed20edc94918ce2dd2013c54b19a2009c5548916804f1a5464b80af0466009c2a580f519263254668869d04a20ca464b80af0466324c64a88e507fa302445786d3049209940ed80470ffd076e1248a8d19262f041ec81db148a3242194c32908aa0f7c64b80af04660ddc1f48b6b1b022fec2c1802b0052) (ReplayFast.packedGroup 6 0x27d44fb8bab125a206c44f88730e5e083c394426b95c632420f3c26b03cd1ca639488689037324440d82b71319206e1558ccb0ea6230c3c5867717661f62368c14f0ce610244b688a8878b0f1438645bf8dc6319c25f8c90885b319c10f895f1a7a3242012cc670f220092047c3571b4900966488c8f19261b4464d8807043e16fc0128aa5156620544af86e3085a023c44f82a8811f0b6c2f789cf0186023a216cadd100e0d5c5aa8427152610b2368c21f12be1b8c54d45bf8d562052012c815043e00944af86e318ce1ae453f82c106b62a5464780a7192216fc368895f0582326c35c877b0fc516fe2df89f5011e13ec355408f814e326c012821b042a07fc16d8a010a42353c4e7808f017a00c455e46d197161b4240acc9d009e323a37bc5a907c1087e10f8c908b97147c52f43ed95d60bdc26488b6843f087c647425f8b6216a4502421f843e317c37180af03622bc43cd8953188627dc4fa804f193a2b745d58b7d12a6341464d897f12d60dec4d682b301aa20942f7421f9a0a326c10f821b042a323c05580a7009e324c5a082a3193a326c37186f707da32543718791117e201c64e8c2b02361c9442b82b315ba252462f8815104e28ec2458669175a097a1f6c6f702360acc40386ff15ba252462f83dd0226109c3c882a9175a328c44e88a110360fb465543dd8b520d5c2e5859e871f326c2d683dd071d13be14084ee9b53326c1a98888897f24fc25f4d059b52323a420c19302d907de13d8290831b2ebc78183a510f221043b98c931a0a06340fb8b39000a06a2401c8031925336e13d8cda9b5722d418f4da9815e32446d3cc6712a634f2181c95d06050d1e76e8edb1e5e3cc40fb887d068d369664d873b8b52290223cc2ab103a00c423c46c58e7632720fac2030d8a07d415643a98752059a49bc93719392b9664d85b105122b9259fcb3f19390fbe1f78a951491207e7f68d4d103e3fea2ddca1b0b7629fa6d1cc8f003200740188aef198519466488ab50ca12f8664e854708ce1d621b8cbbb05460dc413f8bc487c317141f0478599221b8455882028e33324433b82188aab15545f087188e9f045424e46d192921e122cdc8570e9e166c368402d815600b45a847858f0a319c4e841e180be01dc0f04ba5992219dc55a88cb0d761b2240ac8151749349e329859e92b7256c4ae8d26897706f415fcc931e0612ea11bc237057d364664b813d18d512ce0808459096535b65688d6c9b1f326c20a8abe9b0f092445e82248b5732542ea85c50b562a226bbc1c50ded35be3708c909a0f325478c86971a0d2fce1ab8bf29adb301c5024d5f85ca0b8c6af87749ad3177457a4d618dc232426afc1151a9d3566429829b141d354e63a816a9aa326ec2044395997e0e526a7c2a308c21bda64fcc950eaa327c41487249a97064c081816e94d729ac151492d937624b2690cc6710d927fe64e845313fd1bf637e8075019d156e4a9855a9853325c5b586548c4732745d5862293f33244124824513f21b3260bcadd17562dc24e1cc29182e354c5f8481f9a9a207c4e18ff89a1f1aec0d3488b8dc6222c115463395a218ca672c45515eb0aac2f98af4976b02f40618390906b174c41a4533976a14ca626cab118d12ae629085dc8a672ae42994c478b6216a45ab4bfb8206064c0b44be9993a0a9c3b34a0b826a282a31ac01f0032310c4f08635164d2de60cf819d186e3242454c2a50ce222a22f1c2590bc50d261a48edb05f60bf475b8ce51db908461088c9a826f22fc09b48718b7621c25bac941188d11062208c929207053c48146eb863a1baa0c6c36d03190dee27d8bfa86db0dec1b64b5180222fa241bc15f106d02ce68780b295c3275c570479b98be1e6a3d3c7a7192d03fe00780fe8ca3194464848c991922d4251ec2d114790ca61948c969677368c64b4a0597f235bc5f947238e463252361c6c3192d25161628d20847708ec626481993ee20620f5c2df03d51c063808c9691b705544a248b393ea2cea420c84118d912de25b82709127007400c81a88fab008c00f81a88303046c0c087d28ec725cc7e746ff95662ea42994657973a224a30ac72b05450ff601c80ce87db2a942458b57150e045e545867c81fb32742e985cc81d717442de8c7480d7323c37f8c9111861b8403582dd156219dc1018af90c2a318c4af8be519360b94171865712620fd41f683fd080e25443ba823318c62ac43708be5193619dc44687630faa2f045dc8c9d0ba6114c08b80fd01d51f56680849f056e035451987438866253220bcc930e5e328420b46ff80d6035c64746b78dfe326a342c8b3192d195e64b879118ce195c4038c928caf1a14648422189721704204406b880a088462e865712be31742028221192e32440358ae915d62b7450d8c9d0af62ecc5588b8f191e31ac3cc8b7512d625c454389f71471195e5d986a90f3231ac647457b85b20b7c49882d912662dac20044f397161df4295437395a23432110cd4f0f22319c03583f507da0ff4203895f0d5632742e9822105b22dbc15389330af60acc08b8bc1061a264c0ed86a9171a2e2c57486e702023244461837311861b9c3c88c6713da165c5568c8f19362a1c4cb866312fe00c451a8a3909e622dc46d8c9286e734a41b98807192515ee49982dd0f220b7c2bd8aed10de352a2bdc6ab0ecd)) (q (ReplayFast.packedGroup 6 0xd5c4e34283850614945f543e186d20f8237dcc8f015a31da217c7f9113a10ba337c93f0cdd1b463688c948923124437d495d85ee3492490c259168d167e12c84670b3d19366a68be3172a19320f1cc9d175a078a3a8cc9511961d4422d490f99221b6c35a83de805f0a8c0178c1291932c4c58b89b0916301fc1d9488598ba322a43ac96312de26aa430c0250815216e06a89150bb520ee01b83ce9067046c3ab8bff10c120564ec8d79031d1f6e17187c68fb3327408884e506a11006498840105451f5e64e8c0d149d1f4e3018afe8e7b147c1648ad5006e040c6cc471586f2181412844718512147c229809908e20eac019444f973a2dfc5be40f98ea2113a079c391072e03cc07c46ed834232ea363cc5d19fd1ab64ed865e8d4317bc15186bf00562d42278c48b09e118f668d82a4809717fc0254639985a1cf22d5c79512ba28d21adc3bf19a2326a0e4c35b13c207244a6456786b627841db83c3193512ee09f8570882f194c2fd875c87a3254c6cb434d9162325a197c953110909ee76486ad10e509e64b08d6284cb17542c38bf084a7097412987d2842719e4197849e83eb2ac456b41f398561ffc56e84430c7100ee01d804502cd05060a083a483930efc64d40ed8f222eb45be40df8f1a317468f40cb8f22319c40440c18fae1f6c5ca8ff0801f324c72582ed18da20ec6478c911d6e07cc0fa8e4b05da31b441d8c910976230c647800f10663adc0df8e3b04ca2ebc1a68e5f1cba3b2438a871304f20f44060800d002204cc0f5802b008622c468c8c67037a2cf4450895f0c7a327415381c906ae2e446b98c9a81830f4413c8e4b1d6e0bb4636883b106612ec64781f51c762ebc72f8c911cba1c4c38a8265069a3b2446181bf0ace03b4060895f019622c468c81bd114218f40e440c183ea392c75b82ed18da20ec41984bb191e38ec5d78265069a3b2413c83d101da159c3c886c7173632440df8bc501822eb4458821304f6037c40e85ab03b507ce64a885b124207cc36e8874839332742ab85c50b920d2c049811b0dba037c20b81c88c7b319c3c88bad119227445bf81e50c7a32aa2d5c103180903b672582ed18da0dbc2b340c1818232742e2855714ce03b439543d19c960bb463684bb0dc2324213cce4b05da31b464884bb037e09e40de88b084f3254c72582ed18da20ec75b84bb1c762ebc72f8c91118606fc13c85d50b8a16ac2b68c9d0dda30dc48783d084f307d471d8e4b05da3adc636883b04ca0d347648baf191e12ec6488833110a09e42e686a083eb392c1768c6d10763adc3ec8e4b05da31b40fa81bf19da12ec4588c9083eb392c1768c6d107632446478eb703ea325442d892103e61b7471d8bae8fb33b241a68e3b04c907d672582ed18da324425d800f106606fc0fa88b1038e1afc2a841f59066254c6488e4b05da31b425d86e11076230c6478eb7037e0f7c33b8ab10f2222c46338d191b2e22145d98e3b037a227445080d5171e2ebc0fa86a10e9615b43ec85d504e6295464d8a8d102a27946918a5e81db03b406f4a5f983e088252ac357077e28fa4f2cc9d0a92171420b84da8c7b307c31e42798f22254c6338c168047326c13c802292ab2ac448a8955134d26365dc8c5492db21e41a6490398ce06c2007c00f002e159a45bc9410cdd22d6246849702d122c63c88b3a8047008c00e89c71935216e64a8f1b037a3c0c7a2885a82ef05dc696483392a620ca25dcc971e8e12ec69648859b2e2ecc1348b8e8acf194c4428566911f319c0ff488590620afa439ced11ab520ce22e8873106521d671d8bae90e72bb46904869869a38ec132483b99263c0c3b98d2d1a0e06f47a24833992e3d1c69684bb10f231b2412cc9b05ce0e4a40dc2cf0df51bf645e888e8b2b326c2ca8a910df920564f283690e69101e011801d080d00860108023003a16a46724803837a2a7a3f6c45517851f3616e878398be2b74442423f847e091c65445838836160a3bfc0d100ce2bba3a1cc9b13ae1652397cc9d0aae1fb22e5c2c90b951ca60aa8c91119628e45568d0e832331d40c8471d9766362a368c8cb0d762a22336cf271e7918fe45d88d3195518764a48d0c80f73f943468d7e80c7018c03d83b48b7f2ecc5f74441877e2c3c3e6443988720ef44a6442f9162226a216c3530e85105e0788a3e880f10cc1418d3e88072e0c68f429d954e23d2148c89d1b5507762ea811b03ba29e20b5c29d1075026e3368d50806b00d40cb8166812f025c04d816a84d709e4148421f95da13f467e421b92a6348210acf030881083e21d861c83e3175463d4025804a02bc64740259922009464e804f191d00960128c8f0156029c23081f083cf14c40f341f198ce254c0f8420b9802306c48f41ff8f222eb45b841f18f36305a0f3c833104210cc01a816c818f19dc0f84025843e101c10f895f18ce09ac012880719250096649821513ea27dc6338025102a087c4af821b04161b8c0ff85bf15162954647804f1922031c03a80bd041e10bc4fa89f7113e21d43c188b50c7e0fdc0f3814f082d079e401872f0efe10245e7867d0e3a046c3368ba303cd083e59281650da204144fa89f70c7e0fdc48140c786b616fc54a8a55191e32442168997193627d44fb8c67004a205410f895f04361b8c29683bf0da218fc1fb82b30bde031c2018b251922) (ReplayFast.packedGroup 6 0x1de62818940818f324437080c680b7016c6c642ed85da356c2eb8c8115a51dde5838ed10bae09ec75b8ad284f31ef413c47738d021b3c3df8abd168d1db68048ad88ecf402456f473da0121f92060cbcb01811c465e58ff28df72c8c06046f79e7634b21a4c3491e211bb61a48f1280170d2400542fb85f63c42367c2fb1e251a0617d800a87432ebc1d043a5975e0e92333cbaf1e1d0dfe43c837e89f321e43db42ed85da0dfa23cc4f91939084620a82108387340c0e14471859211c20f9cc5d03e50db60988478842b0db410a4635826a357a106c5fd0419005600a86fa88032dac20044418306255213ec01504f9037e57580de8247048c220437188ee0dc2304c6d9115103d640b80f48b67148464645999ace256a07cc77701f1159e4f685668a6f0b743e9451993c222120e4c9ed0391101e4018c96875b3024572439d86ae1bda1becc1116690cce2328d76859706fc445402d859600b2182c9ed0c6903ee09780fa857f1664648423f82aa20da109cbc1042505ae12480850d9d056614b8406828b1ad4409879681ff051407f413b830e1bb2084c519047d031e0638c9081db1b84403842701da1bfc65c40ed995602c654584ec805f00bc64b80b10ef203b40178c63192d03b63d38c90816300bc7a28eb705fa0bec0058f031e221efc1828d6312c221e4636408d9302185a017ce4b05da00bc64887b705f62a447818f11157a0e746b1837d1e8e0afc4f18c6c805f3244589877318ba04244a48c5d0ee6392c17687b705f6023421280ed18da00dc1198a9f1e2602c472582ed0f6e0bec0768c6d1e262a7c1198037011a10940178c5d192204fc292860d15fa04ec0128f47060a358c7818960827712ec5a488c30f221822058c617130233d409d86e3015e02c42f785b3188627dc4a28b65193904ee62e861d129204ec1448c5d0c2e14dc44781591076323a0acc067193a11dc184833307561dfc2ee813d10dd04ee7a383051ac63c0c4b04109875a1e443be886881db0234017894918ba1dcc6488b4113c62c2c50182c909762f0464e80ab014e303457b8be90bdd02364a48c5d0ee6324464d89e1151a1cd420c8c5d19362a344a489e1016200dc119808d12fa185c55580d701da3272017cb13129231743b98c91021231743b98c911626144c28687111936056462189f513ee0c044a883ad02d6199c1598c910e22326c0ac89511886143428987731c960bb43db82fb02d617bc09d802f1e8e3b247688d0b153e3c4c1828d631e062582333c48b055e1dec67a82a28213185c3b1897d130200dc11984490cce2d0462e8cf5046600dc4a48617130214dc21282890d0231744a48617130616ac5a089810a6e1014084800106ba1cf464e878d0d551cf62458a1b15622a1a084c0af084a33d4119803705120424199877f027a0f2a340ca49188627844fa89f716ca25444cb8c9d08ee1f1c27f83088ccf326c60489e10eda0fbc058890489ff2dac6ae444997662e3a046c90501190eb64a4855b0cee2ac45d98763135505666488603129231743b98735130205644a4860318ba324439a89790a1a141c00088b301aa0eb42f78cf514061d9a1d6c9490c063174648873512de1c4464d84250a1a13fc2fd85eb0bea338c3b98e4b05da04ec7a38037046603440338449185e1a04333810316b20eb464e8bad171d056639e815919ad1cf662e85e88e23180c4f08ca484f31efc13c44498f6e0bec3ff8a99154e3b241828ed11ac6342c59d43ad8c0a17ec2248c9b084a0b24292803707560a24184413b8c0a17ec6718c91100e278c461820113b234d458e8c9b006e0254212813b0c121e3c3c5848b185e2b9403982890e7904ee2128ce31922278c69a8201163a025408280370c061b8446188070c0a19dc49f8ab115f212fc3c289e5187e223403380d1075a2a2c43a843305561c443898ba7177e04ec0028cab0e3e21dc156460985921494304828380ce01441418d98947b250455048699c960bb43db82fb18da3c4c54f8f47060a358c7818960897708cc25d4773992235ec5758ae90ee628f4579856101ae286c4344a3d8ee62ecc5898941192235ec72582ed0f6e0bec6368b51153e0e746b18f470f221fd443489c7171e326c3b189bd051228f40ed4869976625040d8896f171d1dce56e8aed1c960bb43db82fb0016324435e8ec91e063b447888d0b0f7e25841ce8d6306fa3d1c3b989e31d6e21a25a8ce4b05da1edc17d8c6d1e263c0c4b04af38fea2bca5a3cd63060909e613c830496831df45c58c5d12922dca59dcf1315852c4e59d87c916263adc17e82fb1e063c444b0887918d91c763c8871c96772c4c75b82fd05f6002c3df8f031e212c4e58982fb10f21eda589c00b1e063c443df8a971e8e324c4f18c90960f0bb43db4aef823231c255ecc951e321a5c336485998ce2162553c00b0f7e3c0c7884a9f80163c4c3df4a9b8a62352a1aac35502d52a4678c8c9500161f043df86971e0a3c4252ccadd14b129e660c8b7c8e0308f411987008c470b4c31142f585ea166a07dc11501f5297e7f28fed04dd188e20a82cd006e0f2a106c3691785070e0e1820c89ef17cc27b862294ab326c1df8b2e9313262c4c4828f160d28d612c8c5f130d2006650880092b72d9c4ad49e59526312c53f49c78dc2318c62648378306132441b49639936))))) (q (q (q (ReplayFast.packedGroup 6 0x26946c78a411b3a001403a85b10baa090c4b488d9055a19a4245404f991e04c4119869d193a013c64d8c5f0f362bc40fa8ab10386087c621837b132e29046ce80390b5a16bc2e780d102da066462d48f1991e04c4119869d193a109401b8c330a622a6c0b6877f0de6367414d85ad0b5e173c331834518e922ce648880718be28f45758ae9159922a6791866710d234ea44ecc91138d09be7ed8fed04dd225e119803715350ea664d80370751223e421816c911719dc64844d3993a0a6c27184d28523201c14840b1954a02c210fcc9d17f62e3410f855913a904ee798813b1e5d067e0cf81a11a11221664d8353077e35646d4408f9936327422a8093011d02fe05f816c90f3265c4ff487786ea1a323bbcc9d08a6265c6cd46e9900e1dda1beca9306f91b7664d8357084a00dc29886e90d3a23c22bbc5770e3d011e71d8c8f06ca011c36e4875895233ca434c7d50db921860568a6a90b719dc648483b960634c241bc6e717c91fa635189dd0df11f9621a843d1951155635785548fa7318c2458a7c8e9311543a447cf9812276c50e41ef83de001a3decc951856166a326c64d20551e1676887bc8eef317c6b644ad8b5a12b23b6c1bd004a1e7a25acf1b096917e65588c90836f06dc53f427d900e318c4c7401786ae005c231827c85bb0b742fc8d4881e303c4258474986be16a45e1473b9a9a1d9a194cc9b13b60ca2388c0790a591c163a482988deb326c21280710d0d03b67ec80ec896b34ec25a44ef993a174c3c2432788c613ba076c71101d906de0db89a1064e267c4fb8c9d1856122c1fb870489571194255451787ae145a374cc9b051216a41cc468799360a242d483908d0b071c0e286be8c6b2a5420a8a848a232bb43cc851116e111f65c6847c8c172e3429086168bc727845fe44b59e461f4a1ecc9d707b10c26144830887c72bb42298b3e87c3325c3708686865327f464d42678a422fea10bcc9d0a9227fa106cab11921070e3708415152a240a0cbc0e5191d01860cb804100c1050e55e8f0512c103ee1ab85e2816b326c2908bfb0e75015e64880570b52326c647858504b202d405489c70eb902d602b85a9193632442c28259191e00040a189c71b0101b625a82aa80af01b464a82590dea32741f081bf00ae17141b4893d08ce000407d81511a4e324c5d98c910cee232c5588b81134e26f431780d504ce22945ec8bd1038605540af852116ea02d46478415046600ac0338afd1b46198a0e1cc911196182c64783eb0e9608cc25e87cf0fd2255a07dcc93192201b412c86f5193a0f840df8057127a2ac46488677192a325c45e8bb318be1e445c0887b0d0a0ca42b4821680db1bd464e8057127a119c1068c9717661e4406340578dea05540af805718ba2dd202bc369193a119c12c89c5038632746498259138a0b9409a84670a9227542e285cd06d200043ff8057193a324c3ff813504b2271429084670a9227542e285cd06d200042c280fb0c6a323c0568d8300da22bc62f88bd119a20741b686e900621f9202bcd27192e317c3c888bd191e2e5c374823d132a1ddc12c8c9d07c21db402c805707c51dde3bb8c9a8387325442d81c3126a16a464d4777882a265a1f1cc9d08ce17146478c9713c20da412c815502be0bdc49a8c5f1642035444b85c9138a16941f1843d16b2034a3b6cc9d08ce171412c893501aa2ccc08a8775138905460e381508c973f6c325473780e21dd2282cc2b0a091bd65dc815f192219dc22046c3884a0eb22dbc5a91a4d1676815902315190d661ac873689bb31645d48c3088370e9469c8b9b16950e262a484dc852b0a8c1b0829485f317141c44111993a1394088427b86fe09ec75b41118222134a084cec90eed03b61ba876d172a3fb205dc10901da0be464d8c6301750be63708c9081db35bc6488c9302120fbc0378add01d90b6e08285de81db252437f880718c61e4468e844f113a22840764109821214dc647410985b6326c4f0806f15ba324c08481bd1b29042603782db193627846498add02120da46ca4109991e08cc09f860305b6009411682dd193627840378c6310c2261c207841b08ba16dc08442db81ae323a037c59d193a3244555806e82a71dec5ba406f991e01bc64d89e11949020e0a9802880df020c2ce8c9d054e114c1e6806f0be6151c5f4845f12a217bc0a880291401020e64e854708a62fa42ce86bf0106029c6474083993a151c2298be90b3a0b6c16e86bf01060b844988c91191e254417c8ca5193516766488c9d192e174c3c2879108a6293c08d88c30b7d0fbe0de892080df01bc1f78c9080df01bc5558c9c80df324403789e119490fbe64b8c670f22230c37086c3192501be6488c9d19360eec22985d3054e1f6400c843308be02042a38be919f601bc15186bf18ba0c14290894914f61b8464b81510a2e25241f78c8f00e6295a037c08119f6326c0378359116214b454a89ed150216743718c9703761bd2409c5fb08ba145a401cb5f16c22d745a6855a86ff0dfc6ad85d7190225b23f2c23d02d91f4e7818c930cfe1bdc34b8f1b1a7106a632381a91a711ef60cd8d5a8f6f2a945458a868f4f19f429e8bf88f2f066c69c478f99360d4c52043cd993a151c26b40959a6a025458e43c7903a0f1c1e68c74823f1e3c08f478b955227bc53d466f955219ba3c2caef1939) (q (ReplayFast.packedGroup 6 0xd2417e8ed112da175c786868f1ac621441ba904320ae2fd459b90c11e4619fc7ec8fed1a9a40ac81f90530aba42b485f90d30c9e344c00587bf0f921bec2b187e70fde203434583070a9e4502183c7b5073e0c1c86c860516b50c1e1b18c7f10aa2c6c480878714e20c1c4918a6f124a0c4c86d847321ee191487644738aea440a1b1c363221e146c88e43638b6a449c1b1913d0a2a44c2090c1211395011e0238c90872b0e5464d44598c46323a0a5c94f0295113e0988896889b1fa464d43e388ba0f8a220c52108f9057e3be8cd8802b141464e4013802600520a7c15f0881049e0a3814f0e51048e09381228813114c2e540f5830603d2110c5eb04410e863808c9681070b84041435588120e82162c2c506a90cce09c8332805b0034016440986fe199a1c8c41506a621e21c6c41503c22bd41c680ce871f08cc4d24213842612721a1cabb0529030688580c1187a3c0c78641ef81b607ba12ec25d0e190c2664e85570e0909ae2908775141503c60788b2e817f326c20a8996815302a40f58c9b06be10540e085a9177602b4499826b05022ed40348391103a02fa065c0cb18ce1c7213ec531061108de36c84ce80f73f3c03d41b7925a23fa065c00504fa032c0028c9d08ce1ba2065c0cb000a1ba40db8c910d7a327442d8549089a03540028bb3045b2ad424f420188121f2c4d841b799221b840028c9510b619420a5caa9122626ca089c5fb0ed903de1d5833500e60e3a027c1b908b2044a004c52906850016002804f08a6002464d8c09100e32740028aed009e1dbc0a589e1102a28d458f847508e6163c64a8245191e17bc119822c801332743108201100e3274002804f0ede318c40a8c8f001232444a882331ac2052c68b82670d3a11842ef8ab10f36120c61f8a4080131dbc6478233193a201c100881518c6013c6b0800515da052c64a83ff18562c042d88c030c8627dc4fa8a551a2e099c34e8995086629040398393083e10542148487094e05a42ef80c903320654230807f014a06dc648830501ee32a400482368403001422e804e800b23a46b0876f009e001405d8c911562254c10085db0cee035440189a6887b2ac46348c9b0f3630fc4cb42018c42323c631876f009e00146488ab118d2326c3cd8c3f132e0fbc10089530a66201c012814b04ce14841b688890b5a1c844fb89f5089e1e7c2908221029620fc035843d086a336c63a8bdf1261113e4f282368403113c0278c9d0a92275400285d30ede08043018c8f19222ac4631814b18d21ae425f8c43152a278c3bb444f8ede013c12c8c910a66180c5588c63127e1ae44f281f513ea08de631879115ba0a4440f42218a3a16bc2148236800b00143708c90800b001444f8c63100e1bf464a409981322902002c04f191e21843b7814b044232743c8854919361d3c4a982330d3a099c6318d61100e32443cd8ab115c630fc4fa89970eee290400285d515d6320a110cc950e9e013c4a9876f0296323c119869d04ce318c6b088611936324436e822106ae1e6c6d2422198c6201c3c88add0d221bfc148844f18061e9a0dbc93f1182318c403879115ba1a44217844f084e300c110867d0b822a2c0db474f809e14844308c9b192a1dbc0a5860306a6323c13384150466265c34e8d8f00e21f6c64d814b04ce08cc34e841506a602d43a747db993a1f6c4e282e519dd21b6329839c90c332444e3483f86a601ac51541e183c21d821c4c4530ba60a6c2718388903f201c4a484fb0162113c3d347f580161efc78183488f372a5420a84be8a973f3c7f2868d0a951de664d8853148629023a7cc9b082a1d3c3c741358d9e2af203dcfd900f502d609a869d01690df6628837c8edf1c0464847038ff222fc3814767937a26b23a7c5b10d2118a63148646844324fc21383ff180608823a4c23319360d5c2d48a5513491c063c88c6707c11b765528a8b14fd1b161a0843b058110462198341181d0b1e21d82c7082113665d686c4896b2ddc5fd434d9e363f9481b84b51a723f6440f8fed0ece410c3b7413b9e5e3cc409d887d11010c9e09882330db9087e7f280a110ed07fe07f8da483bf021453a41c383d60c9c0e0883110c104be2fe8748809f254c62f804f15ba07fa027cc5f08fe32443a78c8f03860d4c20a804f138e265a027cc5f009e1e444a08ce903be32744038c91191e1c043a781c3082a087c099812f069a2f0428887790bba0aac01883cb00d61f1a1a6cc5f1282323c3c8880719221c0402781df043e04bc099874f0386105464e85d302320d34576893709b220fc1e5434d98be250443641df993a174c08c84d301fa2f0457686a88387323c4a08c910e9e013c4038c5f1b4e1e6c57881c30e02310c4cb834d193a174c08c84d301fa2bb40ef434d843e04c41a6421f843e26523a7cc91138e326a334cc9d08b21d3a002c9d5046604c434e8c95117e32742f98d9d093a17540ee80050cd20a921bdcc9b190608cc098869d19ca26946428a54800b275411981310d3a327464a85f3134a1274002811b1b25090e6218bf2809f013c56e86488183327429390a71fca436406080a110ee158c493404f992a324442c889d1936325464888bf191e3274445880718be22cc0988233147a2bb45758ae90fea1a744a0804f06a610544cb82430fea2ba445f84fb0d6a2ac43664243843e) (ReplayFast.packedGroup 6 0x4be18980ab19360d5c11981310b5229542db888f05022ed2024cbb51082258a023c005192e08cc2038c95001e04c4648822718762ac40df809b17561ef2011c8cb07bd003e4a98c9d08aa001464b800f0bfa180464e85c519360d5c07d823302623244024872f0aae0a9c04987590afa04bc37185ef1882008c023412f801e15f464e80490aae1d6404985c50696001464b8ced01f608cc098822b02e202d634e88b512c501266488005192e003c2fe85fb0c0202d43718b43009102d60028c97026208c400785e70be2327464d8233016a32c40ae40b5993a32442e285c901aa0f42007c953193a171464d8357000a325c09882dd001e02d4397812f038e1e9205ac005192e326c64e80fb02620b74007823306ae3244558818b0dc60c4c05a418b800a325c0988c9d05ba003c2ec8c91156215242e287450316291216ec58f08de11b46c1400f993a326c1ce800501f6326c007872f192e317464e85570eb2024c2e2834b054e08cc1ab81311922071c2c282dd05ea1b8c2f78b430046011a17ac00503161762023c69d1a521044155400f993a326c1ce8c5d071e32742e290231936001464b80fb046604c464881c5001e1614781807b2056011c62e8ad11a19011e85380210d3a011c2f786e30e5610f42f94047993a149c64d856f000a3d1c1af80fb1d6e392c17686cf192e08cc2038abd1ac6408c1c7854b169e1dcc267856321b232543ff86972172066c64885d9008e325c09882330d3a32742e28c9b06ae10543c7888f09ca00ac3958222808f417c5fa82f5207e1a9481b8bc7008e191a1c7c005192e03ec19341fb813607ec1d34313942635c43cd42f5933243443d587eb15b61fbc85683a3217e1532056cc4f015907ee17a8c94829b110c5de8a1b029903ee36380fa8293233c55984dc81f703ec6488005192e05242fe89e11949052607d8005192e278462e8a51029208cc11340fb993632740a48005192e0e742fe860119222ac44a98ad701f62fb40fd40fb993632742e2814901f6254c1ce8601176631ca0fdc13705ed0536339830282930e3c648814918ba2ba45758ace82930f545c58953071e327422a8005192e06f464a81bf1922326c1ab85a918ba2fb45748bdd15d617a45288a1b029205340028233192d053621b814d0cb21ad440c867b19be314c01c862f131105365748aeb1436317464d8ab112a618d45c58c9d01ee156417b89d50d6a337c1ca414999220e3c64e845515d22bac50d8c5d000a325c5f68a5119360d5c5c58ab112a606f464a81c7037e05340fd814901ee156414082f713aa0c4a1eac38f193a11540028c97037a325467685c519220f542f289e10b2231742c28ae915d60bdc2f482af0c5a349a1eac38f193a11540028c97037a32540e381c51922326c1ab828918ba2fb45748aeb0a0a17a403a86eb1032245a1c7cc5d02bd0d86246896286330c64156435f9c962c1a189c6b51936284c1898cbf072d0b764998afe846f218c2bb421ba1b21eaa0e1cc950dc6286c61d87551511070664b85fd1b0106a645c88cf195504de36f877082670a7c248412f8d7e1542096c78116da286c35c4113939a0aec44140479e32092471d89411a720e940238b79056e19dc46240f78dbe2b9a078c6590ce621c2069cab50dbe19cc4fc40cb990e0bda05fc6db0f1502b654788a70ddd02a664d8289084a03da047d02319362b6c660904b209a0f5434983db03522f1a034c7ef08f9001603480051922165a034c00500d2023c1f18806811f023c0348aed12f501a60478005026e01a405f8c67000a3244097811305ba237c4f789eb110e0f82034c00519222ab43708c9b011e319c4a481370b5204b406580ad00d2032c64d8c910dc200145568c670a3602fc4a4808f026e04b409784150152034a056c3c3181d01a60978005011e04dc0658c9b19221b845568c67129204b42d480f10266070464d85a9082a01a41408831015a01f434440f18786303a065c0cb0a36326c002808f026e16a464886e1155a319c4a4812d01e2070c46f89ef13d613ec4e88b8d0436324409883a084372fec1b683a08387326c002808f026e02fc0e1812e826f201c309412f811e001465e8c90825b0d7c5c940f199360a1c07840bf811e001464889531505023e64e808f08a62bb410d408f817e1af46338c9b1922146c05f8949000a27b45218c9d0aae1b8464a812f025a023a05fc51b017e006400d801d071e0e8464840bf993a001464886e118c627b405f812f15e2254c5568c9b085604dc012804f046e17cc2e985c901aa1d0211bcc9b00e6034c52b8360826f0e8464840d381a6326a097c807192a30b445f86bb155e252c38d8ae915d620ac41382370f3a0fb205fc00513da318c6488af11936327428d80bf025a325409783a0817f326c6488c63000a27b45788c9d017e04bc1d0412d8dc21c0c09b869c817f326c1af80cb0b52201c0028c91193a325461688bf0d761c6c05f8867025a2bd2069c0730e22034a28ecbb30cdd146e4f18c908a2b066c4394505993610943434379901a0de223ec18908f9133e7f287df0d1911f63fb8bf5073e266412890d108f912fe3fb899906f30e7c868837908fb1eac1b143a38746201223acb37100911ce34087c08017002c3e0439fa21620421bad10b0f650d8e88587b0862701d434f43078c82))) (q (ReplayFast.packedGroup 6 0xd40fa808902a60304576850f0c9103060068c95000a324401a895f18ba07d40449037193615bc06090231e8e392c58380f51d6e0bb43678abd1ac6152c0c486971e3211cc7e78a971fca1a343ef85630fce417c5fa86372172327429387f702ba003464a8c91006a257c62e81f50ffe2b444278b8313ea335a0aed0a7133243441ba825106c6193c46e90ad15b640fc815807b187a3c0c78641539a4a278411340f5992200d44af8c5d03ea03c462e815e81e32ba457580f105ed0306811800d005e00147a38e4b160e03d475b82ed0d9e2af46b18c91006a335464a895f18ba07d40448c9b0ade40dc82f87ff192e08cc098853119ea079c07b80c10a120b5c167851706b22d4c6c140f78a62326c0028c97046604c46038ad110ea090c1d440f5992200d44af8c5d03ea054a044c0cb038500d60068c95006a324462e87ff1a4a2ba45758ace806b00d40028089192e08cc09885091936327434e82670722363c08a8736806b436464a80050c56034c81b8c9b0ade3d1c7258b0701123adc17686cf157a358c81180350a9606243b984cf0ac61f9c62e895f001a0dcc853839b05de095481f902b00f60bcc61e4035992a001431580d305a200d45768648806b00140448c970262360464e8034816b120c3c74089992231740068c950ffe02242f2895d0dbe3132044c0890a1e1582044cc95000a18ac64d8c91192e02bc55884150112092464e8c5d12be08cc0c580f7193610540c58b8b1922327400687ff180e2b4442788f505ea27dc4fa8a5b14e61734466865915ce02d40018b5701ea23ea07bc56105ca1404171815d15d22bac5b48a2301ee0bdc24582b10d6a337c4cd8cee82bb31740af40d3800a324400687ff192e30b435d81c3142e034c6298ae915d620ac51183ec8113106400280370c56092464b80af192231740068c950ffe08cc0448c09120a26fc6928bb7156217945748aeb05ee211451186730d9902261fa8c5d000a106464d8289192e18ac12581311b0202bc64e8c95046614c411d808913ea27dc16a8ad102b902262988c9b06a6106416682d3006e1ffc0028c97046604c4442884302de02241e5415d88b2057425942d58cb20b52179ce4b1d6e0bb47818f0c85df42e41998c9c806b326c1a9841905a600dc119813105e60bbc01a8afd02c60c9c67c836d011201c41a14333a14e149c25f4327993601cc1e18396836f2ad40db431398121ffc61585e285eb2f9c3c48c0717ce1e045ab40998cb22c22016c00d13ee27d432c8c43193631740028c97005a10941448d110592147c0198099192a32444a887e30cba19c436f830280670ce4019409999362b743ff8c2b0c66320c04c412d92a61cd45588bab161225943af812c85bb1b7c17b4295956219cc435426b95d62ba462e85e9192108de62e815e846342b486888dd06ea193c1b18714844f2ba457585e8844743641bc42038cd20a1c038829483ff31740f984431756051c3c48a78838730b409741c18536198a0accc9d054e155c4ea891109c605620c5cc9b06a6265a0bccc2509d504be62e89ed010d04ae4f68c5d15ba270a07dca1b15c101a650d8c4080931f9c034400f86c60942006c9530092001464b82330262003412284370156029c5dd400d800a012464b846508c617bc2ec8179000a325c07d804908ca118c2f7800f192a115464e845d026208cc64885e5151a2bb4095800d038e088c0e086010e6a277c5b2412b82da00ac5dd4049800a325c02485fd001e27846488ca4822f1b8c03340ff889e367205ac23704061ccc63c4049800a325c0988c91001e278465281c1038a08cc2038c950a3232740e3826b18ba179462686df05ee2ca4324404799ea0dc2007c953000a03ec64b8131001e162c2c78581168a04bc32a400f808e161c2be8005192e17f42f385f10c02003c64d835701f608cc0988c910d3a0c9c52a818b009202d409583c1104a0a0408b86e30bde2d0c07f81010e9236946a380c3139212340b14117800a325c02385f10bce03ec09882330bf617f42be8327001e180464d835714aa062c05a80490256209414783c115ba195c2c38c910bb22a641248245192a052461581ff0db61b7c08b8c95160a116a08bcb27010a070c62989f510be28ec08b8a4883ff001464b8245192a0a3c1e0835701f608cc64886dd16862c9c0428c5310ce07944e48b871526123424b8d4302c5062e0028c9701f608cc0988c9115622eac0c5809b0dc6176454c8249048a1ef20c5c131164a10f45fd836c8093325c64d8357046604c434e8327016a062c1188195009205b414080c303fe17ba0c5cc9b06ae295409882330d3a179c2f88825148e0b9c140888f1b4a14b401580ff18dd02d634e8c9b06ae150c294819917f602d40b68da512c615cc01c8a95051e26f44c24047800a325c07d8047031602ac64d8357046604c42d485b7050201220c5c00501f6325c0988589168a011c2bc812f99360d5c11981310d3a012414085ef01fe0ccc6d28171018605b2024c69d19360d5c0244047800a325c1198227037e101c0238c5d0b12001464b80fb026208cc34e800f192a30ac64d835719222c945fd87490ef20c1421e89f5010a070a023c00501f6325c64d8c91008e2ac4371812f001e32440028c971562026c1198407192a04c42ea85890ffe2d141248bab0b35) (q (ReplayFast.packedGroup 6 0x6c56e8c2b18ba0c4c0178c9b010e001464b853714da27dc4fa8b6480373174017800d192a006c5eb87ff008234945748aeb1922179450d895d18321b1402182af000a325c64e8c71021e2bb464882a7022a0c740328d9d01e1010e55882c0808331740068c9500361ffc2ea8bb6803b326c0398a430172265a00dcc5d193600bc64e8557001a32543ff8005192e08cc09882a700c2006c5768ad115d22bac4ea876b003a001464b823302621a740ae8c90803b10cc00e8c91143610f200ec5f305560c2457a86630cd20cf419f85d50b6216bc1878315063609044298a170f8e00fc62185ef054601041db401b80c200bc64e82a71936317464a800d038601ec3e3801d188627dc4fa801b0786265c6488a95156216ec159805900860cb456482a280b33254006802f19360184002801d1886006c4cb807b193a1f1c62e8c971922254c4fb89f50852107c5588a950b76057c15983c303860a9c3ff8233026200fc15188b10baa16e42e788f503e231d46008c03072605b41478d430e2e2dfc4db862f03522292020c0590455006e00e801b005e326c62e8c9d192a1ffc0028c97046604c402082370d39010662182a70866198c15583151662283c641401d8036326c64e807b0f8e003464a81c300c200bc153895318ba1ffc0028c970262294442388a318e204540608005192e08cc098801d006201040148c91167a0d6403f40c1886603040398c910e6a290c05c8b2c81830a9c64d866305560c6c52a8a1506b102e652b835880ff290c038899c8037003464a81c3003501ee0068c95038600bc64e82a71936254c62e87ff000a325c119813106420c3c00d807b18ba057a03dc69d0cc6324421e86e30dbe01ec2b3848b00fe0acc35f864880f7228c2b28c9100be290c3b0401b993a006c00f810f042e1922030c02f1936317464e8557192a1ffc0028c97046604c4057841503d62aac21d818b00c22bfc03d8aed15d22bac4ea8159017227dc52d8a73091603045c586590cba0c0c29a847a81831a744d285f304062afa05cc43b054e155c4428135120e0aaa03dc02f000a325c64e8aab192a00340e1864880c3326c20a818b005e32741538557192a001464b823302620c3c03d84050c56324412480c115da2ba457589d51446198c34e803100c2039405c80f08183001464b8aab0c9102e635a82be80f71014069402f805e2eac4a08c91192a1ffc55888cb0a7500d623a86c0805f003464a87ff005e31746928ae915d62b3c648402f801a31748118c9b192a1a5c78c814d1d6e0bf423990b9193a3f940028f470a4e1a342b780b91f9e2a5c3ef8563005e417c01a8c9512a6003462e87ff15a2213c5c189f713ea335a01ad0a7006a00bc4a9800d18ba32540e1832515d22bac5114035a06e1f9c3f787f706fe1b3c55e8d630a9606245fa899921a20dd412883630c9e23748568adb207e40ac03d8c3d1e063c32017cc9d005e003464a8005192e00d40608aed03861922060cc95029a003462e8953193600bc06090a7000a325c64e803521b2408c3468fe50d2e3c6475b82fd08e63d1c05c8fcf152e1f7c2b1856f0a4e42e40798c95029a003462e89531936030464e8005192e04c4119869d082a062c2f9835301721ffc61689ed142e214c6008c031b521e3c6b484b1111e0adc5c6828f0072350c4c58a8b13720fac46a81a9192103ce81b87e706fe1b3c55e8d630a9606241cd87f7073e09441b187ab21a2266412a903f205601ec61e8f031e19030664d8415000a325c09882330d3a03cc07a40b99936327401787c712a6003462e814d192a1ffc0028c97006e03dc212827d19ea17bc05c8005192e08cc0988c9b1b0a1094227869d0f1e120c47840b981720d641578c9103ea23c417b8453018102e61198131006e05b464d81e71b0a1094227869d193a223c520899708460d1424185ad017203fa024d0a7009105360a68237192205764a98c5d03ea03c20a6cc9d005e001464b80350ac1034e00280d30c5504d664d888500a60aaa01ac603138900be0068c950ffe001464b813112be31740178add18562eac5fc80870b622c945988035001a2b74615808713ea27dc0ff86590f860534648403597f60db415a8c91156207ea017c00d192a00bc62e87ff026a101401a413582a63242017c02f15da00d4289800d192a070c32440f3890a12045fd878e805f408c64d80350a26436485c8c9d18ba257c7f28c950d2e3c6400680051e8e149c0178fcf0d1a03cc75b82fd08e62a5c3ef856302ba417c09a815d192a00340e189ed04d504d61b990a70092152c6b1837f02690576202803481eb32740068005192e2b443198b83121617540c589d51b3903ce01a85130ac1012681b856f0091022661684c9010d00be64e85272046326c01a851321b242e462e895f001a32543ff8005192e08cc0988f47006e00bc21285310512022462e895f01e6101401a40f381e632440fa80f081e7003464a80350a26070c32440899d6e1a746c28cf502da08e417e8f0303320bec55e8d63099e158c0448c9b084a17dc1fd8abb00e203cc5e44089a0be03dc85380c115d22bac04490370ade1f9c3f787f7073e09441b187ab21a226645fa8189043e30f478682ed02fe05cc726849d0bd2310c24940c1992a070c324408980d2324201acc5d12be003464a87ff1922) (ReplayFast.packedGroup 6 0x3c8c797867f043e0124289850d19b500d686890ad217e00d202cc26503e22cc2024d0d90e9a0122027c005192e04c400d82330ae2010c5d58add005a254c62e8d111612144c3c087890916013c01f8c91025a333a027c005192e006c1198131048a08ac62e8a530bd23242017c005192e006c0218c9b12a231745928bab15ba254c1198131009e016405586e314a217bc648886f06b21e6c4fb89f50542026434e8bfb132a2904331802f137a320c14a8ca080b3326c0218c5d164a2eac56e8953000a325c00d823302622a6402c802b1a96019c56e8b0c80cf1a744ca84330be60e2414d828705861d344de837b0bf2232202cc005192e04c400d82330ae22a64021804f1936254462e8b2517562b744a982a305421f1c289822f0e9a1a745fd837b0cc62c5c10689bd0401010e0168c5d000a325c1198131001a010c4f08a511532054c6484043800a325c00d8c9b12a232742e9804f005a254c62e804301020f0c02c806901820abc17b81f51921016664d83c3000a325c119801b048a01640408951193a174c0278119005a254c62e8131001a02e40338c5d02bd019e06080ab005615c40b6819900ce3242021c005192e006c64d8951193a174c02782330262010c57680fd103a01ec016815d192101ee34e816d0be600ac30a4043800a325c00d8c9d0232317411981310186006c64e85d3193604644a98005192e08cc098800d155204bc021807b146200ac34e816d09ee208440e82870536134c1618bc100fd030e0af869d042e1922033cc9b078608cc00e8067019a1da4621842900ee1ce4090810d148d0306151835919cd02e664489ed03862a5452881e080d32bac574802d12a631740348c9080ff26f44d8407b98ba057a021c02d000a325c1198131003609140068c5d12a60c9416589ed14a215c41328c9d0232326c6448a9503860784423822b037635b4498886f050212c40af869d09ed010618086aa805b00b40208043193610540c54041801a251c0168add1a4a0102021c00d128e2b746924041805a31745928bab15ba001464b801b048a08cc0988ac518d617dc2f680d7128e326c20a894119a631cc34e8bfb06da363c3c780750b6216b412f8c83112a2e1c02089310526010c2168483086a354a021c29312860fcc2164041800a325c11981310056177c0b6810518ea1b5438f82b904c214f2017c29b162e1d9c331402d803613bc017801b000a325c122823302622b140dd81b918d602bc016805900862bb4020831d07ce00ac0334043800a325c00d8043193625040988c6b01ae251c62e860713d2279c5b1406193b62fda02cc19503dd010664e85d30232150404085f70bda0f2467583b501aa0a841a0843507e610044778213107100b60218c9b1812006c64e85d3000a325c122823302622b1406b8c5d005a010c64d8941005e006c64e85d30232001464b8245046604c456281bb18d617dc2f680d7128e31743038c4313d2279c47e804110de00ac0b6881d078e0a6c269894d02f60fcc01f4043928200bc00d8c9d0ba60d4c021808119220f0c1d983b501aa0d043a24043803632742e98005192e09141198131158a035c62e8043181200b4021800d128e3492016caed15d203f45d9881d00b200b43ad40598d3a01640b64043882a0d4c017801b193a174c0028c97048a08cc0988ac50376035c6358c5d00862bb407e80610036001464b8131091231aa030c69d111e01662f9802b0e5624c2021c41506a632742e985f70bda08cc0988489008221bc015888f02da0a6c52a8195033216b425b4041976612d46ce402f801a251c4a0802f19222ad40208ab512820d4c20a89971812276c48f8a310e89010664d8c0913b6247c5188744805f2504006894718ba010c4a0800d128e31746b6801b193a174c0028c97048a08cc0988ac5037600bc00d8005192e04c42448c6a805f1a742f9805918122f5c5028aed0e5601040174059993a04c4119869d0be610541a985d300b22bb407e872b0082223a02cc13104661a7420a825f0f1e182c5fd4043993630244ed8a05123e32445128a31176620f422682f6808300ac200402f800a325c09882330d3a006c08c80af048a05b40c9838c805b1e8c3d08cb30cb1006e64a800d003630ac56e87ff000a325c1198c5d06262fe40438c85193616c44fa8949005a010c03983c3132e2cb41c9828f0502016401780c30bde0acc080863b02c62e340da85b2805f003464a801b005e2b7462e83131936010402180730ffe30ac6428bf90b620f0c5968c91010e27d44fb806103ae232c18089a3193e16ea030c00d192a006c0178add18ba0c4c64d802d008601cc3ff8c2b190a2fe42d883c3165a0e4c1478059132e10a420f8005192e32440958c030262155c153807f08a601ec0ca819900c224ac2fa8c750b72351c090407b992a05244a48c97046605b438b8757119601ea03fcc95001a006c56e8c5d1856252404389f513ee2d9203dc2ff0e490186125824102e2274a02ccb8b020e07ca021c00d00362b7464a8c5d062625243ff8c2b190a2fe42d88a55000a325c11981310086006c62e89491405010e4d2860b17f500b6017800d00362b7464a8c5d0626326c4a48c2b010e27d44fb87ff190a2fe42d88a55000a325c1198131006e1094361888f00e200b447e8461055e07ca020c00d192a)))) (q (q (ReplayFast.packedGroup 6 0x41c5fa899902fa05cc128817b219e264456d903f02f2191c78181f082a325245d984f281ff16a422a85c506ae0a9c2fd8be10a8e117c2cf8a4b10da071c0a880ff0156204c014836081a700c4119813f044206bc0b6407f992a001464e8757175a3244465894918ba1b1c28c87ff15ba30ac2bf81e301a6182c321819f0f321e343ca800300fe122c0b48a43020636920f9c039139e28020f8cec915a605045bc841a837306e44948d2a83df3244558893883a732543ab82ad0f7632440e98c94834332542b688cb1921067664a88cb11b234020c3c1a1033a061c465812883d732742a3868283cf08cc09f875d1b0e23aa0f0ca8d07b1076e64a88cb135d075e2f2860f0b45074e4658554839b331c23c41cb8dc634dc64841979cbe39745cd8197005d07264f08d44838332544658aa28373392c17688a9192105667258c911a7221a40ac41b593c21d1a0d8ca9500b906a64b289b2833f31743c6879509e1051e0a3880f16ad06667f280a10331066e62e85e881fb03f456e8ca1088a109c31f418b83161bb20bfc17f0dd9029664b80a50b1903f63c685ff1b110266352809901f906660b8868c80c315ac0308ffb033e18a20cacadd0c9105e6325864c801f266423a800e80c33f94030400f82f205f40074193992a331c61541918492230c463404b8f1a012c180418d98ba2e645f68648824f31740938b2882531eec156874b10b904961b78274824304a40928120831713e428a803482ff0424583878482fb434410d417ba1b234ba0bcd0d9073d05ce86c87ac82e31a543f341638e7a1faa0afcd4d205905761fe8c8e825b17ec09640698a4201a2011c023192105663cb8140829331640a440b98bda02e20aac1b91aad054e55b8178815b2e2405641238786048a0a6c279099d05265d88610825b119c096413b875609f2077c0ef04f904d633084a50e19006e60487ff003504c6153843b106904b61648b10823314c42ee4115928226e45cf892e80a32dac014404d80a20132087c7fb14310436290845314c103fe17080ff0d7d041e81b856f0311016602c8c9c81ff022c3eb40cd95a2033207ec56f04a903de0c689750429031662e80c481eb0bdc0e140f398ba296461586ab15ba1e34245808681e30c5c01740eb91261f5421640e5993a42e429387f700b1035e3c6862681a732543ff8c9d1856030c69940cd98ba1872064c7ff180e1fec5ab40c5929213b45aa8a368187136464e40bd8c8e0d1c1fc40b9882608d429740b7992a1acc4318722816740dc2b789c0814b04e4059409b90121e5450c40998ade2d3a047c63919290136026816c80f701ec64a407f8fe2157a03dc8170ea101a65c68cc880cf1e445bf8ba103b50186137902a802b327464a857f00c2055400a4061992a26342bf830080b3429c2938230809f309c3934049970a1332021c2f11921005664e8915193a0fdc64e8bb9002900d627c827a805f0704155402d93ea1cfa00ec9ed0189006e616806080232b2c189400d8dda2b0a002c01b005e001456e84ee800b00b40068011000a325c11981311a4a2a6464c4011805a00bc64d894918ba001464b801b048a08cc098803515ba2eac64881f50022020403983c3087a1b8c11581b9003a310c4fa8305132e02642e885bd039a107c2148c75014a03240b64011805a00bc00d800d193600d40958c911562252462e81f5164a2eac56e8005192e08cc09880110dc6294461f879b13ea026434e8bfb132a10cc5208297050e072467885ad0b5e10e421f80bd1af90046006802d005e326c4a48c5d003600d40958c9103ea2c945d58add000a325c122823302622a642b8822b0022310c4fa80990d3a2fec4ca8433052e2cc40e48059164e10e42d685af087e0cac19681d3032100460028c97003608cc0988245045606e40068a99193600d4095895115ba00bc62e87210086004435086488087001464b801b037200b464d894918ba00d464881f5164a2eac56e823302620d645298a550132305201ac02f09de006a017cc5d000a325c1198131001a010c56e802f13c200d4692402f805e317402486e3087a3242024cc9b001a010c095802f0786006c0408005192e2eac56e895318ba091411981310ae208ac02781b9009200ac0b686490442144c01f8c910cf228b400e849f019a310c075891a8093001464b801b046604c4122822b03722a6464d8043005e0f0c0408add12a63174498835905020e4c0f8891b19ba1d14648403594a22a62017c005192e006c006802d008604ac64d89510ade408c81b8c5d164a2eac56e89531fca417c119813103363d1c27c868d005e42dc02480ab0dc629446488e4b03621e6c62189f713ea2ac404d80991c7604ec75b869d17f626541bf861908662904367852d0b623c0c05e80b707fe258413c864902c6397478d8d630fbe273c23084a9074a0d541b285630bde250c85386f70c8e1f9c16787ef01423f6c5e38a5f0b3a3f3c1a6824f207e26640478034809300bc85b868d001a00b427c8005192e006c021812b193625448118c5d164a2b747f2905f048a08cc0988f47153215c41158f0303720bec0278eb70d3a2fec4ca837f0c3210cc786896104f2358c3ef8563009200ac0b686490a2605f401f404999360a1c811812b17562b744a982a306b20a4c1c985b103e20ffc1d98f1b0396) (q (ReplayFast.packedGroup 6 0x317403b894919222d0c55681370e6a1b6c17b861712d619dc5d9814b16c5024e5b7829880ef003c4f68c5d012608cc09f8c9116861b8c25d82590bea17ac4a48735148601dc03cc9ed0e6a2d0c36d84490196012c4b5855a80ef2a4c5458c9d0a8e19dc290845316861b6c37189ed02a22ecc0658da3010e175460d8b6f05321d8403b807901ba036c5ac812119520f3458c82bb062218fc2188522812732543ff800f185a02dc64e89ed18ba32445a18aad026e1b8c36d80f50bf602040f3851c810732f464840818bf60434342875c801f003c64840219d9207c405e400f8102008462e800512922b740ca809b001e008456e8c5d12921b1c3058951010608cc159878d10161d4c13182db1401020e01086c7001e25440498c5d1292122c39a81f5010617a204dc3d1089219dc55881f5122a26e44db8cd7170e25c42d580fc81072eb44a4808281270abc0f985aa810719dc5588cb5122a06a2040c00f07de0654010c021129231746488bb30c922ac40fa8ae915d616ec262897f1471017e0268cc2804332440028c5d001e327404083ef027e3b240c5868d1fca00843fa8f1b1292174c85c856f206e3f3c82f832f07a211240e4815101aa26ec4de90231d6e38ec59c837f0cda1f243ef88e708a614843ec8197010605544a481f5156205441198bb317062b4406f8d1519ae1e544fa8c611486368c02f802e8107429c3f78f0311c61cb42a5810717ea26640728adb207e15ac4d48e4b01ed0206037800e804325240078c5d000a008464888cb1766282433b81f50c922ba450d8c57109a008a03fc233193a2dbc0818aed010621ba02fc5d312a2020403983c314ae030202cc64905ba0632010c00500422ecc02c87910c3d01660028021001e32742e98c5d1766252464888cb07a2282406a80410976141c28684d103b2075419b404199222ac45d986e318c21e54021402180de003e64a87ff001e32545d98c5d0042252464888cb0892243c31788a5156219dc262864909ea2f6c39a4021801e00144a48021006b32546488035131a2ac43fe8d88806b2ecc64a8c911196215c33b814f121e2972010c005001e2ecc64a80210f22187a010c00f0d1a3f947e780051d92325434b8f1900163d1c54b87df193a1ffc85c89490ade40dc62e905f1922392c1978449021205fc71d89bd0286358c428817100422e0c64a800f000a252464884490c5e232c4878ab11766282433b8c5d114a2b44603840319ae08cc3ca800113ea00b463084170e6a290c0158a9314ae03442b480750e2624ec3f94021a14e149c22987ef039205443fb90231d6e152c55c896d020e065c0dc8bf50cfe26644d4856b207e2b6c02c89910042433c7818257060d003e020800f0f0600140208791192a22f43fc81e318ba01043c8800f1012325401287f91292114c5bd8add185612543058643190602141198d6f027e2ae46d184330de632443e28c0e801f01040028fcf18ba3274153805f00fe429c64e852700ce42e47648c950d2e3c640058e3b031600d40a187c90ff222f43c889490ade40dc82f8c911c96216437084af05221b740e48eb7114213a4811896d10fe23640dc81e50e5a1c9439186fb0236239c3f7800f03ca13a464e83570b8a28fc27383c4801f003c5fa810701da111c781841a80ff1e444a48ce880bf01040128c95000a317402f8041192a1fe43c8894918ba0df403f8c95000a20cc02088bd0f2216fc648407f8c6600b456886e5194610bc27480b11921017e02f8c9d004a01fc07f89e11075017e6488c9d08a6151c15387f9117a1e444a488590dc212bc14886dd03921e4c11e85211572368c219805f086625240e486e1193a0d0456b8a7f187e2a54520852d132e16c467b8071053217cc01784b3053a0c2c5e6405f8136175443f80c5023e01cc3c884af047a1fe45748aeb00be310c4b48a43105e05740a2860880bf1b841db899700be2a543b480930fa5047e14e8ca30cf903162ea8c9d08a61fe44ff8d41023607745ae811f05ed026e2198c9d054e0a641d881b10189024e01c85aa8107182c2ef407f8a8e117c22983570b8a0be42fd80930532020c43640419e8e252464a8c5d192201fc02087fb019a1ffc56881c9180e23d404d80ff005a2d5c0a38a1b14720abc3bd803902b607ac247849b094d056e09f823309fa11a42358c0d094e059c2f7807102b62a5455884ec81371fec04d40419f9e00147648c950d2e3c640058a971c9605fc08481431ac61bec64889490ade40dc62e905f214e149c0e4902311ce1fbc02080d3217205a40028c5d192201040698c951d92392c0bf81090286358c34b8f191f9e05cc62e815082e738ec7648e4b1d6e2b4c85c90a720be15bc0058a970df640dc64889490392408c47387ef021206e433f80ed020e2fd44cc80e515b640fc0bc86471e0607c20b4c00f17ea041c076867f1e06238a0a8c77b129207d45ba40d3992a1ffc5d68add185607042bf8a63010e067c41489f50c1e18f2020d0a720be15bc7e780051d92325434b8f1900162a5c725817f0212050c6b186fb206e32444a48c5d0392408c47387ef0a4e054422a85c506ae32543ff82a7119625243ab86c715ba0bac2bf860b010a28fc2ee856507820ef4219843f00063194069804113ea23b20a8d0b90fee03fc71d81511d6e2b4c0dc867f01da) (ReplayFast.packedGroup 6 0x3ac0d987e4804302cc010803680b7326c810861b043e06640c4839b171e2e1c3468fe50ec612e44d4856b207e095401b802195ba109a008cf47000a3b247258109001a358c7f28c95001e02bc25d804318d625045d984f31d6e2b4c78d8f0311c605dc0508349029a19dc3cc852b170e2dfc024868d037e164c11688e1156a054c497826909ea26dc3b1896713521cec02d824d00b2169c61b81fd0e3238ec01087cf02b20814811806100222d3c01b81630c6d016e31f8a290415010e02180051766003c05788af12a6031a021c00f015e001445782330da6092402d8005001e02bc64a88af1766010c4a984bb04661b4c64882490b7e19dc1268ab112a21d145c08c2904d2000462e806280b7326c604805a80c7305c5b88c9d15d60cea02dcc9b19222ac44f0801c8087010c648405992822ecc12688c48087003c05788af192a064402180050b2632745d98677001e02bc4578191049a2ad445b86b1056a25044968049046612ec6358d910a56140c36484f50e160ca466184150ed2004c0ab8ce080872ad40028bb3128235bc021401d8cee2ecc4a9801d199901265688bb311d212ec3124047816614dc01b404180d62bfa00fcbb31922282400f4037a172327485385271332088a01acc2d0ffe1aec0c34033993630243ff8863140e081c5078722804b26f4017401f9922234406d867714ee128a00ecc910cee07bc5328908802f324433b88cb0ffe218c38c81fd0d5e236436b8c2701b9004664d90230ad60262007c011001e02fc64d400f8022005c3c1800f084a004400e8025003e005c363401f846600dc292813f012a02a200ec017000a2eb4008879112a6031a00bc011002e369c6484017801e326c2128011002e00dc1198c9d003e00742b0401f99ea14c40128c33079e11dc3e384ff04f9007600780170592327409f85251936004401287910466318c20482210bea007c5688bb30805005e00280110f222ecc4a980c68023254c0088c9100b10046008800f0a6200dc119803315ba007464d84250b520a2425586c7006a003c00e80330d8e005c5418c90806b0d5c37a864907ae117426a80ef0c1900460248033032a00d40198add003a317400785fb027e04b465780110082003c00e85fb006a12ec05380ab008d004664a87ff002230ac08780c3193606843ca82c5012d012601980d715ba007462e898f037e203c60c80490c2e2e0a024c5fb0eba32443718c40808300cc5d68add18ba254c0244035800a00cc06b8add003a31744a9823300b619242fd813f006a06f425d82290492010202dc033188a3242025c707063100ce648804b003a003c019801713c2329202cc9e11949005e00b8c9a806700cc2b0404b803a00cc648895318ba07d402c8c5d009603f2019cc9d003a003c0968c5d006602f44f08c0912a6327400e84670bf6003c28f8233006e04fc25d875d13f616340e38589038a161428b85390a8a016c00e8c5d017a17ec3ae81c7001e07141eb89fb049212ec64a813f169200dc4a9800517661df4056809b0cf202c459e405b95aa183404a80270106027c1478289050a125c1f885950efe011454a83e508420aac24c806307a500ce64e800f006e326c212801d1766324401982d701e900ce23385fb19220f4406a80df10d90076648801d00b600cc4f08c5d08961924574819a8067016c019800f193610941198037019a01cc5768add058a327408c807900b6317423f407999ea17bc61983cf018101ce02d801d0c91016e02d89e11949016e007851f0066326c212845f00e60014019800f193610943bd8c5d00b600cc03786c680b7325406987ff1196327422982a700b62bac5ae82f70916206403a8677075a12f44b48cac80e733d456a8233006e04fc2f781030151016e07c87ff084a2d5c62380c9075a01cc238403398ba003c5d9895303ea2e3c03c8c5d12a60724007803319362ecc66a8cf5046600dc09f80f50a26016a03cc4c512e500ce62e8150803b3244007808d003a326c2cc8c9118ba072200ec9ed18ba00cc64a87ff142200746488c950ffe032c46586311056023a019c00f00f200cc648808d929231745568ad7129227b462e8a4901960232019c00f084a08cc01b80ff0a620a240958c9d13da0b242a38221021a114c09f80330bea02740498c070baa2a7207fcc5d1922045c5a140fd98ba2ecc4a981f501962dc203ccc9112a6317403c40f780ea057206dc7b9192102a60b382c90506034200fc037084a027413e801f00e602a406d80d8813b0a2413e83ab020605bc0d2809d095a0cd207ac27d127e26f45c7405b859e00dc1eb805b1b05039640082a481bf0dbc13f881a81bb307438340bf9b4e3242041c45d0bf6071c32980830a2d012e0258953017d031633b8bb31196061443d87bb0d5e1c641bb40178a6200dc1198cf50b520a242128357002e1bd45b5847702da2bf407740c188ee04ea05ec953039502de0f08c9a81630b3c092409b8fc21f443ee87af0f521cc443188650b8221ea04bcc950bf60014119813f03a62474387408384fe009a03bc0970de1003e0078c9b13c23294648400f801e01dc4f68c5d1ade2aa435c4077801e01dc0958077001e27b462e80830d56252456e878d0c2e324465b873512ee08fa041c00f18ba17ec04184bb0dc62d0c6484083801e020c03bc00f13da))) (q (q (ReplayFast.packedGroup 6 0x135a004c40f0b4a327400b87ed0b061684653869b035e0022010cc910bca049a00bc40f0b4a06f40578c9d0b8e11542c187090d36024c26d807d053e1002005c0af037a22bc4f68c5d155a1a6435586df0db6327417b85c70fda11543548bc1012601f42bd813308010006648800b002e000464a87ff000a232c1a786b512ba1e543388bb30499005e0058001192a003c0068c9b0a6e03cc64e82a7192232543ff88cb006a15b41a785d503bd0006648800f001a010400080bb0f22317c3558c9d02aa005c461879118be1aac64e8807193630244f089490dc20a440c78067063e367c5f287b7051a228465582770df21adc351828f1b420abc6aa4017801e00340208c9b0002317c4038c0913da1ab4502844b145e2894574844d109220da000c00f001a010464d8c91002e364405782330ae204e43cc84bb18ba278422586ab193a04c40008ace802f003c00689ed0082005664d8c5d002e112c07d400b92920054010800b008e32444f08c9b001e003462f80050f2202e464a88bd0ffe29cc448889b13ee27d453481e3054e10ec11980af00920acc09c8101091628e433880390ed205b40b280e9014614a453a85cf1ad50126006800f15fe0b6416f8415192a00143c887ff117a078c1538c5f046602bc49983cb00e200e401686091a3620b4411829d03be087201bc4e1006e32a2023c00b1886003c0068021002a32540578c5d13c229a44fa89f714e6326c180841515fe14dc35582df05b232744cb80471922002c010800f13c2326c20a800d13ee01c40578537046600b43244047926621bc5b58c290566022c2458c91006e327415384e1046602bc6c380b9082a28e43388039034e1b2c4468769010a17cc0738a75023a1272005c015192a1ffc002800b0f2222f40f1800d001e2aac0338c910f2231743ff82910dc212bc3db88a109d221fc332400b98ba005464a87ff0016326c0da8d25176e112c64e8c91001a0a9c2ea8ae919362a34604800f0876325411980af0bca28e450d82f70072196c0d1804307d20d9c1b580f701a22dac37c826d18fa08940b585e08087326c5468c09192a00cc50788f90559002e648800d0042001400a8c95001e14dc0798c9d054e31741b98aff05b20b7c1a984151e8e10ec3ff86971e3208cc0578ec900160034010800f0a6e105411980af056201c40168648801730a4499886f01163c0c1a48abd1ac6392c0058d25176e179450783870059002e00780af001a0b1c7e780051d92002c54b86fb0ade40dc81188e7193a0a9c27080b9214e2bfc08488e30cfe03b4083839b008e05e432380430baa25a42e7887f180630040898e3b0281010e19184d0806f327429f84df093900b65748aeb02ba28e2010c015001e00344f68c950ffe28440e18ae915d604ac64e8aab1922007e64a814918ba300c3ff88cb1436023c3db81e510562e845bf86310989005600a8c9b13c200b400f80151936317c0068987193a055464d8c5f18162ba44c3806f0896197c40387911812003c033802119221b9c15782910d320aa43db8da1051a22843518cab04ee1be2016c01519362784007801f18d604e46c88799015e12ec00a800d00430c7421d8c9b1812317403586ab193a0a9c2e9813100ca0ee422b88f9140e1f640fb8b14803f005464d8c5d13da112c00b80fb1921005e64d8a8d181224d457488f3025e287c3a14015801a0104007400d92a6001400687911766031a006c00f002a32540028017001a1e5400f8020801b005c0028015192219dc64a88cb0ffe00345d9895312b2236466640219922232c4878a4c803b16440524017800a00546488c951196003400789531562005c48780570601005e64886771766269c4d58269192a232c3ff88f7030a21ec13987bb03fa086400b88d90d5e1b5c6248c0317ba096c1458b7c802b003c057800d037a254c0028c91032222bc25d8c5d176631ac2888b7107ba2f5400e400d801a00144a087911766031a008ca6914e619d4245400d801a00443ca80150042326a00ac00d00221e540108005176600344a08c911412004400780af04661e642b888cb0ffe2ac45c0862f011e0d4c20a8015132e004a010cc9111961ffc487895c80271e543be8c9111961ffc62e890f06020bdc0168c470c9201a42298da31ad100460028c91001a232c00780111936302400e4011801a3244002898d193a232c2df811b11ee19dc4a087ff176608cc00780af082a2ac45c0874510f626d44de80d5056a07f400880c5006200ac009802f0be621bc2e183510baa074446c401d9922326c4f08ab100390046648867711962ecc43d81fd018a1da2006c005001a1e445d98953018d00366488005176619dc0078c9518d61e64006824d0b7e010c00880af097606ec5b5894100022ac43a28b8104d23174031400d801e32540218011206e001472581091d9202bc25d8c6b12822ecc2798eb715a63d1c78d8f0311c605dc1a4800d029a358c3cc852b170e2dfc02490a7037e22ec469805b000a234c45d8011206e3d1c7648e4b021200346b18fe5192a003c05784bb008606ec6358b6b12822ecc2798eb715a63c6c78188e302ee02841a4814d0f3214ac5c38049214e1a340df80b9156215bc3a2892d170233140cc826912e61d8c25c8b3913520af439d8107073600840af8bc70c8e34e476d8edd035a) (ReplayFast.packedGroup 6 0x265c0088c95001608cc64e82a70bee17b453384db144e226414c84df16b20b9c587886700620024003400b8016004c5e0800f19360d4c20a80010bfa317430180051292265c64e835d001a02bc57684c30d4e14443ca878d011232544a8840100fe15ec00e400b9922004c0078c9b06a6105400085fd0c0600144cb800b003f32741ae82a7015e174c4a884010fb215ec5b5801d807e00a407840138026324200bc2a302022b1c6774013801e00042fe8c5d0c0600144a4800d002e2bb430580130015005e0078c9b06a610540008005132e08cc64e85f70bda02bc0088c95185a1b4408d849d16b2330c2f94013993632741ae841504660a9c05785d312a21004088857b16d6177c01480b4802332741ae80af0ba605544a88401012624cc028400d801e00043018560801727b44a48c9500f61ffc0e18a1715d2007a004c20902d9001600280090f2a1e342454009801e00043018c5d176600144a086a90a562bac00840059922003400780010012180c62e80051766282400580171935002e0028bb300122824006800f0002180c62e8017001e00145d98009141200043018c5d1282002c00986a68017003c0008603000a002c0188c5d1766142c1a98415132e002450487ff193a004c2f988cb08822fbc2ee8d6909422afc2d88853020a01d41c140138f32003c00085fd001a0d4c20a8997001208cc64e80af0025002e00780010c0631745d98353082a265c00487ff0ac208cc4a085f70bda002c576851103d22ddc0b68a5515fa05941558487161e0e62005c00f000217f40028bb3001a0d4c20a8997001228241198c9d015e002c3cc80128017002400288cb0cee2ecc126800b0ffe0674002800f0002180c62e8bb30d522ba400488cb17de28244258a1b0045002e002800f000217f45d9800d06a610544cb8009141208cc64e80af00161e64009400b92a2003c00086030ac2327462e8bb30a1605541a98415132e250422085dd080a002a006c00f000217f400487ff18ba2f4c1058c0319222ecc0278677045a00d408a890d00962e92004cc91001a000462e800f0bfa00242258603002f2b3c5748648801b003c00085fd0012302462e8941186a00343ca8ca117ee28c43a08c90801b00240078001128200143018bb30a5632445c38b7f181225045d9867702a62ad4497840d09ea26dc4b388d7036e016412988bb0269002600780010bfa180c2b08c9d18ba32540aa8233015e326c20a80170f32174c1a98951132e324400e8021001e02bc0008c5d0bfa180c2b08233192a326c00b8799082a0d4c4cb8c9d192200742e9878d001a31745d98941171a2ddc2628ae9101e002450d8b2b019d003657e800c804300c4015886f05461f1c15083f30fb210b200ecc9d0ba625045d98677045a24bc06a8a31137a021c57687d900be00ba00bc00f1936105464a80010c0631745d9850b1282327435384410bba174c1a989971922005c33b800f0002180c62e8bb30a1625043538c9d0882177400e892f0062009200ec00f0002180c62e8bb30a1625043538561193a11042ee852b170e2dfc20a82330bee17b40578677045a054c55a892f01aa28c45108a33019e03444db89bd081a01d45ac802f06a2368c44681810dae1b240db88bb04b9005e0068031005e0aac4de829b123210b2006c00f193a325464d80010c062ecc20a8353132e32444a8856102aa2504202800b84662ac43e38b8116d626f40b68b3d008a00ba004c3d101aa05d2001c00f000217f462e8bb68003000464d89e10002326c0018c6719221b8455886988003000c006800f00022bfc3e64001801a32740078001001223941ce4009801e2bfc0064003800200240de8c95001e00344728aff1936146400780af001a00041b4800911ca102c20e8aff193606f450689490876327404082a70b8a002c51383af010a005c455801d0f2a1e341748211193a171415383af010a0be422a81bf0b0a008400185f309620d6c1478032803b32440048001000a32742e2800f06d2003421d82a700160ebc04280171156289c17c8455015e2394205841d15fe06f464a81bf003a0082019cc9b037e16144f080cd181200840f68003171a01b2010cc9b192a27846048033008623e4094401d800619ac2f98bb31ac9005e0008009037a32544658c9080170034000800f001206f464a88e515fe326c01040098002003c0048c95002e326c002800d129202bc457875d04661b4c124800b003a32746158757175a00e400780af04661b4c12488af0012003400089490eba002c00b801d193a064c648403988f2075c648401d993632541b4843b054e11542e282f91812289c1d789e1140e23e4042834f055a000c2f98bb315f6256454440178012325400780af04661b4c1248005115e00041ce8c9d175a2b746158757039a3242004c00f015e08cc3698d81027a1d744578001001a22b41238369015e01ac62e840b0d560022005c005001e02bc00088af04661b4c124800b002e326c64a8020802f32541ce87ff03c5002e00780af1b0204f43ae800106d200340208c9b1922005c60480b70006002a00bc00f015e0004119801d001a06f46c884bb00821b4c4568c91048e003c0578001037a22bc604800d04663174546800b15c21aac01886df0db632740fc82f708aa060c49a86a9158203545e089050b06)) (q (ReplayFast.packedGroup 5 0x2b743018649001e00042fe800315ba180c62e89c313e227cc4a08b64800700240078c91000217f40038003000900260078001000e180c668400593b60052001c007001a08cc0078005193a0a9c00085fd0bee17b43018c5d015e10544a4835d000600c40058bc100262bb40048c95004e006c1c0838b1846036426580e101c600da005c00d0006001464e800f00023174301894906ba002c5768bb30025002e00180310032003c00085fd082a001421d8353000e30241198c9d054e17dc2f680af002232543ff800b193a175450784db070e2d6406c400b93c2247a001cc910006003c0008c5d0c0600141a9894906e6001c64e801d15da130c305800b002e289a00ec0031782003c00085fd18ba180c20a800512920dcc0038c09001a08cc64e80af0012325401387ff003633dc1c08c39184625a44f484c5171a01746b44009993a0eec00f40039922003c0008c5d0c06001421d835312920dcc0038c09193a0a9c0018aed0c16002c0048c9d054e174c088820e801332543ff85e3002e283a001c00f000217f462e8415000a001c1198c9d015e002464a801b0006308402e8c388007003c0028009192a1ffc64e82a7000e17cc26d85d50005005e1c28381098210ca005c005193a003c00085fd18ba0d7400389db17ae112c0438c951462254420088db055e0392004cc9d0ba60eec04940079922001c0058005193632740078001082a0d7400682330bee17b40048031003a04e409e83ca8013001464e80070a7e2f04005800f19360d4c20a800118ba10ec4a48997001a08cc15385f70bda17cc0048aed0986131c288860b144e09c42198123020601da004c00f000217f462e860319361054002843b06a625241b98997193a17cc0038bc106ba003411982a7003e32543ff8017001e00140068c9b00023174301841506a625241b98997000e007c64a87ff193a2f041ae8233015e040c2ee8b8d098a14ac15886b50f3200244c985d50e46219c37881610cf6206200bcaf5157e10cc01785b100e2283c18b830d123e2dac01f801713ee154a00ec43b009a05b458781ab00aa308c22885b90d35004e0188415046602bc30586a90f320134563803b01b2040403881ce801302440858d7502d9001e0038aed0011001e648800f000a326c000843b193a0a9c11980af000e1014018805300261da2003c00f000a326c0008c5d0c0610541a9894906e6265c0088c9511961ffc00385d5193a0a9c005835d046602bc2f9849d0236076c544808518720efc21987650bba182c17b82af054601c40164013807a0cc2004c00b001e00043018648800f003c002800d1936000420a843b06a6) (ReplayFast.packedGroup 0 0x1926323c00083a11921000600780010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000800a000000080001000000000000020008000000010200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000800a000000080001000000000000020008000000010200040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000800a000000080001000000000000020008000000010200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 87, 101, 156, 175, 205, 207, 219, 235, 243] 0x808000800a000000080001000000000000020008000000010200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d234464889)) (.fork (leaf 0xc21642b819) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x15a29416825)) (.fork (leaf 0x110197) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd159b244)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee19c31827) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xb155b2b4)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1962ac45883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x129822)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233c48851)) (.fork (leaf 0xe619c32863) (leaf 0x134838))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xf61cc35863)) (.fork (leaf 0x1422744a81d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63cc718b3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12689c)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x11e88c)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x11620c05803)) (.fork (leaf 0x1a22c448889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf7de825a)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de37c6788f)) (.fork (leaf 0xba1542681d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xba15426845)) (.fork (leaf 0x1762744d88b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfa1d432855) (leaf 0x1418d2))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd85a9248)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235464859)) (.fork (leaf 0x1d21a432849) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xb956b236)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x87)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12b8a6)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e636c69893)) (.fork (leaf 0xea19431845) (leaf 0x114621440))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x17e2dc578a7)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x18622c41803) (leaf 0x14585a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe35bf37c)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xde1ac3382f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x120890)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xba1540e815)) (.fork (leaf 0x1aa2744a815) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xfe5f525e)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 2 5 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be3446788f)) (.fork (leaf 0xc21642a819) (leaf 0x106605262))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1622bc1882f)) (.fork (leaf 0x1b22844c889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfa1d439835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd4da2246)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c23646b899)) (.fork (leaf 0xd219c32829) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xb5563234)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x10f18d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12a8a4)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b635469853)) (.fork (leaf 0xe619431823) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de33c5788f)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1448d8))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xe0dba24c)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11f88e)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13a2644a893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfb5ef3dc)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 13 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xbe15c2781f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0xde1ac2784b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023c4748b1)) (.fork (leaf 0xee1cc33857) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdbdb035e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61bc3582b) (leaf 0x126645274))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11d80a)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7506a)) (.fork (leaf 0x14224447889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf3de0258)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ea35462855)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee39c6b8c7)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19226444809) (leaf 0x1468dc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe65c5250)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021c434851) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xcd593242)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x130830)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21642b819) (leaf 0x1318b2))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1b22644b889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf21d439865) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xd2d9e33a)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x138840))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb355f2bc)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15a2744888d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea5cd252)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd619431843) (leaf 0x110619430))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023fc4087f)) (leaf 0x3705e0a013a2504601c))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e638c69873)) (.fork (leaf 0x1f61ec3983b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdfdb824c)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3746d89d)) (.fork (leaf 0xda1ac3284d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc3d802fe)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x12222408809)) (.fork (leaf 0x13625c49883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12e82c)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xc217c2b84f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xde19c27847)) (.fork (leaf 0x17627c4d893) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ea1d432835) (leaf 0x13f677282))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12581a)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63746d8cb)) (.fork (leaf 0xf61bc3686b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbc5712e0)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x5702e)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf1ddc256)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3646a895)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x115623444))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1722dc5a8b3)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x13224444809) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe45c1380)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023846e8d9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xcb58f240)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xbe15c0f817)) (.fork (leaf 0x13e2644b893) (leaf 0x150870))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xff5f73ec)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de33c6588f)) (.fork (leaf 0xc21742a84d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xee1cc1b833)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0xea1cc2a835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd65a5348)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21c434865) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11b806)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19e27c4888f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee5d5254)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b635c69893)) (.fork (leaf 0xe61ac31823) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ee35c5b897)) (leaf 0x1be2844f897))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2022043c871) (leaf 0x14968b288))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe25bd24e)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21bc3584f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc758730c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xfcdf225c)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c234467891)) (.fork (leaf 0x1021842f851) (leaf 0x10de14266))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x20238440861)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f63d479873)) (.fork (leaf 0x106a0b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdcdb2362)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x128649276))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc05792f0)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2402803004003004)) (.fork (leaf 0x16224446889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf5de4258)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ce1bc34867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be36c6b8d3)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13623c45883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe75c7250)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239c638a7)) (.fork (leaf 0x1e61cc31833) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xcf597242)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1422741081d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1025fd3f8)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 8 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21642b849) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xde19c17827)) (.fork (leaf 0x1422644b889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xd1d9c336)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be35c63857)) (.fork (leaf 0x1ce19c31827) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xb255d2b8)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15a2744688b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe95cb252)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1101d1)) (.fork (leaf 0xce19431823) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023e440879)) (leaf 0x1ba2744a81d))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f63cc698b3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x145683504))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdf5b724c)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b43584d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc357f23c)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x14620c11803)) (.fork (leaf 0x12e25449883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xea15422815) (leaf 0xf8dea25a)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1742a81d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xea1942a845)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de39c678af)) (.fork (leaf 0xea1942a835) (leaf 0x13e675282))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd95ab248)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646a859)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x13a844))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xba56d236)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x4f01e)) (.fork (leaf 0x15e27c4780f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xf0dda256)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1b434865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee39c5b8a7)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x18624c41803) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe3dc037e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xca58d240)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xea1541a815)) (.fork (leaf 0x10f195) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xfedf63ea)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 2 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 22 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19e32c6388f)) (.fork (leaf 0x1b21642a849) (leaf 0x106e06262))) (.fork (.fork (leaf 0x760d419813) (leaf 0x7a0ec1a833)) (.fork (leaf 0x13e2744d893) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239c64869)) (.fork (leaf 0xea1cc32835) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd5da4246)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c64859)) (.fork (leaf 0xe21a432849) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb6565234)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x15e2444788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc214427849) (leaf 0xed5d3254)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b635c698c3)) (.fork (leaf 0xd619c31843) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x17e2dc4f897)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2022043f871) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12781e)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1b43284d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc6d8623e)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2744a893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 21 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe17c2b81f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xb215c2a853)) (.fork (leaf 0x1b627c4d81b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3d479873)) (.fork (leaf 0xfe1dc2b837) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdc5b1360)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13b846))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xbf57723a)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2102202402803004)) (.fork (leaf 0x1a224447889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xae15429813) (leaf 0xf4de2258)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1bc34867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ba36c6a8d3)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x11e23445883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xe6dc6250)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d239c71867)) (.fork (leaf 0x1e61d439863) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xce595242)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e27c4b893) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x101dfc260)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233c6588f)) (.fork (leaf 0x1b21642b819) (leaf 0x105e04262))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1722644a889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d439865) (leaf 0x1408d0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x123896)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21a433865) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb4561234)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xeb5cf252)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1c61ac32863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x17e2bc4f88f)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x146685508))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xe05b924c)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1da1b435865) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc4d82302)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x15222414809)) (.fork (leaf 0x16626c49883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfadee25c)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 21 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xc217c2781f) (leaf 0x133836))) (.fork (.fork (leaf 0x720d419825) (leaf 0xa213c2684b)) (.fork (leaf 0x17627c4d88b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x114a27)) (.fork (leaf 0xf21dc2b837) (leaf 0x142854))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdb5af24a)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xde1ac3184b) (leaf 0x125643484))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbd5732e4)) (leaf 0x3483905a0a814a28842024))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x6704e)) (.fork (leaf 0x11018f) (leaf 0x14b866))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x12c828)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3746a895)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc5b8b3)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19224444809) (leaf 0x14d693524))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1288a0)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021c437869) (leaf 0x13466127c))) (.fork (.fork (leaf 0x10613f) (leaf 0x121812)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xee15c1b817)) (.fork (leaf 0x1ae2644b893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xffdf83ee)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 3 6 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 38 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 22 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be33c6384f)) (.fork (leaf 0xc21742681d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762744d893) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23bc738cf)) (.fork (leaf 0xf21d432835) (leaf 0x13be704de))) (.fork (.fork (leaf 0xae12423843) (leaf 0x124898)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c23646a899)) (.fork (leaf 0xf21a432829) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb8569236)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x85)) (.fork (leaf 0x15e27c4788b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc214426849) (leaf 0xeedd63aa)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0xd219431845) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ba36c4e89b)) (leaf 0x1be2844f88f))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x12622c41803) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe2dbe37a)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1bc35867) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc8589310)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xde13c1780f)) (.fork (leaf 0x1aa2744c895) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12f82e)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 22 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e234467891)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x10e615266))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xda1ac32863)) (.fork (leaf 0x1422744d895) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1021e434839) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdd5b3364)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc157b2f4)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16228448889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12d8aa)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1bc33863) (leaf 0x1378be))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3cc738e3)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19623c45883) (leaf 0x1478de))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe7dc8250)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x122894)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7a0d416825)) (.fork (leaf 0x16e27c4b817) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x102dfe3fa)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d236464889)) (.fork (leaf 0x1b21842c857) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1620c416811) (leaf 0xea1941a825)) (.fork (leaf 0x13225c4a889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd1d9c244)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be3646b857)) (.fork (leaf 0xce18c23827) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xb1d5c2b6)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1298a2)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xce19431843) (leaf 0x1348b8))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023c440871)) (leaf 0x1ba2844e88d))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63cc71873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x145683286))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdedb624c)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21b435865) (leaf 0x13c848))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc2d7e23c)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x12620c09803)) (.fork (leaf 0x340580a012223846010) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xf85e925a)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xda19426845)) (.fork (leaf 0x1b62744d88b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfa1d432835) (leaf 0x13de74282))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd8daa248)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f23646a899)) (.fork (leaf 0x1d21a432829) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb9d6c236)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x4e01c)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf05d9256)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba35469855)) (.fork (leaf 0xca18c22825) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1de39c578a7)) (leaf 0x13e25c4781f))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe3dc024e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc9d8c240)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13a2540e815)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xfedf625e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 7 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3446784f)) (.fork (leaf 0xf21642a849) (leaf 0x106605408))) (.fork (.fork (leaf 0x760d419823) (leaf 0x720dc1a833)) (.fork (leaf 0x1b22e44c889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a473869)) (.fork (leaf 0xea1cc32855) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd55a3246)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1d21a433865) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb5d64234)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x110a1f)) (.fork (leaf 0x11318d) (leaf 0x149862))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xecdd2254)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e635469893)) (.fork (leaf 0xe61ac33863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ba3544e895)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2022043f879) (leaf 0x148689288))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe0dba372)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21b43284d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc658523e)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2644a893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfbdf025c)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1be17c2b84f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1a233c2884f)) (.fork (leaf 0x17627c4d81b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023c4688b1)) (.fork (leaf 0xee1cc2b837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdc5b124a)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61ac3184b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11d88a)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x79072)) (.fork (leaf 0x16224447889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xf45e1258)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ea3544a855)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1be36c678cb)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1922a444809) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe65c5388)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021c434831) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xcdd94242)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x151872))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1308b0)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b633c6584b)) (.fork (leaf 0x1b21e42c857) (leaf 0x105603262))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xde1ac1782b)) (.fork (leaf 0x1422644a889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23a4738a9)) (.fork (leaf 0xf21d439855) (leaf 0x140850))) (.fork (.fork (leaf 0xca12422843) (leaf 0x123816)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21a433865) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x11a804)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15a2744680d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeadce252)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b6354698c3)) (.fork (leaf 0xd619431823) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x17a2b44e88d)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e634c59873)) (.fork (leaf 0x1f61ec3583b) (leaf 0x146685286))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdfdb836e)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xda1ac3282d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc4581300)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1322240c809)) (.fork (leaf 0x16625c49883) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12e8ac)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xc217c2b81f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xee19c2b847)) (.fork (leaf 0x1b627c4d893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe3bc678af)) (.fork (leaf 0xf21dc39857) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x12589a)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f63746d89b)) (.fork (leaf 0xf61bc35863) (leaf 0x125643274))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbcd722e2)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x6604c)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf25dd256)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13683c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc5a8b3)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1141f5)) (.fork (leaf 0x15224444809) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x128820)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2023846e8d1)) (.fork (leaf 0xde19c2782f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xcbd9031e)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2644b893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xffdf825e)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be33c6388f)) (.fork (leaf 0xc21742a81d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe60d419823) (leaf 0xf61cc1d833)) (.fork (leaf 0x13e2744d81b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1131ed)) (.fork (leaf 0xf21d432855) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x124818)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21a432849) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xb7d68236)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee5d53a8)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b635c69853)) (.fork (leaf 0xea1a432863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x14227c4e89b)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2022043c861) (leaf 0x14968b514))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe2dbe24e)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3582f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc7d8830e)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2744c895) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xfcdf23e2)) (leaf 0x3883906a0cc19031442044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 21 7 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c234467851)) (.fork (leaf 0x10218428821) (leaf 0x10de14426))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xd219c32863)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1021e43a869) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdd5b324a)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc0d7a2f2)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x640a813024043084)) (.fork (leaf 0x1a224446889) (leaf 0x14c868))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12d82a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce1a433827) (leaf 0x13783e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63cc6d8d3)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15623c45883) (leaf 0x14785e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe75c738c)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x122814)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x14227c1081f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x102dfe260)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 4 6 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b633c658c3)) (.fork (leaf 0x1b21642b849) (leaf 0x131832))) (.fork (.fork (leaf 0x106131) (leaf 0x620bc1682b)) (.fork (leaf 0x1722644b889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd259d338)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1ce1bc33827) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb2d5e2ba)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13a2344580d) (leaf 0x148860))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe9dcc252)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe61ac32863) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023f44087d)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f63cc59873)) (.fork (leaf 0xf61cc3583b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xdf5b736c)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1b435865) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc357f2fc)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x18620c21803)) (.fork (leaf 0x16625449883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf95eb25a)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 23 0 2 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1742681d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbe15c27847)) (.fork (leaf 0x1b62744d81b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ea1d432855) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd9dac248)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b23544c859)) (.fork (leaf 0x105169) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xbbd702de)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x5602c)) (.fork (leaf 0x19e27c4780f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe214426811) (leaf 0xf15db256)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xda1a432825) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1622bc568ab)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x18628c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe45c124e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x2023846f8a1)) (.fork (leaf 0xde1ac2782f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcad8e240)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x114195) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xff5f725e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be33c6588f)) (.fork (leaf 0xf21642a819) (leaf 0x107607262))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17627c4e89b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239c54869)) (.fork (leaf 0x1ea1d439865) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd5da4346)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23646b899)) (.fork (leaf 0xe21a432829) (leaf 0x139842))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb6d66234)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x15e27c4888f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe214427849) (leaf 0xeddd4254)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe61ac31843) (leaf 0x1358ba))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be35c4f897)) (leaf 0x14227c4b88f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2022043e879) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x12789e)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xda1942682d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc758723e)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xda1341680d)) (.fork (leaf 0x1aa2744a893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xfc5f13e0)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 21 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c64851)) (.fork (leaf 0x1be17c2b81f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xee1cc2b853)) (.fork (leaf 0x1b62ec4d893) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63d4798b3)) (.fork (leaf 0xee19c2b837) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdcdb224a)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xbfd782ee)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x610a212422843084)) (.fork (leaf 0x14224446889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf55e3258)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1a433827) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3cc6a8d3)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13623445883) (leaf 0x15069928c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe6dc638a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1e61ec39863) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xced96242)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1025fd260)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 8 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c6384f)) (.fork (leaf 0xc21642a849) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1622b41882d)) (.fork (leaf 0x1722844c889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1d439855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd45a1246)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c6a859)) (.fork (leaf 0xd219c32849) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb4d62234)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12a824)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b635469893)) (.fork (leaf 0xe619431843) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be33c4f88f)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021fc3783f) (leaf 0x144858))) (.fork (.fork (leaf 0xba13425845) (leaf 0xe05b9370)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1b43584d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11f80e)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x19222424809)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfb5ef25c)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 13 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe17c2b84f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023c4748d1)) (.fork (leaf 0xfe1dc39857) (leaf 0x1428d4))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdbdb024a)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be36c6589b)) (.fork (leaf 0xf61bc3584b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbdd742e6)) (leaf 0x1131a5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x6a054)) (.fork (leaf 0x12223c46889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x10c151) (leaf 0x12c8a8)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3746a855)) (.fork (leaf 0x390360680ca18822024) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de39c678c7)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15226444809) (leaf 0x14685c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe5dc4250)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021c437831) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x121892)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e27c4c897) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1005f93f0)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 17 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 15 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1742a84d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x20230440841)) (.fork (leaf 0x1b62744d893) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23bc738af)) (.fork (leaf 0xf21d42a835) (leaf 0x141852))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd7da8248)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21e434865) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb8d6a236)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7)) (.fork (leaf 0x19e27c4788b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12b826)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e636c698c3)) (.fork (leaf 0xd219431825) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be36c4f89b)) (leaf 0x1be2844f81f))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14622c41803) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe35bf24e)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be36c6789f)) (.fork (leaf 0xde1ac3384f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x120810)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14f86e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12f8ae)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 22 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e234467851)) (.fork (leaf 0xd619c32863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xde1ac33863)) (.fork (leaf 0x17a2744d81d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12681c)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x11e80c)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1a228448889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf75e725a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xb0d5a2b2)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x15626c45883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe7dc838e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13766727e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd0d9a244)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xda19416825)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x152874))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1035ff260)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x400e4d280af0862043a800c33f097d3ffe42b88d711613ff64d4870114a21bfa7fdc631131a1e627fcc9a3008603d27fbc9a909d23fd635a86fe9fe726b426f832906f93fc6344868b137d3a9e7538f989fdf044c4d24fed996a32dc7f5c7ef065626b27f4cc971f4e32627f3c1d113513f964d2810f1cd2045278ac08f010939ce4d5835f1ce60d9a7e1cafb15fa3ef62f0809d135d3efe5c08fa517053f365cf86c117413f265c78a0117213f165dd8bbd1f8306540d089a70dae26a27e7cbad1f5a2eba7f0cb6d16d62cfc4fc8b409fb72d540818b569fc73f8c5b38b5516ae3f547f18fd91f962d9c7ed8b15164a2cdc7f18fcb1fae2d9c7ed8b69169a2d3c59f8b4116662c8c7f08b129fab2ca44fb8b2a9fb72d5c5aa8b0b13d62c327f1cfe31fb63f2c5938fd916323f545848fd115f23f3c7e08fc51f923f347df8fbd1c7e38f45444fbd9f7a2a5a7dfcfbf15493f367e68aae9f933f2455e4fc59f8a2b327e0cfc115b93f3e7e78aea9fb73f2c7ec8fd71fa23f4c59d8b3d16522cac5928b15162e2c2c5868b0515e62b947ed8fc71f862b145638ac1156a3c545594fdb95aa2b3c568810b1fb53f8e7e58fd91fae2d445a98b3f16823f7c59b8b25162e3f865818afb13c62bf27efcb41167e2ca44f98b2a9fbb3f745588fa115653f767e18ab49fb719844d24fcb96363eac58e4fd99fae3f545834fd79fae3f647e58fc71f862b5c56c8ad1158a2b1c5608ab51e262aca7eccfd315cd3f5e7e88af49fab3f547e98fcf15d13f567e88af69fa72b7c7d48ae09fa32bb47d18aee9f9f3f047e58ada9f833f147e08aca9f8b3f247e28aba9f933f347e48aac9f9b3f347e78e3d1c762a1a7e7cfbd15293f367df8aa29f973f047e38ac89f833f147e08ab89f8b3f247e28aaa9f933f247e58e3b1c722a127e5cfbd15253f267df8aa09f8f3f047e18ab69f833f147e08aa89f8b3f147e38e391c6e2a0a7e3cfbd15213f167df8a9e9f873f045538fc31f8a38d47198a7e9f8b3ef45464fc39f7e2a6a7e0cfc11f8638dc71a8a809f873ef45474fc1953a3efe4cf8a989f7b266c5454fbb801229240054fb98012291c0054fb7801229140054fb58012290c0054fb3801228e40054fb18012287c0054faf800a273c0034fad800a27340034fab800a272c0034fa9800a27240034fa78002271c0014fa5800227140014fa38002270c0014fa1800227040014f9f934226744dd4f9d933e266c4dc4f9b933a26844db4f999336267c4da4f97932e002a7cac99500153e4e4c0800a9f2325fc0054f8f9266002a7c6c93100153e2e497800a9f1323b40054f8791d6002a7c2c8e900153e0e473800a9f03200c0034f7f9002001a7bec7ff000d3dee3fe80069ef31fec0034f778ff2001a7bac7f7000d3dce3fa80069ee31fcc0034f6f8fe2001a7b6c7d500053dae3e980029ed31f440014f678f9e000a7b2c7cb00153d8e3e4800a9ec31b340034f5f8d96001a7aec6c9000d3d6e36380069eb31b140034f578d86001a7aac6a300053d4e35080029ea31a7c0014f4f8c26001a7a6c611000d3d2e30780069e9318340034f478c16001a7a2c609000d3d0e30380069e8318140034f3f8c06001a79ec5cd00053cee2e580029e7317240014f378b8e000a79ac5c500053cce2e080069e6316fc0034f2f8b7a001a796c5bb000d3cae2dc80069e5316dc0034f278b6a001a792c5b3000d3c8e2d880069e4316bc0034f1f8b02000a78ec57f00053c6e2be80029e3315ec0014f178af2000a78ac57700053c4e2ba80029e23001c2b980049e1f001c2b880049e1b001c2b780049e17001c2b680049e13001c2b580049e0f001c2b480049e0b000c2b380009e07000c2b280009e03000c2b180009dff000c2b080009dfb000c2af80009df7000c2ae80009df300242ad800a9def00242ac800a9deb00242ab800a9de700242aa800a9de300242a9800a9ddf153c0044eed8a7a0022775c53b00113ba627980089dcf13c40044ee589de0022771c4ed00113b8621d80089dbf10e40044edd8672001276dc33700093b6619a80049daf0ccc0024ed586620012769c32f00093b4619680049d9f0c140004ecd86060002765c30100013b2617f80009d8f0bec0044ec585f20022761c2f700113b0617a80089d7f0bcc0044ebd85e2002275dc18700093ae60c280049d6f060c0024eb583020012759c17f00093ac60be80049d5f05ec0024ead82f20012755c17700093aa60ba80049d4f053c0004ea5829a0002751c14b00013a860a480009d3f051c0004e9d828a000274dc14300013a6606280049d2f030c0024e9581820012749c0bf00093a4605e80049d1f02ec0024e8d81720012745c0b700093a2605a80049d0f02cc0024e8581060002741c08100013a0603f80009cff01f40004e7d80f6000273dc079000139e603a80049cef01cc0024e7580e20012739c06f000939c603680049cdf01ac0024e6d80d20012735c067000939a603280049ccf018c0024e65805e0002731c02d0001398601580009cbf00a40004e5d804e000272dc025000139660028023000d395e0028021000d3956002801f000d394e002801d000d3946002801b000d393e0028019000d393600080170005392e00080150005392600080130005391e000801100053916000800f0005390e000800d0005) (ReplayFast.packedGroup 6 0x25544ab885f219547864d481d11d5607528efcf9f23bb3eac7ce51db86460d2418351d98b121baa8ebc6b50df947560998f9ca3a720f44df51d1935a2094417859923923e7c41a89bea39320cc8e451cf8bb61d428e6c9151209472e6dd84991b79472641c8f9ea38f0ea44d54f3393521bec7ab8f331f3d47164d791c314ee21f28e1c875135d3d5e4d491771eae1bea8e0c3ab07423e728dfc9a90f7e1ae48bb51bd9a9e354489088a5135d46ee4d9894d14ee25528dcce871d16092a800c9b109be40028dbc501136546d637389a6a367015c1be51b1934a19bc8c691af8cf63e7a8cfc9ab04c2098c1338f9d073a467c4de51ad841608347cc51ab93560d9c739847308d63b6c75a8f9ca35319444d151a793ca093a8d2c26302b609428d1d0591f3a00f407f51a18a3e099c126519f935613141cf8366a33b0834042519ba2de01744d45199899611242355197891e12447ce519581a2034c7cc519388b2115c7cc5191935a0e0c1c389db220626928c7c9b110160d344d6518d934a19bc7a0866aa317413c1b0518990ee26ba8c3c513088e141a8c2c2651f39460e04c80f4a30324948bb517f8d2226fa8bec8a1114e3e7a8bdc24b13be093a8bcc4cd136145de37b89a8a2eb26c425e8a31096d45ce16f818920fd45c646988dd137d45be02f85a91359437629990dca2db113425b516b82323e7c7d79058a2d3263443086371161459e226912aa2cb1c7c39189bea2c726a44d6910909ce43941be81d11da23aac7ce50a590c242928b0d1410d7e25cc83788faa2bf187c43088b2a1bf37fc70090df12ca26ba8aec77d0ef626fa8adc6ff149a1bf28acc899112a3e7a8abc525079545563f290f51e7f242448789bea27b268c89e90c31e7e3d043245153806626aa8a8c381135943fe47090fea29f2fdc606514d988209a4621514b8da2420a899c6bd226545265278674a28f045c4d2514590fe26ba8a1c929225d42be22390aea2831efc2fa873b219d44fe2e890aaa27b268c7a58f490c9144ee28e824ea273127c4de51378cfa1c6c3e65135935243145029078a26725cc837913191fe29bc48150ff8f8e43fa897c9b1096a28f425c512d912626fa7fbc4e71fed44ae25a89b0a25337a47da8deaa1731e843d490b9224f285c1545125934a0b6c08c50b19e8a42c2891c4470a0944866a783ff1aa1447e6dd8dbd223b245448b8f9ea23704644d251198f7e1f0c7f75117934a279c0895115816217f44d251139a5234ea888cd871f663622883ce0b220d443e22384fca21b1f947cf510b94f64302884c9ad09ce0e0286cd0d91c29441e86c8e12a20b215c45b50eba1d626ba881c8e5086626b2880c6d10d76423287fc989133143f64b7896d137d43e687c8670a1f70aac50a82a6a1f3293433950f78fca3dec87ac8fd14fa2402879c6150b9d43c64d684e7070543be28c820f0a0143b6312898d116d43ae1e78a2507a143a636987ad21cf1c1c37f50e59352139c83c50e38e0e1c2c4df50e19b76124c6de50df9bfe149c70050dd841e141a86dc897137d43667078fb71c21435e35f88faa1ab1efc86750cda19a2692869c73f0e7a3e6a868d06f1299433e4b986bf0ec543363358a5b0cd9432e39d87391f3542ee85d89a2a193268c3d086170c95431e11182a6a18b076c4d450c38eda29b43b250c18c32237c45a50bf8dee299c37c50bd8fd223ea85dc64b14b6192285cc7a9210142de7a68f9ea16b269c3728a670dc542ce2378a2508e142be4d9820f215d42c67c08f9ea0cb41944d750af8a2a140a856d06f200942ae430873b0c3e173a854c85711ae22ea853c73712e61d8a852c85f1f35428e4d690a114520e02850c3851359427e39b89b2a13b3edc29f509b85be0ac284cc447089a40144d9509789fe26ca84ac43f0975424e1a0833d1f31424623584731d6a123c7ce505f868a417a847c9750ec542367d287310d521a92845c963129d42264d182bd011a03e2843c6bd1f35421615e82170559420e4d486bb0ded420610482b0a0ff0ac450d82aaa0fb0ff41fc8f9ca0f71b4482e507983aa26a283bcfbb131224844b78998a0eb26cc4ae896d20e141ce4148a6f105941c64d9895514f62542837c8f111e63e6a836c971136541ae2208506a0d3193c4d150639116418a833c8c3117e26fa832cf7910f6418e4468f9ea0c3194c4d1505f86863e6282ec6bb11e61a9282dc9a90e02298c37d5059823a047c7ce5057877e0ef47cc5055905626b27bcc9af10ee3de443d505387760ee47cc5051908e22da827c38b07223e72826cfa3134a02140458f9d1cda39dc08c504b9c6239027f4cfe9194541267f48ca0a08f3fa464f50459fd23272821cfe919353f3e7e78bb8a0833f3c5db503f9f9e2ed281ecfcf176540ee7e78bb09f9b3f345d550399f9a2ea281bcfcd174d40d67e68ba4a0673f345d14fbf9f7e2e32818cfbf171540be7df8b88a05b3efc5c3502b9f7e2e12814cfe316f9409e7e58b24a04b3f2c59150239f962c82810cfcb163d407e7eb8b029fa33f44579501d9fa22bc27e9cfd315c93f1e7e98ae29fbb2b547ee8fc7158d406e7ee8ac2a03326743ed5017933a1ab280ac99d0bc5404e4d085aaa02326742c7500f933a1632806c99b008d402e4598a73116d40264b185df0ea1401e46588d7116d40164b887ed11f5)) (q (ReplayFast.packedGroup 6 0xc3c2218306a6733ecc44e88eea66f3e8c04783b5010943fe7d2819902d605427ddcfbb21fd452e8a589a8a66b3e8c8795099887e4262855cfa321554cce19f83471ffe26b2998d21105d54cbe15e9080a0bb3e9482e507b9f4a41ea910d22113614cb61f88a2b07e5479e06b8fa301560ed410a91e6a657269473a8e6b02314ca61fa89e907dd4c9e4d1864d14a64182992c8b314be22ea991c2a914120ab2990c9a7036227f40d9531f9366141450d84fea22f445c8a3510191e64402874d0e913514c767d580c6a6371bec4d453198e0226a298bc50313654c5627d89b2a62714144d953119f621f32987c6fd13514c3637f89a8a6170f2c4d753099f4e1f5a7dbcfb713054c1e7d78804a60b20944d64fb99f721532981c0f913454c0632589a2a5ff19244d152fd8c9a268a97dc87d135d4be643c89aea0ef237483b52f78d82267c0b852f59f4e0c1a979d115134217fa978c87b135d4bbe7d485c2a5db3ecc4775073a0e626b2975c82f13594ba641689aca5cf209c4d652e5905226b2971cfa502a14b861e489aea5bf0f344d752dd879e26ba96dc3d3135d4b667d9843ca5af0f444d752d59f5a1b3a969cfa301094b4607989a2a59f03f44d152cd81ea268a965c0f713454b2607d89a2a58f0d7c4d552c59f4200c2961c1d713514b061ae89aaa57f3ebc19d52bd83a626a295dc1b7134d4ae60d889a6a56f3ea403b52b5835a269a959c1b3134d4ac60da89a6a55f12f44d852ad896e26c2955c4bb13614aa625c89b0a54f3e9435252a59f620bf2951c37f13594a861b389aaa53f0d944d5529d86c226aa94dc4bf13614a6637489a6a52f0e1c4d6529586fa26b2949c95113654a464aa89b2a51f3eec4cc528d929a26ca945c95713654a264a989b2a50f253c4d9528582222692941c10f13494a0627e89b2a4ff19c44d2527d9f46173a93dc675134949e633589a4a4eb19cc4d252778cda2692906c66f13493f567dd8550a4b3010c4d5502fa05e49645ba8b7716da2dac7f08fd524b22dd47f08b6b16da2ddc34089a516ae2d6c5a2920d1652036c5954fd5934604944d28b5516b62d149068fd1965218d45955259a4b23f445ab8b551faa3f445aa927724b249d49068b47165a40848f68fc3203a3f1c905901b157e275456052779fa22d5492c89a316822d1493a920c9fab2cfc5a28fd5241949d659480cf165549ce104927185b60aca8accd4f22b23542937c1af134d49b64628625201549ae1a4834b1f3149a64d989730e6e46ea91cc9b1097a12ec4c89238a4cf2fc43868bf2a4cb112c7cc5263822a26927fac9a90e0a3fd27abc9a920b63d5c3848f9ea4c3227445189bea4bf26b41be8381063e497673b8f9ca417482c5694fd19fa22d7a86fd0df1c09496e86f8e02a4b33f445b04fc39f862bfa8f6d1ed161d495e4d5803f1cf20d828cfc26504c626ac7ce8315233e0d9a92ac6f91351494e1268a0304a149460af8ebb049d493e68583931a19493662087791885492e6a7888f1aa149264598f672311491e4d5835f1da60d82922c71904063e7c7d78f9ca48731f49088c7aa483313c6208a1d188548fe44f89bea47b0d8c4d5523b9f4e0ec48ed5239a31e22c291bc4e9124e26b291ac9ab24670d9c4e98362a4633a7474d8fe6a45f0c641e5522da336169c4d2522b89c24882914c8d31161489e0ec89a8a44b25844ae89bea447258c4b389af063211aa910c4bd145e12d290fd067116d487618c852508d5486e18a848f08dd48664d180fd13a603e290bc3190a2611aa90ac19305760aba909c5fb211d484617287c51349483e16182a89fbb08ac1148f98a05317ec3354fdb93521afc8bb4fdf83260aa27e5c16322f53f6620a888f135d3f5e1c189ac9fc7111c264846aa04b3e842c150278d6e1dcc3b34fbf909e212c7cd4fcd934a3fbc4f481189f9f0fec1fb89bc9f9322d453a88b0a41348247e48fcf1f9a40c45ce8fbf204e40947f18fd71fb23f2c5be8b6b16fe2ca47ef8fdb16562ca45b68b6b15f62bf406e863d13453f6e5818b171fb62cac5948b6d16d62c2c58681010caa26927edcb2516262c8c59c8b4d1fb62d8a812d025166640a47f08b48a04f40a47f09027169a2d947f18b7e9f933f145e3520997b62f649048bc91f922f2a904d031173240e48208fd39f8a2f12818d0311fa63f445b29209204e2d3a7e9cb7b1fa22d7c5aa8b5716f22db44fd8b6a9fa348245a58b491fbe48368118b2ea413408c8128b34a047408c904920d1fa23f4c9058fdca41b3f0c5805209a3da2c42905d20b2412269456785a715a1482e4d6920b2412269456885a5159d482e4d48ad100c22b3a904cacf23362b42903cc891f62322a902ccc31f5e3312901ccd1231e334a900d201134a35f421b8d7aa40335ec8818d7ca3ff37548bc8dd6a1bf437c70085171bfd437e86f89b2a03f38847dc8e22a3fb38a47dd8e2aa04f409459c902723da3f6458a5025a04a47f47e1901ea3fb47b45894fc395f63f0c4d1809b15f947ee132824d23f3025c04989af118a268a8fbd0a51f36201c45851f5887e42428f9c6bf0f6a1daa8f8cc4104fa310a8f7c9b3219642944a651ed9616445458651eb96d62db434c86931f3d47a66828d171a32342c6868cff146633d2853c6bf0f6a429a8f3c091010947962c2864aa20b221488251e39366) (q (ReplayFast.packedGroup 6 0x1e74a0cc6d30f31505e91b92a8a7cf144c9f35415934e4ae44ff92baa82726bc18b83f925b550460a0813f1379503e2f786790ced50364d489251fb5502e4d384d102c2502c0cb926ea817269c2688161061e501493754098dbe1b747cd5407a7ca26a437092aca80b063c7cc540385b20aca799d30525ca3dc479954018db61b647cd53ff888a110c7cc53fda53a288c94f53fb9e863d2c93f53f99346177433c9068a7ef13249f253f58bde1dd49f9c76d14ca1da29f8c5270a264a229f7c1e903de41f29f6c5e923493ef67de89a2a7d7269c0f193e9807e4c829f3c527250d4f969568a0b253549962249264a307268c1649182a7c7058426b8319243a28ec23453e1861a4bd29efc15d25614f764d7851901224c2a877d0ef13654f6e4d5803927994f6618892f4a7af077c0f1907ca7ab05a497153d3934e135c0b092b5a56a281c93753d183be078c7ce53cf81324c2a9e6c9ab0632135c96353cb8a26141a8cec0ad011a46729e4c9a70592055493753c7899245b29e2c03703464b129e1c62924f94f064d588c7084626ba9dfc8c7118a26ac4d184d100824a727b5cf6b1eda23ea9dec31b13554eee6ac8d5b2242350c6968d32a77309ec12353b7899226c421f9000a76b0e4c4d553b393464b3c4f092caa763132419f92aaa75f36846d74fc39b2e35cc7e153ad9aa6358a9d5cd311a894ea66988d40a74f343c6915203a40633ea9d2cce519f548166728d00a40f481c90253a3988e316a9d0cc4718c14e7e9a68c30a69f30746185357983a30da815d02b181941165fb8c129f8b3f145f45043979e2fa281fcfc517c54d565e78be2a4873fb49218d109fdb480c7f68cfca407480c9aa903f208632b2901d20319cd4d569aa904526ae31ca9aad35326aa31729a9d35126a631229a8d34d26a230ca9a6d34d269e307a9a6d02b269a303a815d03320562fe2819cfc520662f9278acfa31c92414c78a4fc5a0763f145e851379c8a390c7d08057212600c27d8c7a31f6244da9cecfa301a2023c1108084a3bf0eac41b88410742477a922c71303fa4912879c85d0baa3e8c39985f721e544ce7808efd226544fe7d185eb227d4e6e49686aea73324b42c95397925a1f7a9cac92d12354e4e4c98600a723264c2d650df9326211280fc2ef009147fe29c84a6a04714e40b95031a062408a8f6d03116b647b48ff8b72a07740c481d901f16b944a689490dea6b744a49ad5201a4024d6a9c7cdb71b914e366dc8dc6a71736dc6e353899b3a36aa9c3cd9d1b514e166b58fc6a70735346af53819a96357a9bfcd4d1ab94df66a58d5ca6f734a469e53799a5634f29bbcd2b1a754dd66838d1aa6e7342468d53719a0e34729b7cd091a394db68168cf09fd3319c7f4536b98d23fa29b4cc3f18a54d9e61e8c52a6cb30fc62a5363982e30a2904d20918094d869048c02a0472d6c81d5031a062408c5985031965a2d1a825ce19209540be70b904aa073386470e50419c2e38729afd35f17d93f4e9af8beaa4134d7c9048beea07b40f45e9535fa6be3f4c8209039205e40c45cd535fa07a2f5a9aed03d17a9412e70d904aa1b3383486c50df9bfa437a9adcdfb21bd496e6fc925aa6b337dc92d51299ba644a2900cdd12251482e6e7920aa037373480d4fc79af23f1a80ecd77203944466ba911124023602888d1111b19490e67c8feda406338a816ccb3205940d66589034a06f32bc81b5205995640fa901d043240648146548fed197148169028cc6a407480c66a4fe998f23fa2824cc772091411e63a9046a40f31c48225043a6ae410c9038c6f248631fa903d20719194d5e62c9355988a4d4e617935198364d3e605934d97ea40ae5f090339f8a2f3281dcb7123d93f168ff8fc5207640cc5c98b6f20553f167e28bbea3ff2d6480fcb2d168540865609020a3fb2afc810504ba09647f480f8e26a3fb47f4717504ba09647fc80f8e24a3ff47f47165129a252379c8ff8ddca25344a46f8520ba41637948ff8ddaa41744a46f7501ba036378c8ff8dd8a03744a46f64fc79f8e48046c24fc7a222364280ed01d2402360a80ed1111b1d3f0e7e192011afd3f0e8888d8aa05b40b47e18fed19813f0e9028ccea05b480c66e5035a06a40b47f68cbea05b48146665035a406336a81bd037206a3fb465e5035a40a332a81bd20319b140fe81f90371fda32ea81bd205199140fe9018cd69fd33fa481f9243190d40fe9038c94a093412481f9243190940fe9038c92a08f411c81f9243190540fe9038c90a08b411481f9243190140fe9038c8ea07b40f481f902f172e40da81ecfc5178547b68f6903d206a40b45ca51ed9f8a2f02810d02123da3f0c80e8fc72036482a9a5c58b24b2268a9a4cddf246e37828e9cd711ade474c6b784231ae1474e46389aea207440c21b89a4a3a31dc44d687750eee1dcc8e887e51f3e166441491c923a545ae2fd89a5222a17cc8b55347857a0aec16091e5134d3a9e4d8898f097212fc0d38ea6a68b3e940cd816902a14d0e15d8161049d48fe6a78d51237a48fa8e6c7e523994d067d388070fd21f5a99fc193241d46967d185d30b9d475e4d4870523ad46067d1808d0109476e7d391daa3b3269c38491d8a2df01544d4805722de46044d651a784c6056c8d391a4a24726cc2899122a67b3e8c0568084a33b3e8c8ce533b9f4e) (ReplayFast.packedGroup 6 0x349c6899460a07b40845ef89a9134e2f2ca54903d17ce2feaa2dd34928b54e168e993849f8747f48e98fc2a0374d2480d5111a3a644429aed02126b9481ea3f9206a06f51fc81b551ba042546c9a98c60a06b51fc81a536da8fe4db27e9d0211fa5562e810903c9f8b546c8108fc4a6bf40849af4feda04251fca8d8feca407546c810947f24054e7e810951b273d4d46810951b26a1490ea8d902128fe490c6915589aa36408481f5587aa3640849a98c5aab0b4084a8d902aa0674084a8d9032a0774084a8d903aa0634084a8d9030a69b4084a8d934d186d4d8e9b09362a4034d249005129a69244a29add34926b5482e9a4920aa71347f49c45387a3fa4e1a80ed1d320393f1e8e98d6d1f8d560e8fe8d98ab0347f46cd557f8c3a18847cd557d82da4b8aabdc2db265d55e63158861116139c69378e71256155de0cc819d1f3155d60d281a71f3155ce4d384d724de010402290baaad316142c389a7099655a2ab8d2ab141a4a6aab7c9a51e16165c8d8556d934a10c49318fef0156015c7cc556b934e0b0cab4c19324dd559e270816b1fcd559695e8a0b2189558e4d3804105924f4aab0cd0b23be3432aafc037259953ce46294f2aabb26ac01b93fcaab726b42d1892526095566620827b1885555e2008409137955564d58391007a4a7aaa9c9af01321494970555193661cdc4ba928caa9f0af4991554d92e61afc3b5554b96da1a045b55549935e34bc89091ecaa8f152c45b5545833e0b64157554385b603341565541aa364084819914f2056499c5ef553f918a188c459553d89a2064ca9dd2ad147e4aa2a9cc2c303260ac2a9bc38d071e26f2a9ac09901364622a99c9a32596277c9645531936213440c592aaaa5f024c1328250aa5b0584a965183934601042109182a92b1494a4a552d8082135c0dc552b85b20ac2a94ccf7135a345c68c9527a49e33fc66f8ce8aa4b2fc4a54871f134d548e6898d15249e337c9d25521a1b24d648839518a4131d945348762aa2f440c46f9294aa3f1e8404c89a2a6c340849b0951f17ba5474a8b9208aa3f3f4c904551da9522f228fec9b11b2611346ca5021971e058c5c85349a69226c2a8dd51b20424d2c8fe551b934e26ac8fe80452041474e8e989aaaa33387c8255517a07a4d7aa8ac62b0bea49f2a41c0cd05be520aa89d267179554464d3803509960584937550f929224fc47d54fd832253f2a86c04d22a64b12a85c41b084a26f29efc1df27bd515e0669456aa1318bc2ce9024aa0f0c841fc9328aa0b2db40928b6aa9bf537c481550381aa22caa80c62b0c5e3e6aa7fc05729fb00d496254fba4fe3c8c93c54f98cfa19fc4df54f7934a19e42f7927aa9eb26bc9de94f38bbe4622a78ca53228953be4d28f9f0b3246c2a76c9a50cf217bc93f54eb89c2130299ac5f5266953a60cf82df21f5539ea7384231355539e46789aea9cb00e496254e39e623cb497f50cd934a17ec86650bfa17e26a2a70c9a90e0a1ad492a546b814651aaa6fcf7511f5537629585090a0d536e3428683137d536616181930555535e4d8819329ab132c956531993521c143599318a9a73ae47ce54d193521c143598ffca8c3349469c8d4728c1533e4b9941ca99b130c4de546585b25192a65c7051f3d53266e18dc521c236b46d854c78fb24c22a4ac099292953165f881f517e5530e620877f188553065fd8bfd297f499c5ef9354a9771354a5d54bd8a364272a5dc5211f7147b66998fe19a863552818d0311fc247b2a5cc09527a152de09c92a4a96b47f492c9020a967344ca58cce919fd52be5f8871d17e552b64d38189294952ae35590098f4a4022981d3031cde4b32a54cbf103ce2fcaa53cd4f081a3542a52c9a71f3a4f4401d9414a94726a435a89031ebe4c32a50cda31b61527e4d280af25055276820902e9e4b26a47ed86bf1e49526e5f8871917e5526661a9497983230827aec9a90d661dac7ae930ca92b058412454938a2a141aa48c11f1349523e6208781188545f66a7917d1aa152360b08470a9170b541719458a913087c1108f98a90f084c10a8f98a90b029498e548385860624155548197e21c4c5f9547f994a4ef46535459891a5162a3ec6a7254d3d664ba85fb24263d643b44f259e4a4c32a30d38327764e146b39387203a5182a37c77128dd51ee2d189a4a83b1dcca0e547996da2dac09b813d1f3951de9538f9aa8e351c44d254759f3e418ca39c7e3111151c616f9282a8df1ddc4df546d9a8e3562a35c08725a551a66ac8d66a8cf0b7ca32c19f054d518e19292f4a18f0b6c8635461a716366ca2d945f9b4a51766d98dc29fb33f647ce545ba402482c86c93592082441c8175459891626f2a2bc2c322e551563ba8f9ea8a70b844de545185b62692a27c6d10daa3e6aa26cc211869512e9f289b0a893269447189a50bf6168c93c54478baa49f2a22c6b30ee61daaa21cf611eb61daaa20c9b1032650fe4d884cb22e950f64d286790be249faa1dc9b3042e14649405433a86626c2a1cc5f724f950de4d185df0f4a4c02a1ac9b1033e44aa83fc2b905a641faa19c19f09ce44aaa18c2b905a20ab2a17c6bf0bf625ec3b1542d8f425062a15c30f1f3150a641f883b137d509e3ce94010f31509691b92a8a84748dc2739304a84326ac2688041258d507e7cd94092049507635b876aa837)))) (q (q (ReplayFast.packedGroup 6 0x54b6164952ca9ff032ca7f553daa7a26c2ab3c19b2acd501ea0389b0a7634ec44d853c5868a4f1278ace431e295b5e29489689dab3b544d556d586861154acd56d390b250e2b68c83723822104a5a5233894648ca8edc44907620c448ed5565aaca26a2a7ec0d329f955c6ab889b0a977107ca5d56cf8e5a1aa436c92a6a7fb4ff44d553b7a76e26c280acfbd202940669de9018a983410ca605525aa4a2fca821d35d20855b362eb90ab8bf242aab65c8c50c3222dab64d2892d8f152c4d856c5934a0294931564d8e525932b61c97125155b064d2914713ea4a12b5fd26522e95af64b19288ad7726cc2a39280abdb2634af656b9a3264bd2b5bc6252d6b1ed439b942cad67417c4d556b19362417cb57c4c925595ab66b3901cad57168c8bb56a980b24b12b53c2bf056a26f2b52d34b258d5a8ea6f8f9ead432334976569f8e124c3aa3ec6b128f95a7610b82bd04995a6e22784511f3159362ec964ca0a32314828569981ae03647cc5697934a498c4ec9146ad2b4e149c35693883226f2b48cce119d15a3eb3991c713795a368199585229e52a45ee522da45a16944d4568b918a22da88dc9a524c6276c88d4e8b9d0e3a2c12656899346024c90c51119aaa560eac18d6522215a1e19f89aaad0b2fc48b28bf2ad072fc40fb8bf2ad0304a434089a4acff3a4c74c824cacfb3a3c74a824cacf7268c8348a4b2351532e38494caacf31edc3cc5677a78223144d792e1063226aaa42ce571caa393c8c29484aceb395c72a8b6d16d651e409489a32a962692b36ce8f2cd951a6a34901ca38f342c8e38d0cace7343468583a513553f0e6858a331a194eb69d68fc2acdf2144b3756719f9259be1d989aeacdb3a54125531793664a0451b9316acd726b446f85a325c9584e4d4819f2c2559a64d288df24f1599e46f88c511794aee4d392bb13ae4ac2b32c1250d26268aac7c76914c21d9aadad5b50c4e2cac8188b5716aa552c0668b3f207556d64d18b412b6a2cacac75663934a0b6c93156618c3e1754394964cacbf06340c88f98acbb516409a813b232d596e76c8f9cacb30924748824eacaf30b49268c35189554a64d18b412b1d54669b68c6326ea4124889903526fa33b49c28d03270e345c9c58d27240234dc86c8d472a3235648838d6726b24074905945fab02517a81fd1131a4e4df469b93851a8e40fa8f4d1e92a513ffe7ff8a5d215159560f181b8aca722ec52e88b0a9e7258ca795485a0b252128c2c2632309594628c8506a11f17e439d908eac9f215442c8f9aac9b21642fc927cac97069c7218345006e58eab24c037258d591e292831723e9533626394cca48331449208c2d186959161d98533230d590e15789f1054d59064d68fd7144e454287cd0f9134958fe19183b127b158f606c92c4ac773e648ca92c4ac73168436a96378b0a4092b1ad4c3291e3e7ab19c84d2c632314459562fa7825632b16c0d72c3d58ae1528c56a27336ec6de91cb227158a64d382c32571574eae988b0ac4f26ac91e8a21253958964d584c92315467e8cf9623899226aa917d3c1118a26ac91789aeac4307fc10089bcac3f02ac969561d8192032c7cc523389423e7448a9232ac3710744de5257a48e495c7ce5619a78222dab0bd5811b4958564d3818f2bcd584e2738fe6ac230c4c7ce560f94424b72b06c5dd1f3d582e27393b0ac1318e431b8f9aac0f26bc18b95feac0b4a0c4f79284ac070cfc4d65601900e474aaffc9af25b6278496f55fd862e3e72afdc05b2211467e8cf89aaabf33fac19495f7920a298c47f55cd93525734afac9ad1352014c27391511cf2439288bc051222d57ce3cf85df26013ef604d8fbcabcf269c26895e6a33f4ff401e919eabe3454485092371fd623eaaf7c8b720164642af6c72f12c62562af5c73712e62562af4cfa9080e3e72af3c04124dd462e4d5833f23155796131917aabc701448a355e1a22a02bc85355df82b20922aeec1592bb74b8c23b8470a4673ea47cf4ed59daa3b6491955d993560c648d555d789ce26b2aeacfff11ae574e40491f6a593189431d949125914b0e4d492c313b2489aae8c1552b9f0b2412455cd80b6458aae5c15908d54b264d1803d08424b22ae4c4212b51571e1cd89bcab8b399c7e655c3a22a451aae0c925200956fe01e8f9cab7b48443b555bb82424a92a48c6250c6252444d155b99fde3a2494155b78c724292adac0cf0c6a2692ad9ccf51a2a33849d254398c5650e2ad8c973251956be4d2811d014e498aad6d2cd1d1e4b2aad5cbf117e607f41018f9ca35f19e48d755a993560c6426492c6ab4f49bc75892b8a3c726cc4b991e2ab4b26949068a5524e9568e1248eb3049956864d583132541567e2d1920cab3b048409189bcab370ec419393e09dbb3b747ce55998f76506aacbc0ad266d443e4d98513221d48b6030922d13595656264921cab27269c0b080392b23064493750d1936625cc868558fa06240eca828b54ab1b26ac9608a2f253d51864d7946125c14d4e4d780992aa61494a30ca35261547f64d783b30a324c2a8e9c8df0c6222c2815d3c1220622ea81fcd59270e359c9c5901d2402560486c8da52a3236cc8838dc324164d62a5acfad1f3d53d64d7896329e953c64d794f125f140868108bdd134652d45a0903f1352453ca89902aa6934d248e991fd1a32) (q (ReplayFast.packedGroup 6 0x35849a456ef9ac24d24bf68d3ea0cf26bc8a294f125f2419c9e089a31f7a405438382bd2dde46542f38ff9260648649ca939b1d2a24647ce92991d66405ab77c2bd232a494cb7782a8afeb26c4223854728815fce4d896e32fe613244d557f3936626c4223851508e205644d889b3088e5fcc935821d0a8e4c5abf9c9b1088e55c2bf8c2192d755fbe29284cb02c25e549328470afdb17ec44457eb93620cfc4d557e9936213242239570afcf064cbf2c4d125515f8e0cf9402afc33ef404c92f8afbf5b743c196f2afbb24045388902a85f1efca1757db8576085c7ef57d9a77a0c64a7957d79cde39dc91e57d59cda399c91e57d3935e0c649a957d1862a486c5018472af9f46a4834967b008a5b749375591934e00d4ac854b5880e2284a5a57cd9f3a0c5c84853b39346047c9d957cb9a16470468657c1815e5f02be4d35f1896317ab68cd0b2da23432be3d6df2782402abe2c3b11f315f0e36090f4af830fac51a83eca1030aec84057b9af724a32a9ac9a32a664b3c9e09534a0935524ac15507a0fa541c1f880a71f3953cea7989aea08f055c2354e93a6163a4c96d535fa6be411a7f4d35f26d230ec7f48c4f26da318c9ba904922265b9c9be8d032d2a345c9c58d272e36516a903d35f240d5efe9af9048a6d74d7c9b557bda6be3fa27f6d35f1fd9480e9af9202a4874d7c92157bb92ea1cac94657b994d64a2ab33c6192ccd5ede4d78f9d20fa0c4c96b54b5a96a3e72bdad62313615ece18e92f4af6310844d757afa4ca132426054b9a5b64b7418994b8ae4b142c2879724af5b26b446f8f32af57085c15e96f2af53151ca3257a7a0ae425ab31c9a5015e598a9d9c9a300764ecabd2c3b710a226baa8cd35f184e4da461c8fe9292e5462bd1c4cb25555e860b78488af3f0aeca01579d92e61af4a6f579b9366258c4249292a8bf139c897537799d234148f4936f1a4e4ddc69b937d1a8e5a546ac938b2d5a517ca2d51e99a0a47a2bccc3b72015422e4d9884d21155e5e4d2805b28e15e560b082bb290e024412457939366263442b928caf23269c020956aaf1f08741df80ab23015e360af849108e15e2e9258d3ea92f313c920924d292d5e2615591272b795e1e2928248af0b11344d85783909a26bab4fc9a90b365a7abc0c9b109a2064c9565465aa8a27c4a32577f97e21c845f9577d9a1621046865407a29a312aba9c9b10da65d4ca035449a8921efc4d2577b8a223ee2bbcc8090b424c12bbbc59b10824b9abbac4791b595dce3df86bf0edd4ebe6e08d9f275d5cce6dd8dbd122e5ccabb8c91f137d5dbe2cd870926355db69e09420ac1b58344d7576b9f5e3e7abb4c98d0e5e5662bb3d67d2d115d9604980feaec73f8c264975caec3098c127575f9f7a4c02baeceb508e55d6e7e09174ac1b58348325759a4223f6aa42c09329095d5e2ce9700aeab26c4268819322e95d4e26889a6a1e326b482790f0abd72634af5575184ce09844de4fd7935a4a5c4ed8fd6ae9f1cc43998f9aae9b1aac3b9870525a95d2e4d684eb00b64a52ba4d2110f6a4212ba3c9a3057a5d164d1811d2d11586e213961aae8759649288f9cae831af4953569d84ca024cb4e573f93665c14946573d8a52144c94853f993465bfc52593f8ae771a4499c57398d1e1a5488f535f98da5b746355389a7124d7cb9b8be6a6bf4d7c5ff573797e22fcc5ef8a1117b95cd66908d1f076e21444d757339b7648cc6de57318d0e1a347cf4ec184923b04125572f9426091ab96d23709be240aa7dc5fb29f55cae4d584c9061e4b1aa7fc19729fd5ca6b0e8f14a15f42bc4d957278c5218b47cd572583ca07844de57238bae49f2b90cf9d230a025cb8fd67d2e3b59fc745931cae3734dc6e18d471b663564b569616ae332f2c82189a717f62ff4a548bdd26a9449e89382aaac633efcb1857178f8223744bb928eae2b0aeca4382a8a83b25cc395941d28aa1daab89c9a90b465c02a01c20928055c4690882d90ed15c3e30b8798ae1b560cb85cd551aae492c69f93a8ae130af48ca82a8a1b7224486d57079cb644da8cdc24f2cb23adc827522da45a466c4d25705876e21344d7570382be11a2b7fd6ff13455c064d487bf1fb55bfe2ee8679235143364d288e321995bf612789e504a15bee0f581f320f95be642b88db11615bde620827718855bd64d792d713ca4b6ab79c2a913ea0abab78d6e3225d5bbe0469574a6cb26cc28a9316a6d34da49b28c41188630e450e8c2ca62b151c8c993149e8f4bf47a39300addb0af4b75c2170565452e4d48925229540b64d9928714da4a2a81bd0370a9626c281bc98d055154ae0cf952aa1ff056487f5581934a2d547e89030a0033cc47939274a7cb26c49f29001253648dc7995385a70a56027e3cfc72b014e1e7e39386a08f411c81b4fd39fa62ffa9c4d35f18015606ac09388a8ff56046d35035a06a51fc8168cf2add340d467756e7a06a33b280ecd6920395b9689089af22fa1c5c38a923eadc748dc4d856e181b6186c4d256df81b618d44d256dd8596269c16787a9134557c606d86331349428e85195f0a2c744c44d6890311fe24a47f5837cabeb57d48b156db93660864ad8563fa4d63e64932963eadb3440c21896cb134950e642385d9287157b642695ecac17582c4d853cf935e14949e753dfa7be269aab7cf092add) (ReplayFast.packedGroup 6 0x1cac60c9363229a5f4c6908f711a1a4a647b78e091e1e3c2c88f8dad1f4e1f8498493412bee22b467b89151ac2367c234980b02c22cfc4d38bc92076499cac594c12712304460a8c2718424da461d92412f7a318c9b697bf26ea5b9c68195291a2e453c693935726f2312c62f935f19d233fc9a48d3f0ebe22227a9d3a3240d47ee8fd9014a1df26ac18c833f1ce65f541c884212c4e268c01f89a721de2494b1c8f52a1df1afca6f92372c813cde39597d325325fcc1088f6f25163cdcafb87e5135a26c4877851504223ebca78914513464f04af2969d202b26ac7ce803d2c4957960af95e49e6f5f4c94589ab122a3cdcc03844713613cde4d897d325165fcc78792991ede470c79b94f10e56405429985e727324e544d7914511864f047de89150a2a26ac10884471d6611c40ac854721ba0efc82f8f0b0a2a2454238815902c6242472f4f53a9be3d4c7cd4e5fa9264ab482b8e5f1f4240444d589a3006e246495690b51cc65b7496658078632601ac06d34b008a269ac05c9ab1362132421095a9006e60149cec0ad076a4e72c04d33f2882112c8ca58078a2611ca99ecf99232a415c99e57d38e565f4a7f4c04526015b8e19f9537137a136494b503f89b23f3a822c3192541600e01e8368afa726c44d597f32fa6600c39c89a3214a58e459f8737109a26bc4d890a51ee2600419f8d6118ae476c7d084c91a1a4a646a882111e1e3c2c88f8cf7208a283481f91e724ca3e649d8815925c65b8c7f4503f9fa23c3c785911f253235447b88d0d18ae33dc1088c0718324d8c81d935d2712305461293692f7a499c7048dad134a2d54aa58ce11f8a4db45fd93751822308461d924118c65efc81f56398c462024b1c4fe98d82537a822c211180e30649b1903b26ba4e2460a8c251b96215c42689af23b63e842929267229a34fc69797051a3e252c6f98e091b5a6014bca91e717925bbca60914f208a33846118d9f1fd160169329575255940fe6e5894b1be6358467096e71a06345c6cf903eb007269c4d5884d135e5fcc15d89a709a205841088faf234e5ffc0c98e70b00326b449287e51012168482a57ffa30a3e7404b8250afa726ac42689af08425f4abfec3f313da0fd27b8cf711efe57dabfdc5130632111c23957f9a0fa0ecc1ea57f79fa2499c4d395ab2cea5a3280bc2db03260b0c066854705654bce0b092f29d67111c28a948ca5333dcc7c095f6a5e70b24a97550988425f4a844c9ad0862016c844564f9f36593c9845089935a139c19f9294aa5335846f989b320764d545ee8e091e1e3c2c88f8dad2bee3e047bf8d9f1aa234349b99529211233dc6818d172a1226c46e5833f207e4a2c4c7819f2de1542635f94dea07f5c144a28857109a347c69f8d2f207d3fe606c9264a113249435f94deaa5357dc7bf89ad2a52249453994df0de24b9a7bac15926895bbe7e889a516aa552c8195529abee3dfc4d6892529be1bc482a503b9fa240eca944fd196522cac7e880db1349501e6118c35280d3dbe7b78f7b2bed419eb738d02a91b132ca4653938f26315a877c5472c89425e29983b30a32425c52090eeafe7382435f94df124a5b8cbf995f7272626cc10b89b11366111c2a39364a737111c9b252f9a09e09c4a9b51c3935e470c53a92f8a32326c42a397e6a7273dcc6a887e71a7e3dc47b787e11fd626c44d686bf1e1e1cdc39d87390e56432c10c93931f42315c4d889ad0d7e30b48c88d0d13563e844d889ad067e4e6c4d689b1067e35847d08cf71e163c3c88f8dad20ce26b44d88d612b6a33dc506898f0a8e40b46f9884d1a5e301c9ae9389182a30649b18fa12e6a372c4d8852523b64ec49329795134e2f24a608c1119c25bba833d067167e03447ba506793620cfc60c8c0726c656d49ae9389182a30949b497bd18725b7c59597351b965f9c4d38bc924ce530489791db2fd230440cf81a51be63084a4b8bdd2d3230d463189a516aa5efcaa59351206a33846268d9f26ea5b9c62f8d0326be345c6749066a737268c0688f74a32326ac19f84c90a4a55c493291e701220ed496989a5222a028c3df95010b3a430c93c9191209e09dc9cd5393935e21348a294f125f226ac7de9015067e13242f295712726268c15e93c11f4226c47878faf2fd2494c932902d01a242242a5903711523fe49818e95055a3f04a848f9d24224bcc13b90c2a737057c125503ba07640c4aa58b56addf367ca8c50679a4e33fc9bc9348afd74994ab84f75936213249329570afe71afca6f89251246247c6168f0b1e1e447c6d6890f122a26b4b7197f31efe34347c08d511b3e372c4d88cf7135a382439b87390e56315c60c8219180e4d8c7ba9705128a21344a58857214a347c4d78d2f1be634fc7d091db2fde269c5e4958b27123054bf591e72b0253046088ce11ac25462bf5cfa113624994aba93b113553dd639b82190e561ce439d8f7f1a1a3dd47bd8f811b9626c44d68f0f1f5e3c44bf589b12d0e5fa44d557eb9be640b44c2854b2fd644bc0d381931f82067c0d289a7179226ac264957124ca1124670906719ee1cdc62b872b18320864603926717ba3f4c60a8c251872562c5f38bfb182230849208c632f7e5b9c6818d1726c64da4bde903526ea34846939379186a367c70491e7134a56049aa914f269e313462f935f19d233fcb7788db1a7e))) (q (ReplayFast.packedGroup 6 0x58866a78d5130ce102c2019620b1c3229cb9958df9e9a2202c6ed8491b7962a66ac96952d5a62a2c6dd14f18455cd6c5c9734b1b308249a158d7a29e4d3ac6acd4f1aa2529ca5a51078d6e245c898525ba4b6441ab51c5332d45634e6758cfea96b229ca5a58d19a86633e68998cdb08e34caa91d523308d632e2cb9254b1933c94a5158c7934e0aec0c492bab18b26b418f838b2141630e97b98c19f5e58d2c5fcbf117e656ac7d59022b04f308cc135593934e0aecac958bd807249bac13cc2d2cae30d4c1358bb9b46350c88858b998be4d7ac5bd14f184630d2c5ac08925a55486b56938b2c2e36cc6e1920b2a4162ce09889bca53f4a7c4d558b18a4626f2c57c2090a3a099c9a158ad86464bd2c55d4b3308d4a7e95089d7253d5a8eb4d9492a947528cb5158a9a716585ca2ed45d28b5612625084a31f395dbebb789a8ae1734d46a1970b30923552c53c0a72d2d629602a80cb27895c9eb938f9b0b3e40929c8d3910b21628e01b9136ac0b02bcb0258a1a45a3f32c4fc0372589627682b9492aef70b34213977ab137033415e9272ab971454ae553a7a22a498a901d2031fda4e9cc4cd24f19bd625e9d293a6b12b1c9c3948f9ab127268c4d5923524323b6c82c5891ac0a2692c1fd83f24a54bfe07080df258d3af61538ebd055162063f398809e5f3cbc97f588fa196433ac46c96d25155b6e10b96daa29726a42d1914ab11705649715889814e049c200931ca853342ca148d0cb10f162433d9326a98f1f84a6358858e72620e35c92a69eaf3fd44d48f9f0b2e3d5ac40c91511f961fe3f2883725cd61f616982b5055d61ee35a97dd922e5f72c3cd2112c8561deace8fcca36b269c384858923694c1e48a9306a18f189430c90c7134953be5ee94ef135161d646f88b89e533ca4834587384321cdc15d82a8a96733dc4d689ab19c2493ca595871a0464c3ac37c8c5260161b68119254a9df5624a77586b8b424092c34c2092a895276894925b2939619ea538f9d30cb353c2038d50a9df453ca898fd0aa4733dc4d68ceb19fe548aa76d4ed29dd57a66a78d51294e57a48be53358bae4cd2c31c1551f31408e38987191f3d4bde620939518854cc699892f720460bb2c30d1af2ade165c52b927ab0bf0554971585d9f563e7ac1bc1612fed60c6c189068a2a7454cc1b585b9e464bfac2cc90d122626fac2bc163256161564d485a3237d614e4d69055149e4baac28c7292669613e48a8f9eb09b20dc7cf584b908e235c45c5849a24234b2a37c7750ee651bc41a8f9ea93b4364883949ca75f36b46d893aea6b34d648835377918a211c9bb568d89c654da9bbc61911b622e2b7dc84711b65b2abfbc52908d55a76b4e97f6ae6b5cd4b7d9376aa335cd4b7d95189fa35a747e8968ca0433f44b4e9020aa835a747e89540a8b75beca2d53a7ae6a4e9aa8dcfd12d3a546a9bdd73526f5444eb9a91129f8b3f447e252039fa25a74901539f9fa25a749cf53519fa25a749a855899fa25622ac3cfd12d3a561aac2cfd12d3a5612819cfd1206540c67e89030a29f5a748a7534dad3a3f449a65363ad3a4d8a9b0d69d26c2305c61550d9adf64362883d6fb220d611eb9a8d24b08b5a7460a5843ad3a3042c20d7351a4d60fe9508e731db646127f4c9ab1fd24a82c1ec6bd11f560ee4d688e31eef167c98254e3a9c6418c7cf8f7725f560e63f68904b06f012c962531393664c4c50c92809fd3539c7f454558ee65152c1ac625116560ce01c9136b063539c963582f82ae4b8a921c1610a2a11aa775c46b1dd611ba7f6d69d2e6a3f447f693a72022490aa90d6fb26b65482c16d14d185960ae4d3815b25763adc127582980824b42c13cc4d18324d3ac12c3b32e7d608eb4e8fd12b12453ca8e9584b04309cc4de53a1a7424d7ac0fc9a700826072960ca2d258160764d381573037135c937578782b25e1a96bd7a5109a4b5ac0cd1bf2de1605e4d288df2b3d60567348e752269604e74b8e772cb560462178fd4b01f17d4b7857ada31a5eb2731c9ab09ae4b02b5ec9b3109a5af285ac1612f0d404667a8fc319ed5bee703897d1c11490661d9240abf757ec4d653efa7de5bec7e74e5fa8121eec3cc53e78a2626cc29493e714fa4a229cac27b04ee3e729ccc21726c95a766038219181157964d884d128955d6ebc2975aa69311cc501846ea6f34614929552989c61364ba850ef8126494abf9c03f0722589abe9d7d3136626c4bf9853321dd5306b0b8db2ade3201c4048f9aa1df26cc2a390aeaff7245426497faa7276034963564988425922a97d07d25bd47ee16d8f37ad320ab2c01c4213005602e18c8fe2a80b065ca0257d393565f4c26489b0afa75f4c7b88f6f30161cac7b797f304224a64be98f3723f6098ca97815f0a4a092c04889ab13620cfc9c9898f1362432c7d090eeb01726b4c009341219543be8ed9804aa5f53c48e189a31f7a0af492951fb93621cacbe992992fe608447b78faf23f6149450194f1228a268c9e082bd2a5e40528fdc9ab1e6e26c419f872b2fa64a64bf982111ede3ebc8fd93930e76263c4d589b1067e08447d790ef2e423e74c0580971362084491b96f12536069c141926501420ed4969580b8d7e537a8fdd4f1228a268c9e082bd23f54c264628880a72726ac18c8f37128e37cc6e5898f27263384bf98211180e) (q (ReplayFast.packedGroup 6 0x25cc93492892f0a60dacd9c9b1134e26ac26881612f2166ae4d389b13356064c26f89ad135654f48c78345068666cc4d58343068a269c2688193008266c2cd9c9a3118a61d4cd689a4b3634f24cd7d4872e1166b615d94872de551eea3d9668b35726c4ccf89b30e6e28fc4d3898d099660dc8168a7d251166a64d28b5731fd65e662794972ab265e2cd3d63520973ea497b50d9a1b2412acd2c0a7228d668e29990570a0d668683795eab33f269c22384cb2485667611382252d61666e4629874b3331c6492a5997a9ae66061159980b2e71ed43929972b25f64bc5b65995935a1fb4471955ab327168c8c659919e363c7cb8058619e12618280ecd552039663e10b9931819a64c2cc6c3b3287546968d28f9aa68b05549a2598ba98647aabd6c9ad135226943dd88df2f5965164d487bb32896626b748d02b30f355c80e5985883a5d42cb9c6b30ee665cacc1c4592326415cb0f597fb2fe26a2cc0c22920bd51dea049476a6633afc998585f831e617aca4c9a90d7e3c9498699711f3d63fe6168c1917ba2f2c59f903b26aa268cc7f89a8a6f714641d990dcb1ff63fc9a7937aafb7064cbed89f5329161d630c9874b2ff50247cd85a10f6a3f6acb1c9a50192658a938c2bb24e140be35f94deb07325c4c1c5041a08240bacbed6f1135965ee35a88fcb17f33844d598f3308e342c68698bf274965e6ad59900b01f2694c079668a4e35a6493859778bae4622cbacf1b1e3e3f6acb9c76d14b25112b2bd65731715cc65b6973116d565c63878711137d4dee7a994c32ab24dec5b68b6b23d604b47d792f69dc33b844de593185860624c98596fa0624d52cb6cd0332d7345cc22593db27a34cacb4c51901320932a08cb6d28222daa866c9a50b461efc866596783126522cb2d3ab2e19658e0559146b2c348b492a595f80a24adac86cc1918424d5cc86595d9a923562ac3cc1926a23d4cc169586b1d75d441d198eaa5f34be41379536b2b73c34783960cb043310462191f130414dee5e589a71ea6561ca4798f7b1ee2fc281ad699232a2694b7d89a2a97326bc21094b8af2b392c7219794ae5339247259728a1ff111410990feac97391c722964aa6d74dac81a57bdaf7a40d29b6d36b26d940e6bde936ca1b3436481c5041a1b24102c20d84126f56566c208d38b08b610469b4fd39fa661129c4d38930895efe63297beb0872ff4c215519a6c25462b71d6e31359538ea7189aea29345244d256a3841e5a8a99ed48926796016c0289b0a6274c4c4d95315a62a26cac43d8871345431eb6f90c6afe75fcc4d55649ac9226aa80bc223202d425e84b89b2afcf5f9c4d85777aeee26b2bbcd77913595da63189768b04f5e142a592aeae2f24acb8b56479cae394cb2358e3909e638abbad7751b5961462ea9850b147032cc5157df84325f7ab9dc8cd2e755e3e064978ea8fb1b44a3e5567aace26a2b85d70b2a91501ea039826b0670644c1954798936127482c5117934a047c88b57359b765cd2c95cb6d16d664aca3c5859b0b236f2903c515250162d604f98b4af3f0624bcf5587ab0e481a7f4cfe91345655e24e849b1f39655604b931cb1bb63746dd5953921a36f2a90d6951ab25482ca8ce7b0495653e3da935f8e4a1e627f4cfe924795c6e62593a0a8d33524a34517f9b7636f44898dbd223e5ce4486917eb1d763ac8c2545ba716345ca2d98412e3561864d28f0b30c1546ea8d935eb29b48b494155f3abe6268ac54cd4731514c4e28990532625652e30f86231f35652615d8217055d51769c5945cb28f453c9ab59458b3a45daa4ed20b20365272ca1d7312a6565064bd85fb0f7e1afc9044fe19fc24072c9fc1cf039a3f32959d2b113a24aca81ed03d30855c66b8c9842b08f3454c23581f934e0b0c0c6981eb27b33a4c88593ba49a312ac66c37106d152cea5998cca907560481d9483167d64e62949188b26f2db40968b6ab1df2db45b598ef28f164d62cd930eb0670364c195933917e234c45d593185be0acac97cb6b316704bcc59592d94aa409ac78d8f1134947766dd8dbd223e128c25091dcb2573ebcb985929a3d6480ab02d6051349597eb2f82a8b24f2cfc4d18bcb134e26945aa954b1fa155beab78f9eb24b128423959239cfe4b32b4ed47f1b654e8ec069300a02748b480958bf906e0e8490398bf31ae4e8ac7fcb3f179663fc8a78faf2d39648667089ab135a33dc9279896a9035204ab0584d9a163434bbe984cb23f1fa4aad591d8b325692c8dc90b29f13ca67949300b233245c9195917ab0240eca2b8b3eb22b2f2c4d395b393522f7ca5498e8a41f46549074fc3b08e3f0cad95913806a268ac88ccff31e5420616d9080b21f521c159590db04e45346255877b0ee2692c85cd4f1aa2100c20589bcb037269c020981aa7334e644d9590997be07345ee590782725972c82cc632f7d4fa64d3962127d2619ac81c549042e5bcabbad77508fe4d22a5ac40d29694526a7691af229164065fd9842b1ff2cfc4d18bcb134e453c7e8948123d556861c595a0b1fb0b6c15858fb88fa11d49a458f9aea20932c7bd24517e563d6054825eb1c71764c7158f39a26611ab14c0412c5163c61739002b1df3eb4b9851a58bd64692c76c37306ee48d2c75c39d2ea163a69aa914eb1cf086c10e8f98b1cb34cc6a158e38e525452abdc0cd2af5) (ReplayFast.packedGroup 6 0x64049aa914f321a30649a8951b305a4e82d18d575313568beb7b992aa59f02349675a2d8a3a42728b2c8d522c968aece8971ea85b1eeca165a2982be688c23455cf82c2573a7f7c9a51fde686c82c5a2782b245ead12d921275157ee24a849b2b395d76bae846ab437686cafd5a239d723abc0ee5741a0de5d02d10c4671dda45ead0fc15f04ee091ad0ec8f3254d45468a89a1b9da24a52d0ccfeb103a4a52cf8d21133e15c76049971cb42f032c96253b981264ee29afc7b726bd68563db87372e1d684e8d7967ab4130e2cd045a11a2264df2d07c5d72cf568361c79234aef71504bbd52f987160e4497c5a0ba30a0e64ba855c783164f440ee54ffa9fe3e628f8cc41188647c497b82730732571aa29c2d328a54be6cf792f8b4130c7c94b527ba9961c0a864cfbd21913d2e7a5927ab4031af4b6759ddb3ba26ccd009785131a49a2845c9b30e5e26348455a0781d6046ac08c535302168164d9872f3407258c943571fa30a5c7c7ce4f7584163dd28d6cf99235a3dd2d00c19f2c1626aab87c7a12e1d67fe0f68f9cb3fb098c1329014b3f704d409d8f9caa43560cc688d54a3d333a48f48d05308a4dbc6a3984127065482cfcceb5048d67decf78246b3eb237cb788fc8ac9b18dcb2657a383165e8a7dbcfb7137d674e0d199d2b3e73abc75c92c2b3e31b043778fe6b3df09e413a8f9cb3db52fca8e9900b3d7048c96c59e99b96482acf3c5fb20c61f9c4bd8888b3cb4e548bd571f81265c7acf1cf5b1ec21d92cf0c52f13795f960c597e4aef7133cbbd54bfa0866404a5f9842af4f083c28a8f752f4d677e3db9028af4f14ccbd359dd888e151c27396872869673e2a380cd339d676e0af917b1d7611c2ce8c26333a167667e0912ab2a7654c6dd59d780a667561c89640b3a7066c7cc59d182be45eace7c19f05be5bb2ce6c44725355df676b9184a50f4a2453e9286a6e333d44d6937526e2342c686977d1a0620dcb7396353397312cbdf59c98efe5dac9ca595796da2dac0969956b38f59ccc1059c58eea473acabd67532ae64baa81cf532a06670a809c90514ca2402ccfd99f136165b6b73996ca7234e448095503a3e264babeec6b72fb966c6b2c8f9cb36717ec3b4599fb33e26c44d9884d134e26cccd984cb131a66c2bb6c9b3131a5af291bd237136166cecd9999f136154e67288e4f1ca65292b59cd17308166ce4d98973134e66cc0c4884d1362139c4d696b3095212bc255854b306e4a2cb6488f111e6086439d90cb337e5bc4a9f81bf134654e4bb69502b3873d4c9269586a73f561c9cf924d1ea53fc62cc8ff12b4967060df9642ad6726c44d384cb3366062415d99bf02c206fc937921521f608541098e5d24ca5acca6b59bf934e132cc38c9a7057661c2b14d629134d5d5ebab89a8b37b151c42689b2b377111cb5859b993521afc79299758ec665d43b559b78be61d9acdac0cd29b166ce4d899b3336a151c426844727315cd699f8229045665e29f4c97313521afc867954d1e4a65d67a199aab36b66cc42689b2b0e305849585519a91e5564c7b546f906651babd6c9ad13521ed44d286310b4646fcc0797acaaa3269c26581612ad56306a4b98c129366402940c515042e4a02cbcc9b120be5e02c60cc4f318265e2c88c9ad19ee493cc885791a42243ea947c8d912f21f0494759b3b36626a44d39791136225ec35f999f246e26ccaa88193099626aca8c898f095660dcb64928b0e7641bc15d81612692579c958921d3102268c462953f32b63c6c78f9870aa33269c0c989a90d7e54644d384cb032626cc4d486bf12f6463c7b594d708920aecac999b5290e0abc865921132e95466a8c89a305860584c0d540793661cacbcd551993665b34462819326ee54644d29005135a50fcc19844933595466bc2906f287e188cc2589acaf235e444d9999f13615e46bc899b32a32667c4d855199362268c4ba88c5134e137c51f89ad11ae54644d689a70326268cb668975118a263cc93984b2dbe188cc3984cb306e41bc9495519a0a242a431189ab100e649c26890cb306e5b22c93d18f2a7a26aaaa8c98d0e6e25d4aa892892f0a60dc26589b0af2326c44d382c3032626ac0b095e6b0cf263c4d959b3934e26c4ccf99b330ce12a44d9898f3361619e4d899b31b9612a425884ab333e37cc4d992371a7e2f2cac58bdd17ce26a46169389134e315c2a58d6130ce26c4cd9854b095212acccf89b3134e137c4d6979113462314805861f0c4660dc837902cb0cf36b435f89731b3e60dc81696c911e2432c15d8161269211ac73892b11d721494c338d2d324e268c59f953f20763c6c4048f1f26aa26b467b89ab19c24c3cc21924f0e324774a8c5927934e0aecaf389aaaf2326c4cd984a9134e26ac0b09790b36726c4ccf89b3134e66cc265898d336166ae48194df28863e7acd9cbcb2b162f745f399b3167e40ec9aa9843185a4e246138c39292e4d849b48c57320a4dac4d389b10326268ccd58dcb333e26cc4b98dad1be634fc6b088c51356338426896e71b3e0aecac981612576649c51889ad0326463c1a19875335a2692c93d2ad336a112493282190e5661cccd68e7d242a649c92990b504923bbca038eb71a5a148c22d93e92e6966d60b082bb09a2064c4d992ad278e112493292932e2a521c73e852912c60922cd8c9b30e6e))))) (q (q (q (ReplayFast.packedGroup 6 0x26928b3c6c1033e50d48b38485200949d6d2785f11e9a49d29cbc4f925195b5e80c96d7272e25aad85d78520de6b648b4595581526552d84d6df0f220ac2d83c20933a16c1685f9237255555eeaa18a0d2af56c0e82f9aacb60326cc223854727316bfeb9c9858add70aecb755afd9362138422992aeb5f767744d85af9a7fe622a841c9a90b462494841593ba0c24036c0689aab59f099cd6753db93560d149ed5acf89364272a4ac2c92929678629599e0a567269c0ae81df25653f460c594eaa9df40eca775ac98a4a6b22aa0d5411fa2269a903d20713653d1626e94589e9f3d3c7a28764ae633c3c78695052e622692961c9a50c32236c87c541f9f361674a0f539393560cfc9c95451a45a168ca289282b06b4b6caff93c1306a268acf9d9f3258611a28c3c547230d469e8d39ace9fa73f4c5f893892b162f2c5e48a0f17e54d2e4d3934b2019403e4d5980d201d698e77e9a62af4f5e9c4d95271841249c2c18d8311345697e7239a5eae833bf4ba05585ab0a64ead7bd9dd1361687639e9a1caf475e8c4d859ff843a67fabf8c72b2fe168862329a20b41368244d6542d8c2e50b2cefd9df13495f96bf289b0b3af675c4d6534584164d12c3fd87f1359656e787995ab5eb13444d8505d8dba4172d2cc09534b154564309514b4df69bc4d85a43a422690a7bac44b1ee968668819a18b3931e04ce44fd99fb2353ad50daa133d952fea5f9718b5e7025cb0756c3ad8626cad78ce531c9e56aad77ce591caa56aa9e4c04127914ac64309446a9a711c4a6992b0b5db4a5c7369294ae87058415d96db2e8547be4d9897323dd6bae0b09aeab48b1744d225aeb89ae487295ad2b5134d6b96d7289b2b5d313247395ae7899255c2d72d0cb21a16b8e4d884c93009641ec8389aeb48369044d954efa9de63a2d70c31523556b7eaba912aa50f4a1c4d95add935e0c648ab5adb88925ac2d6cd18f2f6a512aaf2d18f2bca26aad6bc3092f656b56b6e87a105596b4e29283112331696e048820d049142d60b085252e5e42d27eccd51294e3f628a7cb4113462d544d2914f2a822fc45f994af34b664aad68c9a5235e3e7c2f89274b59f0aecbf99720a9a739c4a695acdb01a4a729e7c9af06324f3ac83c30d26155976b2e99070266465ad65c27b24a56b2604b824ab58f0b6ca4482a6b58b521c90a5ac389a2589ad60c31108d96afe9138e6b1fcd6af63189abb91be3f22d5cd9f1257b281c95e5ab787fa4b72d5ac08f2c594cee193933ab5675b7c3129182ac53269c2689628b3db67b4b8c5ab19fba5a64a335aaf9362066c22c9220b55b26c4264844728956aaeb82884d2de95ae6b5c8f98ae4f5e149104e8d931a3a32d44c617351216148fb5a89b5125bc442f9726af6f26bc210803d2f6d41164d584c920893dce7b98f7d25cd6aa68c7833f30ea26b2d53c5290a324a428d3c2090576469ad52c393108226b29eac209033205649ea5aa3a20622d2d50d90124ce5c62d4fcfc125596a7622b845909f2483ac74cbdd1352269c5e4926731d16a6ed4182471d6e3ab4ab25a99842e1464ad1532ba3c241e49958f9cafd348dcbf4598ba73e662c7a955158e765452d4bd1011f356a564d9872b12e641c2d49c9af083e148418c92dab43b1b64d0e505d8e7a4172848cf9d062a4242d48c9a3007a047c965593bb27662e2d47d5592b556a360b1830f1fc56a2e6ab9582b5135bc48e95a87a782402ad42c3192ec56a0e7548eb12ac96a06cee89acb4ff23544df5a3d909a26bc18b9a3cb4fb2694b0e8f9900aa3f3285bcf29216d3fa691a8fe8b1d7098c13298eb073e0e9c7ce5a7b909a5b2ab08d3c1135e41f4b0792db23f25842a7fc3952ea1574604c95d129fd69e60b782e704bd69de31c863734eb41bc7cd90a526813a36426926c9d233a447465a73862a4162a7fd26b29fd69c60b395c6b4df139c19f9530a9e726bc42694f2b4db132c82359a5934a0474cd25a6b82ae3f8ab94c0ab2e5169a674991aaaf47139cbd15a678f7241dad32c7b72411575e80595d72bdd698e35d9476a33305848cc57f986265fe2968c3c1078e4b42bc0c9b10a8e5e02c14c8c5118e60a44d55a619f32424cd2fd5772d51583e4d7960f25bd3a364d78e992c1e4472cf6d35d13522f7c5f399ec9d2f308461d9496b053268c16198289d0f3a1cb608e971d1e4b7a743ce871d1a4b7ad2ec9a30bbe2314834511d9d323a4496f4ef39de23bcc75c8f9d094a3eac88e5a5b8e1a07b44d45a5987fa029c08e931cb4af0c641ea5a55934a1efc30c85a32cd1694e2a396c8b3ef1474cfb593ba0764d745f3990118464d34c9d951ab4a3136c95458df93461774c6f9068b14f269408e98a6b0b361646dd5a4f91c617c444452b3a566269ad26d785088e4a4ad25c08d2b9d69264d28b572a0a56228d6d2652359691e4d8843f09c24abad22c5ed24f94a8e4d692a314624282cffce4320a6531604892d2ab572fc45f995ab134e499c4d494c533fd690e88a8665250556c64d987372b614b0e7548eb12585690639b928cb47f26cc4b89792b47b5c141fc95feb4770854aa75a398432553aa88c9a705925442ae4d5c9135568de4b985ef0edd66eecdd89b0b46b08ec11896f29f6f48947db5a33926a24f48985543857a0824aa153a1a01622ecc16c8072c11546e81d935d17ce) (ReplayFast.packedGroup 6 0x1e74a8f9786a83f507c4d45b198a2641aaa75c4c929d5503626484e709814b864d7851b082e4b82c18d2a129ce6c52c9dd93b3061457675c8eaf244d6c564d5923d301a48d497e5b0fa85a26a2802d06f36393cb615182a52d5e26aa7b1d93723b95f3ebe789aaaf670c2cbd95655807e59527bed65929a55abeb5789b0b3b30cfcba989a909ce6762abec1592af9608e5ef89a913462cfcaa598229e6326943dd863128f548364d584d1067e5fcac92c31732496ade4d78095356d46368c6920d1e623e7ac41d44f310549d64d7852906325182d62c33f358a26b2a2fc33f28bd6b168c791d2a12b132484a4f8fa7824e828b3c30f233162f64d384d124ca0584c5e51e9935e34bc89091e8aa1354244d7529fad363e6482b9755861e62b2835c53120d54f269e489a6afb7151cbed54e5832e0d14a7254238ed63d0c3b159cd93621324ce64f1d8a52149428a89af109a4a1a904c9a90e12165498758799352165c384905ab2f7245ccbd5a65b4ca61e490455cdab9a26b2d8fc5f3111a2222c8bd3891fa6562c9ae8bdd322e2f22974c97b0fda23f2c1dc0d3006e697a913c9a9244e27748624ee7841e45ea8eac4c9136139de73b8edb23aa3b9ac2ed4af30ba56aab3cc7372cf16b367ee85069fb33ef4a304ee190ae6c7292ed5ad24ba4ff2a3cd4792b393b9e7738ee09f530b1c7dc5159a2b23ea47ec56a191365a82c2bd2110f6a0aaa88ec97d0d7e48229cac97b33714a9e83791e2aa5f568ca975a9981326a62948c08b013e4b4a9d9c04f1f993f46268905f1fa1643e15d990eb31f136c27289bca39347242a386310c4a2694cc789a2b2633e64932982ea39347244d987912be21e2c3cb86310c6e18e431289a520de268c16199312766132c3c88637136618e48378631134a472431289a332621e2c3ca879721165b6c4d182c3134a26bc4d981932f4a42944b992912e7a68f435e92a6a7675e7cb6d884d214a25cc35e89af354e1dac0b093b30132091cd1e9394a95b077c0ae81b8a54f26bc953908d02c61d1c9ef9591295a1daca449a59062244728e4c4cb0f2218dc31c86250c620a7c14b82892be21e543cb89a3136641bc4d290d1337a26bc9d99495135e26cc85281932392077c35e9856a39341f44d990a51f4a26944d783b7356a26cc8e49a3d2bfe41641889a7ca39314a4d4a5857a54e4234c2b55d5a31e26ac2688041248d69e68c29a78ae9726b421883292e953c5e42b88d710123c5c45c8f17135620243f688d7278257544c789b123921324d6695d5131a26ac8e497851362067cb0587ed131e488491b880930762694264944b06864ba491b8809307626940cf84c91f426c7c16f8e9b1d46590c4d188c5243a26bad8fd48731154ba6b4c94e8b59b26a42d08925260a0cfcbad9acca39357544c689b1131e26ac40487ed11ae3e848e48f1903524ba4d8f8809135657544c6898f23923c644d881a925d23c749e088d71f420cfc409839328461b544d39755253e3b34cd6542393621fb44d4942305be016c8b38fe6b63f4c1491b8925244226a416f9b1ea8936bbcab04f1d93621fb446b883120e648dc19f912ea5d34ba44d38f1d11ae1fb478b91c91e3257544d8898d0352263c4d588091f4251244d494231f1e4aa41a19ac4a5d33c7446b87ed1e2e472478c95d5136206a44c789ab10123bfc77d944f1352508c954833f260a4ba448e8f87131e26144c488d712e2215cd2387ed24ea26942fd95a5111249e48008f7d1ec63e7c4df86b7122244c278ec9b1099226aa8e4c9b127823c5c4d588090fda235c8e495d5131a26c44c7898513123c5c4d5897110ae3e840cf8f1d067e28bc1a19a471e5a0b7cd8f9221246e40143609b0f362a5a62d87c98d131e43ea796c9b110121fb446b8fa1134a167cc1d902525d249d448e8f2d1f0e26940cf85fb2b4a22243218f7d13463e7cd87915ca39326a42d08925204a4c14418980d067e0e4c9fe5b15a90e622ad8fd26501ae43ea7c7c9a5242217ec93c4f1dabaa26344c789ab1012235c4d8819f0fda3e84264912f2896508c932859f134a035ca7455d59e2e3bf477d95d4b59b26ac9828831204a0e4cd66539784324e5a78bc8091f423bfc77e86230c72540478b8f1d134a3e3cd8f89b10a8e283445593c113465b7c4d588d712e2215cd8b9b152d924a348e48343363547264d889ab09925e143f691c92f0a26ac3f68971281a26c44d59785208a0dcc9d8540d935e4ec4b05886506f60de4a069a43111147268e49570b63f3e844048f171f1e4f044d889ab0fda235cd8f948706866c644d489252ef25c5c4188393118641144d75b1fadbe188c31c8efd1dfe540478b8f1d136226944d19467281a484415e82acb63b25c4b618a6b25196c6e15e94870561472691b9304b62f484416f940cae2f3e3c45589b12e2e6c5a7c7c9b1101242a44c48985131e6c5ad88c37b36216c5e77e8eff2a02269431c862313463c7478b96df135620243f688d712e2215cd8b8831260a6c644d4940d0d7e1ebc908930f336a3e3c4d390db23ae532c8e493b722a96c6677e8eff2a02269431c96df29d16c5e49294e913516c5610c82bd36116c4e36086bf2c25436e2f990db1111565eacb963eb6230de4941515d934a1adc8ae85fb24f21d9c90882192c856c3ea449464b61b5e14a205275a4ea)) (q (ReplayFast.packedGroup 6 0x26c4dbb957b141a139c84d821904260854935929506464354b1d9115340d66d6a5f903116aa40ec59f80cd256a26b421889a905be016cdaa89b1297e40c45aa89ad1352016c81d8b3f0f420334b6e9b77141a584ccda909b1d46526acdac9a9033e5732a4dc21524d56d5681d8b3f20626d545aa52b5b6f226cca5f903b167e18fc32388df135626c495a9b77131e402cd93968b2f4a4f3a95ad4bf20762cfc3239b791366442c4d8918f1356237c31f903116aa562cb6e89a7207a010495a949b20762cfc4d580410c8e442c404918f11be18fc8188b552dba26c426899b50b46237cdc159b5b1ee0474cda900b364e5a2cbd290a5258e6adc4d78fa5078a6dea95ac4d132022f9c5ee818b256a4ae4ad381c32a624aa4750898f20166c9cb4597a5258e495cd5b89af078a3b3408e961d01fd66d64d884d120762cfc8188b552dba263c4c680cd032666d4bef9127242266aa885d10b30e96de6a5f89b136f226ac4d39b811362269c81d8b3f20622d54b6e978f280a606adc1c7bf281d6e064d89b81068626aadc0c9b13702151c4d8845703264ab2dc0c4d113556dfe4d6843100b60c8c273834925296df62d188df281d6dee07f830d2c396de62a39b77a97e40ec59f903116aa562c3d080cd29d26dd64d48bdd24ce6d4adb9c7a50f42306462b9b719d2e6412c4dd4971872626c6165b6fb37a49b2c89c79d0f3e644c4d34f5f9ebe3d6c987565f8576597a8f6d583315647b2d27c88d349d6db62a488b6b6d726c4bf28a4134dd6da615d9272b6cf463cb195b659c9e395cb905af3a0fa6bcc7ce54efa9de4d3adb1c3f9135d6d8619f99d6b6bf0cfcd045a818e0a1ad47888f0d24f6416c4929a80a0432d5c4d289a32a0a4082bbcc9ad0fda2494bbc53dd935e0eec9ee537387663e647ee9ab4a6df4dbc9b990111a05567eacf89a4b6bb016c2739294b6b726b446f87e92de24c12b89c9252e256d6681d9354b6af4ef497d5afd93621344d7e5b55823a029c08d591fb23e26b2da9cbe732016d4622e8dbab69f26bc7e795feb41f268c462861f341d3e463a1874f24f93e167ca8f851f2226fada6d03120762d5cda5c61916816d263ad875d22ed4bd61a192f4b68f26a43d990e6a4bb1494ce854198f6a5062b24c9ab068a5922965d2cb248e4972c37d86f13456d1616882dd137968b691b97e69def3bdcba89a2cb6871c344d35b41857a0ab2d74dae913555f46be89184b67f1e2c3c688b0a28b26bc4239144b0972314c255b3d8e124bbad9dcc39189d6ce6c9b98c2ae9b1accba65a55a22a6952814c9a50f7e40a2d9bc98d2c656cd623e84811fcd49ee369927ab35754f4bf392ad246e5e144b986bf33556ccea009a14b0bb5dfcc2e5b31a3264dead97c9af07661464b075b2d935603448ca905f061a5082d95c5d52a296ca646188bf21c56c9e21089af2782213445b57e5afca26c2a7cc91d29f15f96273833f2fc95a2e426968ab64b5e1491b847f12096c8e21789bcaca314c4b28598db31a26ca9f0c32327c1507e40390d2a5772634b7c51e9908e47a44d7580da4ce269aa8fd22d25456c76d8e89b2a3d3215c42d943a9e4f3c9c975552f83ce1c744d358c79cb239544d3815b27a2631a748c5292cb159fe4d7967f012e3a4498e5415935e026428c9906b21b22d453c88b2ab6b5e14d1f5317a62e56d44d984471361608e1c583912e4156d6ada95f1304603447428e7d01ae268c4d2898d10ae236cb7d88b713564f04d6e50359b765ccc22f9658b0474c5cc1195b510ae263498b95f111b65be445b918f278240d44d85823934a036493289b0a06b11242259265206a3974ad489aeab6b4c5cada8447136160764d38e6582c239c2adad5b50e6e26cabb0c15f2ec166c69de8319062a53cccd84ecf9d9e39947cc581b934e0584c0d53658d825b3a9efc9a709ae4f7aadac9ab05460a9498b89b10892112c8ca9699134a2d54ada8b3f26ba268caa58fc535424e24613936126d24d9422389b3131a358421f8dad1be6372c69f829d050e3384c0e942d13522f7cc11945f184626b49208e8d26da26bc18c990d1362111c4d9945f135a3a344d78319131a112c51e9785282a26c4a2f89ad1f463a1473e922f21826804b785415a4ca417c7d08e5d258e5f1cd0090a4b21b6434bdf96e7282a3a1473e9795049254bc5e4845f35e2546c6cf8dbb23d1505618c89b1088e26cc4c6942d1352517c4d6844b147a499482f8e5d258e5f1c430885f280268529efd3df134d607698b8a3d088e5e14151829d050e269cc5e987102c23a1473e8e7104a6092475b908b240f26bc83e960ea6cb26c422389b3131a3c7298bc2a5053a4c5c4c693649e5b65ec2395abf935241f4d5f804f09ca4fbcab25317a62e269406689a301ae26ac796918f054a0a74af89207135e26c4517905f02b24872903c8c52c6622cc4289206a62f26ac7969317067e26c298bc9ad262e26ac796918f2be2263446f9abd23a622d4b8293c1303a26c482f8e7d35b94f7e9ef93d720fa00fca0a581d935a237caf88f2d231e4c5c4c691d310be399415282a3053a0a1c4d68fa52af226ac4d8981d357a26bca8f9579280259e2c0ed81d301a393472489a73262055c95d81bb24416036c06941ea62f0a9414e93170a2a26cab55d6ab13516c862948515250d5c5e91b92aeaa3f) (q (ReplayFast.packedGroup 6 0xb7c02d84e708626d54b209a1b209e4f44ae38ea9037146464d6903116aa26a402d843136aa57d2a7ed7f51791698e62b9039019a60b416d932eae332f240c989b0a98f0d04a639719298e4d749c493610682698c7218c57058660ec0c894fd30662f7491689a517ce6a84613936926da3a5c60c981b13521eec36997691366464435f923722ed5c6681c935d27124d847219369184e5c64c1d9b74a98f40c45aa80572c9626c2c16cc2d26c24d9c9b4924d18323092d31d35d27124d847218bc9297e309c9b4936d248260ecc748c22ac4358840fc81fb3215699e9a899c2b51b48644d54f5b887e3d6c84c5a1d887e55c423c9348a22f124c9a4583993522494b4f59ff9c9267fa7adcf5b307169de35d95c0a5e724744869838b0b73c84c2d5ab9935248443609ab8b5c31324d705ba39f566372daedb5d13596b7e79c8f9aaedf26a4492976f1fea3e7acecc4512b9557b6af68631134957b6af689b0a7c33a3cb4b57539d7645eab03d607135d57c69599058abdb57b431289a2a5935c5c964560787f2581adccc24704ee1daaaf6d5ed13554b2648388fb1e87124c23955edabda3d0cc5289af08420eccbc78099282a639cce98f9925926cbcdcc907c9e8757b44d78f43135a0cfc1d995f113525784ba993e133b248dcbc79adeb3b33d0c4d685472be257b44d789a92bc25d4ccec833f08621afc3da86370c7241bc39b897337464bcca11575389f2116422b93371f3255d4c514f43888e26a435f87b52bda26bc31b863920de151c39b89731e86249435f86370c7241bc36e94090dc25d4cadb9a770fd2488451795eb277a23ec23c852908e53d0e9799423135224943da87371e863d7479297fb1f3d4bceaf689af0a8e4deaaf6c5470e6e25ccaf689ab0c4a268cbc7884d25e626acbc7884d314a18dc31c99a1232614a4cee84c92ac626b488b8fa50d7a6874d468f98a5e718dc31c89a920de1ed435f84470992508c97989730e6e26a435f87b52846132422386390c6e66844ad895f0a5241bc4c6854734ce2494d319609305a445ca639933068a5d4cca452f393521ed44d68431067e6764dd1923725356e8e4d486bf31926e8c7ed5a639352249439b86bf0f6a508c7829a630dba058c7a198c9092611c288bd60934ee3e9c9de95cb1f313f5627284351fa96e8e9168ff2b2ff26a4492997eabdb57b447888f32c1157b642695ed0a5257aaaf6c447041e02bc299854712e657c428383bd077e18c431295ed13466744dd189a90d7e445c2a3820f0a66141c1de83bf0c6218944d19ba312e657b44d589a9124a1afc3da8547041e14cc28386251346674431c86370c620efc057873712e657c426492f31346151c10785330a0e0efc1de83d7290a13244d1820f33a257ac4d486bf2056394c18a91f508e61284d19502b93521afc3da91031346263439b90591f3a00f4a9993c120564e844038fa534c61b747cc8fcb22de095c7e652f3a5e63b4c9169605228e095ca488fcb212242f4a3b4ed3935245dc85f86e1279266ea88bc9ad0862445c769923724be056477389ab36be4612769c9ad0862445c4d487b533a24bcc7ce8ed3245a015c8bb90bf0dc250fc4d34ed3935a0c7c21880af2c0a451c95182d705d2095c0918ed31db63b6484e9348a4bf26b42188f9924d6015ccd2925f228d427684e94cca5e76694979922d217e269add1dba323595016a029930b1e3269402d98f0b74f26a43da930cb74b3b5c2355ba3934a62944d55ba19cae393c15e9185012608249295439ae9e50e2a1dc9b320a650ea988c7a326216e7eb8989a8b6831684b1c9b1713460334da05b9da31e22e2dcdc9a5019a445adccc15302ca1164971527b9e163c1c3da86bf24f56e5e06694e89e4f3c9c9825b95af0a4882dc9cfc125513f0ea5489a8b22364447e198f2b2ab09941fe9954ab8b151cb224e6f9cde5712b37d66f37235c144d95b8f934a033482c9124a21b26344c7986913613d0e49290a72a9a25cc35f8f251e863d748868906afcf26c44d597e709a2539401c83712c4d620e7cd86a931056b7e4d8854735bd4e9628c854708a6141ac23d8f3308e40449d25b8d9ea6641ed78977f31854f3e4d78421279d5ec6bd89906b7171efc35c9212a8f7269431585f528f540a64d288db20516e267cc803934c14cd639d9334afdb25ecbf65157935e02448ab5483a7123f4cac5935d17ba520c5e4555f9346026421082bd2abd5db619f819f2819594622985472ca150fe932943eabe7268c31295f2a11726cc8458a7d2ed96e1e2948513352a6e1683789b2ae1f1cf43dd970eaca3085cb285b8181324682cd5c9752c3b432c9464ecdaede2984b4f4ea1a082152c86c5b7b96da2dacb3a96652da16c3ecee9b0eb56f3c7c78d905ab707353c44f8d50aca30eccb2856139352016cb0952bda57a3f9aa4dccf7135a4dbc9ba98992dcd3a8e265816104923ef4be75a07862a3e72d2fcf9924d600d4d2f563b872e53fa94ad0a521a16ddebc29aeab36b521c8c052ef8b2e4bbacd9c97533655ff60c584cb22d96d8e0c4909aaecb0474bb25b7d8f7e6df295ad2b513615e96bd2884d36c65ff295ad2b5297e40ec59f89ab134e5b740c9981ab6f341bcd4a52b5a97e40c45aa92b5135a10c4dbc89b320762cfcac596dd0f420334cda926732022f9c5ee82df00b6) (ReplayFast.packedGroup 6 0x26c27c7c9911f1d424e849929eb5f33924d7c56b7931a5adaa41c6d30f5a1e6c3cc5a7791e669dadbec61936f96dbe4c89b6e9d9b3b344d457a590ae5e92db2ce5536c949d64b19274aafb082cabe55a1ab4226aabaac33d2ea96c661d99b18a8bf517c4d85acf8a3a6b3a9cdd39b13656c2610c9b08b0770d04c1d511d8a664472770cee113656ad61da9ab4ae831ce4ba057b9af7226ca8a9c0d9068a069c8a9533590a64cd29e1c5f50e6a4f0a9cbd785272d68560cf93c6ab8f3384d505b71a6d26dc2d31d2652d616dc6db897bcb5436a844d889a700825542d50daa134c6571cd0a9483322e619aae3d38926ba40ec5a0903116aa2d5c7e98bdd17be571cd4489b3339e26c2ae3d38926ba40c45ab88df20762d04c8b89b334f65422d44d42d0da6237cb87873f351168569c4935d20762d048188b5516ae3f4c5ee9a151366673c4d85aa1b4c64d84d508c1934c6571c81c936d18ae525c60c95c72072315c4d89a6326da3fecb8c89b320420af4b8c89b3221a1c9494389b312c65422a4bcc2d292e63a44d85aa1984a4da481c936d1d2e315cd508c57136256045ab8b55339e26a43699712b54326c44d9898d057a6a844d9898d057a2d5c5aa863111be0334d939a15168240ec9ae94bf36ea2f24daa8193135e6af4ba295d527a254b2d50d03126ba52fcd5099ed36ea2f24b5b819f008213448e48b4129fa3f1446f9675262e6c9c8c189af357a57540b093d10371685646f8631131a685436c86db23ee4294a8a864521d956064d89581185a30e462796f72986310c2a3903126ba52fcd5099ed31826dd45e487b5134a3cc40cf9afd09a264ac2d187530eae1d6498b8fc5124a49ecb768b4132ea0734c13942cab035c64ac0582da0624d72c74d8e9305a673c4d9898d369a405ac16cb552062405c4c69b00b1d36dd49ae903113521b4cb898b56a02f1e74a5f99ed17921b4c8e4994ea0432134b3793ceae33067c15e8547262e500a7fdc9a90da63fec4d497192ed2263461396b720413fee4d98ffb2e2626a27fdc9a516ae3fec80b9031184e63a4c165581b6ea3fecac0935ca0434084c16cc232481571e60c9a632b8e60b4b3482bd2fc65c644d857e3936626c42a38ffb16aa40c498b935d2fc66dd2b34c9b104120af4abd89a516aa40c49ae94bf33da6dd45e487bf0b465194a9597a90a965b7c06980d11366237cb3492650e566c9c3b093452d7a6cb44d74ffbb39e405cdba8bc92b155c66392879d131a5c64da694bf33da2f248e49418b69b1c943ce903120766d345ab8b410f6e3fec46f86d90db64294c2891f6ae331e744d49b750da6653cda6935cb4c726b4d3197192b164e24a63935f135a698c98b97192b164e249b092b534c65c64ac59389135a531cca489a72b6663c44d88547339e26a4dba97692b8e309c9b69497313630b40d29314b1e3698cca489ad262e5c64ac5938916ae40c4a5f95c7184e4db49209497184630b4c7898e8a56b3064612936926da3a5ca5f903120766d345ab8b41256a40f49c48c19184a3a5cc6089b0a07b26cc4c687372cf240f4dba942d1f820b7c4d8833f232140f64d9898d2cf20af481e86e130354d7e5aa9031297e571c613936d1d2e490460c8c231fde4d7c15e8b5520624c5c4d8833f0a8e5f8cc7497812326115c22c808d26794d7eac5938916aa40c4a5f95c726da309c74b8c19134a4d7c4d9898d134a2d5481894bf2b164e2461395c726da3a5c60c87252482308c31894c713522f7cc8a93550f3a453cb3c89b11f826c3c4d79a1b2c154d7e4d99769134e0104aa889b09fdf30b49269b3ab183673c4d48bdd36ea2f9c4d398c1202e30b461c5315842e14ccbc79057262956ce4d89a6313662634ca489a70f3a1c944d695cd1352067c02d82df09ce4784ad99a011fde1edc9af86db290a42942fa8f91250d52164d995b3131a1c94a13885f21a13fbe4d689b109ce0b7c02d833f34c64c5c2188feeb4031c9478086d90d525d02ad9c6390c6e56cc8379a00ab9b2634d59c79d0e4a506488095b3ab6e263439b89732c1257b4478928cb293698c39282bd329226cc4c695b30f6a26c40c9908b135e6acca0d981aab67698cca480410e4a0af44d693172e32562c9c489a917be52a40c482df17ce6404ae38c2726da490461195b320622d5c84589af08420264bb280ff0212573419f89b0ab9b57344d85949935a531cca4833f136165264d897812f1e464a857c3152469698eb8c958b2712315c81c95c7305a52fc8188b552af626c2b8cc9ad2e320cfc4d8571997965c649ae938926c2698c85789ad179265245e589ad34c626c4cee89af1792472498b971926ba4e24a6397e534de2644d0d99ed2d6a6d52ca4db6b136542be4d49b75184e4da49b694971d2e49046168c19184642bc4c697692d6e4082857d317136226cc5e481930a8e5bb412e90ae9d534e24ae3d361184e4da2d0dd361184e4da49b6949724ca4e746165b55a3062f22a56c4d72959525e6138c39292d53f64d28b572a0a3f12d31d71926ba4e249b08bc9179626b4a638c57207260b49b48c2736ea26c40c4820905860b6415880d124ca69bab8ccbc9058601044d6903116aa0334b8c89b109a2698c4d6971929fa26cc4d89b4d20622d54066903b16822f2cdaa898d2d696d564d482df2321698ed318fd317ba)))) (q (q (ReplayFast.packedGroup 6 0x12ac254923720ba151c4d9829f051228342a593170e6e43b44d4863113663e94b7e9599134e055cc1792230d824a1cca290a4adfb622c0ac82592df943b6a62963eb5fb4174939829f141a4c5c4d593b1298a4992b67cf9924ca69b282ed2730a8e26cc82e89a30a960d2c14f96cf262e47dc14485252ec25c8418f9afd21da545cd3d8a0d258a403431889ab0992608cac995a12c8243249e09798a1db41744d19273141a4c5c1a596cf0a4a0a7c8fb82892ec25c84d7e92c5201a3ebc31892370952139c4d595a12b264f043d08f4721d96bf61a58e5b13561324d7e505d8696417472d95c8a0bb592c4d556cf9f4249cc2a389b3052e28342a5872f2d9e4a1c82e9a5f24e6151c4d98a0d2ed2544282ec9a909ce01647f386c112e61edc86893c30bea1d243b75a5f934649cc2a5854713661cbcb678fa10c62697c2fa9446b4bf26cc39790d0ad9f49cc2a389b30e5e39147d08e430c62476c14b8a0d0a964c5c430885f214a41bcb678fa110c241bc8528e451c864c5cd2f8fa1214a217c430872f0c625da472f905d134e644c0b184cb2ad5697e4d484e700b2697c7f39365134d5b3e4d1879f1cbe26a427380591fce1b04b6789a7371226aa939d31724e6460c10c821f142e0884111926b1366422c4d791db2c7e68c4c4e97692fce269ac4ed1830442087c93582991352139c8975a31934a015c80157e79f324c5cbf35183a3060cfc4d55183a4e6460c98b9a31313a392422581a527aa26a4ae6943f134d62768c1872f313a422c4d794c52c7d68c693991830e5e263498b9a3128066c3c93991830e5e263498b94031346189493d87b528356c3e4d189af361e6774da689a8b463269c26595931355500e7238e43280668c44d49769134949ce98b820924e6268c15e970f135e476c29294c501324974dc0957524a65e1c159826124d6565c16e912f23ee1364b8f907d2a160c5caa9589d888e14ccc4e5b9b934a10c4dcd570fa4e6268c8c1898d13560cfc264970f1356132419f9183109a49cc4d19ba1057a263410493170c626c1c39b9182b60f3c74d83904f246a0c541879a2b202a47dc01e93c1083a109c805952924ca3e64aba988b1d360acc12a917aae1f26942189b9b36d21cdc78e50af93560e2c8575b6993566e8415e8209360e5c7c82790aeaa53268c15e8209011a4b3c9298e692a525902cd8d2372ae149ce93989af33626da4b8759b1b3ba26a2db3c19305760acadb4d273135e460c4c69b690c4a6d9c16c82810522450ccd88291050226ac26496b7303966c6b5b89ab09922634312968b118a6d9c10489a7303666fc0b0926f201a66c478e87830f1e185c4d496ff264e42ec7de925326f209947d79245235e1ad4dd359b19356606c31288c50992269c0b0926f201a5bfccdf87bb04125d84751919b2cb20924cd8865d248a3ef47f4878526355c3e8c18209262e5c3c15d96b7134d5c3e15981932d6e269adb4d183262e2694db496b7134d6d364d29183262e6da4b5b89a6b6d3064cdb45017832649c2939d273067e26aa939d1db262e0824a62957524e6405c9e389aaa02f476c98b8209298a49ec2929183131a405c4d584c9369a5c3c8528fa13009405eae29183131a56c2939d27b23b64c5c10494c52aea460c4d2927305765adc4d35b4d899255d410489a72b266364a028255321d49ee8ed931704125314aba89a909ce44ba864d2072c224322a62c0ad076a5312cbbc9af10a665dabbec52926865df4a4654bd84da1274a5e5afd93560e2cc60c3152479530e4d78f792986257c87e54c3a5323dbc97d50ed93521eec3698f56a3ef069ca8655c584465712d73c43f09be0cfcd7352cf93460af496758eb82c6144cc05519fa33e63ac4d551839366083c9cd57d184ca465cbe858b18a3a62c29d9c9a5023e4ecaa7ec43f2691610ebc297a2b09f63740939138b2f723f4cbd984ea07740ecc8098432e6e6d62a01d577057a500a95ed2bd135167b67a995ab31ad58764b9961cabab651cbe498b936ab4534b8c54bf9352016c16f91e0b64f26945aa954b2b115c4ec80951d2061579ec6b951d269d58a6b148eb12bcd42264d683292111560602d9176ac2726a416f9612a3cb48b485f594593521b7cca24f779df626b4b788f76a28b14a48a2557faafe1e848f258e9a62e0acaa7fd4ff07364612d05d905293553fea7f9a0aa4c34984a6551b3935a49ac8d98f98a21b6d64c6b546fa8de5152810c8d710b22222b91c61f2e455c6661698d69ff7463c19f89ad11ae3c9a89dc9bd2ea244eaa4bc471144611b276ed8072eba3b72c73d8e72735648e7419922a06340c4c8098432e6e65bac33d82d17ce610cdba8bcb32dd3f0e82198db1796499c7e18bc8b6e34d8cdb84fc5b05a3f12c22cd193089656668c9958b0833464c20536f9a2e6562b74d6e926dd645eb748d04adcf5b9c9b7529fadce3412bdfcc4d2f7d62e662698b89fa73f4c61258839fa6309a9b0cfd326c14e269c48c249def4e246135357a7124d82aa0d54126ad4d3eaa0934ea0875504611503ba076410a9aed03b26b940c68189042a2f345e491b929ab43b68744d84ef19de23bdad79daf3135d6856d0a89b09eb75e147ad570f8db25c3acd5d9ab1365401680289b2b12b6254c41543fa87e26c2dadcf0536b5503619f940ca9d710fca755b03b606) (q (ReplayFast.packedGroup 6 0x6a8c40d88fb2f0a4f1cd3696b1068602acb4c9470aacb26aca0989af1442539c312956513615fcebf998c51d0e3e72ab2c9af0a2626ac3799211245a062c7c1956534d6111c83c9135135a1b04af292370f6e543c4d7910f224626942899aad360639fc0558e832c1e0f64941550f931a22d4459881b2a1d504e3c69412ad4b3c848305413a82626aab7ac9af0632144c96d5413935e504c9eb83192de9504e4d886f3242248b40c59079282626bc0c599bf06321344b5284ad35d539fe257905f1cfe443a9c8d391201d504e4d5941335ea0914a5c5af58f3e504c31286f303126bd4908922d218a41e41229317135e0c644d89211245a4c04d41831913623ef4908922d20fa00fc739958d095a12bcc099a6d2d0265e2d41da831d5e11a2b40cfcd011e196c8305413935e504c9eb90eaa82726c4a0989b30de64844916818920f26bd493a92871f06139426d89ad2d0226bc18c930aad0326cc430922d218a26bc87593170a423f3cd4a978520de167c4d28fcd025641f4d418eaf2165504e4d89413135552e64d793d70c4a48443cf922d25ba4b6ca5c8fbd062641849e8865b2d024c5c7e6541389a226bc31292110f3e0c64289905b088e4c04a099a6b1d266a147de9a691dba417c01f8e7d011e39fc73d8e6320c2196c8264f8383164392834c18924224c5cb75505b935e0c64289930aa0ff4c5c62b4f879362151c2239ad911616b0ed6189aab1cf639c4d95449a69e3d4c67089ab312e51247f650df8a4a695aacfc7bb2b3d406607780f124a5477e8cb94fcaaff3bf477f957eb08b21344ac5499985a1caca4c5739ae72447c34b9858aa4f65aca9398449fcf4534be455cb98325752c60c9ab09926302c29d911135568febc29a3ea70733ac67b952319fe34cccac8d4927064e1c6ac8d5b2593492c69f8d429e4f26b43f48f26a6034b6caff92df13463ef4a73879f26015b5e4d88e491c8a063ca1f52b3934e132c9595013a31e440c4584fe3a31e4f044594f959fde306474b529f99d24a7aac0d22d2b015036223940ca30f0ecc8c351d5845655d2ce9db5931ae3d4c67a89ad312e6dec7f6546799d64812b7ec9ad1dfe3c0c7829a75277a4294b7e8fa728ce57b44c699a120164f0443599d3135a3bfc7818f0534ea4ef48529467334257b44c6900b10d614a49e0946123aa25cc47887e90a8e26ac223886b1f2a14a49de84c91fc65c5c2399013239a244c12096d6b3a74f74ce95467935a3bfc7818f0534ea4ef4b7e85471f4e067c4d584c9088e519c4d685472592111cb7e819f1e0a3bfc8528f0313561324b8b9a75277a201c7d39b5b245a614c22384c90a8e592c7ee95cb2e11614eccd89a2a8cf2694b57834533b26ac2964c9ab088e151cb7e91d5033e26bc28a8973135a3bfc7818f0534ea4ef440390a511e21fa4d4284c908e64b24b8b9107239a1b0435f9013121a1264a339b5b30a648b427282e11fcd614e4d783b3277a26b446f98531e4e477c80c87dd21be210c7c398751172268cb6f842120fe3ea4da75467935a5bf47828eff1e0669d49de89a51f4e151c264819f28ce111c2a3822b04525ac2a33d46733b25a628eac9ab2dfa13842298547033e4882d40d05720d55bf6b7e9a81135223c44b991d513553d0e9088f46a3ab1afc4d689250fd2241c9de84530a2a47547a156fd935a3bfc7818f0534e96a064d489ad0fd223c449290d6a487132c92150d792e6435abe2c3b52f8967e69e088b89d773aeccfc58b581ae0854c5a4f4785622834156541981da03a41b457a189c25e829f5c9a7031613449f554b79a7e5c2ac26d84d1356493c4d657cbaf9626aa89dd6b320226102a16c19f135250b40c989a6b74f40ecdba8bcaaf830ca429b84312f814ffe7cc93ff2a53056490e5b9ba4ce6bf6cb798d6aa1b26ac4d182c90082135c965586797ba619ac0ed85d31ad43b6cb598452023404467f532f85b2034499752bb8c624aea732c9a705763992939d273141a0a244d584c921da60749398a0d262e26ac19f90ed2a1a0e447298e511c9e13242a39afd135e66f42a59a05053e0a5c14485430a8a67744d486d337366bf44d7927333ba26a42a396b713656e6e4d19b9b007a405491a86310f764f0420e830f201654a49328f99311605643609b05245a590491b84d9374e5d4489d870d296d6da64d280af1fc943b64d584c9067e49cc2a39afd135e66f42a59a0513660a7c8769b6913466dbcb6c941924e66bf44d799bd0a966da44d196d90a8e26ccd0289ab067e1324876968b366e2314db7829f052e0a2450685430a8a4c5c3c187870f1e6b9c7a389af1346231419f99dd13526a049169003318a1974b7e9378b5036a0482d870920d23ef42ee8f829e8f269ccdf816124de4034c378f471f7a494c9bc963b1f5e0c7cc6295d7245a26a4811905aa8334a1c78e94192efa636425594c2a833269ccee87a1283226a2a61da0923093e0ebb59378a0d31c2c383873f135e268c462906930de3e0c2c290d320de3d9ca6191c51e9a532ab7ecfbd2cf56da6939854b0a8e26ccd7e89af337a68144d5833f09926da439b8f1ca1db1e443128f1d36d2268abbec16109965df4bfb5afda4e60a7c14b931735fa68c487694c52c7d4e8e4d584c9208a589c9e093a2a1db112c0ac9595135541769d889aab5fb26acd7e84e724e6) (ReplayFast.packedGroup 6 0x38c07396969f0f16644d284c907661e7c0cf922d262e0b7c7e6898d0b3226947908625088e144cd6c8f87281a3c8c8b49401347a57c2cced835330216644d289ab136213243cf819f135e189491b94172e2e6abc1a18345262e3f749b9999d330566064d783b313566604abf90971e3239bcc1a89b10c4a26ac8468f5111be205c8af4f5192e626343929b0b32ea3d448528f86a2bf269416f86ed135e0ecc0cf84470a264c5c8af557f936226ac0cf9237088e488284bc9af076642343cf87250c4a26ac3cc898d330166767de96a4a81b111ca0697171e4d39be7378547136139be4d589b11cde26bc7e0999c9cdf26c473789af0e5e086484b4e6f935e1894846879f0f32088c4c69096b06b26ac4d889ad067e139c916819f0a8e4c5ca1a9aaf2552115cb20835706b60d4c9ee9a60b4e369c47ce508d8e4a504ab2dc9af0a26596a8e7d1cf1f3d67c6c799958a5fb26bc210808f20b53c8e79196a525fa3ef49175231a95e47aaa23cce921d9596e4d789ab06325bd48229ae91d26596ad66d8db328d690e9029846a73316644d298a52d4b3c8cb52598193626ab4cc0910ea1db645c876583da0de49a2a09c9ab282626ccc1e918f1362151cd5654138f6e26aca09983d1e36269c9cc9a0121494e669cc898d136260f478d918f0c4a484491692870a525f6426493171f9a690c881961924ea3a3c8d597852b614e664d5983d1362151c8c79aacb07b26ac3db89b1307a4c5c2649399135e0c64d6689b3131a18943799211245a511cb3783b52c5e22cc9f39a432b72539c7d092652f8a46ac23584af2461511e91692110de64e644d79acd136626c40cf9317307a3f342a185450f120c64a0989a7288e5e14255907933e247849f7908d306a14a4d4a5835931a60d4737960f2bfe55fc8525447a45a48449cc89af359a26cc4c6862513624c5c7e684c90632504c4d394470a4a48b49088fcd134a26bc312879f2eba39bcd0090a51e264c041fc907d20b204b497e5447935e22cc9f3975d1cdd690e4d29a43288e4342c1ec9b109926b344d9898d0c4a067cd238dad28be33d44d686f317be4d84a098bc916ae40c4c41936932de372c6f99399135e448469789a7242248b46cf9317307a59bcbcc9b3f250e58bc91488c91ac23ffc7cb881112ba527c67096851a7e34346168fef26da636c9ba924d0f5630d488999cb30b24df4a1498a8b07b4c5c4d8819f28be4e644d78319307a1494bc2922d24223f344d689a5359a26cc4c68625033e4e644d79413134e1bcc3d587b92b626804d4a90a51f423c4c932930101560ff41fc83f728e24cacd5184db095a539c460922f208a56a4d74922501ce20fc1d6934b203e0ebac1edacd136626c40cf945f135a4e644d79211262e1324d2386f30a4a457e4d884c92e2e48b47e689af063226944c686252eba11ac7379aa322be22d44599283103602acc1e96b11e263a6c98090c51cea41f2737c9af29ce4b6c83e98131cdd58be88196529cdf39bcb175acd8f6e6b32761d26d2c1d55fe7de957eb2db493ccb6522b9362114c9155acd9362151c4d593991362111c0cf9211245a4884b5784e509b60d141a189af0632144c1d99317359a3f747e6852b05663b0c9369a932d264b6a936c3d907be4a0a9ccc625273226c44d5926d13226ab41a18625366e0d14c73539993662634b19526d9362111ccee89ad24da66f49cc54d59362111ca6a53998c4a6cdc9cc54139362504c845854720d1504e3129211245a26bca0983b32cde26cc4c6956513563e0cb0c94e71fc6440c3339799318a4f4498b95b89f0726bca0983b3136626347c189b0a853208ca1496449f0759bc1d883b507664a1c29496ceaacb26bca0983b313662634b3786250de6484491692870a525594a739799135a3e0c4d8556587620ed44d896cf93560c649ed96cea82726c4a0989af1356107c20c956503c2079489a8991131a26cccf091b6a26b44d44d985471356504cab289af0832107c89a89b303c20794cf09122b27b5f24c9e51b7936626bc0ef81e324221edc4d291b71faa5c928dbd207046646da89ac9ab09a2504c4d78a212aca4f5c50381df29ce18943799211245a1edc4d29135231e3c6cbf9918f09c2422495e900b2a62215cd9a990cafe75c9cbf993e710c26e1a89ac7b7282626bc4d58421083e2884ab293d703ca539c31286f3242222cc8af913535724294dc39a0127224c02b93cf1b1032402c40a950790c260f2c86c48326514e467909390b57326944d786250f3e48b478982a525fa4c042a28fcd0a3662ca89ad1352826539c8af8625116622d44d7841f14421064ab293d7140e07840ef81e31042206cd5c84e1331e60f4789851b26016ae6379922d35721894a7388b5103620843db89a535466434908950712fa5c9cab3843f1fa24cb2b93d72711f5541e379922d35721894a7388b5103620843db89a535466434a8383f101565ff4910834524c944d6bf289acb07b25cc852906f30793f460558fd0ac8b33d4cb657fdaffa25cc47d599d888e6674b22556593621bcc908922d2aca062483c89ab135e12acd7557f3935a269421889ab2fe626baab2c9b1135e149491692110de63e0c4d69565136626340c490c50d8244d483c9237282626bc4d58a2129ce18943db897334d6463c40a97fd11f569ae4d2922d116a))) (q (ReplayFast.packedGroup 6 0x5312a9dd53b13616b9ed7389b0aa83410caa05b959f826e52abec4452af960ee721983aae833c04ba054179f82505a821d03b208551aea358f98ad4b5a946994fc59f8a640282ad11326fd5ce6bc2912aabe7268c46295f2b5ff6bfc3489738b307660c4d8843f20aa47244d7896333065e1442695eab40326ac18c9648a39341548e49a01330626c4223879d2f0a2634ad8886110be4294adb94011f4259e493291e7134947264d391c9058641543979427211626344d899832f0a067cd4a89730a5260942249607262e28f49599539294a41f4aff84632b224994a43946aa3932f2cac59357167e40ec77b9369134642343cf90550e5e509c84599832f0a26346f989b1134e4724a549121352a25ccad885291b3e6094430885f262e496c3db8e5f1b962f7cdac98db248226ac18c940f284e41544c689ab0632269c4d891c90e5e660cbc28973304a6a54294908b033e0a249ef9301201a4f4aa07d7e5135a237ca078ce126da3584bcf8cf5249a268c6978dad1a7e30b4a678c35309a672c9b89067222665ac9be8d471ab24e1ca2d96ad1c9e39547499617240e539ca2e8fbd1e52447a92dd983134a26c422489a7262e26ac80d819f24b60b7cc87525b934a26c4cc1942720aa263422593170e5e25cc2249785304a6a54294908b134e067c14489ab27be406cb0780911f31509ecc18447136149b69369b2ea0ab26c4cc1844713654b9e4d692e714e6415280dc05529c94eb626184db255d5bd67e796f4accf2134b335b37898e14842128fa8b307660cd9b95091355660ecc189a3275a406cd009b37135e1cbc4d8898d0c4a6b64a1393e724b622cc4d593c1063211ac1209460b307268c9d6901b34026cdc4d7872f1362152c312925b330626b44d583192c6e463c5398809214a4f9c8059619235647e4a305637b66e26bc80d93ad3402268c4d8862524b6660c4d689ab06325adc14b854b0e5e4c5c0cf963709c255c4a1391d3302a26944d793e72c5e3f8cbae93e12f9958ded9b89af20364eb4d0089a3136218942a3925b13560c6414b854b0f3a1cbc98b908d2c6e42949eb9583135e0c64312854b0e5e42949f38fe308d60904a305583a7ce43449e085d5235664ecc289582a84f1894397886110be4294a1394132c6d4f869f09460ab0758bcac156378db658dacc1c9b1033e139c9d889aaa75b269cd9b89af35d626aab7ac4192de96cde80d872f2116406c426898d1362151cd6c9b3733ba26b48e999cf13494ebe26489aab66f26c480d854735b2268c3129b36a0376c044d8525b899226aaac1c9a5014e04a493157a1887e14dc190848f2f415c2e6d68d3f2e164ea4ac18da31b62532490591292082496c80d8dbf275e36ec6de8ec3275968dea2a9a36abe33e1c8ee5a3db4b23e728b4cb41349150361ed96b8b03b60747a95697a3264882791d8dd1b7d5526ac1915f2a915daea57977f2ed54eee69f93baa24733a480859718ef21daadc1d8f320914eee9dd90111a8d656669f938126fa351c8908d2d288d40469b7901132b146f68de9b8332e16e4e5b6869916d54c7eac18dbb1b7a3554761c917094657a29cccb6d16d664dc34c98d4adcb30b467a89ad322263ccdbd939eb2e365c4b7254b59a9e35448af8f87296949b64d2907d009e49b2bc6c5152f1a4242aa4d8f32a9160564d2804f302a3f32b52cf53322333ac67f9910af1b1454bc64f2798861dfc62056eb9cb2395cbe54f879e0e3c24c264f219e1e3c44c26515f9c9e3944be5599d99c2511abb5d76b2b55660697e9b02a96f52dcac14ffb8fda3fea84bdaef32556c96d92944a9e333c6461a5079a9b649fad7ec9a7179252bcd7e53d7931a429445952db936625c4bcd50ebb3ba26c2dc3c03924c95016a44816928096beea118f9eae4f651c7f3545b9b5a6134b99945aae7b611c699571397ce5c4ad85cdbb36a2637422d8e92a93f2694173949e9e33410ca8e98dab06b111cb5753e1814e4f828e7d455239d6c96d9292a8a11b26ac846879f245a18944d8983513661cbc0cf898d0f323c643769b0b052e0a94b9e97272206208446f881b35f64a0ab93d8350f3e42344d9872f0c4a26343cc8f19211626bc4d5831913621324916819f0dda6c2c14b82a52e7a0a24b9394e7370e5c1485290eb0db24f7adc3c9b3131a25cc397908b135e18944d59287348243449f388b124ea5e142ea9515231e57647478fccae7b26cc397908b135e26344d684e7067e4784b2099d7209e25cc8ed973d135e5c1485288611f4a1b64dc389a7240e022cdc4573da51a5e14b055b0b8f3e4234c1a89b30e5e18944c687991e32422c4d8819f135648b4a2f89ad262e6c2c881882111be206cd7d9470b61726bc18c89b312e61bb478c898d033e18949169b0b2b625cfcb9e90a50db2269cb9394e725b60fdc1fd93df27ae0a0416282b720f16beea8391152562434283cd98f20f15c9eb9388b4a1d743ac12292dab06b60d44d89afb135a3a34d8058359362151c4d898351356425ccc08599333a205c8af8f20b33b26ac4d89981306a16644d79097333a3e1c916879f033e269426483b30c4a4c5c16f8fcd2dd63c9c7d185d52d4a4e6428c80e723263b0c98f56ebadd6269a793c6d928025bc479384e7067e6e4a790cf21135e0ecc312879f0a260c648918f23260210841ec83df20b6) (q (ReplayFast.packedGroup 6 0x6914b72cecd32f54e964d794c5260154a64d389a913465adc6978b3f26ba30649c49ba71d2e4d5c5ee8bc936b230844d489a724ce651c61698d72f7e4dac9599113135613246cf89af19ea26b44d18c572baa66746708ce919fe3584a9489ad1352268c4d389ab2c7213244d783190a4a25d442b93a5134626b44d489ab219a358426489af087e48740ac953b23ce417a9d2c9250fda1afc47e9099215a48742398f2d1f46187cd228159122a3e7c82f93a4aa5334fccac912128da5a54b5694731b5a53049c792d3134a479ca9489a90d7e25cc4d68925134e26bc8f396e52f0a1124aba90fb24226952b72c9af23ce26a44d689251b5a44844d189a72c72358462b9267179213246cf8d2f17ba2cfc90e9a9f02c63b34dcf907b16ae5b946998d432222368ca648db11b964ab4a4e95751b7e3e9cbcf911eaa530d1482f92652a514b4e4d486bf124a168c3df90beb4ab65d42cd90bea8e713244d789ad135210fcb6a921d02b251cc1a2905f2f8a521c04891e734aa4b4aa39c43f099226b44d48925353e51cc4d285a30f7e1864dbe88df237e603c7995473935e479c98053a5b53e3b32a9dc43f10ae26b446b89a9134643344ba89a709922cfc4929a9f2a763b340d393a516ae168c3df8f590bf66df47cf8f7328e55e7e89f8f9aa7a741bccba5301899210fcb6a93ff2aea0d1495653df92ea24943f686bf20de241a9d2c4c9135e10fc90e815921c2372c697935d18324e24dd38e9717ba2f24dac8c211352269c9339947185a635cbdf8c572baa66749ab936b2566444c18c8d9f19ea26b449295711d9a5dd4c7d9657322234ccc85821720a64e92cd0cd332821597e29282092f2a597ac2fd5d52f925624c9b92f6b33326a42cd9998acaf30647a99b3934cd504674f89aeb2174484cc05519985a30d4be495192ba96e9e9ae9ba6b4cb34bc4d792b334c9695eb1c9894af7726cc42b97bab69f26cc42b89752d9164264d9897532115e6e4d989752f356996cce9113281d64264249288a75b048c4d255bd8ef256f2a29d45321c9503e69f9121281d61164b1872b12e66112a2bc08f24e9600e1c89802a5774454b8853f5a6b23a829f9d91113556bde6749959277656daa07d37d281d4e36900938cac9b2fc45f996832b5607c4b265b1f908e6c7a7f8cdbb1b7a654c8ee89131fe16abe0df9220b4776134c4b58e79356443c4d8854731ce60ec19f943323260344d1d58e79362151cd56910f1362639cd57884d2b8e33d4d7b819f0a8e085cb21921127e61cac9fa94cf309a4dd44d6897305be2d5416982e12576372ca2b8c57231e0d141a18a2f333635845a08d9f088e4884b8b93ad037e0714c849a6517e25c4c69f8ce11dee3fbcc8290672d666d3c1d984210a266cdc7e7809934ad6d3e696996b27025a54da794dd3116415ada7c4470a8e586cda78d3f1b5a30b462b990b282251b4ac496ad31b65304b2b938f19d233fcc79970b312e4e7c5e4985f241d6d3e2868fa8b55f443c4d8819f0a8e085cb2182d305c226bc1d989b10a8e6abc2898319366e136cda758e7b60226c2d32c8df108e17ecd8f9a651ff651d2d28c9b1098a6942a7dc8db29f569962fd897b34c9679e46d884733cd6c7e4bd9b1eab7f54ccb4495beb1eb5a3cbe5826b31e950d62a39434a1d7033484d5457ab1660b45e4945716a94bf697e903aa0f317bc83c5a658d6e409c10c9a64a7e7088cbd457a7b1aa51b295dc9b123a3067c9155b1f8fda235cd8f5691ad224042d02d691227566decdb8f9eb5ef26c4ce789a4ac9b103c20989bca21f443cb269af7135959368879983108e59344d9898d340959364d885471356443c4d8964d23a2111cd6c998325766ab41a297a6a3a3660c42399dd0a8e26ac2239ad9033e660c2fd87b70e4a236c26491d3131647449f9564da21e593487589acac9b660c88788472c9a26cc4c69a04ac9b26ac4d2910f136262942a399832c9a6ab41a198e6ac9b593442389631e2e6682a07d69524b557b62899a56a3a3261c4c8971723a1443ecc1910f0e5e57b4d1f89b0abdb26c40cf95ed09ce4ec44d555edb306443c4d68857135e263439793e713560c6421089b11e2e68fc26495ed2666576404a9460abdb215c4c686372bda401274fd12121174dfccae93872115509e9009426a71b4e3486c5981a6fe6574adb5aafb55e6602887c9b3135e0ecc4d989b10a8e26cc4d889af221e3a7c4d552fdaa3a6d4a74fc9af0a26602c74f92fd3605397e6a18f87319d3f16818951d1f89496ea36908aabff4d648205129a25252969c7961721c236b2a9cd1112416368ca6458bba41634ccc5d94c8a393368c8e452b399c25b9ab03d3811a865a549b3908ba7165ab490094c1284f43646e1938cab6f5a54b56938b298248046e19041271b482c9ac547fa8fe4e32af5d47f1b69585eb0b938ca393585c6da53699a92356a9c0cd4727014d9e6a38d5aa6c74d8c9b35357a6ae4da29b0d36126d148066f99200a6b737cc9ad53599be64d62c80cdf5240153fe6fa9358a4fb3ef493e4ef1931a26cada0c6d5368160f6c1e89b2ac3b58744d94ef59dea3bc2b3fce8b2cfa59fad1fc447347d567eacf89a4a563187c958563bac7653fa7bbcefd1eed6d6e7819b5ab5f33914d7c534da0864d32d9bc543366d47de1a591f6ae47213cb9154c5841a) (ReplayFast.packedGroup 6 0x4844b7089a51cba168c46f9ac330fe46c2774c9ab099226bc18c94e50a4a26b44d18ee9128e252c22399d92ec651ccb70900b29ce4f7482f965b1d0a56a2a39d4e5134e26ac4d189ad135258e4a399502a36353848d84e859cba414a774c9ad1352268c4d389ab1dd258e460c8b3f374e30845ee8bc936b2315c93395d51a5e4d749c49b711d2e6414959911329ca26bc86595031f4e10fcaca81592d3243346708d3f32b23a12da7c9710fda24947ad8f2caa071cec76290ca9dd326a44d389ab29ca26b44d1873b2c72432ca398ec58fd23bb27efc2bb1fbd3bb6837962b924a435ad22cce91b3e34fccac93bb2242350cb4a96ad222244a2a72d4e5360226c2a72d4e5262e26c4d2294e505360a1415089af13560c6429285430a8a1324b158bc902c25e54d75934335a611a49328eed1cba06e47628ee9137a1064b67562b935a26a44d194e5348a26bcbf7963924ce151c6b0829b050a26ac6978b3f26ba30649c49ba72c566dc474b99052566444c2928d9f19ea30845ee9b592a065754db29761333a6d3cbe58d3f22424e04a368dcb2d2a5ab489491111a8634ccc798cff19c233a2d22da45262e5392a9dd53926b16916a7289af348a26c44d689a9134658e44d789ab0632539429284c92a76085c223980b33b2601c0b196510766461c4be92d30d7e2494b7e907b134a3e6c06b80d9227e66ec82f96b91f823facb725a45afde26c2a9dc9a929ca26ac9338d2f167e4d7460c9389374e315cdb88e97320a4acc88989af135a30845ee953b135253944d584c9135a268cb7089af0a4a235c42b9a450b4666544d689a329ca26ac4d789a9219a035c9805995b4ee2494cca89710fda463cb7892e71f4617dc93e888907fe3dccb0783b12aea6014b5780d91eb64004d68553b9a7e44849be8e8525a636b46cf89a91ac234bc59f935d18324e24dd39b711d2e64149599113135e44849be96950992499c18c852518422f744d28b5701ae03649329aeb2b2a5d745e4815936b25a6482f97c52baa6b5cd79999d326e51b4d3396ad29824e3c8df4e859b9626bc8908d6109920c642928d9f1a5e26b459f89a3087e43849f1930117923a1473e91e736b248bc4d295d5221666748c7946d2ae25dd4adb5a45935a268ca7289a9135633842649267135e0c646978b3f26ba30649c49ba718ae3a5cc82852519ea30845ee89a501ae03649329aeb2b2a11ccbae8bc902b26d6482f95d52ae266746748cff348a3b8c4d584c9135e0c64bba8dcb1ac234bc59f935d18324e24dd38c5736e23a5cc8292b3222614946cf90e12a76591c24684dd32165c84c6752519fce5462bf7c525134e132c0b09ad303260aecbca8e6524de397493297ef290e11ac92896592bf944a66cf8da32bd65324905935922523a82a72d4e5360226c2a72c9b1135626bca7289a913465adcc0754e5934e6bacc5dc9a709921494ac9979524c9603ec078547135613244d78525135a26a44d1854b141a58e4c5d8bc935d6058415d97952f0a499401c94e5124a06e4916870d135225cc35f928d261e1b4485258bb9a5e2cfc9ae8c1927126e9c62b9b711d2e64149599113135a26a44d1980f2c723584506854b24ce151c4d58d9f135e33d46108bdd36b25754cce9b4f1a7e44849c0946d2d2a5ab4a8194c51b9662ec6d694c1271e503c9008dbb1b7a3a8448b891526b247ac90594c91b4644446a18d333222699c9698b56b177372c26489af0632367c21f90e12afa699482f977525555c86104967322be5a9cb9055039ac234bc59f935d18324e24dd38e9718ae641461089a924ce2f74dac95d5333a26bc4d189ad2c726dc49599113369e448469f946d2d5a367c9c09695141a15142a1854b0a8e33d461698d71b965ddc6d692d329824e3cd3289a516ae48048e595031d426444c5d9358aeef372c26483191b3e10fc870921d281e0564bba92d325562694c7dd1e720bd6d3e697999d1ac228342a285430a96151c26489af063214946cf8cf5135a235c42b8fff1b96463c4038ce119d233fcda798fb1b5a69dc49289710fda3e6c946861f2f0a401cbae8f2d25426ba4ab0977731e64774cd05b4f99ea26b42a58fff19c233a467f8807231e372c42b88d71a5e66746b08a0d0a8a150c2a389af0a4a367c60c8c2d369e25d4cd598d72f0a11cc95592372eea3b8c94799c71a6650443f686bf21a2654c30f85f9211e551c44487af1f0963ee1048cf519d233fc6e58d2f333a26bc2928d9f087e4384a7e848b091a5d74955977531f611dca088d3331e659ccda298f4b38f63ccc2999c71ea5603e4d889ab135e14944d689a913461324c079aeb27c66b4c4929715337247944d689af35d614949f199b908966b4c4d4898d3512064c93889a4a3cb5314ac99264ae2b14944d4819305765e54b8a98bd30ae1afc8f294e4b01f269cc0789a72a5226ac26489af063226b44d193a5298a4b4cbcf89a5068a0d0caba9ac6b37326a44929785099225cc3da86bf21ae66e4cba87e91f821b4ca0499991f466e1c990580f93525adc4d151bf9ac2367c67a99111a66350c8888da329924d6c82093591b96482abcfd4c5135258e4492852512e61afc96989a505b643ec7e081a7034a55d476697c524ca4f642398feb21ae65ec89f906eb48b215c3f68971135258e449286bf213242b42399a9f0c3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23144269503237e152cb4851bfaca234b459f935d18324e24dd38e9718ae641461089a9134e499c5ee8bc936b25754cce9b712566444c4d189ad29ca451449296390d7e486c69f938116ae26946d68d9f19ea26ac9cc93871ac25ab4a60938f237e145410b84471b966dec7e081a7034a3b34cd18c2d31ae595cc88970b19c2674a863cfeb2c556dee4d189ad29ca45144d38dcb1832315cb288d2d17922cfcdd38c211352499c5ee9b592baa2d5c4d58cf526ba4e2474b9905333a2494b1c86bf243634fc9cc91bf2dfa111c10b85151b3e36b46b096ad29826dc4959911327024e1c26488c5255a463c1a29b7b3346431c7d299d932ee58c2dbdcdad271e35845ab89a518322cfcdd38c211352499c62b8bdd36b257546cf96511a5a539467a8ce119d2674c67f9b7b2e1565de7cd93bd127265da8dfcdad167e4d749c49ba71d2e6414cce9b712566444c4d189ad13522494b1c86bf243634fc9c08d9f270e3584b5694c1271e499c5ee8dcb2b6e36ec6de84a3122a245c8f595e934ce46fa90dd6cd215969564d4892521f645b490882db34a94516a7289a3118a21344d69145243655f430c88df324e22e290dd145134a5f6c5ab81610996064c21f94e513462cfc9ae8c1927126e9c62b9b711d2e641495996511a5a444c67a89ad18422f744d489ab2436372ca9e8d610a96150c2a29777210230b4b108c19167e6e9c6109145032626944d189ad29ca26aca9e854b2eee42046168c35118a213480586230c3e35846e584cb087e058490d97db16ae4d749c48c5736e23a5cc8292b32ca234b48898cf517ba26a4933985f33126674c5f9651134653944d6947d135562fe69f8ce119d233fcc5f8d332776350cd7c9ae520de35449a08867205958865e599bf1cca63fcdac962125ee5464cce99111a666574d7c93ab19c25202c5fcb57134a3064c7998bf22be3e1cc615819ab125f24d9cdb9336714516a7289a7228a268c462861927f226b446f957d1352168c21f884d0f7e4cd44d584c935526a7c492981927c96876908914ab5f35ab46cf937f22224e1c89451459352269c4d689a32c725394462884d1356132449289730d7e45142a585472016187c8379ae526821fa49de8907092653f28a2c9a3135a5394b2889a7135635845ee8c1919ea315c6968bc91352499c59f9ba718426d64aea935d27123a5cc82999d36e24acc889947d1a7e4e64b568d9f27025a542648dcb16ae269421f9145087e035cd7c84c9034a6872d7cd6b135f248828a2d1451a66350cb68906b22515b466b096511a5a53944d691113516353c6a894a72752229cb6894e51aa2353c45389a9134e2284a6586bf135a249460c99bb0b363b3492a8fc12f2166ee5ab89a51352269c9338bc918ae33d45ee8b3f31aa64dcd338ce1312d451667a8c1936f633fc6708ce8b43b55d482f830f343951f64d48925099258e421f88c52d9a4f7c837849329fa4ef4d3a86d10e725d04a3e8ecd02c6418c8a29496a7332d5c4d28b3f134651b49b38d431a664e64c88506b8a2a085c83583bd077e55d4cdd95dd24414e669cc9a66a63f367c69f93bb2702350cb5696952b6e4c7c894584dad5a6a2c8945a4fb49e6132dbdccf536f626b2b28d65113615ddeb70968b14e658cadbdd91131e66decd33565193565944a7289ad1352268cc4497772b8a465c2a599bd118a58e4805861f2fa1465e4d689ab3112465c96989a4afa33b14d725ac99b765ccc22f82653591465e4d189ad29ca59444d598892eee14948f382db232e5f4487d577793524b4c4d2884d118a58e4bbb95030a965a42bbbd1e70a4a26a4b1c9503232e5f444b989a90d7e249487d9211217e166ccba97852cbd5a462a3900b0c3e4342c44c9a731766baabe8c0d924ca597a8cbc9a92c721afc4b98319099224947e081a7034a55d476697c524ca4bd42398feb1dda44fccbd565fab2a0564b5857ef934e5fbcd69965eaca326b4b2889ab134a14949f192d3134d55f62a588df34f559464d5965105b60824b6a91e72aea1494264843f063255f49ff84732d32454c246848b232e43ec7a397d1012e1514c4496a6b40b4cd4b7859d3967e6d646168c1931ae33d44d199d31e4e523cc2698973317662c7859656aca330b4a7289a31356231442696d523ce55d46b09651167e4d7460c9389374e315cdb88e97320a4acc67a89ad18422f744d48525099210fc18c93e32c8e4ffc23989a717923e841a291530926499cdac96af25ee5754c6b854b331268147a9900b3222187cb4893df2eed3b3e1dc83bb2ae962fe67a8ce1374e308461a97c919d233fc4d68bdd135263ccc5f9b7b2b113f7ec6b948f1ea552065ee948135de674aa40ccf5135a2f744d498972902674aa9ec9b12a7a064c1a2834333595c9eaba969921f56be6109848735f1509ec8898f31ea63e1c7909634abd757aca3f9426a4a3546492897272a265502774d1eb269d53964d89b0129ca1cdc4d889af1356539429289ad1352268c7749aeb27c662ecb1c95029dd334bc59f935d18324e24dd38e9718ae641461089a9134e499c5ee8bc936b25754cce89ad13463ba4b1c8d61141a152c2a389ab135e6dc4959911329ca1cec39c95032de23ffcbbb4ee99356539410c89af0a4a26b44d489a31dd2249415d979503266bac90a8fdf2de662ec22592651d9e) (ReplayFast.packedGroup 6 0x26a4b5b8c5736e23a5cc8286bf2b82526c889924b1842499c5ee89b1134a649c5e49b592baa6674a72833f1b5a6b54c558d32b5ab269416d82091b3e66042189b6935aa26944d48dbb31ba477413280a52d8a3a3cca691b523b245e40b1845b04955f7ebef90cb0b0a44f2ce6c33f3399617ec3989af136253944d188c530be4cd430c93f91f6226acccfc33f333d3ec64d5987330be26bc4d188c50c324fe4969933513521efc6b08dcb0d7e25cc42694e5136239f462b8c19167e0cfc2648fb11a5a4d749c49ba736e23a5cc82949b222633dc69f89a924ce26bc6108bdd03262f24dac95d5333a66249c095389f634f1c95491432e5a3eec81790bf3192165ca278f9f1ed624447b0890b264a22e47d8898534fd673602883912145617e4d594e5134a2d5c6b08dcb13521afc4b989af134623144268b3f26ba30649c49ba71d2e26c4c398e7d18ae6414db88d3f24ce34b46cf8c2117ba0cfc264985f0a2a111cbed8217339a5fa4b579a9f1792069c0d299a336b2415c8498c2d2baa58b47d180d70156662cb748fbd19d6444c87693812d2a4e644a1906f0c4654fc9a38f1b2eb23d1a9cccd3f1b5a34b44d78d9f11f64e644d2881f362e6c429ccccf72a464e64b5694c1271e6484b85585f9362539419f89a508622d5c6b08dcb13521afc4b98b3f26ba30649c49ba71d2e26bcc398e7d18ae6414db88d3f24ce34b46108bdd30be26c426494e5067e26942188d611b9626a435f8973135e268c462884d167e4d7460c9389374e3a5cc398e7d18ae6414db892671a5a30845ee8fc103262f24dac95d52dd2444ccf18cf7124a58e4b4f95032d225e14837929b1f46187c89f9723341e0decaba900b222a5b041878989130a1a6c34e934922aa65eca65881f261d5a466968b3f26ba30649c49ba71d2e53944d889af30e639f462b990536e230844d4926717ba064c5e49b592baa5ba48898fc116ae26946b08dcb1a7e36b46cf89a32d2234b459f935d27126e9c74b990536e25ba48898dad1352499c4d78bdd13466e4c7669a6719ee33aca91999d33124c7ab48d69113521afc4b988fb29be58e4a81880f103e207483891bb23ae4c3c4ad895f13125cec7cf569199ee6674cc4938127325a44adb8f6334cd617eb5793c72286112422588fb2d3243ec90882db217e30b4916881f186a631467b949b30be6674cc49113270254e2ca6c9a90d7e1c24792930f24226532cf1cb57134a34fc6d68d2d135e367c59f999d33124e049cc96912b6e699c6dd8dbd2cea64dcc24573bae76438accfc44713521efc35f897309925fa4d4f98cbaeae41bcc6459a3888e069c0d299a29cfb26a4b5b89a2b0e726c4a7289a730e610fca205873a9ca26c44d789a70996064cd869873337e058415d926f1346269430c8e7d12e61cdc4c696872376111c9564e7d935239f446286bf12e61efca2098cb067e26aac65c9a709960584937900d2dfe26a48a192a929be240cc65999f204665d47cf846124aa0864cf186571d4539f615d819302c2082489392151cba095c1288e7d287d632e4d4871931953dc63f38f71260d61ce4d394e52fea25cc4d394e52dae26c44d79441361a064c224969930e646ec4c699ad306626aac5fcfbd0cbe5f3ab10daf1326e480ac93c20905b64852c46c95b311958c6cf391aeb7171ce4dc556579832625cb75915f2f964bdcb2b5651a88e62acb285977b2d6549cb75915f25ee5f22ce9d2112b0167b6b4c9a30a21b2f7488689a8a4372cfc90d89a2a06b447c81a96dd310d57ae9bf91112d2a57aab2bd6751fd96c9e59f9b27134556862509af2a34f082429282bb216a469c1e195a0a7c714949f14fdf9832477488f9af11fbd529e60c94a730ca595ccf6551998326e9c6108bdd1352269c5e59b592a31662e60c8b3f36b2635ccc589a2aa733384c558ce92a71595e79396f72bd154e66d68d3f1b3e54e2a72d4e51366595c2a389b0b22336ec8e58f5332ae53bab2bd4e51366085c9cd89b0b033306459f9ba7184230b461a8bdd135260644d15b7b98322cfcdd38c21186a4d749c48e971346672cbdf9b3929dd6bee7ae9afaa43726945aa954b29dd451667a89ad320a419ccce996b2f923c9cab054e5a9ca26b44d18e8d22896d56ce59b552f7d44364d38bc924ce4432d2acfa32ae963fed7f8b6caa734eec6998d432a714fce9f98d32b0db34fc9dd93812b6d5946699908aaf2326a42cd86bf307246fc7e09790a37f26a449286bf217d68164269a0533355b4e2eb96d2a9c326a449294e0a28b45144d855eb9b4657aac0cd8192a3154e6b4a96ad29824e3cadb92011b7636f482084a3122e4d64af49538a28b53944d689a9134621344629145237e152c2a3900b0c3e188cbe851bfa37e132c0c989a9135a451449294e5109a268cb2885a33336463c8b687bf25a66df44b986bf337e40bcc3656519ac246fc26582bb032626a44d69145124a36b4a728b3f26ba30649c49ba718ae6dc474b990525665944696911319ea30845ee89a3134a2d5cbed96f304121afc6e598ff2de626a435f89730426085410c89ad13565ac482f84492d326952c7fcbcb31fe6d64a8c9989333a5a4478b921ab1c3353c6a894a731c15a466758cff30a64c7e699931ea37f26b44d392d3237d42a6d3b96f1215146fe4d689a91346269cb1c914529ca)) (q (ReplayFast.packedGroup 6 0x28f42238619041235846d685251b3e33a4c8b913b20fe5b743d087a736ca5d848fd8c57209e3dc482290112c322624d648b551346552c4d4926729ca30645ee8b3f1a6634d469791a71792699cb69507fa9ca26c483f927318ad41fe4d194e530e6082476b8619298a26c451e89ab067e41fc59f935d18324e24dd38e9726ae33849b689a92fde499c6108bdd0892112c80b994736aa5b9c674991722766bdc6e58319088e552c6b08dad0a4a367c7b89011321634cc69a92731a5e23149bb91a7310e4fe45e4972711b6215c4b89a77369e51d42fb96f0ae4f6484ac38b5505b6479cb935ac9b2166b24d7f85f125856bde59f935d18324e24dd38e9726ae33849b689a9134653944d898732fde499c6108bdd298a11242259017328e6d54b7389ab06320cfc51e84471dae18641048d611b5a367c9398c572baa33a4c8b913b1b963dc4d7b9ba320fe4834d748391179242e4b134f71a5a662aa80bcb3f36b26c9c80b8bc8a0ff26ac18c8dbb1b7a6b242518915122e3c1c73e54c5a9ca26c4c3982090a4a26ac19f84c92b2a0564a6296dd36ca52ecaec84192d5e55c40d384e309b25d4492980912c7d5316c3989b1135656540ac8163063213249a485252eba26a4a72833f3362268cd4f9aeb17923b5c30c820923b2531483f89711ee24f1cab8828309c61364db29823297657649d184191f7a63e283fcb3f26ba30649c49ba71d2e4d5c670936d1352268ca7289b130e65fbc9338c2117ba6d64ca39b552dce41fcaea8ce9322e44ec4d5924f1dae552c6b091db2b8a5a645aa9a67240a63ccb698ce119d2645c69a8dcb34895316c3989b129ca26ac26491db298a55d48ba50b999c233a4c8b89ab0832268cbf787a118ae5b74a5d924f2a9608246b085251b3e306459f91db2b8a47ec5aa9a67240a63cc85c8e5d2c7e02448d0824d04c2667c8e59139368a6042ccfcdcb35ed60462719810a17342e40d3999eada74b4cc90599fa98a58fa7b8d87b1cfa3dbe94c8f6f1ee139f64d58f9f235e3eac8279830b0bf3b6c9a44f7d8da63f0487d59298c4664a276bc9a505b653944d8987323b649cc8f3957521f60364b4c926502b256544d557efa4e65fba8d4c9a3235e3e7c7a491a89d8336ec89c845f1d813ace6a19af8a1f317c487c5a5baeae41baad4c1610a4a5b3cad481ab34b56e8edd19ac8b0e726c4c399b00a487111c4d392431d663b5c26581610a2a085c0c982bb1ef961cec3989aaacaf662cb2b5873a9ca4edc4d49873135e26c44d1985f1cfa667cbc288f12df64ddc4a0918f2da641bca2789ab099255c491b9756b33f26a44d198731cfa26bcc2f924b1a5a26c4a728c19167e4cd46b09377118a5adc30c918f1b96315c9fc89ab333e656e9ae9389374e6dc49698e97320a526c8898cf713521efc35f89711b5a499c6cf8c2117ba26ac670924f0992419cb96996b30f2632488f9a2d33022f246999b592baa62aab62d97b269139f64d486bf30e6539473e96c5127a250c4d7985f109226c44d189ab067e1324bf4975b118a5b34cad906f0c4654fc8288f1b261e441444194cb21ea3deca784e7d9b5a26bc60c8b3f374e308473e8c57135261cc9338bdd13625b144d297db17926d64aea8d2d26ba4e2474b990536e25ba48898d9f16ae668c616998b30be1afcae08ceb322e4e0c92590ed2a4634cccae992127564074a60938f12e253944d5833f088e372cb5781a7034a518c6b091111b4610c482b8db129926734c5a8f232939518e223833f2fd26b8c47d83bd061e518acd1d6c5136253944d5833f042e111c28a99a32d5d39f673e9872ad8b5b144d559298c3e41bab2bcc19167e268cc4b96571e423eb4b7b9928b03362e4c0c910cad8b2d5c4d289af30be492c6d689a930e6499c69689b11b3e539460c8b3f374e30849ae93891d2e2f744d1833f09921afcb5b96cd18ae6dc4c8296c52f0a6c34bad906f2536372c5e48f17246e6d6467b949b24125754889999d1ac258846b08d2d167e4d7460c9389374e268cc3989a92d6e315cdb88e97320a617c4d796cd2d8a41bc78b949b2226492c610926717ba5394d868bc936b25754cce89b1067e1324bad86bf2f0a4a6c91b920922da06946e58dad35aa62ac6995ad59b3e0cfc264975b134a6b54cc0969923ba10c4191805107224a8ab10cc2d3316548c699995d33026be48ee911f2756523cb1056c5935e617c4d196cd30e626a4b5b86bf118a26c426494e5067e26944b896c52e5a4e544d489b130e6617ca7289af1346358460c8b3f374e3084b628c2d186a34b49ae93892d6e315cdb88e97320a1afcae0949b222633dc5ab89a512e2492c6d692671b3e2f740c98bc9221a662cc5c9523333a34cccae8dcb33026be46dd8dbd275624542508917086247acce692f724054e568a190d70fd64e5406c80d724ca5aba9cad0fb24224e5479297df29455cb6a279417324f1fac86b56c5934661cc4d496b7134a082416d96c51ac2268c4d7987330be372c4d486bf2b8234b459f935d18324e24dd38e972d6e315cc828c2124ce2f744d889a5324e2f24dac95d5333a6dc4a4d91130992539419f8b5712e2492c06c80d735c64994187929b269248dcb9689152fba47ac9a899c32a4634cccae9af932424eaab62c2a71f8235844d189af30e6617c6e58d2d167e4d7460c9389374e) (q (ReplayFast.packedGroup 6 0x268ccd88971118a26a4b6686bf251e649c311953f220a5a2c78d8f1f11fa23448bb930f36921ebc7c699cd250d422eaca815933d967364ad895f137d3d7e4b88dad134a5394218998b249661cccde89a3118a2cfc9ae8c1927126e9c74b935719c24db462b99052dce35842a589ab0992151c5ab8d9f13526064b6686bf19d242a4c8b913b31566dec7af97850956112422593972d8667346e596990a52422c4d29699067e10c4d048a0d09920c648f38ed7236644dc72d83e92bf24a0c8a3984904fe057c743508b9a5a34cc8458dbb1b7a6d4422f98489ebf26a4c39854b1346662c46296cd21521afc4b899bd1ac2315c4d584c929ca0cfc2a389a533624a3cc938fa10c4654fc882968b1e363c7c47e88d11fb63d7c3d790c71b9626945ab9819315634b46998d9f167e4d7460c9389374e3a5c9ab8ce126da6414b738ce9322e44ec9259b7b26fe5a544d486bf12e236b44d194c9211664846dd9859335262044af92092c193a1eb3e8f9ca18f56540ac8ed6b24f41bcc939ae4b3172cfc9ae8c1927126e9c74b935719c24db462b99052dce61cc6b08a0d0a9626aca72833f0a8e2d5c4d28d9f135226bc69798892226499ccc5978509561124225843f1b965a646d690c7331610fc225844930e612acbc289a9135628342a5854729ca215c4b88e872519431e69f99ed0862448476b8c2d30324df47d09153306644dc72d8973288e5a545e490c7281e4ea41ac9b0b2a066092743c971134a5a644d7831909920cfc2188ed71f4244dc72d86bf2a063a1c8b1598b935226ac4d7988924ce2cfc9ae8c1927126e9c74b935719c24db462b99052dce34bc88998731ac253942a38b57134a493c6108bdd35d656545e4815936b257546749917331626ac4d7959502b25394cf69158b31767b4616998b240a63cc6998dcb348945664d789ab2b2a05644d294e523b63b5cb4c91f735ce34bca7289ab249e338460c8b3f374e30844d489af3112499c62b8bdd35d62f24dac95d519d22d5c4d28c2d33164814c798d3326ba4e2474b9905288e0c64264934926ae4db4b73911330e635842a18a0d0a96151419f85471b5a26bc5ab89a51b3e372c9558e9f22b21364c6e99572ab23fb28accd2f135e367c74f8dbd122e128c8ac937f2d2a53266cf995d27565ab488894c11b464e3ca64938cabd7350ca9dd4c11b7636f49c784a3122e4804af4953b21b16396674946d19fe5ab4c7998e52bd56dee5ab89a5185a6dec67b90673032448ac26c405359d4ea667b98731ac2151ca728bdd3156595c69993ab27524da4c26565796ae595c4d255239a5a2cfc9ae8c1927126e9c74b990536e2526c8898d3f19ee26a493398731ac2152c2a389af1b5a367c6108bdd13466d64d7b999d33124e04a9196952b0e2db45b59b93326e599488f98d524b5548e69f8d2d135e36b46cf8ceb2a4634cc9dd96071a8636ec6de8ec335f167b64d282db23b667b476b50c7ac82431c1c45151a9ca10c46cf8c19167e62acb209151202247c4c88940eb09311a4c2491b92cda596413f92629d0f2694b4c852523ce3b5c8d9805723ee0c7c1f08e8730925c0c7ce5123b156448a780cf010e724342c39d4e530e64edc4d55873936261ccd8057ef93521efc35f90bf0b2e65d2c0ccc19167e6e9c6108c2d186a6062c39d873136226acc4489a92fde53143df91612f0a539419f91410992486cb9698790d7e17ec86189a3088e372cdc588db0892112c30c96b718ae25cc6b08c19167e4484c479029258650f42ce995b1f3634bc3f596311ec257da90dc9b122c2111ca7289ab249e2cfc9ae8c1927126e9c74b935719c24db44d197ef135261ccc4496b718ae6414b7394c525a633dc83396b324ce30b46b08dad1b3e30845ee921b23b6112c223978525a626a49ae9389374e3a5c9ab8ce126da6414b7389ab067e493c6108c2d186a1afc4b9843123ce3b5cb4c99cd2aea60cc89b8e5b221a6314c5c92f71ea664846e59016a4376c9c90d95d519d262ac8088dcb30da69146dd8dbd1a6a1284c908f5320963f7a8b0c9a92fde53143df89a30c324504c3989b113566224264831929ca0cfc35f89730a4a5654d4f99b12eba058cbab8f251fea5d048b0906f29463e6c3f08fab0bde39f4aec90c314964f048d454c593465fbcc3989b113566224a6297612f0a26a4a72833f2d6e2694224844b311d5d864d29873136226ac26494e52b2a05648ba81a71dad623eb4c91e71dae55d47d0914321f6435c90887eb110e623adb2c6230c3e64a483fd9271f353b5e8f3963ea98b2d5c4d28b3f26ba30649c49ba71d2e4d5c670936d13465fbc4d49873136226acc4496b718ae6414b7392670992539419f924f184230b461a86bf12e635845ee91db0862479caba916d2286435ca62844708964994b4c983323ee44dc72d90fb17924434908998b217e207cc9098c525ee372cb8d901799d2645c89d920531e634d4d2254c593521afc19f95752286240c26483190a4a5654d4f975d324a0564b4c8f9921f647dc9088f9d1f566322bf7d8731362539460c8b3f374e30845ee89a913465fbca6284490896405c76b9af7a4ce5754b5b8c569daf268c4d494e5136261cc76b94c535ee372c46d8857167e4d7460c9389374e3a5c9ab8ce126da5fbc9338c2117ba11242259017328e6d54b7389ab067e) (ReplayFast.packedGroup 6 0x269459f8ee92f9262e47d792f7326e4d3a92ad255360226c2752cc191d495e5e60c9031184240ccaa095d52f925a0cc104ea5b28e6d52bb6c5472ed950d64d8833f28693ba68188c21167e268c61a97c931723c9c774569b81b243eaabbc2170a2a035c06c96992aee5a6c752988aa50b151ca7454359362139c2239434acdb151cd5657a5863e5e928dcd1b92cda4a12db1d587312d69bec1982bb136269bc22584492d32521cdb14ea582b23a94a4b5255935a26acc3989a524aa26c419f84c909ce067c95495710a9615142a1978508961124bc18431134a5a640cf89ad09ce132419f82df00b65e5cadc9109209e4be40af9a2308d20c641aa89af109a6984b6d9950af0714a429297832059495692a854713614956c3989ad1ebe26aabb6c4472ed93d7e4d8833f355961cec398f5f1366151c4d855a996ae269459f89a32e366ce4a8d4f5f9ebe26acd7394e49ebf61cc7af95a9134626ac96989a709ae26a43df85a3124a1afc92a97011f8261c44b989250c32263c46f9b7d2d16408c4d79b77205d5b0e42496c2a777367c69f93812d2a36b46708ce931564eec69996ad2bd6581aba1d74308d156a64d889ab29ca6b9cad489a730e6263c4d18f5f0c324e4cd3d96fb118a3584a7289a92dfe283415d898f1346186414f9273214e1cdc32c8f1d1d455bfe62b8dcb134626ac4d384d705760584c398a0d24de4034b7f8ce1167e4d7460c911b27126e9c74b936d29ca493c67b9375311234b48898e710a8e2f745e59b592a9630844d4990520ce65accd495d52a324944c7b820916aa395cc5f9378ab53268ca7289ab13525adc62b9ae71362372c6d68f5f134618649c99873131e69ec47088d5118a4fe4ad48d9f1ac253944d5924f19c22cfc9ae8c1922364e24dd38e9726da33dc9ba990520ce5accb7d8d3f1352499ccc58d2d32d64e04b4a938b141a151c264963318422f7490099a921b257549ac9b59364e482c5e486690cbe370c0b09a0f2f9e5304b56946d1a9e3544450886929966adc953598bb0e6151c4d594e5249e338459f935d1832446c9c49ba71d2e4db467b9375320a419cb59898f13463d7c9c996fb1ac230845ee8d9f33162cfcdac9b271792479cc1990b4b3175754c55936f1b96503a85ad26535d556a64d1911f310e1e8c3d39858a72726ac4d7939329ca56a4d7389aaab5356a44d85393b11226c2ad4c9a9134656a4b5b8c56ab5361cc6b095a9131e268c7af8619135e448469f94e51356493c6978cf719c22cfc9ae8c1927126e9c74b990520ce65aca3698730a8615142a3833f1b5a26a4933911b26da4dd48898c2117ba367c4d18dcb2726503cd7c841929ce36ec6de91cb2272350cc108917122a0ad469991af315659ecaea97c91f7a6d6461a8bc9216a30b2ad4c9af134626a4ad4998b2d6e315acc5c9a31ebe186442b9873131e236cb0c96f9231e35849c955a9935662244d852ef93560c64739898f1ac2367caec98dd09ee3a7a9c9c9a924ce53944d5924f1a5e33dc6708b3f26ba30649c49ba71d2e6414833996b22364db49ba9113135e0c64610987317ba367c4d189b11b966b9c2648547208a6ba47f293931b5a0e4c97b92ef0a4a26ac18c8c192baa5f24dac8c35179230b48cc95a8a5df62ac6998e9f23ba19ec38492ee9ebf3d7c4d859c98e6e26a43da93e8a2374e249ab57a7af4e5ab27f2c9ab09920cfc18a838b25413d7e4d18f5f30e6189414f82970512539498b8a0d132226944d589a924e610c4af08fe522361cdc3da96b52a9a3c744d39889268626bcce488c50d323a8a7afc9ab29ca6b9c7af9873331666f44d188c518ae28342a5854716ae2694a7289a9296e11242258dcb2d326064cf69081134e2f249479522b0332694a5b844908965a64c398dcb095636b47af8d3f331666f44d188c5167e4d7460c9389374e3a5c9ab8ce126da315cc8296e71ac2150c506854b0a8a26aca72833f0a8e2d5c4d48c2d30324a3c6749b7b3156645c89d98e1335234d469699211dae5c1c8a854b7934a52dc05782db331661cc506854b13561324a72833f13464aac84597773621422ea7289ab249e3d7ca5b908b1a5a2cfc9ae8c1927126e9c74b8c57320a338467b906732d64d5c9b696e722264534cc598731ac2150c506854b0a8a132419f854716ae26946e592ab09b266a4be49af7325e62bc4d38bc92a456bde60c8b3f374e30845ee89a913465624aa09af7179563866d68d9f1a86581c9b498e0b35336b469f8ce11b3e33a4c5593bb1a66350cb0398e1b1c26be2a5bc9a91ebe61cccc599bd1346231462b854b0a8e4a3c6e58d9f30e635846708b3f26ba30649c49ba71d2e64144d28b5730324d5c9b696e719d2645c89d99592d2a30b46d68d3f0a9626aca728bdd135233dcdbd98ab27765ab4a609129271e52dc900992121b266a49ac92672416595c6e18bc91b7636f4d7584a3122e34b4af48eb2a51f402c311861f2fa13ace6998eb29ebf26aca729ae7134a5394218998b249661cc4d188c5167e4d7460c9389374e3a5c9ab8ce126da315cc8296e71ac2150c506854b0a8a151c6cf8c2117ba26a46d68f5f04120b6c94784490896372ccf696992ada34b48409a3136d23d1c88989a71792499415a926736b23e8cc2795d521525942947cf5f29ca662cc3999bd0a9626ac264833f0a8e)))) (q (q (ReplayFast.packedGroup 6 0x26c4b52884d118a2f24d23900b2dc2067c16f90fb0a8615149428dcb18ae6234c3989a32d1626944d8884d118a691c80596e132524a1430f862327a962366968b3f26ba306488d8ce120724e245e4903b1d2e6414b7391131b5a21344d1968b118a402cc94988d0c3e188c6b089a716ae26946cf97d11e02478c5ef96f134ea257cdac8fff117664cc43396751a7e656446e8d5119d2511cb03946d2d2a5a1469996ad29824e3c90090d926b2482c6e18dbb2396655cac3920530a54f564268f0123c621c4d3a5a47934a61cc4d8884d134623146b0819f135613246e58b3f26ba306488d8ce118ae40e49c4903b1d2e6414b7382df2d165b1c81a94e9348e597c67a96e101ae036469692652226512c95796b135b20d0cdce815904264f54971984b22060abc61686c112e607240dd81c72dba3ba45ef8bf133c614544a18939246255dc8dc9131277a441cc6f9232ad4b26bc4d289ab30e6479cc9289af134a26c4c3989ab2cbe151cb638ce12d16268c6d696a5135e26948f389b130e626acb2f85472d8e2cfc670968b1f423c5c93299a72b295a96b528f03100e1fa47ff9a431dda2f7ad21cd9f134a61cc4d88d61135e448459f935d1832446c62b903927122f2481d8e97320a5b9c69791131a7e4df4b4a89ab2cbe150c2a28dcb134e2d5cdac967519d2511ca07946d1b7636f48e596ad09422454cab912930ba561cd2156a5b0e65a2c4d589b1134a26bcb2f96a502be058c6d691e70a8e5b1c18c85251ac2372c62b8b3f26ba30649c48bc920763a5cc8289a72236338481c8b571b3e268c4b990cb20f6235c42b9ae50c3e42acb0c8fd8a0f7669cbc2926508be47bcb9f91531b7641ec9039a6517be025cdac95d4b24b26c426496d527fe138421f83452ae1690ed219048b34f34fc4d789a523ce26c40ac905f02be36b4890965f0a8615149ae8c192236315c81c9389179240ec74b99052dce34bc88983190a4a35840cf84c91b962d5c6cf960b25564d2467a84db32ae40cc674944719fe4dfcb4a9a65334e51b46de8c2d2d5a649424f9721370644a2b52c9af134a479c2a396c7063214940cf84c905be4874234978524ca12ac8a98055345256864d7852512e6432c8f7973f2b4244cab2fc9b129d2035cb2f54eb833e53aa80dd1e7033e499402a963caceb2cfcb3a5ad38a4a6bacbca9ad308964994b4c901ab34f26944d791e72cbe150c2a28dcb224234fc0cf84c91a5e315c9ae8c19271240ec74b990536e25ba488983190a4a36b45ab8d9f2c1611cc67a9a65333a36f48e5946d122a1284cab9af9334e4d3cb528d42acbf067ca7480d924ca597a918c4c90a8e6764d815675a06659d4aeacc19167e2f2481d8c21134e57549188f0f2ed548c660c8b3f179240ec61089a7134640cc91895d4b26f2f2462b8b57134a61cc59f8ee9206630b4c9b8537015e0824bd09a78b23b19ecc8e57e59a7e51b2752d35d18324e245e4903b1d2e30844d38ea533965dacb3a9540ab532cfcdac8c192076308461a95a8ad1726b44d59ae72d1550d64d8843f2c156396cce98e4a3bf13248ef568b9362372c4d5968b30e626b4a1a89b3206a058415d84d703125954bf2884d1346495430c9633231e610cb7d9a7b2206139cd0497431a5a4bdcb6d8d61249e552c67b8b3f26ba30649c499dd18ae69bc5aa8fc51d2e6dc4c829375222625ccbc191bb19c24d0c833918532d65264be499a8ae87135c0b083190a4a5d0abf2d8732d1626ac4d7852535d65e540c482bb09ae05844d689b12fca0cfc273916708964994dc4805900720a6cb20919b0371581e6cf93812d2a350cb0393692d5a54ea819cc19179240ec61089a72a8240ccd3054bb857e52eab45c9ad1356493c67b8b3f26ba30649c48bc920763a5c88d89a7286a26cc4d192550c3261cc81a968b19c24db49ba8d6112e630846d68d9f1362372c19f84c909ce067c95499d72ae215142a197852f066dcc8338ec12d6621349349a7b118a62348dd96d9272e4a2c62b88e111aa68249fc895f25ee5a149dd8cf7167e4d7460c9389179240ec74b911b19c24db49ba96b31842269c4d18873281e59ec9b7865f1d3e62aa9ddcd2d32d64eecbe495d529325bbcdac875b0eaa016c32f8bdf3432438c86b93112ee13a7eb7795d49d835e146cf89af1a5e444ccb5940f1b7636f476084a109460864d74d73f35e56dce30c89b312e66414db98c572cf2690436d86d910be47ba760c9af0632637404b946108323b02b45d873135a26aca1a89b3206a268c92a861912e6552c6d68b3f10ae236cb4596f9116e463ca7389b135d213242738737347e55c2d74c9ad249e34bc67b8ce126ba30649c4903b1d2e315cc82906732d6446c9b69375222626bc2928319136640d44d88dcb0992139c0cf8fe5208a6ba4954957125ee0e3c1c685450a865e142258449272e4a3474f8d3331565f24bcb949916aa0b6402d96991e8e68a4b53904f012e4b8274fc5251ac226cc6cf8e9f25de025c7605035ad8e517c0cf89b0a86b26b44d5943530e54fe64d18619118a4fe481a5a61af92556460c95d52f92523ea47976ab0a763ccc2996eb1e426174ac35109b10e3e7aadccd433673457cc6755a9b1ae56a2bdfcc1916ae40c46108c2d186a2cfc9ae93891d2e26944d199cb2f7e6ce49a74ee998322d5c8188c21186a) (q (ReplayFast.packedGroup 6 0x237cd3d936d13623a340cf89ab109a6aa426496c7284a11242259b33118a442c403880911be69ec4c4898513622134bc2861912e6681486599ab22665e74d2688fb12b62054c8d95a4b6675a64a74591bb23646bacd5c6bd3409572e4d8936d088e572c4d7978513465a944d599ab2b62217c4309b33311166aeb4596a5134618649b695cb135661cccd5819f0892111c26489af06321494bc288df02c20aecbca96cf08d2595493296191f4200e442f94ad2b4166aec39968b13565a9446f89a30c324db4ae59785088e66ac4d798bb2236067c2258449088e13244d783190a4a5e144d1965f05be479cb4c84ab0966499480d8fa122a601548069a2920fa40e4b82885f25be5844ad096dd08d208bc1585039aca6201cb0e511b96aa372c59f935d1832446c6708c572072448469f89731a5e35846d6954b1b3e4e245e4903b1d2e6dccb73911326fa5a548198ce9288e503ca368dbb1b7a5ab48839763122a128c894956129da6bc482487bf31e62f7cac39204b3575be478b8857100e66aaae5cd2f167e4d7460c911b19c2263462b9039271261cc4d196a52a9626ac4d796c72cbe2d547e28e97320a5b9c88995cb224234fc9be8c21136213240cf968b2462372c81a8989130a14949b6861911be35846d68d9f30a6058415d97952caa61a49328ff1185a00e4adb8c35295a6602c29cd2f167e4d7460c911b19c2263462b9039271261cc4d196a52a9626ac4d796c72cbe2d547e28e97320a5b9c88995cb224234fc9be936d136262ec81a8cf52d1648c46e58989130a186446f8d611b5a367c8199853288e2f7ca3687bf302e6bfcadb5981a28a51b2ae5c9af224234bc59f935d1832446c670898d18ae40e49c4987313465a94aa589ab135e5b1cb2f8b551f8a3a5cc8296e7222630849b689b1317613240cf903519ea5a2c9188dcb1312261430c88df1ac236b46cf90cd17be5624c29816129520aecae5965530d233a4a238ff1185a33fccc095e7284e34cac29cd2f26ba306488d90392dce444c5aa89af1b5a367c5e4903319d2511c67f98531a666574c859af91fe24eacd78915f36c54db6b52968b11be26acc3989a326da69ec462884d13625b1cd5493f6a6db26acb4589a32d4a4db44d79aeb134e0c64292861911be26343d096790db61b6485295d32c323f64a8a536d934661ccb4589ab2d4a26bcd7589b12462372c6708b3f26ba306488d9389179240ec74b936d2b2a056418c84c926921494bae8c211a5e18646b08dad2a96367c62b819f320a582cb738cf52226656462b990519c226bc4d8819f2c1633d48338dcb2b2a056418c84c926921494bae8d2f0c32237c6b08dad1b3e597cb6385470a8a401c8f3905f255648dc26d8f7722a60154b1e9763281e4514cb58c351a165bacbe58c2d06b2025c97097209eef26bc18c8f992f8a4f64d348feb1eee5862caccb552a8240cc8a28ce919fe656429296c714f65ac4d6c987501220ed49175959a00e34fccac91212d2a51b4b56940f22525524bb15231935e0c64918966d27ba463ca73910a9eef3ddca835007935e26c426483192666401ab52d6a513465a2c74689af30e626ac8b989a535a626c2bb1c9af0a4a6374bb1809707fa59dcbcc57d78122481abb1c9af0a4a36f4c6e84a3012e481a803c9af0a4a215c80391ab012e51828b9c9a32d165a94746917330e626ac4d789a523ce64928b9d873134e26c40cf89ab0992268cb5291732ec618944d783190a4a269416f87a123ce5f5cbc2844b24ca417c8a980552c7a4034a5d84ab34525844b8295b0a97726bc4d594bb13465a2cb529173134e26c4beb89a523ce49947d08fff30e601540cf844b20be58f48a98dad2ec618946b08ce1167e4d7460c911b27122f2481d8e9726da367c6e5945f225e33d42729a51041230b4bdf8ec12d6a0ff4b268bdf31ba56a4d325a51b0e6067c4d589af134a479c225905f225e1394a2f8cf534a2372ca5d926500aa58f48a997850a4a0b7cb52931705660ad47e78ec1293e10accc7852d297a6b3c39b897335d158464d7907d25be5844baf4ec1af0a36b44d589af063214946708b3f26ba306488d938920763a5c9b696a52f7e56c44b996e720ce6aac76083591a153ffe7ff941f347d5f5e4d789a523ce26ac26489a330e65a9431283190a4a0b7c98b87a12eba56549a4815920be5f5c93680551f9a691c14f82890a8a150cb3e8f9d2356126c76d849529ce62ccd8a5a47934a26bc8f3959502b2067cb58526d935e14947cc97c52f666bcabebc9a5009e5f5c7e65763a62e26c410b89af063214944d282df033e151cc0584472ec60acc11c926d230d45ce4c696a5934661ccb4589ab134a5a948b982bb0312691c16f9777118a213480586230c3e6c248685777b0e626ac4d79ad3136145ce15d8189348e135c0b082df32ce45cc27b92172eee26bad23c2df2d8e0abc15589b10426085406c9a62ad1f457ccf7968ea5c7056410992e2ad4b26c4c39819f134a0b7c4d1968b2d4a21344628bc9348e402cb7090fb0a861514942861f0c4635844d584c91b962cfc9ae8c192236338462b9039271240ec74b99052dce367cc9496db21360ad4c4690e1286a64dc270843f205a33d467492ab1e024f54833913b231e69d46968fff277a219c69f94fd1aa26394b399458b11b61cc4d1968b134a) (ReplayFast.packedGroup 6 0x4d6e9c0935b27e95e06a06978121c236b28aac9b330861afc4928973352a25844d1867f0cfa4554898593db27a6674d1b55ff99ea4484a678d3f2f926674d9e96ad2bfd64f66cf89af224234bca678d3f3279610e3e09076b27b53049cd938f222248046a190d9327a4fa2affd40d298244449c78d43240264f4aff57a39362476c4d59833291210c416d833f299e26ccbd1984309ce016ca02844b24ca25ccb4c97b925225e94d38540587620ed4a0297c4b27b26ac6dd8dbd0946245cab0924d32794e6eb4e938f24024e6c86c57f1a0c24772d6dd111281939364d889ab1c9a6b6a9f4d38126b13eee4b78fbaaf0351fcbc0540dad3a4e3c900904127374d64a50d9e91b3e5282b2fd65f26b1599e4d9896313462134b3392871012201cba75781a40257fe9c095fea99f26c42a389ab299e26b47af82171362111cbc089af26f626a41d989ab299e26b419f84c90a2a4e6cd8c940d135626c42239aeaa81b269cd4f940d134a66c48a087bf2eae41bc9f497f12d155e064d589b1299e26b4bb682171352268c46289ab299e26b4d0789b1067e1324223851527362134bc09a9f12e61afccd8968b0bbe1e94a5589632fb21cacc2d96af08d66764d7381a72aea058c12090571f46473cb16902f34b6269286ec9b1088e145486e83bf13561324d07957522e95e064d389ab13620cfc2239780a99f533cd818fb91362533c9cd9ab133065a2ad58c84d134623144d8844735b226ac2649aad33360d141a189a535620564b4599d92b2a53d27dcd4dd33065a2aa6edb03135e0ecc4d88447279614bca6e89ab099214540cf8fb930fa5bd49575b039356087410d9b02a99f533c80d92d3134a085ca06c9b1088e26bc4d58319076626a426489a327364f2cb5b91e72d165654cec9a350482417c0d3940d365d406e10b89a3118a26a44d589b10992111c9cd96b70d7e406c2c498392f223f04b6f9175286e539280dc9b1273625cc4d189a92c7224944d584c9088e145480d831936324d2423595032d1651540b19008a03721344d188c52d16177c3d294ab29ea258c3958f7908d6058c8e754cf9362111ca6789af13566bac4d354cf842e268c46289a71362111c4d5939b299e064cb5754cf909a26c44d589a335523a34a675907af92641c7f34fb9883e0afc7dc59d5935a0144cea54f9924253e2b7ac9b109b626acb7a998ea8ab1afca2a5a97934626b4b1c9a96acbf53049c0511bb53e475a830c9a30b124182d4bc9b12dfa6a5ac5dc9b12dfa5d3a9b0d8b926c166de7e99360b1734bf4c415719ae26620a830c67b20c13f9ed668fe72e3262e2795d6eb22be4bda920cd3f22424904927937cb51734fc8889a8b344b529cd1252c18632135c96093ccb0b7616c795930ea5ab1ad496a5881b10266dabbcc9ad11ae5de2ad0c623226551563ba945530631f94cbd524199ea490467094b0aa3b4d747e28ef731b6547482153b58cf64ed4c1854adb0f63dbc7cf515ba2b626a2b2ac9a50cf243e2b9ed4672e79683e22783bd2ea9684e4d18619342561069bf978b308142de4d189af118a177c42792f11ef2268c3d285df0e5242dc35587730ea142de4d188c50c3e42dcd0753f399ea4fcaca3d0e11b5a52828ebd1d7149a3fd27dfcfbf3335621e4d187a5310d3bd6670973ca9df44849bf4f199f8a3c62884c9a3135e177c4b18619118a3de488459fda8aa3e7c359876ea213268c3d294ab2211679ed669b54a6770ef499d5a37b67a5ab2783cf07346d4ed62c493b49e173c2c78899e69e0326cc77e8f009d8b3bfc7818ec4a5fb4d7497e9ba6ae27619cc169712b3d33714cf4535b9b864d6a9c0cdc333d1645e6759916b203372cc8052019b964802b59d6b327016106c209380a227444c9c0537dad664df2920d84126f94dfec20937ea087410c92058dbb1b64902c23d8471a695e76bce89a8a0f341e44d24fe59fca67f280acfe520295b0eb6189b2a9f753ec4d255e7abce53ba77ccef91de9676eced968aa5631ccc9584fc39f8a2f7cac48fc3328e26a2b67d36b25655506c829b712565651eca3951d2a814c4e4d896af034e4c4a899d13313453cbe0868b569e573cac7975795ab6a067c99996aea45f513c91754ab8e561dcca555889834a5abac84c9b312c61cacc84579d9d9a5d347cf53b58b2e4ed2899c585286d4986383870b24c13f167e29ba6b1f726c427084c9087e63ecab859ab936213840cf843f244163ee87f98fa9eb750947ad92acb40b08d4118846aa15b3c5c856536db0e6402a885c9b332526a5291fd1bd247e1ebc986545393520fdc1fd93ef28a56cf669f912128d94ed633d93b536795a3eb75968ea45f1aa48ec507fa0de41faa75c90b2e994a5694a89b2aafb26cc426896325265b24d8655cba08630d2c8ed91d134968de787872b346d533ebed89a4a263646c898558f8be61dd4ac7592d8e5625ccc9694ce9fc334fc8908fe0b0e764a4c225a378d7e1efcd1b5925ab0e5ab2b52c4d9098655c2ac3d12132b950f64d288db2879523eaac948eb71b30645e48c2d269e269cdc69586b23746bc488991aad175a2cd8089b0ad175a2c4d196a5324a61ccae589ab118a21344d89aa92afa53aac92d5cb13565a944d1968b30e626bc4d8843f09c213242929571324a463c1da8091245e442aae5c9a32b962314b5298732d16))) (q (ReplayFast.packedGroup 6 0x34bcd0896950c321e949278cf713623384833996b27ea6cf4a5896ad2b0a53045e494a5241a6bac90097851d426a549ac874f2fe24e02dbcc9a3134a533c4d98fe12d16258cad0933536f15da6a6789b31fc22694bb4968a9ccb3f84b4589af299e568485b59bfaaea449a7f0c9b11356269c2688fbb135a533c4d989731fc25a2cd7581610a4a0c64395844b08d255f40c99593337e3994b2f963eac2f5304b0b935a9fc326bc4d294cf1366269c4d88193346e5a2a9fad1211a7e67c4d9e96ad1f8e633c9fa51099f7633dc8848ce1296144264d58fbb135a26c44d194cf136626a478391091ac26b9c6d691210f4a367c30c924f1a7e67c4d9e93871fc226244c296ad29825034a5291112402350c75098cf26b234bc9c0988722fe69727f0d4cf135626cc7dd89ad35ce36b44d48f07221244843958973249e34fcb5e8d2f319e350c7f08d612b4944264d7884d221146b68ed91aca94f529c79595209f773eeca6789b3136226ac9379b9f033e40d4b3389732d161cacb5e93eb22aa6b74bc2960aaccf3eeca6789b3135649bcdcf90351362139c0cf8525067e268c4d286192d16599c9f587a512e61cacd959ae728be582c2a285432f0a6a54c129a570e9e1d2c9d1836b06ea0e441c7838b06de514cd7983f325764782dcfcfbb136249bc8ed89a9373e479caba936d22aa5a2ab4dd69b30094db64d8926f373e479c4d584c9134e564c9329aeab73f26949699b9f24de14944d58319136213244d3959303260584cdf8e6526d949be7dd94cf136626ac4d189af24de40d4cc198732d1549be4d794cf136626c44d18973373e2314426968b0e56258c8859a5324de44ce89990b6b73f533c4d989a5373e3f04d1b968ab3072314426900a9f77533c4d989b11356268c7dd89a9033e25ccb4584c933061cac8ab82df22da0c6429291e7346a4fac3d28ff928c2107c9e09add2f0a64a490e93492eba63ec7268163047608c40ac96c72136417cbe397992d3255c449d960f27b248dcce283fd357e3facc8c97c2a2af3eec4d4968b3306315ca6789b30e56367c4b98b3f17be4d844d8819f19ea34fc4d589a3134a2d54d93954b2a3a6414b67861911be68dc4d78d2f224268449f587a522ae35846d6969519c2419ca5795ff2d8e4d345e49aeb2f0a41d4d4a89610e9e14944d58319136213244d1816135d611a42599107327646bca7c91cca69b34bc4d7968b19ea2cfc9a69585327957fe7dd89a9299e26cc4d8819f2d162694d1b93eb135e367c6978d3f167e2f7c9b08b551346552cd93951d3306315cc8296cf224268446b096950c32237c8ab8dad19ea338483394af249a57fc9a68f19179230b415d9868b5bb26a416f968b1362067ccc194cf136625cc395916d23ce3fe4d1a852513560c642649a950e9e3934b63973f35ba583c255926507fa0fe4cf991531f396b764d889ab0632479c72685430a8a5a2c4d193eb0f4a149416f84c9033e4874bae823b0462056412082372136417cd6e92072c1e5b7cab8993b083204b41fd93ef254a663a7fcc2331ff1393616f89ab13621324b45819f201a084c7265a35ad16258c4269a34a2db26c416f89ab09925a2c0cf89b3134626bca798963109a4ef48389a5322da40341a28343290d4fae4d78525135626c4264819f134e4facc63959305766bac22597d7317968de3958973136226ac4d18963118a2134d549a53346d455e4d589af063226c4264819f09c266ac21f90ff25565b1c8c7834520be22d4be293c122ad3caeb758f211e566072726c9b11c9a6cca7ddcfbb2d155696888939a9f773eec49294cf136626c44d589a309920c6429295a5033e3f040d38193034a5f144d387a5220258e4dad91e72aea499482f8fa72b364f64ca58f9b1fd64ac42ea993b1e8225cc35f8ecd30a156967dd95a522aa6d6ac28d97b08e54556a6789b32202268cb1c90a5136226ac4b9872b2d6e4554a6789b30e5625cc8f389ab13620c6426489a304120b6c8068ff92d8e6144d295155b46a1d2caa6921122aa084c118959508924e5cb4c96c721f54556a6789b312e61cacd1a91e7135626c418c84c9134640347fc96c730a168d64d589b10992694cd269a352439614693a90d12782187c8054ff9936226ac11e824105623fe4aca5b5ba99e26cc88089a32c72429449289a50b466d6cc288f9aab4b26ac4d884c9134e564c7dd95a523ce4994d7555a5934e3eeca6789ab134626942d1861911be5694d7593e32f0a45529b6daeb08d2112c932965f9d725f5ebe297d6a2635a54898538ba716597a7ddd68b135e533c4d989a3118a21347dd96c726d93eee4d189af1f762694a67926f2c7242da806d0fb346a0abc06b80d9047e499423550b7935e26cc4b19a95216e41ba937c9ab136213244d3959303260aec0b0926f201a57ccb7999ad046a459a7ddd68b135e2494a6789b31346177c4b188c5109a599c30c8fbb1ef22614ab994ab342555ce4d589b10992268c4d3819305760584cdf95732f9e1d343a28679235e646c81192d4a80b444c6a1946d2d2a444480e9780b46f6934b575781a3925e02a57d4cf136226acd789aef295e5dfcab091dd32d644c69c59b3d2cbf4804b56965f1d41695e7629a56abff660c62b89ab335636b4aff53f59a8644449fa55a193462314ad053f5a81a5b1c9cd547fa8fe) (q (ReplayFast.packedGroup 6 0x4b9e4d896952c2d639ec7389b325ce26bc42689ab0e56258c4d8819f221e1324a328973352a680cb6493c7304e0d141a194872c865c240e2988aa1ff26c426482bd033e1384cd590ff212a152c2a28543231e0d141a1905f3576521c046909b134a666c992921927825974966835129f96aee06696df35762692964d95d25924da29c5cdad1362447c8be938aa8cb5e14d4a50979e2e41ba84ad09513616bf65aa8bc932de6bf484b51319a7e26c4d08944722614b9e97389b131ce26cc887872b273a26ac18c84c92c924994a32854b34065422bdcc9b32f724fc447895d92a02579e8c788b0a8cb26c40cf9465043e5ac2973d8e713661cac4d892e70a96680ca8489aab2e31efcaa652e7b1ce26c40cf89ab099226cc4b9872b3402542442692e72d5e0d0cc7389b30e5626c40cf910f057a02642929487055e5c24908844b02b2622c12986c132e1425e5aa89a531ae425caf352e7884226c4c7389b324ca515cd2655699362139c9d890352f0a5eeaa3fc9b1273647246d690e128fd680e4d9884d340561beb89903b16ae666c5a050b7ac1626aa96bc421136602541fe927525ae4a229c5d46d27154b6ea8099f4b5536aa44d792db134e568485b56c38e66401296dc9b312c63eec4b888471346177c4d882bb25b6152cb6496c30e821ccc837992930de0584ab45aa99f7626bc42389a3118a177c4d489b11356151c10b9aa925ce0cfc90a89a730b6538c28a84c9088e5fa4d7396af353e069486e86bf310265ccba68ff5122e48449a48471061e08ec79b5881935e419483187430e964becc4093bd269143764d8854721ba4b9ac2dc9a3135226ac4d892e7067e48544d387a50a8e26bc46285df09921afc22397e9353e616a973daa9135a4b9c4d389af1362151c80d54e392f63eea973cfbb11ae26c44d7884713462314bed8625373a4852d54c9b10a8e3eec4d489a5328243744d18fbb1352269430c88db2caa26bc46289ab1362211cd5485470bbe26b43f689250b464b9c90a89a70f4a538c2648447223548564d8854703265352c74c2bb032663a490a5925899266c4bab54efa9de6492c8ec9a3135a3eec4d288e30c3264743f688572fda43344d485fb135626c4264897128966c94a128f5b21323e048a486bd1f3e1ec4b7890db1f164baac92d695319e6494b0b59df9f76268c84699deb0973eec4d989711346501cb30906ea5b726cc4b18fbb134626c44d5819325b6463c19f89ad2216612ac1ac9b1306a26aa96dc9b31f7626c44d593c70e564b6a9b0c4472d5d3f868668cf69f775a2c4d88fbb135a3f849b0805b05be6c4c21889ab067e6824a6789b312e66d747f5974b09ce1cac2648e65352a6b7447d874b0dea5532d04d68b341244cc7f091e713623eec4d689ab067e533c4d9897326c2139c2649035235a3994bdc8fa135ba218442f9894b41344cc7f091e704123eec4d68431135626c419f936136ba0c8c2739a0933ae269cc6398330576618c4d589b11f7626b419f8fe122664d84273903533ae5e8a9b0d68b1fc226ac7dd89ad134626c489993611352533c4d996b7134e60cc268873712e618944c6879f329e1b7436f8319214a4a54ad893f11f465e14823963ea6c35a2c4d88fbb135a44cc4d5833f18ae2cfc5ee936131726e9c4d48cf7299e26cc9268d9f23b65ffc93390b517926d64c6d990526d6526cb5e8fbb135a44cc4d88fe11356476c18c84c905b65f04b6391e704125da2b5ecc2d316e5f24cc492412d7a5b1c4c4898522122d5cc7f8d2f12c65684d2a9a94b1ff26ac7dd89ad35ce36b44d891331ac25a5467b9989249e533c59f89a3333a4fd4d9e98d32d5a4e7cc7f9616ad7b5af46979248af8344cc7dd89ad1fc25f046d682db13525ffc9338b3f374e2f74c5c90b517926d64c6d936118ae64149b5949b299e26cc4d889ab067e476c18c84c91b3e1cac6b09121249e33dc69f96bd1a5e6844b4a91e71e3a55d4b4d8ff90a8a150ca308419346e082416d91cb22725d4415a8f4704a60564b4c5a37ac2e5ab4a36996b19c2419a924cfbb135a44cc4d594cf1ac26b9c6d6924f19ee66249fa8ce129615ffe85a89a6b0c7618cbff50b59fc226ac7dd89ad306644cc4d891e7216969569e39a5520dd5da6aba900ca2675a2ca6789b3135e25cc7dd89ad1346258c39588c52afa442c89989a6ad7b5a2ca6789b312e61cacb5e59878576064cb795a259a5a26bc67b8ce12962633c6a1901d344a661a7f0c9ab13623eec4d6833f299e26cc4d189a51fc25a2c26487a52ed2139cceb819f2492149418c8619206a39944b99a370e566a54bdc982535ce517c4b0874f0e9615142a19061327619fc33e8679325a268c4d289ab13621324b4597691f7626b49248619067e0c647f087a5299e26cc2738e65352a1d3cc9d86810cf219f433f90610e962584d73819f0a4a0b64caa915d209e4e8ac96d92d1f3e3ebcd79815f22ba11a4169849d092e3f3c4de8419355545764b98fad02be3e7c234891522ba40bc94c8923123e3eda732d7852ae14926bb4968b1fc226944d58fbb135a533c4d989a3135e258c2ef95a1118a213430c9035250e4924ba757699356268ca678fe1134a26a47dd89ad2d165da47329ae71b5a35846cf91211a7e499c59f8b552a963f149ae8ef717ba6c9cc6d8ea918ae64149b5949b36f2) (ReplayFast.packedGroup 6 0x4eac9b496ad270a5c34a065469b082633cb5992e7249651a2a1cd4391f3541ce4d6907329c24632c71d87f24694bd61de830f25e95366a6c98e713521efc4d798e331aa1cac4268963136226ac26498db067e6b9c4b986bf1e0e694cd269a9f2c06632ac6dd4d931ce26a43df89ad0b4646fab60c92530a95c6667a90671a5a26bccce94b122bd53664d789a529b25c64b6089a6ae3326944d8957b18ae639c4d4926716ae619c5ee9719135e2694a6c96c1179265bcc6d9905256626acd738d9f2496033469695c71ac230b4d3b924d221e33dca4d97c93312549c82a969532c226acc2294d8b2c3639c4d489ab13621324d7398d5135e21344b189710e566934b01924d16ae30b488797c91a5a499cc338bdd2e322f24cb798db320a6624a93958f0d7e36b4925924f134a03346b0843132c2585cb56995d319e3384a5852b3a9b226944d792b3134e5b06c6a89632d825b1ca2052b3934a26c4abd89ab29b26b9c6d689b10992367cc7389a924ce4acc4d28431249e2f745ab9719019a5414c6a89af109a258c62b95c71ac230b47f7924d0e56519435f8973352a6414d0196032afa694cbad8985131266945e4910f2f925ba415e9131322e4e7c5a088c50bbe53d47bc92f124c24c349089a051e8d645e4d486bf1a7e34b44d7991732d6444c8af92e731a65ab467b94eb28d944c64d486bf134a10c4cb091312422508a959d4d9135661164d889a5341e409aa6cc9b1135653644d381930586606aa6cc9a5136255ecc7389a924ce26bca6c924b308a26b45ee8b572e322694a8298d5109a258c69689b118ae26acae38d61185a3fbc926872b12ea6414d2992b32a7a2f2488797c9333a4154bcd89af29b263544d2872b109a258c4d8897534a66114bd581a7034a5d32bcdd79b29e62d049cf9780a9e726bc426896329e61e94b1c88c50bbe5b34a558f6920ca48bc7cd574d842e1cac4d7884d12c625d4d29851535015e066cf9695135e1cacbcd884d12c626c44ba9a532b1e492c67a8d2d27e66574b56978111ea4444670974d34764eaaa6cc9a5136255ec4d594d9134e26c4268804102c255aaa6cd4d931ce26acc6a95c718ae2f745ab97191fde64149598c2d1a7e61144d280cd2a0a35846cf89a924ce1cac92689ad135e21344b18d2d1362315c5ee897322026a54d2988f111ea54f4bc8974d1792443c8be97c934226674b4a946d2d5a5e048888d4327e64e7c5a096392216469447a89a9124a132421f89af109a258c46285df2fb23de49a4979d08f26e52a6cc9a5136226acc22933b204f151cbd5978f2ae961164d289b1135e03344d698452af669da810d6cd20fd69de3f698d51e2e25c4c7389a934ee24944268963136226ac39586bf20fe58acd29908f0bf24084bc284c92422409c83194d91ff6269cd4f8eccb08b26944d8957b31aa61144c489852d8e639c4d489ad124a269406689af12c626c44d5872b0d7e3b144b99735352a5e1447984c92f1226ac4d798d50e565cd44b19a951b3e571c62b98e717ba2d5cb8c8fef320a4acc4b989a90d7e30b4c2296c7135a24944d280cd1a5a3584ae58b4129e652acb1c90f720de44fcbc88f9eab97639c4d49267249a34fc6d68cf5135a2694066950516ae315c5ee95cb2f926674cc491132d2a609c5e4939f31a64fcc8af8d431b7636f49b484a3122e5ab4af49adaaf13269cc0f82c30082064ccbc978930ae4ae47d199991f365074a379800b04f639c4d486bf124a26c416181932f12615cc138775217e166c9c55735b08a5b1c4d280cd31aa26acb9a89a731ce26c44d280cd308a5b1c4d598d513521cac4b986bf212a26b42239444ae6b26c40c99a9d2e6961164d289b12af626acc6a98e7135226bc4d296c1134e26b4066884d12c626c439586bf12e66114d019a53212a5e14a22c4c931ce26a435f8925019a085cbc897ab2f1e51147cf95750fca0c3cb6256c1819a26c4c6a89ab0e566114d0197852e694c4e02b964ab11326c44d9844731116e6e4d38bc93735580e492960333616356d8089b0ae5308acb9455b9811e3c5408280fea33b0efc8ce595f823e657a860dba730ce2d045ab88c521814d9e69f8d2d135e51b49b395b931a962264d9854731124c4acafc03d0722657a9d6d22d0b464eb4b6054eb935253ac8de5257a0be495a99dc34326755cd62a39734b32f111c2a39997267d457e8af8f872d656696cd289a49cbf34b4a2394b11a5a26bca3693671cbe45f2af8d96f1fcd44c64d298dd00a2047c7e65121a24234fcd089067296244c4af893f4ab972d5cc338bdd13526924ae555139b3e438497355cbab96544cc5b55bdb4b256f4ad751cb9b7636f48e59733093e02541fe99d3263a04cc4de4f43aaea0aa2a22d8e71352511415e8f42b3a7025420899d2b327269446f9992b3fb52c4b595029934a40a4dc595009e233c447868f090f7e67f27ebc4df06523f5a8afd8411a7e5acc973915f2f4d674e09a931cb26b55ec4d251bd935246f4c9a917cb34b6694ce995aea9d753ac91f50e793521ebc87356b39a7e67c4b5992e72d5a6cf49b38d2d31a15106bfa946528814256a1192112109609e3b982bd2f113ecec2c8fb322714dce0d381a526e5443ec338bdd1352269c5e4926732de62dacb0c9a92e66447cad799a50e124844cb056c393662134d018f172d85))))) (q (q (q (ReplayFast.packedGroup 6 0x269c7af86d313461e7c312994e9ebf50b44d58f5f135150cea1997f52859677e7dd89a511b626c44d599df033e48aa767c9b11356111c9b08ecf250150cea19942d042e268c4d387a52d8e26ac4d8833f1f765db422384c926c24edc4bd89a93552601cd4f9603034e0694c758f6f30f6476490b943b1f3e4f2c4a385332b1d50cea1696c7135626c419f9785128650cccc69aa8a80f484416d954ca85b3eec4d98857285a26cc7dd8857280e55a48f389ab13620cfc4d98fbb134626a4b3090c70992476cd7396c71d4e601491b8fa12b26440483f542db552501e4d884e713560cfca038fbaa18f26cc7dd95691362215c4d59b1d200a5e147d090c6aad33eec4d989b11356268c4d295690e5e2634a1695b51f7626c49399940ab6b26a4ada960aaad326947dd89b1135655a47dd89a51366651c4d48bdd1e225f62ab4d9411352067cab457d99366268c4d58fbb10ae5f644d884c935ce0824c849b0d1b5a3eec4d189a50c32236cb2a89b310ae64244d589b1067e493c4d38bc90f4a44049338ce1276a447c6cf954b1a5e258c2ef906326ee56849848f672871552e59f89a3134a552c5aa8c572b0a4d747e28ef72086641494f935726d65ba46b08fbb13626674a778fe129616c3629289b3134626ac7dd88572fb226c42648161361a5b1cd8e978535d56c367dd89a3134a186446d9655136625c44d589b1067e6c34d1698e924226184a568468b28f3eec4d989ab10ae26c419f84e7280f40d42648e65363964264d789ab13620cfcd548fbb136625c44d59909280e5b1cd0a540b934e0b24020940aa7034e04ca399e89d3b0c3cbae5b9b97ba6e6c4d45217a42e3a748295b3db67a397a9f4d20127d2410682096c721b1397ea588d3f1cbd6356463900aab770b54add5899b1a65cf4c4c98cea56f080c95b5a0d9356134cd065281a50226ca788c9750e5617ec78852c1a58255c2b52d6a513614d869b089b0b1cf26c44d598e713526354a6c898d3566269c0209550af1b26c499d84c908a6151c06682bd2e8e5e3cbc6957535225abcb58834f33b1397e72f8f0926cd53664d594d91fba665c1d989b10a8e0cfc21084c9088e683c95691d52aea461c068808f1e2a0f7caf65997935626c47ee833f249e665ca6c8c5731aa0c642649ae730064b5cc4194d91fba26acc6a872b319a680ca845883b1064c4ca3290c6b107639c5ee8bc92b1626a44d3926736a6620c7f79905185a36b44d589b109926cdc6cf98d512e61cac92695c71ac226945aa87bf25a63c1ccb890d5221e33dca4d8ce10ef24454be4906729624484b598d2f23ba472c4b1884d30f21514d269a9ea8cb1084a32945724c94b5e62b924d31ce665ca6c8fdd1352269cc6a910125ae2d5c4d597bb200630b488797c92a0a6b9c35f926717922f7467095bd28ce42b4a5855bd98ae639c5ee99971792562c4d489a724ce6d4cc4189ab29b23f74c6a91012f764b5c8018fef320a49345ab8c2d221e5f24670929f2b8e5ba44d8833f09920c64c0189730d7e1cac06684312b7a6374989885735ce36b46cf924f1ac267c4a778d2f12c6693486350ada73e33dc5a089252cc242b2bddc9a525af236cc7389a93282635442b89ab1362132418c89730e561084c6692d72f765e14bdc500385b603344d884c90862400ca449662b19b5b1c4d884c906320cfc210939d23b66334c025489a73a26c498980cd067e0c648ed92652aea55c4a448371283163367538037319a592a7eec9ad1fba03344d298e7332e4b4c4d34fdd935a3f749b9964736625364c739997134e4b4c4d2972913521afcc6a89730e560ecc4d88547124a26ac18c84c9088e144cb579a9f034e069476696b91fd623f479697fb212a3e7ad98c9b129b226ac9ce8547057a6cc48938e612c95591e7ee89ad332e269c4d594d9084226c4c6a98e70e564b4c4d283190992591cb6382bd013214948f3927528ca5abcbae9595034e0694aba82372f8a5eccd2c91a2ac8f26acd019508a6e726ac9b989a529b226c421f84c92daa56549ff9647046e057c8a99a3ca6e726b4c73999725a6269a7eed4d9136226ac1a283431fba5b1c9b989a5057a521cd5adab51e854dceccb9372b23f26b446f89a90b46647caad87e52a0241ca7eed8e7332e269c7ee92d313594dce4d698e725a6269a7eec9ab134a26c4a6c8fdd26e663f27eecfdd31f94dce1a19372b1fb63544d595090e56680aa44d48931f94ffe8f393fe9fbb26c4a6c89ab332e269c4d28343068a28bc4d68547088e3f741539221300e3af49088ee31fba6cdcc7389a9230e4474cf091bf222a10ac9d6581fa46e55c2ccbd4d9332e26ac18c842126a54b0691b8eccb32f63544d5804129b21084c739997258221340208421136226b446f981f2d8e69ec9e696c700820b0c210918f09666aec9c292ccb03f26b44d8819300820b0c21093cd231e607c4d689a9124a26c4d9b83190326134402082c30842463cccd966b3246112c0ab9a6d244242cc0dc8eeb25a23b9475c870d1cea3b1c10282071cc647fc1d09aa5074a39dc7a28ef2b03f666cc0f9922b32f26944d594d9019a26c4ccb98d512c65194d7553858632134404783c7208e417ac91c3430082417cc91920ea9b326aca6c89a7058626c40c9981ab4c726c406880d334c551a6696996b28d226ba9b4cd2d135e) (ReplayFast.packedGroup 6 0x151c27a912ab64710a4d915a39936625cc9469a41347157864d98973251562160de8f46a55b4654be2946ab0573f0436982a89e573064795556fad8e535aa1ed43d2add535e22494d6b35f390c72599aea14b5b7c31882a8b43b5e4ca4a9a1d2a016cfe9089b3f1e8d6e66d8f976ea81348443db9642af275b7c318954ea9cb5184a72547592f6211cd8f94749e57633c7959898a5836a7c9604eb59d6a057ca4b5a41936625ccd205495adbe18c47a355419d2e55029e3c9b312e62134944873b25b5693e67a9067135a26bc4d994b12e3251a44b887ed349d6a9eb78991ea793269c26893c8a91f523c4d49aa7278e6a9cb4598e729294f1e4d396b713460264c7382bd0a4a568ad53c299053e6a9c4d889ab067e4f1ad53c9b1131a523c4d4873712e66a9cbc9898d12e61cdcd5389b1291e26a43da809931ce0af4d4c95a334820824109821510be2184a049b99214a3e84b1f5793934626ac7dd94612d6e0cfc42b9793134e151c15d819309a260ac9cb92acb73325cc35c9b993109523ec63948f1361631ec739460a91f139ca4789a5318e0264a4785252bc1631e4d189ab033e631cb5b94beabc3269402d843105be6244af082bd3535523eb4598e701320af429295a3291e26c41a58349290d523e39b98e701321edc15e8525291e3ac4ad197392e7e269c0ad8189048e3ab413b954d051a489ab9fc7370f6e263415e948f2b4625cc10b96db042a084cb9f926910be2184a0091ef2e821af4dcc51efa3de3e847cc97b113556e660b19b98ae7326c4273819f053e5ce2a47c26304120932758ceb1291d6d4e4d58ce1249e6a849ba55dfa90e577c7cc5ab5819a6ad2af8d03113522f7493395f0aecb0334bb25a8fa7123a5cd9d9a8f36a56d56aaf9303290e5d9c7ce546ba90e51aaa47ceb7048d4ffe21089aab74f5b1c4c69b96aa570824a955a2f96aa269460c8fe72f925624793cf27345d5e1e1099786a1834304c339ba7115e2d5cd3d8b40b4031324b6a9a0127fd672e60c99cb291e6d52cf3cc19305a4e24c338e9717ba26a44d38bc924ce65bccf35257a792417aad3c9a7059226ac02084d12792569c92b9320aea748443da8f46a67f151c99f4eb59d6a5d4ab45d68b28c35184a1696e1355150b67dd9461135e50b44d68f171f7651844d78847285a26b446b89ab13462314db69b9d355a6aa278bc9b31e2e612aa30cfbb285a26b43f689b11356268ca3097950c4a1864311861f2dc226944d497db13664f8c7765795935626c4a3084d1285a26b47dd88d72f2a5b1cb6197950a8e26c2b61c9b32d863b8442b8f1726665e1447896192e9e4f6c18c93e7208e5f14d345795a8c23eeca1689ad0fda26acbca9aeb33565182d75c9b327c66bacbc2962ab35726c44d5844735d55e56a3089b113525e54a3089b1135250b44d68fbb134666acb7e8f1731760aecdb3821732ce5f6caa29211134a484c8799086b3576c044d85795af2a0aecc3499aab6cf085ca3089b1262e6d9c16f99dea8c350b44d694612dc226a449289a30c3e188c4d38fbb0fda26c44d59101285a5184b7089a91346187c4d389b1352e6c02880c9b3220264a4b78964f277a1afcdb293df0926132484c9348a9d364a44d956e19346189430c89a50c3e188cb708fbb136253a494296c71366215c80254619346269ca1689ad1f7626c44d594612e2e5de44928ecf1366440426483190d7e59849ef9099222e41fa767c9a3134e5184b8b942d1f7626c44d5844709920c64b309a9733b23b3c1a2943aa8c350b44d68fbb11ae26c44d596c70a8e5b0c77089b32f0a215caca96190486090418c9460ae2f5c5c4d889a9033e268c4d387a5285a26b47dd88d70fda26ac8f489b312e2215c26483190a4a66acc3482d904126c7411d96c3118a69742348989130a6e748069b25134a2454c8d5b1d8a4a26ac18c89b109923eec8f489b310ae5c5c4d4819f285a26b446b89a330d20b64104823b047a56548069785134a6c748798989130a64748c799f928c166ae4d58fbb3356149418c89b1099250b44d689b31e2e215c4b8819f11ae1fb44d196610e56401484b9071131226143a592f31362067c4d582150426393482f991ca5e75bcc11d959508d2112c22492f336662694c8e97ed33666e743d88f84ade75bcc15789a50bf65c428f4d717136226a40cf942d135a3eec46b89a3088e47a4a6e88c5373a60d2a6ed4dd13515c5e4d8942d135a3eec46b89ab13465c5cb63854736de26cc770872b10ae5e1447992871f1e5654294831904825182b8bc9a92f2a26c44d4819f285a26b47dd88d70fda26ac4d1844709926b64b8b930523a24232bcacfbb136226ac4d9898d0e5e5e52a16d42d2fea3d7c4d1976d2dc250b44d885470c322694a749aa9134e6dac4d5833f1f763b3cd7397e922026d92bb6d42d136226acbb6942d134650cc4d395a136d626c42a389ab067e3eec7679ae72fd24404810576daeda6aa2a19d433285a26bc28c89b10a8e26ac19f980b26c205640d38ed6a86750b44d7851936d626c42a3943313560cfc7dd89a511b66504c44980b088e13249b088570482069cb0c921720b56dae4d889a9285a5db44d54f5fa85a26c42a3942d1ebe26ac4d8833f36d63f04a6a5b6bb6d650cc4d1879f0c4a653adb5cf5f285a26acdb589a89ebf50b44d885472866)) (q (ReplayFast.packedGroup 6 0x5dac5f896832e725a5c4d9966f057a44ac4af895b11be26cc4b98f0127da086439d96f12d094fb694688f12a024fb496d512bad0644ac5f897392d2e26ccb378973205a694c7aa93c6ae6f52a45e4973736de2d54cb78bf317e254bcd7796833256269cb4b89b324ce5dfcc638c1935e256ac97b985d1f563a5446f9a7b16823f0c75289b319c226acd5096e711be69ec5a08f211f563584c638c191b3e48e4dd0911f1b5a30b4785934f2e364a7cb5994b128ce33d47a999dd18ad3a564d690b71d294f1e9e389b29d2b52a44d389ad33ba56ac0498bf12d0644acb9c9697136659bc15e89731d2a45944d697392cde5a0cc6382bd17e252a44d3969736de2d54ad59af125ee024c67b985d1e425cdcb898c191fa6677462b9b7126ea54ac74a968711b6440c74b9905185a5134be499891f563584bbf81bd1fe636b488f8d9f19c267f28b2cf470432694c4af895b22c93a564d689b3033e69ec84d89ab318e5a2474a9252a13726cc4b993972c1626aadb7d68322562fc4a5489a72e725a5c4d9966f057a067c0669b6f213608644b99a5312be256c8b29a7b31865d144d558c3b6de315cd7898c72952269cbbf957b31865cdc60c8fd3185a6cecc8299b726d65a0c5f897392d2e26cc895966f12e603340cf82bd21360864d29895f12b64594d3d8b4125fa5134be496e91b3e4e5c10a821305be35849338bf32a5e6374afa9239135633846d6960b314a5f14d275683a25635842a2854317e252a44d397392d2e26ccb3798c7057a067c933977f2e6e30647e99af1134a2d5c16f80cd2e263a5cdb78c572af6426cdb89905185a084c10a98c312e651349cb97c91b3e5ba4b418e572ed66374afa89ab19c2582c87f98a51b5a5f14d8f9718abeb26b402d926b086257d2b41c9a517e22fcc0f8968335de6bc4ad5905901262694c539557014e10ac98e99ef13796dbe066912b17e25ce4b4b966f057a67744d69b6f289268e4b9f8e572f0a44ac14f8bf12952269cb9c9697136667744d692272cde0af44af895b21d626acb4288f309920c548c78f8eae7f56acba289aab4733ab44d95449acde69027c7cf8f235544ae5f8969713660af40cf912b17e25ce4b4b966f28925e14d1c80d301a24992a24cbf12d2e26cc15e819f28925cfcd575449833e512427392211355512662b9af1318e52a44d3977f057a61a4c61973718323f4c6169b3b320a6e5c5aa9713289a5f2467a99892e722fcc5f8952f2d2e26cc4d688df36e25ba4d77992b22fa067c5e48d6134f626ac6708b412ac24884a589b8d289213840df81c133e24dfcc238dad2c86592c9b483b1290d44ae4d282df019a6e5cb9f82b2ad2f111cb4b99cf134a151c0cf99dd135a4c5cd5e96ed231e44aab4bd69713555aeeb4389aca25706fc8955739ae725aec4d596cf339e269410b8547109a067c5f88447355a4884d6299c0ad7726cc10b84472d755a5e10b8547033e590caa781bf01a60344b4b56cfae72631c15e8bf1033e6bbcb6794bf2bc2677475889a534f64244af084e7033e549406980d1135649949d85091a16e3d1c0de89ab067e5d9c878831f2b5542de0cf80d301a2499485b55e1abc2367ca5f96cf109a5ce4a5489a72efe2f245f98bf12a5e631cb9b9aef35e226b467a90911b5a47746b089ab19c25584d5093752a4a0334b6f9317134a2d54cc188b718ae64accb78b4110de40cca8e9905349d5496a5489a7318e0af4b6794bf2bc2257c4ad973917e25a144038809231e21344d584c917e61c8ca929aef367e3a3486997672b565dac18a8ed5246a470476d8ed108e65e14d1f928d12fa43f499488bf26721a144d25b3f9e8e06fc732961cad0b2134d5d99332d0a6cfc83b5091887e067cd779af1247226940668eb11d1a26acba384c9212148e621f84e1109a067c4d584c921fe18c491c55e1ad9e21340cf8973205a3ab49448eb10e722694af0884d033e26ac81697852c1557864d693c791e24f1aa5fd6cf109a067c87594bf2d9e43ac42688df135a067c27395e12f0a4172a5fc9a51d5a3ac2d4dc973353543ae15e819f17e22fcca5489a70e4654944af895b22e245944d689a533ba43aab67c84d033e25cc9cb96cf09ce4ec44d5516597e62fc44709164ad9f6bc4c6394a9134e5dfc10498c32e6e30647e98c2d367654945f88bf30e465cfc62b9905043221344b98d9f2512256c4af9397042a084ca97917d336e07c4b419aef135a33d4b679171297e150c2a2829b05163584c37918f2f6a26ac67095712ac243fc83381c12c96521cd6b95ab1f56024caab937d22d651d29becd3f26fa5a549c5996b1a5a108486f586f9ac25cdcc638c191fa66cec62b99051b3e52a44d3977f17922fcc5f8952f35de6bc4c3788bb289a21bcbe489ab19c24a7ca58956121fe36b48ee9468a97f067cb5889aaae7f21344b99397042a084c0cf829f2d6226aab9cc5292e72086410b89b3109a5cfab9cd739033e139cd80884d2d0e52fc294902d2f0a4172b9cd739244e14544d95739935a14a40cf8eb1134a14544d9884d2e7218ac317906f20595ce60cf8eb1134a237c7e4918f17e214a4b9c8547338252fa913c2bd033e2fc4913854709ea6aba913c84d0a523ab2d57d31713566abc1594ead8e6e5cfe4b99288ae732134403880921964a1a758c2bd21d56a6e8659288a97f) (q (ReplayFast.packedGroup 6 0x3ad2c92c98d213649a4bc296bb109a3ab4c92909b24d223c4780960933ba26b4cfa900b10da4f0ac92c9a90da645044d5992530795aeeb5d873721362634d5e8f031dfe60f2d5ed18f131a3c74746884d357a269498b968b057a26ac1a183452e8a521c809909b11e625cc9465013ac12404c7f19a91374a6d5c7d1808d2c3e3a0492c94011f364094c35922d28e226a2b5dd68713596e96a4384c931ce3e649328159292e3ad4dd28f9cb57b26348c79abd2d75692eb4598e7042a692a84dd09b13616d5e15e808d01a24b329fec03d07224ff491a88c736ad426e2a3909b339e5a2c0cf93172dda3cc44d559cf8a8e426c10b99cf1f76553c06980d12326067cb2189ab2442071497196b0b39f673c4d29ad9128e5ea484d98c7042e067c2a3968b28123d64bc994fb11b625cc15e96f327f63e7c2fd927f1eca590c170885730fa3c2c3f389af2fda0264cb483ff1f1209f496e912d1f6a542ad6cd09b042e673c4d285472d16111cd6c97932df1673e84d99cf2d15426ebd489730a8e26a4b45909b29b2085c15e92431d161afcd8c974930564214813905710c21cec3b194230ed63ce479a98392d16426c8429027341e26aac1cc9ad29a260e449298431ffa5dbccba87e521ee250c49e88fd201642c47c993c12fc2470cd94831123f9415e84d968b210a409cbd494d92486085c2a39b19057a26a4c1597491d164f4c4d69a0f13554f4e4d486bf12e66d04c1c89252a064f4a842d09b042e151cb4582bd36320aa40d381a529b2490c4d4982b210a5ea4ba489a522826a9c4d590570a2a111c4d484c92126580ccda5b19a1361454b4594d924860af410b844713525ea406680d301a226943df9141354e6c6404980e113563ad480a5b198a2a577cd0789aa9d17085c2a38e8b363226ba84dc9ab2f5226a43da8737088e5a2c4b9854709925abc15e85152136085c98b8f3133b60acc0d381a50d7e429cb019057284645dc88a8f5d1e4a524c8c08f9f245a55d48498faf25ea5eb482c83e30235426e7e086d330354deea8088b6a33b1ef483b551b97922f744d489a72a365adc5a057a9ad16151c4d597a908ae11648ca919d2aea66fc79896ecaf5326acbd4937b135e426c2a38e4b1c8e0ef4b51509ba33a151caba909b337d4dee2a3937aaf534c5c4d597a901a2034c2a383bd2d455ea606682bd042e151cbd4933ea33b03448ce56afb1ce5182745c54708a63a2c8c789ab042e1454b5781a5034e6a028cfc9a9134a168c3df947b217e1ae4b785985935666148cf50f9934a236c87c533fa67e42da745ce8b1355578eaf189a49d173a2c4d2968b019a151cbc7933b2aea409c84dd09b2dd93a2e10b84530a8e14c4a4989ab1d164ddc15e82170a8e0ef41df9575214a3f244c69903206e42dc8e8933e9d1726ac46f9ae713594dde4d193771f7566d615e821731ce0234ad18e4b1352269490899b50a0e3a2c82786bf07ce0f94b55951f22ed6a9e4d689a522966a9a99fc9a9134a4cfc9088547042e0a3c06980d1232645d44d685a3353a42fc360988b34c56a7691b9220a2eb132406980d123260a3c2a39174a67f3cc42a38217134e4cfc0c99a9d01a24f24cbc4f319e620b7ca4794e531ce490c79882df13520a04a4794e531ce426c4d78421282a0264d4c8519052a5adcdaa93032ff1523e79882df1352426c4d7851905020a5410b948f2d16639c2108099282a56e44d396b736aa4c0cbfc55b988420104adc95d09e635a2c79889ad067e426c4d7851905020a5410b98e72ef66a64210809932d23afc1d992dd240e59fcbdb839101fe39a4b208eef207d3cc6798968b31ce426c4d7809908420a04d4c8519042e0eccb3f97b70992462a798d09b05020a54b458f31134a237c318898d0a8e111c9e79ad92ce13cc64d288df0c6226bc28c89a929ca3cc4acf98e70842026488a9415301a67fc01b95dea1370a444c68547109a426c16d89a5358a4d8284dd09b135a3a344d198e7109a0a041488295131a151c10b844709925abc28a981b24420d141a19ac5246e269416f89a90da65e3cbc696b12bbe6724ced99d91f7a026449e93bd062a0d4482c9188af1b5e344d1509b867e0a442a39360a16f3d1cb2181a5232954d672a8e51061e477aa0ac3bd282966fe15e99beb44f082cd1359358c4a1864c9a5b4b934e26a49338bc92b166dd45ee95f11fce2d5cda59b589e5752c479555e3823e578a8c4d189118a54d2c06c0ff0d024b32a46c4cb02c26e94a4654a79832529a9d9c9a5019a4ecadb0c9ad09ce6d82b9bc9ab2d160af4b9b96c717e260344d89b013036263493390b71352426cb45980d057a606c93389a92e6e26c4d80898d068a627a84dd26524425ac40dd92e2a16f5a2cb9b96c71c9266bac06c9b10326067cc0689a8b13f5a2cb9b96c717e2034cc4f81bd21f559be81b89b2b74f6e9c4d9512d90ae26144c4912d2fd95cdeb45973713614a2ec739739251614a4ae74e91ae723a449455737ae6e26a493389a703260aecc0d89aaa8ff367ca3f56978d7e1efc2f78764ae6f5cdc4d85739936608644b991baa953215c4d95737ae6e26aad77d6df0c620aaa96ec9af0a320ecc96e5737ae6e5424b455737ad165cdc72b9aef295226b4cee8bf12e725a5cb3782bd033e42dc4d5831f21360cfcc4290f0a95352a44d397371cae) (ReplayFast.packedGroup 6 0x5a2ca8489aab3bb4504dc24e87ab463a1aab1c9ab2d1626c4ab199dd2a125a2aceed9dd36b1395e72b8e53062a477a939d2731361628eb4581a73145550eb4596c71de2550a77acef5333a4b22920d24133594f3ed8093cea0db6c0483654a9b60252a2c92db0132495016d809404a7576c049d553d3b6024f4c4d95269b60249a2945db01251551fed80947eb5376c04d4d50d3b602434aa03db01280e26ca860db01218226cadd3db01374d51a6d809468a0536c0481489b2b3076c04cc189b2a5cf6c049735617b602585a9c5db012715457ed80915ead676c04b594f01b6023c02a74db0129d13b16d808ec4b7176c04dc5562bb60258aaa81db012a054f7ed8093df13655876d80961ca66b6c0499a5397b6024e5ad20db0134816b96d809ae4aa2b6c04a8a5a75b60269d2943db01250d5be6d8096f8ad936c04b64502db60240b2b37db012cdd4346d8090d0a11f6c048475579b60255e2aa6db012a994356d8090d4a3776c048dd5141b6024502867db01219d432ed8090caac036c04b005b85b6026e12746db011d19474ed8091d2a62f6c0498b509fb602427ab5ddb012d754fa6d8093e8a5276c04949528db6024a329cddb0127354076d80901ca6b36c0453d89b29de36c047785289b6024a22a50c21904121d8a7ddd5091f7545a68b489a2b2db26b467b996ca71f231c80a569dad3a4e3ca509358b3f710a4cfd92d8a4830d24ab7596d93563384cb65acd979230645ee8fd31d2e641469f904132de6624d6692411a5a65dc88952b7b6ea619cac58b55330e2f227f3d06718326b347f399773679657e028995f256e6d0a7ebcfd713596c06d8089b0a5934b24ac389aeb18f631c60c903ab5fb30b460c9afd3719410682089a6b71b2d544d28f531e4e6e32857c9ab099242baaa2c2092d8e55144d85ae1b5c226c28e4cd9f239252949c093589e5734fc79594b11a866594a539111296a625a795cc191fce3caac20d9f130815cbe0b082c92e5e573a79ecf3d1e7649e2739d0af1ce648d4d069a2b071a62c2877d04f25f243ba8add15b261a4c3c90898a0a56f00ec08f92b6b3cb396472887630eca0864cf2578ba2265e2c82a53cf90c621bc9445907a45a46fadacc9b1360226b4d7089b0a0772f244d3903b36b2641adc8c159292d52a6a549b91279e3eeab0ac9a705920554b0a4f05900e3bfc78289a924ce2f74af88fe716ae6d647df8b409d23269c0c9981ab20f5134c835ab5857a6ad2934d26931ce3a42dabdb571345392672499aeae73085cb9c5359a6b2640490052afa55e5b1caf392aab6ab639cdaa509ba1366892d45d09b351556feadf89a2a5fb4bf4d17591fb23e2692aefd8e72bbd51ae8ca946aa4af28bc92b5617ac2e26c275aceb52d15535ea6b89b0aecb0af4bb251d7a3ae26a2b14c2bd2c513c7628a8f1d13654a6ebc2929aab770af4add5787b1ce5e1aac8c2bd2b2158b610a962cb13362649f95ba1b1ce6e82b95c3432e55682e74b9b71341541065e495f0a6b34d64820529ba46e4a6a9e2c0592789639ec739460a137639ca305359a6b2426ca7f5925b24a26cad70dae1136549a642689b2b5376a6c4d950d392e626cac80d09b32013b1676289b2b7176e2c4d9562bac5626caa81d50313654cd699a89b2a72f4e5c4d95b01a1366c02a8ad515136569d6d3a89b2adf35be44d9508fa11e26caabcd57913655536aa689b2a1ab43544d95141a28226ca867d0cf1365432e86589b2ac0323c44d94e8d928226ca8e9c93713654c5e39c89b2ad771cec4d953e9909a26ca9cdc989136540764c289b2a7574eaccb292c9203a4e6c8e48dad294a43849f4592593626494d70927313596b86d70863121365a2cc73992537420824b5d884d262e263415e89ab099263548e98e8d2c0220248698f1d33a24b2c01e9a2b062a46acbc29268b5c326acc929ae124e626b2d70c84d134a64940579ae1124a4ecc3699317131a692439f87910e7a1e1cae9910328a23f6ad24cb572766619cb9b909b2d16639c60c8bdd1d1a2d04d249acd305a4e2474b99cb26ae4dac67096e71ac26b848ce84c9134a5414c929ba104125aec4269317131a0af478e92871b3e67444af90e920166354a4188bf10de6a44a8698591f3a546c18a91df235636b4d1f90152e3143a684d898d109a4a1c4af895b324a0824b4598e71e3a67444d280af35c2467449293b30da64c5c3c586bf21d23ff48bb870b3652438c916917132666e3c892880d1f5e049493092eca7676494b5d898d33ba4ecc4d65ae1b24a5aec4c689a933ba26b49d9d09b2d16269416d98e73742082442682bd0e6e49a47808f1d2f0a23c4b0493b3201626acd1588c735c16496b5d884d262e426cb4598e7131a0af439b92691e023c74bc288f12c1264944d29a07324a26944c6909b24d223c4b5d884d1e025824bc287371e3a4c5cb4598e7057a5adc85399dd135a402c4d588c709926854ba28e65053e46acc9f8eb534e5429eb5b90a7222a1cdc4c6909b24d223c4b5d884d1e025824a4186bf0f6a1b4cc9289a51d5a257c4ad97851e3a25cc98b968b057a26ac264974533623f6c792930d35f648b4386870b1f5e41dc4d298e70862624283bc9ad20ee45c490f5a079352677416f89ad27663a3480589ab118e1324d0a9745053e46ac75a9a06b123657c7ce9891051a)))) (q (q (ReplayFast.packedGroup 6 0x2d04ba392192b7e3e7404c841d074e39e469698212a5a4514be4910d2f1652c47a998cf312e3bd4cb296ad1f8e51fa960d7bd21964342cc1d68b2f7a0af4cc198d52b7d4466b459765273e54444d584c9019a5ef415e90d30432084c10a948724ca417c18791192d8e5b24b9c9a412fee08bcc4994e93305446688c89ab0992084c10a905f2a22521c93282192eca26a474890d3353e249496097d530625a2c9cf89ab19c23a44a8897652c5608641098215290e499482f911913521324d4f92c1061e2494a688fcd354233d4ab093751ac2639c60c8bdd1fa63bc462b8c2d21c26804696956f2fee60dc1168bc91882562cd9d9b75289a4514be4978b2962633c96496ad360155be6cf8d6117ba3bc462b97bd31ce30648698c2d251255c4ab797751792562cd47990520ce51a4a5890411e0a61545ab58318d7e508cc189afab6036c04ab857d589920c3c9a44fcda1a626a47d786bf35f54466b4589ab0992084c10a905f2a22521c187923524ca446482c8edb26914466b45951113561324109821520be521c187923524ca446476d9348a2335a2c4d584c90426085482f9511290e0c3c91a9119220626a43df8a6124223e9cb159765273e3a4406682bd1f9a48b4bea8f9d1f565a24462930f2f7a1b447be994b2a8d4c3e492930f30fe532a88cd68b13521efc90889ab0992084c10a905f2a22521c187923524ca033488c97d524c65a2c10989ab2a22521c187821520be132491a926520b23b6c9a45263a4c6570c76d9348ab87029c7ce5119ad1654444d589a90992084c10a905f290e0c3c91a9265019a446482c8edb269158aeb459765135226ac2649511019a0af419f90af20b258acba99487061e48d41b78375223158aeb45962b2f0a26ac19f90af20b25d944d48e9109920334d7395712a060dec1bc92d32b86433ab15d68b2eca26a4a8889ab1d22033415e962b2d160cfc2648215290e499418798ed2ae158aeba99ae7135258ac40f91beaecb5a2ca8889ab1d2213244d6833f215e4164bb28215290e499418794a124695d96b4589ab135a0cfc85789a9273e3bc474884c9019a0af4ba98f4705c65d94b638a0d0a8643bcda99b051f3a657c8a997850d7e5804b01930d0daa513c86591412bc5454eb4589ad13560cfc857939f2eca5b1c5068ef1019a0af47a382e30a8643bcda99b051f3a014493489a8a9435a2c4d480cd21a655c491b836d06e21afc88c94a1217e44548a95269935a434c21886bf21456c16b4584c9135a0cfc91a8ef1019a0af47a382e305aa26a4ba998e71d22434c049925304f2586c26c9641245a1afc7329b0508c649a2da9d68b135613244d6833f273e3bc406682bd1e8e0b8cbb2854321de48d418c8d2d05aa42bc82c8cf736a63584c738c1917ba3f4c62b8e91185a4054adf929d2ab240640209b3b1d322f24c82958b32da6dd4bc5944d2f9252cc96496ad1f8e5a2c4d589ad067e42bc7eb99fb1b5a44e46cf9616aecb5a2ca8889ab1de2033415e8f4705c60b544d6833f215e416467b9b531ac2639c60c8bdd1fa6315c74884c919c230b484f92b7289a3e54c8290672eca5a2c6708cf72a2226ac7788c5731ce30645ee8fd31d224adc7ca990520ce30b4a2680cd057a26a4c15909f1e8e0b8c16a89ad067e42bc82c9b531ac2132420e89d3084e43bc7eb923d1b5a0c3c35f8d9f1f320234b1692532dc63e74cea995f246e456abb2ce53202a56fc877976520323f5c91a8e991b5a0c3ccfd8d9f28d65b8e89c89ad0862493c67b955904f25f24b7194b107c25aca877d68b31ce0af487756d5adaa5a2a782c9a71792562cdba8bdd13523bc462b98e7183230b478298c720822d045ab9639266a3e6ab6ad6d535696c06bba9b012a25540e4d495030b4246fa748d68b057a3a42b91d72322824e9ab39d68b31ce0af4b3991c72dd65f2cb4798b120b25c72afdd7bd2bf53f6e88a89a90d7e3f6cac091538cc6451ac51d4b128d14906b638ef103264902d65d68b31ce024c15e90d329426b2c3b255e3ad16047c06689ad08620144af19119222a433aafdd14121a15446b45951120b226acb4581a72c96041c778968b019a0af4dac90fb1e8e5b1c2a195fb09920c54d205511ad16069c7d0939f019a0af4a8889ab314a628c1a2964b22a600dc4d489ad245a615cc608e571f3a5a24cc1968b13525ef415e91bf29d25b6cba958c1ad165ef415e90d32a0646ec868978531823e74b44861f3305615eb4589a9057a5b1cc2b91be9e735aec79c90ce9c8b5a2c7238e451c860b7cd3e58c193561324c60831530bd427eb4582bd042606941545a41af7a434c9cb9348b6b35a2c066854505c643ea9cfd68b2a1226aaaa6c2192a995ef69f494a9135566de7788c5731ce3064cdb97bd19c25b9a793d68b1ea63c9c9cf50299dfe26942ce90289de33bc4dac93e93482427cb4589b136b24fa4cd68ef113565e14b57927309964a1c78e98372e5e0234c92940aa4e75a2c93996af335a058416489b136b24fa4ab189a91de2434c84f9a411e0247cc78e96012c1265fc9dc8193350e5234d809ae0a91b3e8cad35273ad165abccd68161059226c42659b5927d2558c4d48ef124e6434c84f9a4123e63c74bc293b9291a064cc9294d2a4e749cc4d659ad934e6494dac4e53ad16150c7d4c5231f515a766d6969cb6b3) (q (ReplayFast.packedGroup 6 0x6e5edcb968b1cb214a477880cd2f7a0af47218e4b1f460854d8d966f1d624844d6f902cb72f6e5c10c9a4d13625ef486982190426694cb585b97ad163bc4758968b1352396429489b1019a5ef415e90d32cde5d4c81692892d766b7adacc525135d39664d8939f2a223964dac9575372e26aadacc9ab2d163bc44d89b591cb2639c9cf9ac102be544406694971d6a132424b849d1d720864109975d2b765ac4187961b2d8e150c14594872e7251e44de8fa1006e6294dc2842b2a665c8c4d44e59ad164e7c4d88e5902be544406697bd057a434c51e844924ca5644aba89ab2c96629491689a9237e615c9cb9752aa235a2cc7382bd042a544272cd68b31ce4e7c0af8ef1136226b4b0982bd1cb25b1c75d968b273e3bc406689b11cb25b1c84f89ad011a49ac4d5968b13624c4c2649ae324ca3a7275dd5a31d76687cbb2949713555536b4582bd31ce568cd0f954c9cb35a2cc73939f02be26c44d696130d7e3964bde82bd21a66e9c3df99e50cc65a1c4d593131d22132485f99b1272e54449325ba7ad16639c9cf815f136226b4b0986bf08620334bde82bd21a66e9c9cb844b0892568cba9808d33ca49949359575222a015cd0b80e5228d6e9eb458ef118ae639c9cf96f7185a306472c8b5730ce5134be4815f13620af4dd38ebb1d725654b458b5717ba639c60c82bd2e6e30b4c6b9b9b22d2132c0c980ef037156567a998e7273e12446d69ac1185a3064b7b93631cb22f747e99b3b1de2315cc82936b293656546968cf7333a5e2c6cf8e511caa6374c4c92c9270e585c6b096acb74f4e7c0af949713556e5e2648e9c9cb35a2c9cf89b1135a584c7788e591ca20334bde98e7057a434c16f819f372e139cdd39b7f00b63d1cd119b590a864e5ca43821902be11c47d0834b2d5257ec2618e4530ee0394cfb56139352584c16f819f00b63aac8725407ad163bc44d880cd2f7a0af486982df033e6e9c7a393972c1556eeb45826f2b756b06aca89aeaecb5a2c10a8219019a5d92acad68b31ce4e7c15e80991d76057cd0f95a3042a086477889b1019a5654b639ba713525d94b4589b11de20334d609575280e43eaacad68b31ce4e7c15e809902be26c4ad197bd21a64e5caca89aaaecb49940d3940721f5544604695a2a73f26c4b45939f019a5ef415e90d32a2226ac2648ef12eca067c16f9ba7372e3ac4d8d9739272e08641a1830f2d92690491a97f71db608bc82c98932c1626b4a749982aecb5a2c9cf89ab1de2315c7488ce1019a639c60c82bd21a626a45ee8fd31ac25d94b158cf522325d4c860982b330e4adca688f952a825584c8290671e0a52c4a81968b19c258ac67a939f13565444bb290c1019a0af488c89a91d2260ac77898e7330e3c14a588c5718322f747e992b72a825d4ca68956136963ebc82c901d273613247d48f95185a513484f8f471ac210fcb6a968b13565d948608ef11d220334bc856d5adaa34b48a298cf2b7e5a2c69689a9019a0af4ba9982b29a245f4bde88c52c72367ca0286bf124a34fc873908f11ae6e6483193df1e7e3dfc7bd96a10c824beaadfd5bf24321074046948b1f320c3c9a455039b5a540c9e986bf2f22508c6cf908f223e5aca782c9a91de2315cc738c1920823c14b608b569f5f5a2c7788e911352033415e975330563ebc72b89a921a6540c35f89252f226beada5d68b13561324860939f1de2446415e80cd13523a44c15909f2ea65d948dd9b4b33e2417c72b8fa327a567c6b458315246a3b6c9a45b4bad165d944d58e911352033415e91192ea64304c1594d12ac23384b158cf5273e3bc462b98e718322f747e992b71f2a6414833998720b2660cda594b133e23b1426491bb213e5504b2996d51a5a633c96498411ac25ab476289a91de25ef4d8093bd1e026d0479c9a749f535a2c2138fa8aca75a2c06697bd057a463c82f808d24321864b299103320e658a860d68b13563a44bb289a9019a0af488c97532d8e4e7c5068543218212bccbd905933063b148dd8ef11e8e0b8c16a84c92f7a46fc9698f01245a168476f968b28b211ec971842b32c6417a76fd349277a0d3cd3a861f2b7d65eeb458e911352033415e975323761324bde90d3062a395ca818ec50d7e24948df92af28464d242cd881b32f54306b45939f13563a44bb289a9019a0af488c97532d8e46ec26490c1062a48d476d9348a1835a2c9cf89ab1d225d944d480cd057a4464ba996c72376150cbde9059330643049de83191d8a3b7cc9c96bb262e26a4b1c9a74b2734864adf8fbd118e64e4b4580cd057a26ac18795111de26e447a34edfad1626ac74897651352033415e91192ea65b1c9cf905933063b14a888ef1237643041878f470a865ef486996c90a526e4430f90d32f7a6b7c9465b91ad16416406682bd243256fc046841d1f32522cdc85adf935246fc2d09b849d8b26a4bde8ec52a0646fc8678f010b426b7a8ddd0d32f0a10fca8191baa1835a2c4d584c9246a03349cf97652d8e4164cc189a91d225ef486096390c3e6b94b4589ab099226a4bb28e91246a4d240668ef1057a44647a382e305aa150cba98ec528b23b7c1d18f9d014e4eb48df50c1ad164e7c4d58ef118ae639c60c8bdd1fa65b1cbb280cd20b2660c8608f95320a30b4a268ce1354258ac67a82bd22323d1c17182d50a8659cc9ba8a0d1ac2) (ReplayFast.packedGroup 6 0x54047cd859d26323e7c2f78f4b2d2d5fbeb458bdd185a639c60c8e5916aa619ca268ef118ae5ef4b9b97ef2aaa34b4d2588c516824bf4dc58d3f2582511c77f8f033709511e81688651aa235846708ef118ae639c60c8e5916aa60b49c498671f2a6414a23946d2d5a367cbf78bdd336e5e2cb4a89ab134a26c48e48e9125a647b2960d68b371634fc6b08d9f2fde2f7461698e7183239645aa9867289a3bc462b982d27123e54c8299b72aaa34b46709737349623145a092fd288e5e2cb4a89a51df64b0477e92db19ee52ccd9e8d432d5a44446a78d5130ca2284c77958935164722888d68b1ac26e2c7788c5731ce306472c8b55305a4e24c338f95320a3384aaa8d2d2e6e30b4a268bdd2fde692c4628b4125fa511c4d28efb336e5e2c69f92c11dfa4b6c67b9b3d2d5a52cc6a18d9f2d2a44448e452c1a5823bee72c89a52f7a3beca8a886d35356e2ed2597ef135239644d297bd371640a494489a91cb240a4bf79a4b1e066e1472c89a511b617ecbde90d3205a21943f58888a5136a6c7cd886d2a29692eb458e59134a5ef499289ab13521efc8699a4b0a5240b49448f6d26f6432c4d8996f1d22064ca96870d356d692eb458e59134a5ef4992918f2aaa33846cf89ab17ba30b4c738c1916aa619ca268ef118ae60b49c48f95320a66dc6b089b13496034c79589ab13623a44264918f2fde39644d289a90f7e46ecc0f919e9e5726b467b924f23ee6b9c8578f2b20ce36b497b80932f926374c514f2bad163cacd2580d31f4226c472c89a52f7a4c948c797ef13521efc86991f7215e1afcdc2954d25163e74cb785fb3595692eb459a4b1cb22694bde9325231e26ac4d891992bbe024c0469b1b1ca26e92d8dd68b290e26ac4d884c91de23964c73808d01c26b8caba92651f326c6c2a2957131160564aed933122f5577eb459199290e39644d297bd264a555469697ef19c2367c5ee8c2d31ce30645aa9867289a3bc462b982d27123e54c8299b71352358415e95df2b9e2f24dcd904132de511c9259b8b2df65e2c5a0969535fa3e8cb788f2732424eaad25d68b1cb22694bde93251356692c7de8093011a54544d891992c4a5a2cd25808d1cb22694bde93251f7a46644d8957513561324049918f2aaa5fbc4d487bf1f42034caae80372c964b1c923922d1cda4ef47ce92fb1f5a650cb4598e702be26ac4d48e59134a54b475b917b043257eaca1d96f0bf6236cb7d888b328649dab12dba51f32394401e8fa52c4a65f2d25d68b1cb22694bde97ef13560af48699a4b1f42034c01b92cd266a5beccb79b852515692eb459199057a577c068968b1cb22694bde93252fde26ac4d482bd31ce577ca438fa3349654444d8996f37165becb7897672e7946664d48fa726f626ac18789b1233265ba795ce59134a45044d4537b9cb22694bde9b8b11b64deacb7cd611b3e5fbc5ee98e7183239645aa98671de2315cc1693891f2a6414cdb95551a5a338482094472f165a545e4996f134e2694bde93251e56237c4039b589e5734fc6968ce113563bc462b98e7183239645aa982d2712619c7ca99051ac25cdc61689ad19ee493cd738f2b1fce426cb4e5555ad165fbc4d58e59134a5ef415e809908420c6429297872aaa3e9c8ca96492d160af4c7380992f0e149421090d3118a4f3cd4693032abe086474397c507f2437ab24c9b1264a1324b24918f100e4a8495695df135a54448275555ad165fbc15e98e701325e1c29289ab084239644d297bd21a65554462886f279e40b4d4d8219262e5aecbc28fa12b464b6cbe289ad21be5d541fc919536a95556b4589a92fde0af404c97870a4a26ac18c84211cb226943df97bd264a463cdac88df135a55549898fa12f8a437caa6907ca62739644d297bd35364b044399514b6b339644d297bd116e18ac31792c0afdf5a2ca8489aaae7b40544d65809ad1626c47789808a66f5a2c77882bd01325e1cb849195266e55d2793d68b1cb22d544d298e72e6e30b497e8f272e79677672c89a521a626a4cee97ee9cb326acb458e590a5226c4bde90d336b226b4989833f0a3a148c74884c9280e580410c9487252669341878e652d4a138cace94a124695806b00968b13623bc406682bd1e8e0b8c16a939f36b226b4b099753280e132474898e71cb2148c28e833f18ae5bdc60c8c2d2d8e60ac95b944d2f924904bc2929b1d1a5a94867959d137a10b47ed5241ad166d644d689b12626490416a8e590a3a148c1719537273e6b9c6d68525280e394472a98dd1b3e0cfc9278ef118ae358461698e718324e7cb7b936317ba3f4cd9d990526d6526c67b9989136226b4b09946931a63d4cdcd8f2f24d15806b4589b11de2033415e8f4705aa396428e852336b226b41719537273e584cba986bf280e1324748833f0a525ef4869902d25125e14b0096bb2d4a580c865944f2b3a26f4b0d95812eae10b4cf5914707ba4282dacce5936b2396429489b12f7a434c7489b972d163964c7389b10a4a34b474885291de2315c9cf8e551ca23eb406697bd18320af48698fc1033e28340c989a917ba4b4cbc88bc9124a1afc7e98b5722fa57c481899e736e23584b74999d2f1654d47d182152ea66d04d6f93d32526477c98b93bd34e954d64d881a709924e7c7288e5531ba367caba92652a6a0c3c6d6934925ce128cb5692e92fc9))) (q (ReplayFast.packedGroup 6 0x495c04995ad28424efcc1496df24764654c098e892df2440c7648ecb07e54ffeb4590d127fe3bc410482bd24ca26bc9f4923b1e8e0b7416892112af62694dc088b10c5e55e499293c11356639cd53914b067e69d49de84c91ce54ffe868968b1de2082493289af27d255ec4d29b81116218bcabc98e7264a4f044d69b8537424054ce88529205948eedc096df11614996b4590d131ce026410482bd24a6095c4d890d12d163bc415e80992f0e6e041048f4701a603448ca9265062248ec4d693ff35764d4adc0db8127d252a44d55b81b70226c2a58c9ab19c2493ca5896b2b7034344b459b81353626b426f84e713523bc4abd89a5246e434cbb986bf1e0266447de56bf81a65a2c0688293051e5afa7decfbd1ed654547cd5a9ba1a25a2c4d588071de255ec4d29a9b135e082415e986931aa5f1ca4a95012a564844841914b1f82606ac34d0d12d1626ac778957b370248dcc3496151eea467ac34db8130d24344b4589ab06f6592cc738209057a3f94bda925331da0234a155869a1a25a2c778957b134a463cdc09a9b135e61a44d485a3135629ccc738209057a3e64b4590d11356463cc738209057a034c068919524ca5ed4b95830f2692037cc1f4f999e8e4844bda8e911f324344b458e471c963bc4abd89a51352168c4d58a73231e6e8493297b51d220c3cd538f3d364246aa7ccdaa71f463cf47cc99bf36425b2c01b84ab33b64b2ac34d0d12d1626acc738209057a54acc3484e509b646542a1972b330a037c9295a9b93624344b458ef12af6269404c9b81231e434cbb989ad1012201c4d59a9b21961084294928d37425ed4bc295d8aee75a2c86890d3246e639c10482bd09ce137c4d486bf1e0266447b58f9b219617d4bb9826924a5638ec7698e2ad673584b595b81b702201c404918f2f6a55c4bc2961cb7034344b459b811362639c10499d10a52463c81696231cc96e064d890d12d166e044d79ba1135a463cc738209057a4e3cb2082670a5a14749299a271f7a0234c268f9d23ee3e64932832335da3be420592fb277a0f5cc564ef99df26884ab85641ad1643444d69ba12c82413c4d551f7ad16034c8fb584da1a214b4c265641ad1643448c79641135a6e84dc089af271e57bc16890af1cd2399c0269296a15f4344b45918f135a6e848578f9cabdf5a2c868918f2c823bc44d6957b134a6e84dc089af271e082415e94951e8e034caf7831f1f3a39a47338e6b252e09849525297ad164a5c8c792e301a239644d55297b70226bc4d6918f252e10bc21496d92bde5334b6f92cf2fd54b8eb4590d11de226b419198e704120af47a392e3011a095c92952e3a1a249947cc957504b64b8adc0d68b21a23bc4dd089ad231e639c10482bd01326e049ce978724ba494c13089b12c7e6cdc06991f71e8e41f47ce82dd063e0c5cb1d9297257e1254d914e5993621324bf550d193625a2c8688e59134a5ef486989ab206a392446f900b1162202440390cb251a6e1477d95089c935a2c72485430a8a26ac4d6833f2fde60ec81a819f2f7a639c15e90d30992582cbc29265272e40b4046852924a6092497c846324693926b4589ab135a0cfcbf7983b09ce067c7788e492f5d40d6b4596c713565fbc0cf90d11de239644d297bd099240d44d688df2d62084c225988b2c86071495756b1ad163bc4bf7819f2d8e39244d596b108924654b84905f21f54346b4597ef1de25b7c15e90d126465b1c72c89a50c3218bc31597bd31ce3c04d729b851f4e40b429489ab2ece6bbc8c796f1136226b4db093c5215e6e94a888f9cb5df5a2cbf78ef12dbe0af486893232d8e39644d2862f2f7a18acd7298e71356542430c9b85205a14a4bb38fa71e024c944359a7513625a2cbf789ad30765424db0938f2a226e92868ce59134a18bc31597bd04324344b458e59134a5fbc15e96c71362067cd7789ab20bf5a2c10989b1042a417cbf7819f225e5ac40e5964b24c95fbe72c89a513521efcbf789ad28f626c44d59aa71d215fbeb4597ef13625b1c4d589a91de239644d2833f09923a449db91412eae3f0436a944f353e505c7d3844b33ba0864b845757afde5b1c4d589b109920cfc4d497572286580c0d38449290e4354b458e59134a26a43df90d32fde5b1c4d593b713623a44a2692d30d7e13247d4833f1f5a510c38293191eba3fdc916929b2c06592cb2091630892521c21790eea1ab26a472c89a52fde5b1c4d593b7289a435488a98e7285e3eec69f87bf21a626c474898790d7e508c9698cf71b3e2f7460c8b5530ce3bc462b982d27123e54c8299b71ac25cdcc04933720826b346969695333a4e2ababd44d2fde5b1c4d593b713623a4472c89a52eae6772a26d68b2fde5b1c4d593b71cb226944d487bf13623a44c3c92d319ee1afc6d68d9f067e493c5ee8c2d31ce30645aa9867289a3bc462b982d27123e54c8299b71ac2434c10c8e8d23a65f4cb1a95092f92662498b8fa730126e6c7a998d331925a2c4d497ef2d8e26ac9db86bf1b5a26c42648d9f067e493c5ee98e7183239645aa98671de2315cc1693891f2a6414cdb89a50f7e3584bde82bd21a65a5c7a787811e92494c04c946927fa4772c64d8c9223e3e7c8a194691f5a06940d38421208a4ab48275317afde474cb6389ab276e434c4d48e8d2fa64c5c72c89a50f7e26c474898792282) (q (ReplayFast.packedGroup 5 0x4cd4a7b9079245a16748819b85214561e64d48c1918ae2d545ee833f29ae1efcc3c9787135e3f4cb899a0b1a5a493c67b8e97320a4104cc4996b2f1636b46cf96952c2e5ab47ab90d12d1655ec4d889ab09925afc7e08ef1057a5514c739543134a463c4d68e911352306462b8b5517ba0cfca6b8bc92e6e3ea43df9879249e33dc7e997131d2e641482099892f0e34b4cb589af1e1a3c3cb98917d34ce51b45a0943d1a7d3d5e7ab938b1e1634fab63d68b21a23bc4c73957b057a55148c789ad136226ac19f84c92d7e069c4d496c7041248dcb018e590892023485b825724a53ea6b4590d1231e26b44d5924f19ee3bc462b98e718320af4abd954517ba3f4caa18b552e263a5cc8289b1067e535c82099892f0e34b4cb589af09925afc7e09ae71b5a5b1c7d48e913742367cd0589a5135240749cd93590412634c6b094691b7636f4ca99733122e128c48995e929b6457c87c88db20da17c444696df292a2224a1882dd11ee23e4da38fb2af0f463cbc389aca87b4344b458ef12af6550c4d288db13620af4aa289a9326a50f28afd68b21a23bc4dd098e718320af4abd954517ba3f4caa18b552e26315c8c79a0b2d8e34fc8af940536726372b5fd0d12d16463c4d6957b13625b1c7788209057a0aa4b5f82aea9af4344b45918f135a55ec4d896c71de208240c994d72dae483a8c7c9ab21a25a2c77898e72af60af4b6389b1231e082472590b7337e023412b9252a31f5a2c725918f2af65b1c06980d135c5392e868968b231e3bc4dd082bd2af655144d498e72a8626942d188df13625b1c1048e4b1c8e535c4d38fa7135613241878e59124a48d497f98ed24a6098c8e0919f25c93e9e868968b2af63bc4b63918f29ae269c4d884491f4e0af4aa289a92a8626942d188df04123d1cc159211124a6874cc993af1eae55c44d5830f31c5463e4d5968b21a2463cabd89b11de2550c15e95452d8e08247488343067e42dc9088fa3232a3e94c8f4fa3ad16434477882bd2af65b1c10489b1068642dc9089543067e3a44aa299bf1f466a9abc3d0d12d163bc415e80992f0e55ec4d896c704124e748ed95752e1155ee4d890d12d163bc4abd89a524ca26bc9f49b81057a4c944d593c1118a5854b4590d11de249944d79b81057a54ac0cf932f01a66aec4d6833f09ce3962b0ad61521a25a2c93289af27d26e04778957b134a4c944d58ce135424f04c738c1916aa60b49c4820918ae619c74b99052dce4ffc46d88df135a33dc19f90671b3e6e84d7384c9202a36b47298e5133a26374294851d2962410481681932a5a4efc73281f92d1958564d3961503260104b149b572b4e) (ReplayFast.packedGroup 2 0x3584b4590d1135655ec8c789ad1de26b9cc739543134a0af4aa289b109925afc7e08e912d8e475cc3c90d12d163bc415e957b2a8a26a44d5918f135a639c60c8c572a862d545ee89b1067e535c5e497371f521afc4d287bf21a65e1c4d79ba1203a4e6c6dd8dbd32a66374b99891307225cc4d338b41326a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x49008001000008000000000000000000020048000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x49008001000008000000000000000000020048000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x49008001000008000000000000000000020048000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 90, 101, 183, 204, 219, 228, 231, 234] 0x49008001000008000000000000000000020048000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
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

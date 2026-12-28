import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e636c69893)) (.fork (leaf 0x1ba1742d84d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1be2fc5089f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe45c124e)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1d21a432849) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xcad8e240)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xba15422815) (leaf 0xfedf63ea)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f63746d8cb)) (.fork (leaf 0xe619c31823) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbbd702de)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x5702e)) (.fork (leaf 0x19a2744688b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf15db256)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021c43786d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd8daa248)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xba16c2a853)) (.fork (leaf 0x13e2744d81b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x109e0c264)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 7 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 18 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1be17c2b84f) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb2d5e2ba)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x13224444809) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xeadce252)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23a4738c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd259d338)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e27c4b817) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x103e003fe)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xda19422825) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xc357f2fc)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x14620c11803)) (.fork (leaf 0x1a224447889) (leaf 0x14a864))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf95eb25a)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f63cc698b3)) (.fork (leaf 0xf21d42a835) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdf5b724c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x17a2d44e895)) (.fork (leaf 0x1422744d895) (leaf 0x15587a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x10e615428)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 9 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea35462895)) (.fork (leaf 0x10815d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ba36c6a8d3)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1021fc3783f) (leaf 0x148689510))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe75c738c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xced96242)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ae2644b893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x101dfc260)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1f636c6985b)) (.fork (leaf 0xea19431845) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xbfd782ee)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2b44680d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf55e3258)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdc5b124a)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x2023c440871)) (.fork (leaf 0x1b627c4d893) (leaf 0x153876))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x10c611266)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 8 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 26 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1c23646a859)) (.fork (leaf 0xd619431843) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb6d66234)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19623445883) (leaf 0x14685c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xeddd43a6)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23b4668ad)) (.fork (leaf 0xe21bc3584f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xd55a3344)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xbe15c27847)) (.fork (leaf 0x1722844c889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x106e06262)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12be50278))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xc758723e)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xda1341680d)) (.fork (leaf 0x16625449883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xfc5f125c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xf21dc2b837) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x12781e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11161b268)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 1 7 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 17 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 10 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 21 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1742a84d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144858))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe65c5250)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e639c718a3)) (.fork (leaf 0xde1ac2582b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x121892)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xea1941a825)) (.fork (leaf 0x1aa2d44c895) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xffdf83ee)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xea1a432863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbdd742e6)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x6704e)) (.fork (leaf 0x19a2b44888d) (leaf 0x148860))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12c8a8)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x141852))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12589a)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x20238440861)) (.fork (leaf 0x1b62744d88b) (leaf 0x152874))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10ae0e264)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 22 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b235c6a899)) (.fork (leaf 0xe619c32863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xb4d62234)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x19226444809) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xecdd2254)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23a4738a9)) (.fork (leaf 0xda1ac2682d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd45a1246)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x20230440841)) (.fork (leaf 0x1b22644b889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x105e04262)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x11f80e)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x15222414809)) (.fork (leaf 0x16228448889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xfb5ef25c)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e638c59873)) (.fork (leaf 0xea1942a835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe05b924c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be35c4f897)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x185703604))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x110619268)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 10 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xbe16c2b84f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xb0d5a2b2)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x18622c41803) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1298a2)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xe21b435865) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd0d9a244)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e27c4b893) (leaf 0x168eca592))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x102dfe3fa)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f636c4d85b)) (.fork (leaf 0xda1a432825) (leaf 0x126645274))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x11e80c)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e27c4780f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf75e725a)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3cc59873)) (.fork (leaf 0xea1cc32835) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdd5b324a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17627c4d81b) (leaf 0x154878))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x10d613424)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 9 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b23544c859)) (.fork (leaf 0xe619431823) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb8d6a236)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7)) (.fork (leaf 0x1962ac45883) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12b826)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe3bc738af)) (.fork (leaf 0xde1ac2782f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x124818)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xda1ac2684b)) (.fork (leaf 0x13e2744d893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1328b4)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1d21a433865) (leaf 0x12de54278))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x120810)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xea1541a815)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xb215429815) (leaf 0x12f82e)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xee1cc2b837) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe35bf24e)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1622bc568ab)) (.fork (leaf 0x14227c4b88f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13583a)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 14 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba35469855)) (.fork (leaf 0x1ba1742d81d) (leaf 0x114621440))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x106a0b) (leaf 0x146685286))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1288a0)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde1b43582b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xcbd9031e)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2744c895) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xff5f73ec)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f63746d85b)) (.fork (leaf 0xe61ac31823) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbcd722e2)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x5d03a)) (.fork (leaf 0x15a2744888d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf25dd256)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xd9dac248)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xee1cc2b853)) (.fork (leaf 0x1b62744d893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10a60d264)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 22 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 18 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1378be))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x11a804)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x19224444809) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12a824)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23a473869)) (.fork (leaf 0x1da1b435865) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x123816)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422644b889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1318b2)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc4581300)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x12222408809)) (.fork (leaf 0x16224446889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12e8ac)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63cc59873)) (.fork (leaf 0xfa1d432835) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdfdb824c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2844e895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1348b8)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xc217c2d84f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f63cc6d8d3)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x12622c41803) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe7dc838e)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa611421803) (leaf 0x122814)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1025fd3f8)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1f636c6589b)) (.fork (leaf 0xea1b434865) (leaf 0x125643484))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc0d7a2f2)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2402803004003004)) (.fork (leaf 0x15e27c4888f) (leaf 0x149862))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12d82a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdcdb224a)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023f44087d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10ce12422)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 23 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f23646a899)) (.fork (leaf 0x1c61ac32863) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb7d68236)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x5)) (.fork (leaf 0x15623c45883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xee5d53a8)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3345686d)) (.fork (leaf 0xde1ac3382f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd5da4346)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22e44c889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x107607262)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba3544e85d)) (.fork (leaf 0xd219c32849) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc7d8830e)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7a0d40e815)) (.fork (leaf 0x1a625c49883) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xfcdf225c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xee1cc33857) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xe2dbe24e)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1578fe))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x111e1c268)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 14 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b23544a855)) (.fork (leaf 0x1ba1742a84d) (leaf 0x115623444))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee39c6b8c7)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021f42e83d) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe6dc6250)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d239c718c7)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xcdd94242)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x620bc1682b)) (.fork (leaf 0x1aa2744a815) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x130830)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f637c6d85b)) (.fork (leaf 0xd219431825) (leaf 0x13a844))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x11d88a)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x72064)) (.fork (leaf 0x15a2744680d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xf45e1258)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13d673282))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdbdb024a)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xea1cc32863)) (.fork (leaf 0x1b62744d81b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x133836)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 15 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 8 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c23646b8c9)) (.fork (leaf 0xce19431823) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb5d64234)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x11e23445883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xed5d33a4)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239c64869)) (.fork (leaf 0xda1942682d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd4da2342)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xda19426845)) (.fork (leaf 0x1722644a889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x106605262)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23746689d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13c848))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc658523e)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1a22c448889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xfbdf025c)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ea1d432835) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe0dba24c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x14227c4e89b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x110e1a268)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 17 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 10 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe17c2d84f) (leaf 0x118629450))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb1d5c2b6)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x18624c41803) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe9dcc252)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xe21b43582d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd1d9c244)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1035ff3fc)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xea1b432845) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc2d7e23c)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x11620c05803)) (.fork (leaf 0x14224447889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf85e925a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63cc718b3)) (.fork (leaf 0xea1cc2a835) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12681c)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da3345688d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x10de14426)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f63746d8d3)) (.fork (leaf 0xd619c31843) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb9d6c236)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x4f01e)) (.fork (leaf 0x19a2444688b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf05d9256)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023c4778d1)) (.fork (leaf 0xde19c2782f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd7da8248)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xde1ac2784b)) (.fork (leaf 0x17627c4e89b) (leaf 0x151872))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x10960b264)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21a432849) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc9d8c240)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2644a893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xfe5f525e)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x145683286))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe3dc024e)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17e2844f88f) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11361f26a)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 18 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 14 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235469895)) (.fork (leaf 0xfa1742d81d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x128820)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x202384688a1)) (.fork (leaf 0x1d21a432829) (leaf 0x13065927a))) (.fork (.fork (leaf 0x10613f) (leaf 0xcb58f240)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c868))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xff5f725e)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba36c6585b)) (.fork (leaf 0xe61ac31843) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbc5712e0)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x5b036)) (.fork (leaf 0x19a2b44688b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf1ddc256)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1021c428831) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd95ab248)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xbe16c2b853)) (.fork (leaf 0x1762744d893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x109e0c416)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 7 6 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 18 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021842e859) (leaf 0x13783e))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xb355f2bc)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15224444809) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xeb5cf252)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23a4738a9)) (.fork (leaf 0xda1ac3282d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd2d9e33a)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xee1cc1b833)) (.fork (leaf 0x13225c4a889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x131832)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x128649276))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc3d802fe)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x18620c21803)) (.fork (leaf 0x14224446889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12e82c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f63cc69873)) (.fork (leaf 0xfa1d432855) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdf5b736c)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2744d895) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x134838)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 9 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3544a855)) (.fork (leaf 0xc217c2d857) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc6a8d3)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3cc73877)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe7dc8250)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce38c63867)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9611421803) (leaf 0xcf597242)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e27c4c897) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1025fd260)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b634c4d85b)) (.fork (leaf 0xca18c22825) (leaf 0x125643274))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc05792f0)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2444788b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf5de4258)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdc5b1360)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023e440879)) (.fork (leaf 0x17627c4d88b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10ce12266)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 115, 59] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b235464859)) (.fork (leaf 0xd619431823) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x11b806)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023f470881)) (.fork (leaf 0x13623c45883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee5d5254)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xde1ac3384f) (leaf 0x140850))) (.fork (.fork (leaf 0x107145) (leaf 0xd5da4246)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xde19c27847)) (.fork (leaf 0x1b22844c889) (leaf 0x150870))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x106e0640a)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10813d) (leaf 0xc758730c)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xde13c1780f)) (.fork (leaf 0x16625c49883) (leaf 0x14b866))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xfc5f13e0)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfe1dc39857) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe25bd24e)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f636c5d89b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15787e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11161b434)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 24 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 14 3 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea3646a895)) (.fork (leaf 0xba1542681d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ba354668c5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x102a03) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xe65c5388)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xcd593242)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1005f93f0)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be36c6585b)) (.fork (leaf 0xd219431845) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11d80a)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x6a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf3de0258)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f63d479873)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdb5af24a)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xda1ac32863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10ae0e41a)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 15 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 22 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 19 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b235c6a859)) (.fork (leaf 0xce19431843) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xb5563234)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1922a444809) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xed5d3254)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23a473869)) (.fork (leaf 0xfa1b43284d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd4da2246)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xba15426845)) (.fork (leaf 0x1422644a889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x105e04406)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c23746a89d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11f88e)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x19222424809)) (.fork (leaf 0x1a228448889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xfb5ef3dc)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e634c59873)) (.fork (leaf 0x1ea1d432855) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe05b9370)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15687c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x110619430)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 10 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe17c2d857) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb155b2b4)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14624c41803) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xde14427847) (leaf 0xe95cb252)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xe21b43584d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd159b244)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x720dc1a833)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1035ff260)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xd219422825) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11e88c)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x12223c46889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf7de825a)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ea1d439865) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdd5b3364)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x10de14266)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 9 4 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1be3746d85b)) (.fork (leaf 0xe61ac33863) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb956b236)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x87)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12b8a6)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de39c5786f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x124898)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xbe16c2784b)) (.fork (leaf 0x13e2744d88b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x108e0a264)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1d21c434865) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x120890)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xee15c1b817)) (.fork (leaf 0x13a2644a893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xba15429815) (leaf 0x12f8ae)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x144e82502))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe35bf37c)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17e2844f897) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1358ba)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 14 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1aa34c62895)) (.fork (leaf 0xc21742a84d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1be27c4b88f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1021e434839) (leaf 0x146685508))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xe5dc4250)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e639c718c3)) (.fork (leaf 0xde1ac3182b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x121812)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2744c895) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xffdf825e)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be36c6985b)) (.fork (leaf 0x1c61cc35863) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbd5732e4)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x6604c)) (.fork (leaf 0x19a2744888d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12c828)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee3d479873)) (.fork (leaf 0x1e61cc31833) (leaf 0x13be704de))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12581a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b235c2c857)) (.fork (leaf 0x1762744d88b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10a60d418)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 22 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xd619c32863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xb4561234)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15226444809) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12a8a4)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1b43582d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x123896)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1722644b889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x105603262)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xc4d82302)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1322240c809)) (.fork (leaf 0x1a224446889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xfadee25c)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e638c69873)) (.fork (leaf 0xfa1d42a835) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdfdb836e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1422744681d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x10fe18268)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 5 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xc217c2b84f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3cc738e3)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14622c41803) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x129822)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x122894)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1622b41882d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x102dfe260)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1f636c6585b)) (.fork (leaf 0xda1a432845) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xc157b2f4)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x640a813024043084)) (.fork (leaf 0x15e27c4788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12d8aa)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3cc69873)) (.fork (leaf 0xea1cc32855) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdcdb2362)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x10d613266)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f23646a859)) (.fork (leaf 0xe619431843) (leaf 0x11e635270))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xb8569236)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x85)) (.fork (leaf 0x19623c45883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xeedd63aa)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23bc738af)) (.fork (leaf 0xfe1bc3584f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd65a5348)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xba16c2684b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10760740c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3746689d)) (.fork (leaf 0xd219c32829) (leaf 0x12d653278))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc8589310)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x13a2540e815)) (.fork (leaf 0x1a62cc49883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xfcdf23e2)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xee1cc33837) (leaf 0x144681286))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe2dbe37a)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de39c578a7)) (.fork (leaf 0x14227c4d897) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x111e1c436)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 2 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 24 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 14 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3746a855)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x13683c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba36c668cb)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe75c7250)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xce595242)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x13e2644b893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1308b0)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b634c6585b)) (.fork (leaf 0xda19431845) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xbf57723a)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x79072)) (.fork (leaf 0x19a2744680d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x102151) (leaf 0xf4de2258)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdbdb035e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xde1ac33863)) (.fork (leaf 0x17627c4d893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1338b6)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 15 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1c23646a899)) (.fork (leaf 0xe61ac32863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb6565234)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13623445883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeddd4254)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1b42682d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd55a3246)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xea1942a845)) (.fork (leaf 0x1b22644a889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x106605408)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc6d8623e)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xba1340e80d)) (.fork (leaf 0x340580a012223846010) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xfbdf03de)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf21dc39857) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe0dba372)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x110e1a432)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 24 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe17c2b84f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb255d2b8)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x18628c41803) (leaf 0x1458da))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea5cd252)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1b435865) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd1d9c336)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14e86c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x103e00260)) (leaf 0x19a32462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1b432825) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc357f23c)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x12620c09803)) (.fork (leaf 0x16224447889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf8dea25a)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63cc71873)) (.fork (leaf 0xf21d432835) (leaf 0x142854))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdedb624c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x10e615266)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 9 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba36c6989b)) (.fork (leaf 0xd619c31823) (leaf 0x139842))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xba56d236)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x5602c)) (.fork (leaf 0x15a2744688b) (leaf 0x1478de))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf0dda256)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023c4688b1)) (.fork (leaf 0x108a0f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd85a9248)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xb215c2a853)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x10960b414)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d21e434865) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xca58d240)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba16c0e81b)) (.fork (leaf 0x16a2744a893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xfedf625e)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xee19c2b837) (leaf 0x145683504))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe3dc037e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1be2844f88f) (leaf 0x2b5))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x113e2026a)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 18 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 14 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x248448088b3125d15ee4a788f5142a23c22bbc88711120c322bac42909a915c641285708ae7158c40d857190520cb2171c2e3061115b632488890c6d15ae4a086ad13ee1a9a2b4c4f90991159e1b8836f0611159621a894c8ac7252c40b82cf1035158625d84948abf0cbc19a83188abb37ec70544498892312a2adc449189114e62248c468a6f112462245358892310a1c3c38716a514ce1c38b508a630e1c5a7452f870e2d32296c38716950e561ca8b448a570e545a14529872a2d02293c395167d14961ca8b3c872f0e5c5914523872e2c82290c397163d147e1cb8b1c8a3b0e5c58d451b80162c4a28cc4411585145e2208ac08a2b110455f451188822af2286c3a11569141e0ae8a9e8a03057454e43dd87ba2a3227bc3dd15150fae1f58a7e889f0fac53e439994de113c1cc8a6089c3113c52e409d92720272047c935011d018e49c806280a724d40294051926a0142156c2ad12991336481858b0e09131e16e8494898b175c496874a89870dac18444c18c861aaa25ec9490966129e1618320893b1abc31e868e8147028c184449b98be3184162c2c51291112661f80011881108e3ec87dd12b505be0b789408757251c1878059062d0e8e49f868f13b21a321cfca95152e02362c6808d1295026e2d0809b12850e5e58b836116310e5659c8b3b020b193c4a081050ca2250a1c5cb25130e2c9a09dcb5516ae04b6096813b127e19bc4a04387968e0d945a4415f960a2c0c4c18adc8017002c5788b008017126c0af8441158a0e8455b842315460f74549839507160e5c1cf83a3070e002c7048e071445002e0058a30870f0e1c51f43a3874629221cfc39f14ad0e5e1cb8a6687170e2c53b439587562a120afc441074205741ee83eb15b22b6c5648ac315662ad45538a9f151a29fc2248399072a297c5308a5b149e057c526444994de1124535449b88820e840ae8aed15de2b742388ad515862ad454e8a9512ee2a5a238cadd158e2604564444f889e292c1a48a4c889f0e5452744498c0624f2220cab906c62aea1d0c15d08462a820aec44108920e841cc839514e229cc5358a5f14c2296c527815d149911261f58a8088830f74547442388460fac1d58a8288470f7454843eb94f2000c53d43dd950e0d2c54443ab87160e8453a438b872e0e2c5324397873e0e5c52a439f87460e7c52343a387460eac7038e0514410eae0058a2e87470e1c51e43a187160e64531438b872e0e2c5294397873e0e5c522439f873e0e847028e03143d0e860058a2c873f0e1c51d439987160e54528438b872e0e2c5214397872e0e647018e0114390e660058a2a872f0e1c51c4395871629041ca83971bfe37f450c43978016289a1cac38714690e2e1c583951c0237fc50d4395801628a21c5ca37070f24e4519400b926a2892004c00913ae002a1c1c00913aa002a1bec00913a6002a1bbc00913a2002a1bac0091392002a003c0091352002a002c00512d6001a1b2c00512d2001a1b1c00512ce001a001c00512ca001a000c00112c6000a1b0c00112c2000a1a5c00112be000a1a4c00112ba000a196c93b126e255a18cc939126a2552186c9371276254a184c93512722542183c00b1266002217dc91d00150b5e3dd800685ab1ee400342d38f6e001a168c7b5000d0b3e3d98006859b1ec400342cb8f5e001a164c7ad000d0b1e3d5800685831ea400342b38f26000a158c79100050a663c78002852f1e3400142958f16000a149c78900050a463c38002851b1994003428b8cc6001a144c661000d0a1e32f8006850b196c003427f8cb2001a13bc657000d09ce32a800684e3194c003426f8c6a000a136c6330005099e317800284c718b400142618b6a001a100c5b3000d07d62d8800683e316bc00341e98b5a001a0e2c5ab000d070e2d480068383169c00341bf8b4a001a0dec573000506ee2b88002837315b400341b78ad6001a0c8c569000d06062b3800682ff1594003417d8ac6001a0bcc561000d05c62af800682db157400341698ab6001a0b3c5390005059629b800282c714d400141618a62000a0afc52f00050576296800282b7001c295800482b3001c294800482ab001c293800482a3001c29280048297001c2918004828f001c2908004827f000c28f8000827b000c28e80008263000c28d8000823b000c28c80008237000c28b80008233000c28a8000822f144400441158a1a0022089c507001104462608008821f108c004410d85ae0012085c2d30009040e168800481ff0b3c00240e3859a001206fc29300010376148800081b70a3400440d98516002206bc28900110346143800881970a1400440c9823a0012062c11b0009030e08c8004815f045400240ad82260012055c10f000902a60868004814f042c00240a581be0002051c0dd0001028606d8000811702bc0024085815a001203ac0ab000901ce054800480e3029c002406f814a0012036c0a3000901ae050800480d301cc000406780e2001202cc06f0009010e0368004806301ac002402f80d20012016c067000900ae0168000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x9240f9c9a1048107be68483c71a15026e6c18d85115a22bc1964019806e24fc01c894700b200a4015802506921afc37b870712920ca42ee832511760b1400c8653129e07bc01b893f0052009c04d87570ed2197a04dc027004a1afc49e802b005200dc49f8039128e006445a848d0ca6253c2b2894900b20c9425b88b311620ca42ee82c50dee22ec04d80350c5e00ec00181f3005600a401b893f0072251c00c88b5091a194c4a78565116622c435f8059004a0ca42ee82c50dee252419288bb0136009c01a862f0076000c33587750d36071430d861d0d3e22543218715065907ce34e83a707c616fc2f681c50c36187434f8895113e190c19688a712b6249c440827d126107be4a187090c9d006601586bf00b2009419485dd058a1bdc4a483250e0e0d241d6802b0d7e016401283290bba0b1437b8949064a22ec04d8027006a00e44a3862f003200dc49f803b000600a41a4893d03e6009c01286bf127a00ac02c85dd0dee252419288bb0652026c01a8039128e18bc00c8037127e00ec00183490eae19ac34d87750c4a18cc14281c5065a03d438a894f0e32098c4a781a109ba075c0f78355099d098e4a585810f3a1f243de830d04c609b4366471980561afc013836907c507ce34e81f303c609041d3876907c6189431985bf0bda03d40eb81c50e32253c26c894c875b0e9c1d688bb12861c24327894f0352133c26c894c8cab1d5c32a4719928e1c644a585810fda24142bb86dd059e0cb43ce881e8e3313a44a64715858a00ac013834900221c5426286f10cfe15dc0474715874e0f8a384c77b12791a864788a0911ed197e12481f3048118ce4a3862f0b1616144a586a10b630f9c4e083e281371bdc013802b005200d401d8039128e00dc49f86bf0b6218bc32f863312861df449e809b0bf618c44a78769048206ac337464f92861934488866f0c9e2252383c09b12791bfe66d8cf08d9337242768dca8bfb02446ea8de70d9217f2319c1f3127a18cc12046fd9a920dd46a546f99baa1b2232fc027005600d401d8039128e00dc49f86bf0c5e197c49e46f7804a00ac02c86bf0c262502374c36907c51b9638a89428dc710bc26546dd8c0e09c444d45e5838a161c2f6894b0b7e179234ac3511295184e4a484b9064917961a883e28bc7178c2f286130d291b3634c86b9113502460488dde8d9302446ee43938726252a210c42112911b162df85ec8b4b19a432485a48d83249c498469f9216241c4ad4697927e1a5c34f86908d7f10644a446358ef61dd43c186351285134e26b84d28d77184c30846b9928e0b4416a87c68d4315fc315469d8486267411f469b8eae16f42f64699928e0b0416387c68c27277c30942af855e253234ac5e30bca1842349c42709150a1649f868b050a1a22303c607127d1a3e44b8a1711350b3e0f882cf065909c6138893e8cdf19bc4a1468797a61802332c5b90af1181e14582870d0d18065f484ea8bf7181c32f86550c610b3e4a382cf05a61f1a1c9c391135e0e4a275c0911816301c60f8c1b185e30b461e8c3b0892156c62d8c5918d631a463c8c77190e300c6428c9b1832325c5ff8caf185632ac60a8cc518723304614853919ba30dc62b8cf10a6e319c6828c5318ea346c6328c831a5a31cc6498d3b1902329c6a38c8f197a354c6518cd91abe32e46768d6f19aa34046bf8ce91a2e363c67e8d291b36344c69c8da71a4a35146d88d371aa236ec6a18d5d1a9e35ac6ad8d7b1ace362c6bb8d971b0e36946ca8daf1b4636e46d68dc71b6e373c6e18600859f07c41674479927e1abc31c869086fb1ac435a895a86f7360c23c8d84813f37242758dca813b068426a40919bb20df46ed408f8f7a1ffc3cb8794803300d4046893d0136199401b893f0072251c02c803b003600a40158025004e0d24006862f0cbe18c43b486550482253c0cd8943013a027c00c8091011e0dec2fd8943129e252419485dd064a12e425d82c5122215dc4a086858c9a2252138c27104e61a1a306c93d0d3a1a64306467f8de21bbc18646758aee23b2337c9110c9a1c2a332c4191291183630589ed0c190bee4a186570e160bec486895a8cc71bb4375830c8c03375c6e686008cc3367c45a8da08cbf1d5c2de85ea8cbb270c1f2465b8b8a17aa32cc64d128118d60da823e8c0f219c303437b87c60dec1f345b18c5e18d43ab85b08caf250c38a8a070e1919563b481a90481194e45a894d085e1232328c6a313f21a92327c6ed0aed18d6121893d0c671da4318c5eb13da17a2317c87910ce0f9a124c769049118b6100832c8c5724fc4a386250c7618f4186832d0f7a1e5c3e44625927e1a244fc86868c1311a44d7846a8c0f21c443c894b06ba0f92167c2cf065918163ab85ac8ae715cc4a546019bbe37546f38ddd0bfb37c46f28df91bde37dc2ae45fb90021bb42e285788bcf250c37389110e15177e3ff830c8bbb252419489b3064916d64a488bb06490ca619489488b671b9c4a7450986fa142207ac0f5129916c62d6893d07ce16f443c85ea8b5f1e6c3e445ad90ce172c2f545ab85be0b6418442e385ce0b8a2d4c93f0a921acc34845a79286245438545a586c21b7c31d86368b47240c47745a184aa06a4122459d928219243514249833609222cbc3c507820c621dac3c309e20ed22c8c6690ad905ce0b989408b1b) (ReplayFast.packedGroup 6 0x24f43608577128619344888059005622541628328845f0c944a441c7874e1bf438f8027004a00c400c8715127a00ac01a8039128e18bc6998d3d00862e3401b8b6300522d54581851b072e2b1c534839907d60f74283850d0a322b5456e8ae9073e2a6c558851715a22b9457f8b0f0a462cdc1ca838716c22dd401d8a5b09c229b422784f715322ab428a8acd15c22bec5868521166a14ac2998b5f16e22e2c5cf8aa5155214445658adf15ee2c2428f8b310a5214c45ae8b6d17122e6c5db8de1127e198464480591966007c636800318f60d241248c110c62252464f83290bba0c946b988bb09360b146d581c702aa1abc321809b0d1e181c4518287051a22cc45a894d1ac62c9c3488be51bda364c2468b2b0cd619a430984b70aca149c5fd8b791be6355c44a852f1706244448789130e7e2d6c5cb8bcf19ea37442f68b69176616fc2dc8b7f1796347c1f185b1061a2e4c5ef839b1296337c5d78bf51a12162c3cd8bc71772313c5ed86c90d3a066c5e08bf10f0609d45d18bd7184a30c45d48bed177a1a1a0e3c02b0e2a0164012871f065217744a483251176327c01a803b004e00c400c893d0072251c3178029006e24fc1248dbd00862e345b18b551606146c1cb8ac714d20e641f583dd0a0e143428c8ad515ba2ba41cf8a9b1562145c5688ae515fe2c3c2918b37072a0e1c5b08b7514b61384536844f09ee2a645568515159a2b8457d8b0d0a422cd4295853316be2dc45c58b9f154a2aa42888acb15be2bdc584851f166214a42988b5d16da2e245cd8bb7191232cc00f8c6d000612e45bc8b83172e2ecc5e58743116222cc45a8d93129a358c24684b70aca1794196809b038e1dd43c1869c838f355c6f98ded1b560b1424d8d730c5e09243188661184a071c1d386fd1bda126c31782490c6230446998d3d1bc219845aa8c7b0a062444487873f1ba22f3c67a869b0bda2f7c5fd85bf1a3e0f8c2d8839b1296337c684858b0f3a2ee462786c90d3a066c5e2827517462f6c6188af1175a2fdc5798bc1160e2f5c28e8bf3165a149c2978b5b16d22dfc5c98ba9177a2f4c5f784eb05262fa20e3cdd3112a227c082864d05a2229c16b8bcf189e342c5ef87450c361874619895b0c9e0e9c37e8d0b189e2f3c612808d049230446998d3d1bc22d5463d8d1f07c616c41b683a50752252c66f8ccb19ea162c40f8bb9120a1b245e28bdb17ee1d1c0e386fd074e2ee46128c11044e08bc0ec8ba304262eb45f28bc117e22f5c13141c797f6066c5d1824104062eb410981c7060d1d1e0ff819a8e8b0e9c37e8bcf049218c46088d331a7a37845aa8c7b0d3617b45fd85bf1a3e0f8c2d883a50752252c66f8cf50b162ee4364869d03362f1413a8ba30482080c5ed8c31175a084c0e38bf7060d1d0e38f8027127a00a43a187750f061a723a1c043171a00dc5b1802916aa00c45818027158e0094534839907d60f74283850d0a322b5401a8add15d20e7c54d8ab10a2e2b445728aff161e148c01d8a5b09c229b422784f715322ab428a8acd15c22bec5868521166a14ac2998b5f16e200645528aa90a222b2c56f8af71612147c59885290a622d745b68b89173600ac00180390e2a24f438f894900b2177419284b916f22e0c5cb8bb3069224fc12489470c5e18c43198bb9178a189407a8b251656149c2978b5b16d22dfc5c98baf17822f7419482c51176179419686b90d1e19345e78bd717e6146c1cb8b37072a0e1c5b08b7517162e7c5db8bcb17c22fdc16784b1096e1d0c4a3862f049218c404685770aca16e42c0894d091a17b44a584e9093e18740cd81d503ae09341088959077e0fc421247439b26072a327c8810c9d18065c98ba8860f2f045f28b2517ae2fc45f68b2b09d6149c5f4852f17a62d6c5de8b6917522dfc5c9429397c6084c5f241cb8072251c01b893f004a00ac02c87150bba252419288bb0076009c01a862f0d72180419482c5113e140c6ab8df3184a1a3c32681050052092431286bf000600c400c893d069218c46d58d73193e32cc00f8c6d0022072c18383830e86251c149808f0f2e16c44a588ff103d1d0e18685811296066c10181ff01a208444ac83bf07e210920e5c90f19ea140c4a3862f127e09242f2809b093637b439f81ca8c031ad43ea88c083970e9c37e8dd1179e342c49f8249128e18bc3188633177230446998d3d1bc219846448c7b0d3617b45fd869d0b7e16e40cd82751a3e16c41868ba30482080c6188cdf0f2e2ea40e58213189e2ef46e48be517a62fb46b186008bcb179431847418cd2167239fc61b0c3a1a7a38fc9410e2a016401580250c251c663cd881c8e2b10644a44709887612cc24546f7903e252a35fc64904da1afc36644d391760f1a14cc42909a50a4e4a3829305321f22360c9430ef61664376866e8d1b24fc35786690c721a3235fc8bb078e2532349c4df03b5197e23f89588c9f1e0436045fd8bf2180c2f643c78916272c24743ad89661a4a1d3cdb306ee36d2131cbed181a302460f8c1b185e30b461e8c3b0892156c62d8c5918d631a463c8c77190e321464d8c97195e32ac6628cc119b6335c6788ced1a0a340468d8d171a5a34a469d8d391a8e35146a98d511abe35746b78d6b1afe35ec6c78d8b1b36365c6d38da51b6236bc6dd8db91b8a37046e78dcd1bae17f2124c7570ed2))) (q (q (ReplayFast.packedGroup 6 0x162c2f74405880a217c1f3469b8a961a6a3ecc92d07c51f4e5c686b7171d05ae13e855902d61ab23e5c43306111f1600485128983250435784c084e725042b582730d660cb23ddc82f106a256a3c3c78714d90fae1f58af8807700ec6e747b9807637321cfc39f15311dae3b58aa88f6f049c09784c28d4b1a944a047b58f96251a3d9c0bd034e1d6a3d8c1d913120772064c0f10192076a3d7ccb3066e32d23adc34b06be1d6a390cbe30e422f923d6cd091056342a3d5c947061e038c18847a98d860664196800506311e7e612827d18451e4e5f88bf317c62f945eb89a5179d1e4638380990e171c2c4a1478f87c625fc1f643138626251a25dc4bb12911e364a3831712de0c4a0bbc17712811e2e1a883e88f130fa44db83e28eff253415584e908c917de4a682ab09ae11922f0c7e71295169e1f8841507d914ee0958253048d148e4a1859f0b4d146e25c8123092d09f613e89430efe24f228bc25b048114062cf860a88e325043268324888304ac12043a181ea0e6a193c32712910e5e1a4853a872b250c322871b0e1d0e2e3f787eb06190e1e1e183bf12b1057665983471969002e1c58523070e0e541ee8b37072e145c280800b02ba0e842208b13162a11c428d8ac9160a178454b451b953a2ad428d8ac9160a2a9c2fb893c8a372b0c5578ac115ae2ba45788afc8a031404568851b02be2b9228bc51b02be145c5748aff00162c52291c13b16c10e2e5bb8b750a462d8c1c58b648a470f74599852b0a66145609d8b5e87bb148c28a83eb15fe0f7428b8aea8a2b2c441f58af115f10fae1ee8ae715ca11c41cc8acc87bb0e642808ad2873314543c4878b07ba0fac3c383988f170e7c54d47898ed62aaa3c3c9490f0e24f4535855914d11e1e4a08a6b00c229a23c2cc31000e30ca3c1cc6d000a31ba3bec94918f60bc463e47799a7a108469f44db929a367c2528da08077253401d8dcb09b6372201dc03b129d1dde6f583831bd914666f980091be9145e2808ad70a321dac1d08ab28a03145c3bb839f0a011dde3b58aae83ff07fc4a1476d928619343b887128ed72a943838aa68ebb250c32687710bcd1d6e04080768ea314fc2f5474f929e23d447b87ff0cc51d361b183188e93251c43389470a961ef43e4474785760bac14d47458a8a1a423a1c6430d511c8e00082e10e451c96151838c8e470a8414d471f8b0a1c12018c40107ee00c42f7447b9b0611ec6c247158b7614fc29d45b98b7216ec18646dd85920b04364c94b0d7e284c40e46bf902a252a139c941064a09cc35344eb928613fc27580ab928602ac351c097063113ae4a180fb09d51a2e4a587f50376233440b4687929e23b450988f489870d9c26142098412250a263c4b3098d136e26d894c899f133c4a746618d1624fa307c93d0c1e16d432ac619065918d60ce819f061118ce4bc81da8c5f083407681dc8c27067c03b4477929a128c218846488eb11d423b83188c0f02cc05b83088bf7111422183088bcb2524210832a8bbf1f5c3f0832c85eb0bd44a445b5927a183c0df860a8acb157c188450d8482092c4d3874a8a0f205c4a544fb89ae10bc26a44eb841a081a055c1ff040a02ac223c20f06310e96419883906590e6e0eb897503b50c963518940860f124c4de848c813b13e404e42878aca1232138c5810bd5098e40085de83971ef4186417592861b0432689110aee225204fc8a91146256a02ccdd10a06374a01dcdc91b96027c482894a80731c94391895a806f1aac01ac9df0d5100ae4c5817480532284453895a803300dc49f8039128e00d402c803b000600a40158025004e0d2438a893d0032253c3298655050e252419485dd064a22ec162826304e2181c36e8897129a111c26c81a90395098e4a3862f127e253c32a85fb038e194c312832d0d721afc183864d1286068413189470c5e253c3cb87c90f7a0da41f14263861a16044a584dd04c6227c27d8355099d0c1e35c894f0d9a0c1c4a386cd0f2e0ac43e44307912e0c342c0894b0352137422381ca850f250401580250e2a01643094263929e111c27c84d08397134427d891b1285071e30b85870bda252c2df85b08063161c4a54019804a1c5402c802b0bba009c012802b005200ec02c8039006e1c544a3893f038e194c32a826312920ca419282c511760064321828680330d240138025005600a400180350076010c02c8031007200dc00c8715128e24fc0e386530caa24f42fd826312920c9445d8329058a2e345b18b551606146c1cb8ac714d20e641f583dd0a0e143428c8ad515ba2ba41cf8a9b1562145c5688ae515fe2c3c2918b37072a0e1c5b08b7514b61384536844f09ee2a645568515159a2b8457d8b0d0a422cd4295853316be2dc45c58b9f154a2aa42888acb15be2bdc584851f166214a42988b5d16da2e245cd8bb70c662ee45e4862501ea2c9459585270a5e2d6c5b48b85172e2ecc5e28be10c6a18bc16785e5065a1ae434781050c9a184c25884b712862f3c5bc81a109f22f6c5bf8ba304062fdc5c98bad04262f045f28bd717e20c1c2c0894b06aa137426a85651b26072a183c0270052009438a893d038e0d240158059007200dc4a3893f0ca6098c31a85771b26072a143c6070d1d098e3098940838f009438a802b00b2177438f871500b200ac01285b50692071c38f80250e2a) (ReplayFast.packedGroup 6 0x225214bc2b3052e2252156c2ad0f42251a422cd171a3207bc67e8cdf19d10a9615182a50faf252c42f85068ecb128421384c68b1b1f5c19bc337128d0e0e43283830eca1632248c4a105ba124241fcd651ae914de6ac8d350a6d20f66878d20906f339467f482f99ca33e2416ccb9199d20ae24d8ca29043323c6514785991e32a23bec7850ef9207e5f48bfe8ffb2fa460247a98a162f4a3c3cbbd17a51dde5de8bd8874f0e9c5d4407f80fe2e12332cb691709157603f8b7e8a6b2da45bf45338a66211c67d45338a66211467345338a4e20fc668452789ee20f465d44f7893620dc652449b893613dc293853518a9126e24d8c9089ef14b427b882f182d14b6292882d1801149628e882b17d51476285882117a9142e285881f177d142e1d3878717550e9e09d852d172904ee03f8525170101fe1d3813b16d501de1a580b300fe06cc03b45058d7a064c3d444bf8ffa15fc1a586e10b36199202bc4bf00ad04262828108869f142c1a740558a1601521ccc3990a65113e1cc8af5089e1ddc58543a7873214742ae8af680770e9c01d4853874e214a426c84d10a523ce6c08d9091e335fc6c848ef9b02363a476cd7f1b1d23966af8d7091bf357c6b748d99a5a156a46acd071a39232e6828d1c9183341c68d48bf9a0a346a45eccdb19e522d66578cc4912732c466348918a62326a3c1c783193511266058448911f30342244835981a20d2446cbe117e922165ef8bf491072f845fb487d976a2f22005c00b174121ae0058b9e8a672bd428e43998a660e64567453395962b8a26dcde309b514ae6f084da8a2b37846f342f385e62e22270c2f3170d002e179800b17150f762708b6c85e721ac28a85330a560bcc1ee8b3490d713845b9485d89c22dba26dcde509b502466eb80908077371c01d48539b8a00ea3dccdc30f7121466e087b8874f36741d3484d9b360e9a3b5cd990ed51de66cb876a8ea336543a8455b9a76156a29ccd390a711bf669b86fd0ef2350a37ec6fd1a9d211e6718845999a20fe65b883d994220de24d8c8c8a63316c298478398ba14c2297cc590a5d14a662b85288efb314c293449b8a6a1df43c18c510936318a3c1c78318e11df63be8c7e8893307c22448359842112228fcc1d0a3d1e7e60d851e8a2330642884785982a13da29ac82f0a6a1e14609879f184d1e163c28c34905f2ff4416cbe710572f44410cbbb103f2e9c3c3cb910a5b2df4292c13b16cd1476584844e82771ddc09d852d0a4a2ca4583851c827704ec5ac477795e615765658ade873f296c1cf451994b20e7a26dc4db0a321ddc6f845198a3237e226dc55d09b61ddc6f744db8a3237da1d3c3a71b62136c6d343a7874e36ea3b5c76b1b5e136c6d2476b874e36e23a8c7511b5a136c6d14751874e36da2adc55b0ef2351a2adc6fd1aa514e629c87791a8914e637e8d508a6f14dc3bc8d408a6f1bf46a645318a6214dc24d8c6a8a6f1e0c63c45318efa321a297c52f0a62126c63445318f0631da297c77d190914a6294852f0936319a297c78318e914a63be8c828a4f149c294849b18c914a63c18c728a4f1df464044498892149c3cf8c2e8a4f1e1461e451f8ab6147c3cf8c2c8a3f1e1461d45118a7214443cf8c2a8a231e1461c44f78a6e13dc3cf8c2889ef1e1461b44e189c214c41798b2f0a51138609d8b5c889f113c29785270a3e2caa227c13b16b50e7e288876b073e13dc22784e10f0d10d621a894c84b336a425d8daa838f071c318413584aa094c12c8751127d028e24784950286028a070c361026a03f4070481d84a603cc0ed47478256145a3a1c9410d5e1d0a3a2c34b00fa01da38ac0010e8d18ce49f86b30e8918be10680ed0c6618ba327c3490e29184e1a5809900ed178e1a586128b87178c49e42718b8609c2004c0090c9d1d063a08940811f0004047481b8696199224ec49d127d0a0613e82808adb0d842b6459186c21642026c2d1128e0b5402686b88a272c1430f8b02883b12dc004841d0a2520662f689e30be5205e120899304891826304894c8b4b22242d240b186c602c2353c6a712811ab6356894089a313444a744c98992253a389c71312851c3e38789428e231c444a1470d8e1a250a354c6a912811aae35589408d231a4449f438d871a252a3cac0010f2920561bb88c08a1f0e0c28745b786c616da407c81d1295203640c894a820f041449c81068537000414d48099036252a2b7c0030add0dd61ba88848fa31f444a347cf8f9e251a232c465129920161b080e0871f0e3c4a543918722252a212c3750849199e1b286668c6f0d2c03b430f861e251a019c349006511b6236894c88c7118c4a6446988d22532233c467129911ae235894c829f053c49f415382a624fa147c3610c6d080e1018942840b08144a14007800e0a3a103c20712850c8e1918948862f0c5c4a34315862a251a188c311128d1f1e3e389468d131a2449f47c98f92251a401c383125d1f363e6894686570cac4a44801864225223fdc8f1129d1fae476894e8fd323dc4a7461591e6253a308c8ef129d132e265894e8c17184449e4579869615e22a8c61512791486305893c87d70024289404d941e1f32025c04d0096251c2a8893e85e714841798b0d16062c1430f893c85e72bc41f5414d829a24fa175c2eb05e60c223f0c94f12221b9c34347dd8eaa)) (q (ReplayFast.packedGroup 6 0xe7c28e4533873e245428c85328a4f0e7c28c89150a4e333a2aec39f0a321572296c519073e14b252ac39f0a3214945ff43a78a320e7c1d3413b8a320e7c09d415f8a320e7c0af450b8a320e7c2858bd890fb002c43e484d84b2213201dc2590075214e12c88528ed709643b5477984b21de2472c99d11c9237e4ce88de8a73289429c455b944a34bc2ad4a53933a356a157c99d1ab90ab643b8802826f0ab4157894a820304044024043829a010c0a94133826604dc1844a5192960aac1fb83510719293e25082e50482123405e80bf0f9529364a5830d13c61e6c2834a4b8282050c1844a4988661f2c26180bd0c25291e1498bf0948b24f40a885550c1d290e20c83e2948324fc12d812b0299282e4068a0b1011278e3f987f506190e4e4a583510b2e0e4a41ac86113c51e0e4a3803f06290f465f1822117c90f261e483d112b1147e48a8a25133a09644a18bcf05261e1c5f687fd1812147c41a852f0f06325c45a8cab0dfe330445f8cd711b233b446f8d0111da345c4268d29012214e426d8d5d0df235ac4288d7b1b161de23c5c3fb0f15205e12a8816947f250c488864d0e2528f6582861f160528ee56385c115910e664a58ce103de0e6251cc13904f2091a51bc7630d1128d61cf8519027618041d387d316f528ce254812b139f12344e7848e94630cc4199895887130ab41c4808d0a0d28be041820f03b928b60798049095a055a515cc9f129233046618a298f5e329c6448c92944732f465f87af19122082479c2591afa1e6447988530ef2024442886f909b527fe38689ff0e1521ae17283ff0cbb19741f3400b8a3221ac5148b79144e288c0054a2989c2002a513c18316c526766aa84351aad146659280f5164d0e7e4ce839f0a9a14624cec93f133a0e7c2a78518933b251c28c804f073d245648a899d1295289669981b71a61136e6f484da94470f74179496792ce252a2ccc5d10b3215e2510c12b143f12cc24b45d58baa155c4864a1d8fa62d9214cc93f007a128c02dc0f30299006602d8019006505ee4a784f5053103be0bd80ee9437104c1f743978baa155c1cb47978f2e1e8c3ca49fb93f6227250cc3fb07dd284e2e885d50619281e01e80328c17182c0b6852093c318642a3896913c217b2502c61b0c3a256a500c94b055a278e2c5850692e3278c37b481b8b32206a43cc7630a9618c2252c4a5129921d6151840c859b1ed416687c88c0717e430189710bf9103615e829a836f06dc43c840d128d06de43a894a830306dc0c085e88ca319444a049fd92821abc32186a493f70b2c44a49f38256128c24649f185da27be20c878e93d7250435786410d5903160628318930b334c6778d011309275e4a18911131d264e4c987d08d230cf418c449d927e1abc31e849d13ba1a424eac49912b1262e13c898a93a71abc19649d18d621a9a4e4cd7d11e625e43cccd8b1b1a0dec6b98d7689c71e643ca418f971a063c5c744ab8fa62dec29a444f8956138c287439999d233f4689415f8732057c22749c7997a27066498ca68d8f2e343638b8e899b18f43b184cc83072e340c18b8e937734241ea8d0a937313fc16183b1138e0ef2145c9410c86227414586aa936f359c6bb49b58e520cb24d9c5150a5526564a084710c9a26524d7cbb917810a264a089430c821c4c14486aa9357136426a43a59a120e9468549a981e611aa0f8c6f703e2141a4d3c2ef05d20c224d1c1b103660c224cfc1a5034e0c224cecc4d055e313a48acc4d055a313a31cc639051d09de48a859f0a4609dc388499582e21aaa4c2c8d5108a236469488df0a7226124c9c9dd0f9d263e4a1871b0c8906e66808d1682f306e40bc86ac931b0bb44aa498b827208fa4c3c4b30929048602f8120857f0afc14d498591da35744bc89839ad626066bd8d8a92ff04e44a04979909a1de404888510a2a1be429549778e3a0cb21f4c3e913760f924abc6690cda0c3225ac4b512ad25d62a1830c92e327842f8496f847e263c122453d8a7a0e5a4b6c28d04fe1c4a4b5c7c903021f424b4c5470c3217c24b3c571065a1e7440749658256258e251830689bb253c0d484dd0995146e251851a8b37166c2bc49618962125a4afc8710a9625762c587630bd5255e09c848a92ab04e425c848a92a712c424c849484a3094413a824492a3250c326859f12321c2a499c757126513b6276894c928b185c2c285ee80630ffc30b8030816b02d405c83089277080c4c5820492730c3449283968c8b191438949378e0e148249ac753126719ac3a549318976123a497c1410286130a47ec43511f924ae2a08396924b19e433b830c91fb23f44a0867b0919247e0938308923b1c1c290491784f2092a489c9410ad61ad4358869e921b150c1cb45e386d602d42f14315862226b418a49099286083c04b820283eb07040fa860a920b161c30b85ee9203175c43085870c2e1d5c2f7418b89f2140c3f54185830a062c2cb420983620382103c2550176066c12541739286081c4bd820880572504015817291fb12344ca84948f9710c43e548f7853e0a6a090c03d0172048401942998532253a077c0ef02a523d63b98942835b253c26c81ad099521a6151829a90cb02241c645e3813201f42f14863850e12844a648478b9e15e23d0c2f705f20c22159c2b310c610344a542b390d2251a158c2950562) (ReplayFast.packedGroup 6 0x2b666598cb502ba1a4256bc43b13221c2256ac6ad0d56018425d880095a709f42904a6994d2252a49ac92d0db624d2568c4a112992b3e096830694d329a42b94acd8aae2a7a565c21104162562370c6df0dc20c324ecccb30bbe32d2313c43d13b22412310c6210c4e026a472cc1104d2303a179c8e505e62b245c142f385e62e6a564cb8d171e2dec4cc8b78958f332c1b68cc89257360c5058d848b8f171c4954ac58ef624f2561c19106592b0625d848a81b3075406c81d6957f16f449e499b9336074a3e6c9470f9a276c3e84abd897612cc44e48f584fa092c34e819b11e92aee2cf860a95730fbc20183f512b10ade15b829a930f251c25082a1061d14f63df853c887710ec4c345cf9282048c0b740858b9e174c18640718632111c043806b80e2021403580b08757251c1fb82ab07552ade5cb87d303052a861a884191541060e5b28665127e2e5c5cc818316f214d255ac0bb04b607ce0f98242956720244238ab18802251a550c2db15412abe129899f04812ab63cd838b0f29263e4a189110daa263c4bb8712922f066c48b49b38b7a1d2a32fcd1f07ce16c41f9894b19be197c41b88ed1a322a045358d7b1b16214c04889b30df221443b58d871aee359c5398aab9a2634543d68cf5105d2aa612a860704812a9e0ed80730186157a030c06112792a961fe89589547095405d824095430fdc1f64a9f92821dec2384a9d817621aa21ec5870c2e17c20c6c43d087e1da20c3c187031a165a54dcbe3043a2f924d2c4bb078d22364a784d909a1220e446888317c62f945ed8bcf134a2f3253dc85f0fda216a52fc5ed038a17aa529c011002e130c15d841907612456496824091bf24f45788a3b02bd1f7e1b38a428efb32cc65a87af0fbe251a157c77d055d156e2ad82ae8a53156c46f45118a2214a2270c4e1173523961798b9c855f0abc47246fd855e35b2298c6fd1a1e349a297c52f122a14c464e48bb8a5e326244cc52f192d1bf637e8a528a7334ac29c4769817a29ea2e0c5c11279176e2ed893c84d309a43b4893e8bb3176449e45dd8bba297a190c949113a226445d82c506412a664a781ab13a121a617583090f9621a252dc255017604e448b487585d20d6c43a4865929613a44324a45910e1e9404745d58cda1752077c0ef127d28b60a58a448ff30994516427784ee250a327c5570c9d17463fc85d09417120c52d435388620d4c1518714908f282c4a546d9836602f41b58612889f1024227458f8db2163c2be8846862b0c544a346658a3219924ffc9ff12852a5e48787e8952b24fc2a58625094a2534549c7cb060d2a463e58964951f240c30a4a8d94f22572545c4b1096e29f2544c94f0bf6132a543c5cb150b1dc4373893285c70b8c541c4a109192a06694853894ff017c01944af895e143a53ec257049a256253dc0bf061129e62a5854d061d18fe4fd832c8c7318fc31c4439886e10e41844a77817a18da2acc77d11bd0d1641e834512b101b609d83a70c02060c5bc406180c215644a0406b80d601b40ec4a759a2629ce5298d250df924ee30f893c811724ec4a1408580ea022c0ec407180e202140ec4a6f8bde27642f849d38d66274a4faca3d12790d166598345196920f665a8cb3068225221a2c345129114de41e8536938b1fc41aa894a83971efc0e544d1929e132c4e284d08e1f1c444fa870e8b9b17345648af102bd04a6092812906110bc6178894880e7075403981da946f250c5e6872113ab2f5c5f649b1927e152c51b49839122301c45a879f0dfe14bc45f8c970efa32ac46f8cc111da335c4268ced0122340426d8d170df234a442885390ef20abc4c14835920620d2223c20d088d19064a086af0c821aaa173c143001a0b9c01f8a6e8f6b127c4ea479397e61e4c5e68bd682f31ed41668179065913ee1aa84f909f525f6123897d047d0c9e4a48327136208ba35dc6bb127921a615d835310d129c63b18a6c94df0c24303803294db219c2a585ec8c9f19b4327465f9b06361423d865e832f0f4c2844195832a065c4ac4a5b89020c644568a5a94d70abc6b54a698b0e0cb235bc6b70ad5299e154831894cb1dcc3854a63858a0b0c530c89f13ee226252fc22f065212ec162889494bb000c1e783188acb251c16e85648e33252c42f871894b7000c1964a598f4e1e5252bc26503a9289618685770f4e1ef43ca4a1984fa1c4a4b5c53f0cfd18162a5860485a71f444b582d3065917462e8859a93a324443f5476f92821dbc4e84961893225822b4c94f036a15a2500c871036e252c1a883ec83330d4405d84191431064e5c68b8f0326066418c46558c2e19524e4c9470556128418740ad829a02b40a7474f929e24443a7499d8942253249ac77512691b8e4a784d70dc5018603089488eff2534250877e8ceb253c4888674930b2bc40af487786ca0cb2436c86d10ee256a4bcc94b120628024b8c94b12e2203212cc94d04b2272246cc259144a26746618cd7197a261242ec25912f11df651288d88a6f267451285368ea309643a846fd944a1bf228cc51910b9126e48a877c873f146448a839f093632a2294c9150a51149628c839f0a4a3012297c9150a5d224648a889089c3146427043dd8a320f7203fc39f0a3201fa179c51905e513de28c8915073e13da415c39f0a32245441547a98a320e7c3d4451d8a32)))) (q (q (ReplayFast.packedGroup 6 0x193448442f5928e0b741a98b37001e2c92127c81f093508564a382dd0755023e06d82d705a20ed437087a3011e29844a388ad129a128410a83b50dc21e8c04780db05a229844a688a1114e1e5417a800105ae013449089271092210442a86f7049e0dd4502893c86eb0b1c16b837500521d7c37a85ee842b1fa421782151299013e2a6804f127d093e4a384a10816272401f824e876b0b1c4a4834905ae0b44290849105ba25342508353166e004c592425d85ae342c6e9815902a2026c6b98d031a2e2a042ad88ed10ba362c6bd8d6314d5093e59b807781320d5c03b42158a422c5c26b846c81b72cd402687d1127e12a44ee894905ba1b543fb87ed12960db420c80db14c60aec456894d164a10cc30440db9296068c06d809712f60eec1e183bf049e085449f825d089e253210ac215096e09ec3e240db927e04ac25482dd1296068c00283b5077226fc1e283bf09fa036c49f894b0812097427384ae81b7036c10a460981d2182259dc04f0bd5093e49f812b09520b7400280db849e036c08280a713f6157c25d832a842b0b74518895909620caa06dc93f04ea093c0b9821501b60c64023814e966b1ffc4ee8b350dc127764ee8b3b0fa225343f6894b06c2252416e835316492cee59a8262967304144fd4b378f96292c2464b35909e193c49e49dd927e1f443f6894b009a094c49f84a913ba068c002862f166a010c0954b35888e0c6404381dc93bb03cc4a647d1928e0b1c1688867129a213c3e7c9470fa21f3c57f854f13ba24fc079812b04a6053216ac3b912f60eea163c2c705aa2982290c94b0b1614824eacbb905262f044ea4999947601340d18ba3027618045c68b8f13322de44fa8af1074d2cc60798b30966710bc26c89a885af0b2416b8a60966309945174b2f88322522596c0f112992c8e07580e0827728ec49e8af1147a04ea4c2c985147728ec49e4a5197862f5c57042d185820b445304a11913232aa4e6c94b10e2162c35f49c5894a15824d4c94d094626a24c1cbfb0e6d237e026894d09f2068c267480d861202641d844cf885e0da44d542cb939a133a026cdd3128619344fd84bb009a2984165894f0352253c4a6842f11191756217888c8433157c10c8a308a43252c35f8a1110190b2e16482c705821e8c1628c9f1292250c5e686eb0daa198c0d582cb11be0d244a489430c9a14844a4834905da02f44a683c7028221a2290c49105ba253425084e9092a1f2c04083570c6e24f438380950ef6284c2ab86570a4217942af821d0ba9237e4a587ed12e10b2e3d1866306920bb420c82cb154216c44a380bd1402150434c84a5092a1f2c4a642cb8dce347c36a8bb903562e8c43e87a30cc60d245fd87a5158e0b1c65a82c91a1633d41608d9302a2056404d8d7319be271405e80bb127a2bc446f8add147628f428c897100fe0bcc1b688e111d62adc5d883ed1b7a2eb40db81af128e32242a089830d32358425282ca938b0f8c596892f128e2b4424745d581e2075a248c9470a821efc43387ce85971f2c24a41af95a212543e5894c809b250c32689fb129212ec16b82d105aa22b44a689c5129212ec0d7894d12921bac36a82cb0fda098c4a5834909d20d4c593893f009a0b744a382f50baa24f2026c04d010224f45948a51128d01361a487cb14961254248804c8597253416882d712922c8c1e381410596128424a843112e22c944a442cb878e04ac49f82cb128e023c33187bf0baa24f24e2c2ed078e050c20c8b2f094212543e580bd0b620f9c1f1840113892cbe20c82ed078e04ac49f81410286251c597841905da16c405e8868965f252c59680bd0f9612542a58871094a1f1a596c94b07ce0f8c43989c586da1bda268c42f12c906be4a6894f085e0b4416b84bb035e12844a381ab138a2cac26b84d0835f253c4a6842f09b211ac075894f085e2cb417581af09a12cb621784949657252c42f86f6938b253c21789c509b206ac2654b298f7e1752593c94d09d2128c0798aef0f9611aa592c76908322c12591c2d505960b4417a82dd0f2a251c3318867164315043e7404d928e12942a1804c963f12842178494963b04ac58dc4a9091d283644d8a0d11392c661fa83e692a3250c3bd8950962f04dc1558834962b17c42f78a6f009e09a40a64aa587e62a9215ac3cf10660ad2589c51117da300a4dfc3b1137e0eca584cb090fd52c460cd8246906b20d44a54b0f9296162c585451191ca144224dc8e509351e7e472879e911f2394447444991ca112227bc8e509ed20ae472882a8a4f23942934b0b9616252a586c94b011a2c2e48185069613280c3f44b078b7e219c42d42b590ee0c62054c2b50535029e05480a702a5096637e82591ac6359a3f8c279047d0d661ac87f11295260e4728bc711062f6c22489af130501be1dd806f07612c161fb835107dd2c06129891695ff251c25284a3059a152c49f4afd9316250a57dc8710a9617aa57cc94f12061f9c3fd4af785da2bd625c83c695e732b451545a3929e1fb42d14aef81e6094c4cf808103a92bb62de87550e952bae3d68cf4935f2fc43c98721135d2ba627c864b1285286612181f314312b9e26c84f506d206a426a4ae589d207522e3c5570b8d2b8e254812b09191b2e5c686cb171d2b861498bec95bf1dec326871695b736246b1883e9257360c6c288af1255) (q (ReplayFast.packedGroup 6 0xb0616482c10ded1b4636886d306192a664a383ff061d104e2098b18951f0df42b540cb847e032c1204a7d832217a252ec58b1206158a40dc663103527261f289c3139129560d4819b1532250a524ca47020a1942523c0eb1009290e139832d13be1d0a51dc53f13c51e8e2a286191031138e3d184e2946b1bac147c647051d08d611a894c84e713044a0832d0aaa09ca511c655103127a632188af1419277649f86b30a8a19824dfcb79137e25020bec17d0bdd276e0d586e70482094a4e3cc9f1292251c64587af138d0f960db886107c9275643085ea937f15744df49cd83760c324e4c1b710c20f9a1e7cd09079e342a4dfc601143a01b24cccc9f129232546538a2292f7342468589bb14ba0e9235ec58110350a0e40281e103b50a0635e86c3065904265f1821d17c9041e140810702120a0a4bbc655145a155448fc9e90aa1242643f885a81cf039c40248f38caa17ba472c36306590d76079835c91c3130c1f148df86da1fb452148d994de17c42a7814c87730ee41f648bd8f8a1f42453cd090796342a452c16d0bd1228645288ab12b515062e485410bd522364ca832c8083251c0208033063e0c4a43ec1ef19bd21760b4817f0d4921562b3871490a335cc6bb8ada9093214437c4841896e28c21aec4ed08c909661b489f080b3016412c406d86ba28ec036465f80b2197a28fcac700b2147a416c05911e520ae563805911b11ff61ae8a3b14691f7602c885c8fa32b1c416439f86ba28ec472839e8a4b28ec1ae85248f9f2b1c45e46ff958e1bfa03fca3b00fd13de51d835d09ed1f1651d835d10551ea651d835d0f51147651d835d0a3914ce563835d14762394299455d94761572296ca3b06ba14b23caca3b06ba29521d3ca3b06ba0e9a0afca3b02bd18061ae86008a170d7451d850a8ebf0d7443e400b86ba002c5da8bca8123016404846f980b21be237acac719a51b8e1ae8bb08dc30d745d646df958e335a04ac09500f229da304c6bf128e182418b46bf90e2153c2f545ad8bd616b42ec83e28c1306dc59d45f386360c5a2b2c71b12ed15862c58755128e16f432a85f30fba013c0db830e81d303a4402454d81e6136423240f781ee2012293c35d158e28ec64f85268a430a4c5e644e797de2ee43c344db8ffa1442264c105064912be0758ae48923107c1f5446d929e1fb4547444f81e62b9202cc0591ba2246c6e9405980b2250a205cbdd0f25061e2ef894909660bb41618419065506160c28187070d101e49287750e950f0e2f789db0be50876110821d06310dd60d4888c86bb2e8c0d58ba485eb250c5e78bdb148d0b2e4a784d706ba132a12ec435159d06be4a7835d0dc5068e659858d1969013602688df129d023e4a782cb0991013602682ed1291013651d808f165e2b1c0d7837512960b5c02681a317460b44203836d0fce23ac4f183ed0f1e0f8c67a8dbd0dbe1bbc3758add017e2fec5e781b7130a24f457886bf0a3228f403f8c9f011a2adc5d6825c846b11b44c48468835f28ec64f8949011e0f0c203836d06ea252c3f38b2f0f1e0b4416b82f507da100435f858b15ba261428c808d07fa0fcc3c48ad111d636f467a8cc9069201340d18ba30db224f45788a3d00fe2adc5d681af03461b9c11e8235091e12ec25b84b1081627ea0d7cbfb04ba2f3c32689fb097606ba12ec04d03462e8c5dc887d130a14641798bb1178a220c5e08bdd0f26223c603879f0a5e0a4c4ea82d71a160dd466f82c7196a22d437f88bf1b26023c68f804d0346374c0ac8151013635cc6018511117632ac6608cd719da340412e8d1719d22a04669855b197a23b4653885d192a362c24d8d7b103e29ac3c38d61133229244f98b6288172b2c0b9c10502e5102622387b0880f0b4416b837512e10f0e176894885eb0b4446f8dbd1912251c1a48d9306ea337c4a5808f1a3e0b1c65a82d71a1601340d18ba31ba605640a8809b1ae60db447087e7199233d459783c305e2252464f89cd10e21afc17a808d130a101c0d183e3047a1234524894c880f2fec2038bcf0c9a27ec2b08a4912990f0e1ba894b058e0b441e14407977221f428c82f317622f14441829317b62fc44478891116a1bfc45f8c070f3e22646558cc119ae33b46808d171502156c476884d0122136c37c88510ef2362c6bd8d6314d50f0e4a3887116410efe25b8aca87730c7418b437586a20dd40478b2f07c60bb44a443b589f2133a1d5c0470ac90dd604782c705a202fc05e8375128e2cbc4a482ed14020bd44a68353166d0dd65508948842b29ac6bd408f811e237c4a740db8b2e0e3a047c2d101b6023c163821511be1fa4433894d10ae1f3a17ac4a50f8e152c49f84a3129908564a482d105ae036c0478b2b129a0d4c10a80eb05ba2c92155ca050ec229b210ac08f05ae0b4406d8b2b129a0aac27484a112920b74232843308622c92097c4171595028e097891e811f25344a384a11292023c168804d03460b5c06d80a3041a25c459684e903ae020417a40a381b60b5c16880a309d225c2051c08f01b60b5c02682d112e2251c16e81a3000a0dd410a80710632021c1d5840706a613c454583c7014608a41ab86128757251c15582dd062e0cc419984fd09e229f21bac94705ba068c002821500e20c641ba8087034612ec4d28495028608a43e5809306ae18da1bac9fb020a) (ReplayFast.packedGroup 6 0x24445cc80a70ee21b9c2f3876d0382253425180f306ba24b408b8a1b129e029c49f894317221b9c4a684a306ba24b45cc80f3122225043b687710c9a179c0e084bb10e2035c08384351192221c234846502da19ec24487b705121f6c19683ed0f3a22b41c2888d0d1d05b64a089430c9a253c48887710dce1db42f381c1127e2534251835d10e2035c083893f129a128c21a83071291045e4a382e5022e25043b8864d02da265439c873110ba206208bc107086a232443188fd08d211943db82890fb60cb41f688ad08020e14160868e820f22744fd896d0659035e4a087710c9a151c0b689950e721cc42f640a7927e029c251894c814f24fc0958b911436253c4a1894d172a035c0d589db017a02fc3b4825301e614ec3e580e9014e054a06bcb91127e04ac50d84bb129a2e5412980f302a6035c05e80bf0ed21f2c4cf80e9014e14ea06bc2530256250c4a789111282193434e8aaf143209f417c866f050e070444e89fb05020a34352832d0aaa24f2053c0a7022e035c0834b999436253c4a1893f17322534251835d125a2e6c49f8a1b129e2e644a1894d09460d7449682650532252418389f106d61f2a5cdc4890f6e1f6c3c7435d929e1b9c4a689110fc2185421a835c973324fc09580bb129a128c5ca8b97927e096c0958299155d2e5617b843109192e4e4cf8aa8972312cc4a44b0f994e2d02237c4a301e613a42374ab790e22c3a272c4e5156d1b962c986e48faf1e6c3eb4a1b927e253421784a30a990b4e1fa8a1a83e307c416986f6924b05940b38a9e911b250c4a0864d0ee21c4c38581c10a0e0b042c0892505122232292c14b0a492e2e689853897130e6429c432592821dd41924ab582562ad25c3c8bb19552e1668a853896eb2dd44ec4b818bf621525bfc58717092da62ef87c696af327c4a48c951462329c64487af16b91d764a0877512861d7432689951222164c145452b8c9a27ea048c0910a552d462b882d4946f28dc59a4b4982be14d2599ccc10dc52996681883714c92cae6448a3095df2ee45e0877716d12ab66818d1694631e1437a8c9f104127965dc851d049e14843a5421990be2cac4f2880e842f086410b8a30903705540a38a688a0b14145c646e988321ba21b9c373081904f609e81191035280600a800d15dd22463de813f1559223e4338a0085cf004400782e68a5f223c2974449889214ba3e7c88f1121145622488908123024428a46df8dbe1f3a592c6df19dd1b8e36f8cec89c3138437142f385e61b8a3cfcc090f3d1b865cc86e09237246c2818942834306845a44aff85b62c92573cb7f12950ed60d083b4885310a457345c78cf2171a52dc4a115fd24d62eb893492ef066c52d487d8fde2d5a43acb33129918e63348638885710ac43a44e792ee139a1ccc87d0731294652884e6903f23042ac8b008937207c24d4b0199d2340c68b883716a1299668b8d1315a122864508d8493cf250c2cf8a648f2b35cc4f3411f823e2c023a5c7950935021e04380b08d9f1dc4367874a8c1318241894b5f97da136a4bbcb5f14a1149649e815112ed1446292851087a31f143e88a9b07a12c6626c843909952c461298b1087c30f8458c491f99d62e0441b45b79a062e0467445958b2a16da307c93d0caa247c30747dd91da1f725c2c829101d28363008776903f1ea4149881e864b155c192409f8c36195430e8643013e28325b9c9431232167c3bd864d13fd26e620c89b88307060c37046f5997e1bd25afcb7317d9203627f82c308322d7c174880c97032a8466f4b7f8f3a20cc5954b7d832a0c625bbc4ed09ae141a4f3c09b072b358c4c0419193ce0e520b6c19102da1a925bac36515b12dce3908bce96e32dc424d474d9b06361404d848309021d32094c1290481023e4a781b5011d2b865708942905b20b46b18d668aa7106416d855296e32d3440f4b6f9916251c4a48c9f0f5e29625b6c8a3140905f60be85ea8a2f02ec28b4b6b994e2d725b4c4e705262fb25b3cd091a160f4e1e583d312b10dd61ba894e87ab301c3cf42b587aa0ad25b0cb970dc10e76284839d04052036261880c81cf267c0734b5f8586130c206880c8a0b14145c74b578b062d5a5aeccbd0de92d6e041855e96b3253c48886630d0d0b7e29a86008083251c16f804096af1b4c2cc4b519502344c5a84b559a2e1564540898096a718045e14b5194e601625a7c19b10392d3630087868777165c1dd4b4b8e7e20623edc41912911df66598cb50efa1f6c4ad47b99a12342c4dd82b48df31ee437c43d187a22b625a4c4f915b52d1e04c87b2968b0c2c6444b43992a329a15ac839056913262648202968332f437a8ce88763078c0f283b0867b32cc19e8cb49333266437a4b3f8aaa1a9259ec99505152cee4a482b9065e0ca2351cb8d171e064c1b1828089cf2f0c5e68a3717ae139a1ddc3bb076e0ae43514b3598061442023c947008e0cd41894b2d95ba24f45788a3d0f51018e03080629643066c26f821110390a6e15d829a96330f6418749c7938e1bd256dc439135514b6296849a85170a2c31f4ad18a5214e44c0c8ed14d61f764c087dc90fb33ac67e8aab10fa344a42ac85506112b3e2c185628aa70da41ff80bb07dd14f62a9853c8f8b1f1429387d1158f1ebc644454d8a9a253255bc4030a1d0d161a28a5990421f42164c79b14b1))) (q (q (ReplayFast.packedGroup 6 0x170c35d8ae708f2195206cc1ab035201be30a894e806b1c9414f8949127a02f405f885710960f7c42783d905e213b401a80d90b0201bc0d5819b0352250c4a686750f7e17ca037c4ed099622244a68b6b0be500d61ec808d09da0f7c037838d12961c9414f884f10ae295401a84d512920afc4a640d9811a0bc44a58391071a25341518a4b050e267c1e38961093e118425b80d9070d0afe1ef84cb127a02f405f83d905e20a8c2f9876914960d840758a470396075c0f586c080df0f7c2768725053e213c42b8a55099600d446388d1129224f405d80bd017e023442583d905e2176c2c08587129a17cc5b586490c72164407a81d504d208a43d18ac1075a18fa01ac3df09da1c9414f884f10ae295426580bb15ba173428c8af1127a28f403f8ba705e62f1c5dc82f5193e252400588830fa602f405f808d1096210c1ed83d905e236f440a85810b0e204c408880b129a358c66f8d0b1b2626344f98b7905be2d8c2888aef0f3e14bc45d8cab112628ac37f85f30f7e1ef42a58b6b16b2255c1b0864912862f3c3b482930a5a2664674803506c2253417889f30eca12843e182e3054212543468229057e08d425d87b11136083c50540359912208417480dd0faa12ec2598d73006a243c281831b00de1f444958192806b27ec4e98034902b0f6404684ed07be0e341c8894b053e213c42b8a550e4a252405e82f1129a0a8c3b48a4b095e0f1c4b0824d04ae12dc1c34035806a09ca3eac99306561a345b445f3928e128424a8b37054217cc3914725817a02fc3e5894c8a371f5440a429f929202342bf858b053e02f405f87cb12990a7e4a580bd07be0f64178829f05e200043de8769128e050424684a112990a7e28d87bf128e267424a848d053e292a28dc3df07b20c341b08769129616944a7894d09ae1c9214fc29f0be623da255c83305a909be13789cc88ef09a43ab824488df2534274894d054611da227c7cb0a350aa607984e91336113a0bbc427063211d4154846e818b010c062416f927e18ec4d840f9884e0bb4510405d8a961d9c2f6402b805605dc02e80f8805b05dc016816e830712ac0c1408f929e0da4047462f8336094c3174337828e052c2ef8336975312942464ba796c21f4c0c14ba5825a123216fcb79128224fc5b187d305bd2c7e25d8b1e8b331bb42cc4ba3965216941864ba190ce27825cfc94f0daa24442bd4b7b929212cc15e88008adb1bbc2b64a7f89ce2cd2512c08d011218124ffcd1514e51e3652f89d28c5b2cb44a4417d82fa18b2304c78d0c110eae4a384a9003600741d5433986722b2a351c6a30935048e3fb8a2481df048c077483592961fb441a477392861dcc4ff4477929a03cc23b45ab861216ac4d7c13314fd12ae28c894116f62e0c25542f597820bd45ee89ae83ff041432681fe973b162c43085ee97370c34509890c897b018425e4ab18b820f8a077c4a301dd21ce4398ab094cb13fc1de44e7930a14645c18b611786142c273851094af253c49687ed0c211d2e5e7874a914322846c149bd886a10bc3fd48c980fa295a31ac7cb0c69227e2c38b988c6f2324461889e8647252419189bd0651064e37188c114c9063e040863683132e345c78193127e1f4c4a0818f031127464a786e713a11c5e37387ea80b7016c49f4299927e099414c45219222164c38b44f79772250c5e7829309ed14464c2851917062d8429a860115de2ee428e85110a42136a510c4a314412e66438854b0bd12e46082889a96d7072c5834b5b8b0e17d2499c20d00d513963ba893284d7127c13584e494af03cc52b4aaf929e15dc5574691868e1a42484c7e31211044e22c81130735085e4a3878d042e0e6c3d880f116b52d5e32a8a6e90070d9c17447598b0229ba097c12f0655085e1978335042d03e607c8318867f111c19f8aca84371d6440142178436085a19ecb5d16ae0cf40ae8109049d2cb64a68af702712b0e4a38afb0a9629b42c382850cc20b345614a238b7a1d5c142875714452c8e4a786db125a168a51dca3b12b92c6e22381d6892313f42484b0f929e1b6c481861480d7111c0358318959b118422e839a955f243c3434635861218d459149b38eae26ca548c39b03ae023457d4a418272125a437c9930cc106260c48318900721bc49188ff1005286605a83ff07dd27be0968af69327129424a421f9326251a10dc21f04360c62255c4ab144e2d82411cd930ef11e962cf85710f4a2464411406b810601aa13fc27f051a1c32279c4f312b125b60918b1a895719945b084ab0dc123f60f48718841b0834078839a911b10641f7485d8fda0db44f746158c2a285c308481997da1e7a2a3c5470c3217b2234c98508d11f6e67e8c95161d1ce654087ad1a2d1cc666086de814f029c25c89488cdf2b7449e8af1165a28f42f3c24f0e422792244c93f09460e12234c66516c10e1649f8253070910065668940863b25044a1864d132a041e38581070e250ba6174829a814f24fc053894909a2253218dccb313b20c6c1b2831c820f070408340a7814e24fc4a7894905da237c05f80bd152225321c2c0f302a50dce49f84a301e6290218eccb315b20c74037435d89b206a42654117822e29a2160c949193e1ebc5b5416d85d20dca08bc79d12e1035e4a786d515f1016e132805a814f286c4a784bb1282250c49f8b910c9a) (ReplayFast.packedGroup 6 0x97e12f850e848709f43b8824289e70bb437440e986121f2c07444ef921e04f450187ea89d710d44b2894c89cf19cc4864087812e021a106c19b04190dd64a7842f06e9138631088a0816324ec058443f8b7a257a086c43f091503fe07f810d08c513765ca876889ab0b944b6447d809e251a20dc21108f9062e27c818b04c6253a1f5c41b07d511f623e8508899713bc279416d858a221c0b6426f930a09ba130c19b04aa28ba036c7fd00da24fa0e1c26103861c3225ac5bd0b0e21c430b84558a961d5c2fa443b927a16fc43f86ba881f10bc4a6440d861a155c49c43db83960f464f88948879713845c682f307ba2d945b18997171d0e9e4a58873081d01464a3854f00a10e8e561893e85072684141402b805625021c6c1cb17350cf6511893e822f252c438811686370e9c27342fd802226ba177c3a714fd0ba619e894885c7128c4a6411388aa044a16fc5bd09c90b265bf894a857f2adc4a5421b82b2206a10cc7e5059106ee3878942835b1a844a741938cee15b2077c0ef127d060e459821a82430bbc090416d823a22420b0cba7030504f654b894e81c717bc13488d881bb165c16a40d98432252a062c46b018a054a017c32b005e200202ac48b13221252029c035127e0bc44f9894c806b0f7c42185db006a02ec05f80bd14de24f40c9805300aa25344a480d90bf6005c42a88571096210c427813705420a8c5bb8507128e203c46888c7119e25244c6894105ae195431c838d16d503660d48b1880ab014c0c980bb127a210c01a85db14de185c1ed82f1017a02fc2fd84b5128224f405d894916f612cc0b682bd0e1210ec56b8137065604b41148237094a0bf401780e3128e21e42a587c70b1a177c4e9836507460c644a680f508ba01ca029c193017624f442180350bb629bc30b83df109e0f6c178894f01ba06b44a08053031a122c118823701b204f402a40d992922dec20682bd065600bc07184ea80ab0bc44a4840d057a0362029c0bb127a06b44a080dd129e064c00080bf006a215c421884f07b60f6417885db037604f4326877b12ae05140b287bf02c2252435685eb0d060aec400832b005e018c032805500a6261c4a641bb817624f442180350bb629bc30c8617013635cc2e6851905e62b745788a3d00fe06b44a08ba7178e1f4c5bc855d0c022f0c5ee87930016220c06e8dbd0326005c05e80bf1b260f7c42783db05e2250c5e78a510f3e14bc4a68d6308620f1c4f98495047a2d8c2508bfb0936251c6448949193e2cd464a88791462226427b8cab15e62ee41e8889319d61b7c15f88690376337c18d42bf929210c400b82bb05d221a40dd880106560b5409b802f057d05160a2894e857f0ad440741bd894212520d6c0dd05e204e41e3894c828b198c33a40dd857e037425c894881bb02ec0c980350bb602f405f83df07b60f6425d894f000224f44218a6f0c2e212c42782f1129a10c40d684ed01ba12cc4a440dd929212c425b85f30f7e181443c854b0bd609a44018137053a0374151880f1296051403089df064606f44ab8ba50d82127c230819b067e076a0dec2730dba209441982d502e9051609b880f127a0b7c0a28957174a1b04230819b03b606f412385d107610b7e4a586170c321d0c54f865512ce12ac4a141ad929a06b44a442bf928212e44a441ad909e10c417885f3054a200a0c9c5cd0a3202ec56e8af1127a28f403f82f30016210c01a85db14de185c30c80bd017e364c42b884b07be213c178876914960d8417184ed129a358c21983c701362cdc15f84a113e625045bc82df128e32245b18949193e1f4c5d38bc30c0a21e45b5854b096612dc5e38bdd0f262fec5dc85110bd635cc44187cf07aa27944cf84d909d206b426f88bb192609a44cc8dbd19be211c360859919562bcc1238ce905262f3c44982750a4e1b7c3da8193079634220dec67f037a2b4c12342e3817e02f41ef82e303561da452580bb127a210c01a85db07b20bc42658949129a10cc2f9860510f2152c2f580eb04d20a0c12341bb929633840dd44cb87be00d405f80bd127a1da417181ab15120d8442782f1128604f40e58947065225321c8c48b12aa196455e42e3817e267c1788857017a292c4a480bb127a0b8c4a085db09ca00d41ef884307b20e44112827d10ae02ec49e85db05c6250427280bf133e02f45258769108600d4537884f05e2132c2bc85f9129a10cc4d28a4889971da41b080bd1496072c4a38a4f12990e4612382690bd6152c1c887cb12990e462f9894c871b0274360432989422cda171c0bd1496253415fcaf712910a7e38b894e85070894118828284df26fc16f41bb83de064a0d0c949065225cc1954035929200d44a082f112aa02fc05e87cb1299036609b894905e212cc2458495065604ac17e89470a961f540e540358e4a0a7c4a4808d10ae0f7c42783d9006a03640dd884f10ae00d406c80bd017e0f7c171826f05c616044278857006a03643928949017a02fc1ef83d905e2253456d85f312361efc3de857711f2198c0d0894284df2c644a641bb929613744a684e9071a0afc4d5826f0376185218dc7ad03250b8e2c0894d04df215c4278035129e18543928949127a02f405f884b07be0f6c1ec82f10bb627cc2f987bf0f7a152c0e5826f0e9e255c1b087e912861da4487850314a60d4c15d870705aa)) (q (ReplayFast.packedGroup 6 0x2fc05e85fb128e15b4313894911ae239c26c83b51286059c09b879d100e2e04537814101d619541c888af08cd059e1da894309b20db43fa87f311d606a427a80bf017a17ec4a3854b12920bb446b88e702ce0ed44a181a9099e136405f80bd12920bb44a3841906c22ba43b48b8105760a742d6894112ae2b142c8867b147e2b5407a802f043a19f4548416793c6059c0b285ad153e25044e28ac50f8e143c4f5859c82c3253426c84f5076a0c743e482cd026e201c5c08afb14de050407582690caa091c0ed827d02c10c764a182ed138a264c32984b9025a2504562831c8b3b0b1c196416982d222920b8c9410b3a19243558171051519ee4a0864d097612cc59e45e78cd619ec4b1893e892f128c051849686bf179c3a540c586d227c2049c093018903a605180e88127040c232407b80f6024c1af81b314ed1db6010801b04aa111c041819b0f6116a620c878a8a9324fc4e9866b0ea6127419685490b52198407a84a508c90ade21382f7053a0ada3acc54b14bd1d3e1f9854b128d021e10783c5010d0a3e186863b051d1bd637a8c9f10411cb633b8aec8c8f250c3bd86470a45140649e887f0a011af637686bc8e5716bc446423d85ba04e411e47278f96258a392c577129d1c5e377877513651c3e1728a32894f12ec03084a68a3f2cb428f470b811a01f42f747098e4e084c4a147019a1220c468546f7993e252434488b5158e2262071c4a301e6075404680e285fb069c0d2860706120bac01e82fc86770cec19c46df84c619d2253c9490832129a365c99f0e891b1e2aa856e8d8b029c24b45c78f7e171a350c947009212a41ff82e50f550d661ac87ed0d420b5235fc12b03e51aee4a08b790fa61912356c2f507a904ce3c686608253094c09440ed82661fc2057c93f01da02bc0ed426f84de1e1a350c3c112951a6e030822e8c5b1abc316856a8d13224c64f8caa8d0704dc3e34535930a14d2339c137101d19665708b348c8b2e0c5b0463f9b06112c4a644c990c217143ac41738ca211c40b9408b8116132231cc6550d89185613a827b12b1180625d8b1c8beb066c12a8244830b0b740c245e18d6615ba2eccbdb17e105ee4a7835502f5140649e877b0a0116be07b894c8a071b2c28140dd86a203722d6c5fb1319169e0c684da8b2b1e8c480832c883f0bb40884397883e25620a9c7bf072d030e0308322815f02bc061815289df13bc4a744db8966136a2bec0f503b50e46176839089b70bb4245443f8b0e10fa018c031128d135e3968666882b1ea414984da86f303cc02142cb8a961d5c0c18b4a81ef03dc21884330ed103de07b82ed12910a5e43885ae80df13b426c806e850b135c27a41858942287a015c185005508f625084b9092d08ee4a186e713cd044620c888e81ef03dc4a5823d0476176411683c7091a2ea44f98a830222127c49f8947017e02f405d82cb127a1d5c2a582971292255425b894105be19ac54a8a850db60a1407a894315ca13a40468a2503b617ac1e18acb036e187c32a85a7082a00141bc833f0849147e16f8940896b15dc2774297929208ec11e80f7078e27cc49f8a83128e02ec4a582cb14121cec49687570a962ea434480f5096a19844948923127a123424f81110bb208b44aa84b70b4e250435a86b10a3e1cec4f980bb127e1d5c11e8ba912aa25044ee83ad047603dc1e384bb1506251c4a582cb0a960a1434480f50e6a24f42ec816f0b2a234c46d85ad100a0414192829713f60a2c18686550afa0f0a2d6c0bd017e21a22cac73b047a2ea4541894713e602ec49f87570a9619844aa89410d6a08ec07b83c7097602fc4a582cb14121a2425a8735124624f405e886901ea152c3ab82cb100a041419286510832223c2d6869b0bfa15fc380873f0ee615dc27d87fa8a3f2b94274808d03b617ac1e18acb10da1cfc4a1872b0ed912d61a8894a81ef24f44f980f6887f185c414859482c3250c393864481c72c54071894681ef03dc05d823d047617641168a83127e1d5c4a386530a9610fc57d808d129213640ea8599165a250207bc0bb15ba261428c82f3001608f411d85d9045a253c6de80f71a3e24f45788a3d00fe05845e388831b260f1c2468ba913e612ec250893f16c6251c3ab87a300da10fc57d8bc31772102c3bb89490b860eb44a08d73011a24fc4a3843f177212d404d88710d36060c2a58757191219ac2cc8285067a19840ea8ae5074a0b3c4ec879d0d321ae435a84ed19be1bdc3e3868f0e7e358c3f38c9f0c9a0b1c67a88db0a3d176e20c83ec8b9f1afc57d814c81530a7405440f781ee27cc49f44e580e6031207bc93d129e24b405d8861047a08ec2ec86271292139407b866b13de250207bc0530eae253c3f680f7098a1bc42e189410c9e19fc2bb84e289cb02fc05e805309ca170c4a444e592821dd433584e50c9e274c33f80010612291c0828ac10d5503de3ba85c31281039607280f68b9b03ac0804575825a122a147c957051d159e16e8af483ef173c0fb83ba887310e4184856705370a8414d44f589ea15d20e0c71303821c2a2e1c13915ed166607a80f30c4916360ac814702aa13b426c84e914d217844a74579817603044af456d92be1d8c2c589ed173114b627684e909b2252c3f6806e89cf0bc416e84e7128d143e4a085550d6615aa281c6c711ca062227bc7f709dd) (ReplayFast.packedGroup 6 0x162c0358add02262fec11f80cb04f62d9c2508c891772128c49f89410fa62d8c5bc853507ba1aec5e08773192628f457889e50f0a0a4c33882f5141a206435f894714621b446748d031a2e192c44187cf0d7a1bfc4608a810ab61294124854b0c4a03d46de849f1b262bc44f2829317722c042938bcf03ce075c26f8c9f068906ce4a087750cd609ca089c94b0b0e24fc4a3854b128216f4335854709820cf433082cf0f3a1a6435c86b512e21f1c1658187058e18dc46682de81871064176807507c624bc251893f049212844a3854b07ce06dc318806b85da01d4209841907c624bc1b587df094624fc24f84991546081c061827504f618543a9806a81f709f43ba823e81870bb403a841308320f8c497894109a616c44a5836b06da0f9c0db87df0dd2128c49f84a1128e127c24c84a51396023c551820704aa1dd4335827504f6185456584f109be030c2a1806b120603ec046858903be09cc22c879d032e25c207dc1b7129624fc4818b0b01f6158c09b858f0a91030e4a5893f030619ac312866107421ac435a8903161e1c0c2838563156624a409b87bb0a9101ae26f84f10932127c5658255041a11ac08980eb0a120c241e6801900d501d6250894705da01d4159885f0d2a223203ac4a3127e12844a384a508320bb40cd80c30a960e6c251893f0942251c061854b0366092415b82ed03362cb44a084a1128e128c49f808f0366134c59480c30b7e189c2a584a500ea24b442b8193047e296c334829680eb128c49f80c30b7e189c25089470a96066c252808f05da2504594857700ea06cc26982490c4a099c2df893f128e19ac25a81cb0745099e11f827d0326099c32486cd04e50e6e4a5835306a213a45a38a4b07de09241f88631011a170c4a086250e06127c24c84a51396166424583bf03ad0ade2c08630852f09f41394193928e072c14b830c8187066c251893f0942251c252808f08320bb40cc897704aa252c4a088df165206cc2698aa311ea24542eb89350cd6060c3b684c10186250433586f11365030e0c981cb061a29ec0b6879b10f622040f887cd09da23ec106837d0d22030c3534193928219ac09f864903261bbc355867d080d023e4a784f9011d06ce4e584a3127e12844a3841905da12140a0892f028616542b483e3036e0adc4e5898d193e2504251893f0942251c20c82ed125e0f8c5948595036e15a403a8d7316c60f743258b790d7619c444187d31b26322424f8499069602640d986d9011a03ec5dc83b50e8a1d6c03c82f5178236f456e86051296337c3e78a3d0b7e14d45fd8d6315f6189c4b4877307aa11dc04d8b750d12324c508827504f61bfc6538b3315e22d9c5ae88c102c233a452c8d03106e345c5558ad0856f292c43482bb100602a44a5802f026e118422e88df0dc2066c223825507362c340ef40fb836e1d2c2d2894b1206293206cc00912b501d617683ad125e12cc16184ff13961064176802f065601d420c82ed07c613fc04784b30586128c49f84a1128e272c21582b71006252c09b845708c2117446f84730dc203ec18c809704c226e406c40759496026436c83bd00ea042c23a831901f611ca00cc143003106d60da84fa8dc316fc0cd86e0837b109c25982dd03791b864a5856d088e076c2ecc2691521153e36c8a4a88fb2d4c50e85fa88c71e844f94235929a128c079823508c610d4276813c862b153c23e425f8bb22d843708ac90a6901160228314842f1db412a894704be083410b855f054e0c540228932884b0fc4212402b805625023bbc24f03122d323b9ca0d162619ec3afc2930d250fee1fd8864878b24f45788a3d0ab90f065b08a2702bd037637e882d1299007e20c801f05720372015c3c5078200aa3a5c3fb036e21e2180c30106550c964a0867906490d0e19c8343088d0cfe1ea86f686730ce419f472d8a6a2d32349cbcd169911ae4ac8acb0d25119e23589ad08cd1c5e4a18bcf05262f5c40c406f84aa066c3a9872f00de24ca0afc15f16c21b845648b488dc710e45c186e10d762d945a44469927e2d8c3e9846888931d7c224407f887201fa36bccc30dc51b466618b248d1322ec34446bf917632b235ec8990d111ab65f7879e8cf72fbc59a43cb87962f12338c3cb178d002e1e5800a85e70bcc5e2466585e62f1a325c2f3001501b603687768bf701b45e145d9930a199228cc9850a31057e0af86648bab129425d84948b2b24bc44644158bae165218dc31b0829173636b872c896b19c438b440d896a253a147c6d1051d0216042840c86b324b4543419985da06621aac7f706b10a5e14b894685b306742e6429b85b20a6a142c3550509106e26f841a8b5b17544a744f789ee253a2cecb09129d16463fa86bc8aa309f438385508717252c594838b0fae0c32224c883089113d659181991295096e12d86be88931ab4224443982be14621c8c943179a1c842ec435f8b3e246456f431d85e6002c5e3888285c713b426c81ac843b2d1464540c5818a04ac3f6894909e602f405f85fb05c60c1a0b3c6490c962bf44a041618a3a0d7a062c7ed129224fc06282db09e602fc05e81611292050421c894c82c324fc4a484f3018a0b6c05e80bf0bf61234250894c818b0db447188e7129213cc20c88d711d6251c176893d018a2ac41f6856d036e152c28f81a9017a02fc2fd8161129a))))) (q (q (q (ReplayFast.packedGroup 6 0x6dc4a581eb025a292c1198273069602642b186dd01ee077c47f890b1186084439f802912260ddc44d85ff154a059c5b5894683d7250448a81f305be04040d941df9296158c36e80f711fe246c488890b00522e4410141a1818e2bc421c827916f21b8c33289410fa6033c56e893d147a15745a9840b0016220c13d827504fa06dc046808f010e252c176843108661da446f842f1b7a109c6b98cdf005610641eb892f0986347c12484d3003218c42a2854b062a1d3c3dc8947191600cc3d783fd0f9e018432889fd020a19345e78bd705261c5c35e86ff034202344a5890312f207442b1856103e506865dc8b4d16be324c35f8b3311820684129822716c62fec29382c119d216dc68b8a810ab6358c32f41a1834212c41e341d985da12c41e341a188d625645658989089a13c41ce4113886210cc3b481f3085e10d401582ed09ea1db424785e309621f2c2358959159600640788989089a13c428483cd0631031e06782ed083210c42198769127a031c58181b7011a023c043894b11be10bc6de84271ae610d456e84770c6215142a58947022606dc046876908ee18c42a58947062a0bb41b5892f098616ac11f824b006625043ba866b00c2134c0e4817282270f8c2df86270bde026c0888bfb131608fc4b78245128204b42438a4b1b26026408980f7123624440e4820482272d8c4a0894719be252c32a89d31ac6044c64585190c961aec5bc8671110614544a087d30a6a2d4c20583d50d7a1bfc3bd8bcf15e2126c18d8c9513321e145b786bf0da233a441b8aab1a06346429c88d50a522602089c56b06ca018411780790abd0446176808d1296237c59687d912820b7c3ba866b020219540d983650c5a12ec2698061149608bc03c855e8203158c46280f6818f06dc04680c70c3e29bc2de85bf047e24bc1f140f785ae0b4440740c3857203fc1de4087820224f41a980c3168e292c274819b03320d44015841905da10cc3e5876915fe00642d883ef0492251c2df81b707f20fc42a58a6d0bd6187c0468087091e12dc2588acb03ae07640788a8b0b2e03da080c02b06a62d1c525830681ef0c64278841a818706641a88353011e10641768763018610d421384330ed22bfc2d883ef128e06dc2a580590f96292c1a4893d0b7e1d2c536857f01ee251c2a583830b4a134c13181cb061a1e5c32a864300da22c445187c905221a3a07bc5c31281030e0cc876306a600ac17680c300560d4c20c82ed160a02fc05e8b368187251c088854b091a292c36c808d0c6224f2036c6430e7e227400488a9140901ae483890b0a9616fc31c8a6d0c36187439f837d005222c428d40598db20234318893c806b0bb425c8a408057023c17684a10946272c252849f128e24fc03580bf018202ec05e893d022200d41a9835110d2292c4d180590af221e44f0808d0b0a00ac49f8763128e152c2698a9501ea18f44028101065a041435c86990d1d00ae4a084b904f20824248802b08be11841c7405980d602fc01a8353134602f45258869094624fc25089470176152c1768111127a030407b849f0932272c20c84e901d60a0c1238269049a18c42f6848b011a187c25b81d715960ce41c38424806b1284644806b01ee2fec2518b6307ba192c578815f0cca220c28a80bb15ba24f451e85fb08160f5435e893f128e152c1768111017a030405f849f093212944e5894b19be15e431386ff17720a4c0cd83b500da36f45898c930d7e0164061820f0416077c5ba826904522ccc318858103d61284644829309462d8c0af85fb00da2c4c64983dd0cca102c1ea86bf1666082c10783b51b7a192c44185150d7a1bfc49f89470a960bb4088849f093212944e584190576200c1b380a9026e111c0c487c90f8e358c1a3802f193e00d40d084b7194e347c5bc8d9316ce2d74089881e83d71da431a8361148e25045bc81eb03da1f4c0658161083a2f3c68f8a3116ce149c6c98ce91182076a0efc19b05da01ac05e80f7093e126420c8247090a292c24882bb06720caa061c4a3127e01ac2508947129615e40cd80c11396077c401846108ba176406141df85da12844e584a50932127c251893f16c601ac4a3894b0af20ed46de8059191203dc5fd829315e2057c05d8add127a28f42fd8bb900da2c4c64983dd0cca102c1ea86bf0336192c44185150d7a337c37f81110182189c2a580bd017e1da4525863506c20b64123894116f235cc134824d0fa60584318854714621e142c0809b19d21b446b18d0311aa364c24580cb096e347c5b38b5483b720dc5558b011a06346429c82ae8227058452c40cb928e152c594819280b3322407b8bfb128e252c2bc829315e2057c05d8add127a28f42fd8bb900da2c4c64983dd0cca102c1ea86bf0336192c44185150d7a337c37f811104f209d413d8231044a25045bc8b670fa60584518878519d21b4468188c11a2e0164118827b0336251c2a580bf083207840f181e51596291c26187690576200c1de8137021e1f2401a83ec80b3030c4018769148e03ac0fc846b179e20f46b185270a52327c41b8aab0a6614e42988d9300b1030e230845d03b501ae035893c80eb066c12a85f5018e1ec43ec8b0e80d72cb40cd841905da01d41f1892f1282134c2d88cdf12960db41f381b70dd2347c251893f0942127c24c84a5011e03ec12480c3011a) (q (ReplayFast.packedGroup 6 0x240c587873d0ea625043ba866b098206dc4a5858b0ac619540d9845500610146218803f0db2292c1768087129610cc3b4893d0f96013c596894109a606dc00c808f11be10bc6de8427086a00ac20c8bfb03e603dc13e827504f62684578805101ba29740438cdf129610c42198769127a00fc36c8a4b0f96013c5968b7901ee2bc437184390cca25043e981f301aa2b7451e855d16a6102c005888317f60f5429782ed0832023c213842f1b7a237c0db84d304fa2684015801904ea09ec21a805101ba015c64586bd0dfe05443dc81a302b22ee4094877316c6324c4f286bf0f0a2ccc5ae88c119d2340c68b8d9301f5015e4a5801902a21ee40d18b790dc610e433289410fa6292c0f980d515ba28f42ae8b530816002c4418bfb07aa14bc21a8cdf00da15b468f8bb9052604a43b98b630d12279437f8c950d7e2ccc4608101129605443dc8cdf043a28c46748d031a2e2a042ad8056820300cc03086510c9a2f3c64f89990f8a364c67481da80af327c52c8d93160101465bc86e3087219944a087d301aa2b7451e855d16a6102c005888307aa14bc08a82690032337c4a5814b02aa27f43dc80611b2600cc64f86f7043a052418a8a110dfe2d8c31882ef0b16324c4f28ca713321b5c67488c11a06345c07d806d0616347c0288a8100ae156c2088b01074e20f452c40fb99be252c5b78837155614e42ad879481bb2de437184390cca25043e981f301aa2b7451e855d16a6102c005888317f60f54297811504d2134c6b98cdf1296195407d865516f21b8c21c866512821f4c0f980d515ba28f42ae8b530816002c4418bfb07aa14bc08a82690d66155406e85450ade1a942c58639066e19345dc8d93091e347c6598bcf052604a43b984b1169a093c5b1868916ce325437f86bf073e2ccc5ae88c119d2340c68b8a810ab62c0464f87c481f71ee419681c70c4e227c18a85bf191600cc35e80610dfe19443268bcf1ac62f5c4a387af1a3e322c5fd8cdf052604a45898b631926126c35f878516662d744608ce90b6e15645b7865e81ef10c42198769007e1b64525869c81bb09a406a80c78a8a18c2027c5c3011e021c21884330ed2252c17688df127a00fc36c8a4b0f96006432e894109a6013c20c8435084e01b44a0824901ba252c002879d057e031a06ec0dd0cd609540f940dd8a9616fc4a5885f01ba09f410340dd898209cc32a8b5a818f066c12a840880db252c42f8941069209242df819b15f629b431387a301f6160406389410cd2255c0e5816d09c60cb44fe80610bfe00cc1918b070606248406588b100d9031e2608273011605c403588ff124222cc156408b8396138c186404f928210c4219876905da197401f86d90f96292c043894b0056013c33581f3091e0374430843108661da4176865d127a16fc4a3803f0db21f2c00c808f010e252c46f802b0336095c126808b12960cbc07b80c71519022e18b82a7018d013e4a38431007e1b6452582ed08661da432e87cb003224f404780871296237c01584190116018459d803305ce013c43085bf12ba066c0638409062e095c12680f7078d022e0cd808f010e252c21a843108661da449e803f0db2292c3e582ed0cba21844a084d3153e251c00c834911be00ac07d87410116251c3e5843114961e0c173831f078d022e12485bf0c4e09cc00280c714f20c5c318895d06660cc42c08409061a111c12b84e302e6212c30a891d09e2022a06ec0dd128d03de1998447096e210427884df03ae03c422683190792142206ec783063e0b9a063c45308a225e458d403f810e252c176843108661da4063865d10c210cc17684310ed2031c44684c30b2a023449e802b007e09a412a86310a960c541888033063e0f1a01fc43108661da417680c70b2a19740cd893d011e07cc48a851f086210cc3b482ed018e165448b894109a624f447a81f30cd6130432e85d70336092c13d8087129610d421780dd111a130c1a4808d011e237c213802b0e5e1bc4377867f020210540d9826b02ce10c4219876905da19742ca824b04f609d4047888d0986021c4a58419007e00944a3811302da1e6c0e580f70645059e01980610ad61dbc2da86b51102059c4a581830f761c620b3c21708a20c3a07bc341043d03760e88b2303e5031e0cd808d036e033c49e841905da10c4219876903420f8c2df8a6f010e252c31380c704f2023c46f8427086a03740468a6f0c3a186c4a58627128209f425d88b7117227dc269812d149601e40b3865513a60d9456a816b057208bc18c8335128e2bec3b3873f12b622a419040dd805207445dc8293127a02340db80cf08320bb421884330ed206841f185bf14de187430d8619010e252c3138add147a031c13c89410fa62bc45bc827d011e237c2178dbd084e10d466f802b04d2088c1298227039e07243188afb09a62d8c5fd83150e9e251c64582ef19260b0467481df19be2de44a087d305de10e437186650aba2d4c2058a0d1032324c35f81610f0a1b5c00588830a5e1af437f8d0311aa252c00c80330f72018468b865113fa19341968bcf0ac603dc293890f118620dc6b18cf51a2614a441785391b2614c406e41df8f96026403c81df0caa0d9432189fd0abe018424783130bba2a2c09b844b1236065c36441679296158c07b88ff0d3d00a630e861b04f2250413d827504fa) (ReplayFast.packedGroup 6 0x252c46f8037076a001c49f84eb008206b4487891b005624f40cd812b04a6092c079814d008600fc1b58367083207840f1844701d20ae401283b302160c8a027c7b1011a17ac399872f0c210106176802b000e24fc01883b5127a066c09585af04a6092c04780f3029a010c01f836b06ce0c542de89c911be1064276881d03aa07840f181e5088e023406680e9057203fc2f5834907661ccc397859b155d00fe18a8253033616bc4e4808f01e6237c27584190fb21cac1f180d3007e13b440e81e303ca030c223403f8336295c09e872f0c6202343d8840905720ec201bc2ed006216bc4a589c9011e237c003893f09d6106436d890312f200dc0158007127e04ac04784eb006216bc4a582ed11be27244bc803f0eaa162c079836906d62c3c393873d04a60a642e7403f88320bb44a38a83086610bc591848f07c6010426140378fb2286c3084031800e24fc095803104a607ca018c007127e04ac05f80bd0e4d001e0158031000e0c1a014ca3b12f1001e015803105da12540438cdf02562d8c0158031006a2de40038bfb00522bc401f8add12821f4c49e8a3d05de146435d86650a6a2d4c20583d5125e05043b482bb0e46322464986bf1296251c2bc89e50f0a1b5c00588830a5e1af437f8a3119d2340c46a83b51b7a03044388627100604dc17680a9046e08a4096808f083212ec2598d731b2600dc3f687e71a3e0b54033808d12d21b244198a42806f35cc66f86d711aa24f4060894b128e21c4313857910062504047804f128e152c4388137000224f4060894100a62ca43e488b1116601ac2c08051061a1a0401b406b90e229bc152861b0c3a1cfc47d80d8809f347c033808d071225a453788ff11f6026c30d8d63009e068c3be878104e5019e3d88409041e05744958d63009f156441587dd19ea1ce453540378c9200da014c143125e00ac0188035025a00fc00380871296023c20c82ed11be27241f18067097600a448189790ec6162c2b188031496268c36c804f04fa24f42df890504e5013e0e882448053019c2588057009e1064176892f07c61654043894b007e272404788df033600ac0188035128204b4003811507fa09144a3827d0a9624f40a984950b7e143c25d84b30c4e13041398029057601ac04685810f620ec4487857702e2022a035c94b0f3a259c25586c8805324f44a585bf0c4e066c525834b0db215dc046802914dd019e176802b0062125202bc4fd04f612dc1f5404f88320bb449783e30b2a021c4a5803f1392023c0cd8007005600c401a894100ae1064176892f0b2a021c4a5803f1392066c0158031006a04b4003808f00020aec4018723026e251c2a58495097612cc033808d0b0e1604035841905da24bc1f1894b1392237c0958941025a09a4126806d0a96250420c83d305aa243c412882713a6198445888b3127a16fc004804e80db25c447f8051127901ae12287b103c60794565810f0779019e0cd894b0d92019c13e8275098224f41e9850f16a1019e23b86311279015e525834b0db2023402b8269044609340e481cd039e019c035806d0aee172409a406d81322a9427881ff040a244455e847f08cd01ae4a3854b0c6224f2033c2ed0929015e52586d9011a0d2c20c82ed125e0f8c2ca894b1392066c01a812d048a24f42df8a6f0c4e125430e827d05da252c4e488df0336250425d84b304e600a42b18a170aee23fc47d80090aae2a3a028c54b16520c342bb84790c9201ac4fd8638809f2814536403f800e00c4043802b011e106417680bb007e06dc20183f5092a123425b84b1125e09540cd85e31596292c401813700ae24f420c82ed017600c4015848d125e0f8c01f83ff128e023c043894b10ba00d44a08903009e014202bc7b1011a1b241288acb157213c426f846b08b6065a028c5a51296240c1c58ba3011a00042a7404f8696160c52582a5100500fe015803105da02ec2ca8306800f00ac01882ed0b5e001c2ca8306800f001c49e4033928e0cbc1538312800f00ac018830700660ffc4a383f5080600ac0188035128219ac3ba850f036e023c043894b05da16bc46f8419125e08ac119823907c61f6449a8b29092a0ed42f184bb096e12c452584c11596000415d880301521ec403a81730cfe04dc0468061098a1b24191806f0ae2019c16a800707a500ce0158031006a25043ba81b7011e021c4a582ed0b5e19ac20c80570eae16f4019892f07c61f6426284b50de200fc00082bb0e460c342e38946807f292c36c870b011a181401f8947110e1d94088403f8b7a1d5c3ba866b098a25ac4ea403380560c1c018caf1086210cc3b482ed007e1b64043894b127a292c0278b2d1282014426981b7011e237c217803103360354043894b086210cc3b4893d007e1b6452587cb009e2cb45bc86e308721994176808f086a10bc21388df0032250426980510eea19ac287874d00622ee417a8bc103360a4c00588830f721f4c6de8cdf000a05640d18409088e09a4113825504a605cc56e8b6300c228f428585110066327c40c8b87043a0c5429786bd0e622ccc64988c1194e2d746748d031a2e02ac4a58b2d05da237c6b9841900da347c540855b1b260e52055c94707e60bfc1938a8b09e2137c0eb80f501e21a5c0558911051503560d9805708060fd4103825504f61ec40ec8aca80af16f431340319296))) (q (q (ReplayFast.packedGroup 6 0x1b9c49682ed0d0e10bc2464069928201a4430864d12221dec4b282ed01c503a64a484eb025625043268911127a16443bd82ed09a603a417689410c9a1b9c00385af026a0c943ae88df0e7619d2074c1e704a604ac0cd81f31622009c05e81f903f607f452980e883cf093c08389db004e02f439340e3927e128c079814d062a10f44a084d3091e27ec44e824f014e0a04083832d08a21a940d5827f0bf2038a034c253025603cc0cd81f30a76009c0f381dd00d21c9a127c9410d862cfa125c943129a25240034249884e12cc176805483af075c3d882690b3108e60f58654846f1bac323422f97722964010801b021208ba11acb330156008400d8109162508ce331835e843b2de410e8940844b2b74112407395ba24f45788072845f27d4293422b95ba0f12114c9eb094e1902113caf102c1008e5dc89bb079e008c3bb41d5966607520e4c9bb039106ce6b98d1f1ac625344a38b6f1542247c0d9894a8047008c54d897a842f35cc67a8d63042e253207dc28901f5089649e8af1147a09ba111c8190ebe1ab210ec93f16c61f4c3964217806233a467e81b283ef33f40fb420f8b8227220ecc141021905c60a0817083930f3c0c441b38ab22a0410a88f1039e06546c18d850122120c457818b12f60762089cc95010e33a4089403b99d220dc0d98d63129a33d408a882f1712078c294892b007626ec0e441939502358c4608a750a5200ea089cd63129a33d401881a319fa2a042ac81cf022600ea08bc571022d05de3348192815f09f423b4073947a149a015c12b04a613a425180af0256094c079802b00e605da00cc14114961da400c420d906e08265c581cc840f185c1e141bf84a61102064c94d09d224fc25180f308de04ac1298a010056053401387cb164e267c23280c900e6299a01dcd63129a359c0df87990ef2062c01d8090840b07bc0f240438a32010a101c18b012107fe64981150062073a0fbcb8b0a5207320f6c87f157507ae43f87e30f4907860f0825e83cb230455681ce83c7068c4178529170a07320f0ca270c89077e67e810f168101fe0af8a2700fd00ee01d81db91e206ec1bd8d7283b329d43bc8d670f3106d66b381b483ab06e40e7c559150207364768215032a362c0488779031507266898530838f20fc6c441bf8dfa35f20ddca6b11dd06d65358d7c8367340c68c41a39a02232a0d0cd011a31067e3258884832f192c441400b8016220a0cacdbd1099063e6de8852831736f442440e7801e039a069c0d3129d042e085894280bf017c4a6418586760d0a0c1c427030905ce0b3850a80af015c49e4019833e00620b8c42d05b105ae096893081bb03744a4416784be17ea03fc07f16c1057637f88c082ab006c52c40ad89c2188c056414f8b5e03fa0a4c94d0b86252209ac5af09e504466b98cf5073220bc5398d671aee1e643bc803b01221be43a88d8710a2360c6c281110a6d04a62b28520806f00dc127403199ea00c208fc41905b62c12018c8450062340208accf5119622fc68081ef19be0362018c0310da1044e5398d831b0a344c088c8af090625ea022c2e1009212b41508a9880472f943848be28043008c0108044821f051c0a5804e803b05640ad804e8037006c00e804482171c743724101929e243c57c40ff88320bb42d840fb83820cb207bc6f519d103c65c183c081532f3c054894281df159438f832c81bb2e1c05540d9992600ca054cb53015103565a98a0c80671afc01940d38aee1f82066cbfb0b5d030e49f830901460a6202bcb7912822bc456e8a3d0aba015a060c943179e0a4c5b840ad8c42026c31488a081572ccc51486d681532f5c047c2931625022e0cb880e810f0b04595407b992a327c4cc8ca719d21b4468188d50a52345c68c87ad19ea33f203ac013001e049c393407187222ee417a406f8bd206fc0dd406d87f6252a035c1b707ee141a033cc950f09017e251854c80b324443424057927a2bc4289847c80a30bb42598494809f27644a387af1291011656c89488083251c18c855f0081010e12f86bb16c901061ff8044807f2de437140378a062d32019c6d70063327c653402b927e094c1bc4025928e1284019401f8976125200cc09906ae063a003c2ed0832023c0158057000e24fc09580f909d600c42d7802506a206d40cc8b050b622afc3ec872b128e06dc1fc83f1006e007c01b802503320bb401883510e56106404785af0fb2001c49f8abf0b6206d41a984eb0256015c01586db0eaa13dc00c83f107f206dc1a8893f0832026436c807b00b20dfc18a82d5076e02b40a782b909e22df200cc041004a06d41768419011e00c42d783510fb2001c49f84eb0b6213dc0cc87550db600dc39581b7160a251c55f812b00560d2400c893d1742251402187750b9a013c0c5857f077600fc2f5404f8eaa1b6c3ba85cd080e098c0c581cb0f2e21dc1dd4043927e04ac4a084b904f2017c07781f70495010622789a30f9625042f3850c803f2c8431782a903360e14274811f032a01c4046838101c6250449e8005003e0ae41aa896909a6185c19689e9046900fe18a80ac806f001c129893e804b023c01885af05da252c46f8007127e13ac095802b01e6272401b819b076a094c49e824b029a010c2de8315007e0d9c1b58041004a24fc14c80cd01d207843d84025809e023c01885af05da) (ReplayFast.packedGroup 6 0x2ee40218bc1179e2f5c589851905e60bd438b8cdf12821f4c5bc822b018232540198c8b010e33a4556894d0f96065c29786890dfe252468f8d9312ca064c5b1816482ef2ee45bc822b0181017643886270a96360c6c2809b11561acc30c85550f46149402e856f0ec21e04211416b87be0f642f9416580e620da057c94d015e0ed44a140af99be2ee40218bc10a320bcc17a8717032e14bc4a18293179e2f5c4a4894d1296009c01d893d02ca01545fd8b130d121bfc4a0819b10e21eb46b987d31ac62de411580c1192a00cc4608d9302d621fc2df8627010e33a45568529015e337c4a4894d1296009c49e805517f625043e98bb916f2250c11580c105262b740218bc1179e2f5c5898c95033606fc5b18a3d15e2021c6748837193e1f12057cb8b015d05ae6c9894305262ee40218bc1179e2f5c4a4894d1296009c01d805517f62c4c28c82f305ea1c5c66f89410fa62de411580c1192a00cc17681970a5e1a2437f819b037e2d8c3d68d731ac6347c0438ce9155a07940c98d831b0a11ec41b84190cba11fc03983e319120ff41f9892f0c2a08fa0b2ccdf0a322ee4179804305ea065c5e087170a5e322c35e86ff1292251c3d78bcf17ae2504013893d1286066c149803b12961eb46b987d31ac62de40b2886110fe16fc313822b044a2d7c06c8c931182364c0b58bfb037e03045b1878500e62d746758837155a2e2c29480af839a026c51680af0f4505ae4a580551299059666f851917720bcc02182f5032e2f0438b852f19161af437f8949128e1ebc5e78bd71282009c4a1819b0526252c01d87ad0fa62de468f822b044a2d7c06c8c931b2605944a58055129905965fd81bf01822d8c3c2807316ba33ac48f8aad0325058e2e2857682ab2fec06e822b0ee5053636c8112828b255c0b587a700b1043e5b7820c81c70b740a24069928e152c3368176807701a4488894b01c621844a4894d004e01544a082ed127a164409a85bf0c4e00ec2178145128e2ca42bb8163025a19a432980ca807733d466f8add0a322ee41798043129225344a5802700aa2fec22482f507aa01a449e86f70dfe327c5e089410fa62de409a8b630a6a1dcc06e81a3170e038c43085bf0c4e28f46c98d73007633d466f8add0a322ee41798043129225344a5802700aa2fec22482f507aa01a449e86f70dfe327c5e089410fa62de409a8b630a6a1dcc06e81a3170e038c43085bf0c4e1dec51e841905da364c326891109422bc40b08c951332043c4fc816b04ba1a9403085550bba0cd40a6410f92821dec6b98cdf1296358c287809b029a00c419a83a5098227ac25d869a807732246498ca715e214740b082e9021e00ec0aa814c82c7251c2a589410ef61934430850f167a1754065868d065a0b4416387c6828b10bc4a0877b0c9a24442508b1f174a10042bb8b3c827f25044a38b290a961dec3268861019604fc346814510ae05e2087c0d91ae6051c0878a59007505366b98cdf1296358c4a6874d0f7200c667a8ce9006207da089c94d028624bc52587cb053501a64a580e31292253401380551296218449e85bf0c4e28f46c98cdf15ba14645dc82f300860bd45fd83d508922f045e78bd712860a4c58986890dfe066c6b989410fa625344a48b7904560ed40608c9500662bc40348cf519be14645dc82f300860bd45fd83d508922f045eb829316261a2437f8c950066068c35f894d076a2524176894b10c216fc3138d93033635cc6b1811116c6021c674803119fa14a40898d6319be2b7428c8bb905e6010c17a83d508922f045eb829316261a2437f89490f5e25341da894b10c216fc3138a3d1b26066c6b989410fa62de40a18141125e053421887cb0ed2184c03c892b03c6327c45e414d925e05044a08d6319be2b7428c8bb905e6010c17a83d508922f045eb829316261a2437f894d12921ebc1da894b0c4e28f46c9819b1ae61f4c5bc829b14961da430980791256078c64f88bc8227293c1e38269049a095c25b84b10f462d9c04d820880d33224595803b0a4e2d8c2518068822304ac1298a4e81c72b7428c8bb905e6010c17a8949129a252c013805517f60f542248cf51ae625043e98cdf1ac62f045bc8d1f05da038c6c9893d147a327c37b86ff15e208ac3b980dd170e068c2ac813516c6058464a8999022600c421783b509e60da45408bcd017e02f410a88f1022208bc644829b065104d64a0877b0c9a244417684a300ea04ac12984eb09a62e5432887690aaa276c0f9810681c7347c28c8bb905e6010c17a8949129a252c013805517f60f542248cf512821f4c66f8bc116f2250c5e7829304560ed45eb8b1301821a2464a86ff0d7e00cc0d18d93010e085a034c075025613740df4055928219ac2d780070eae250c488864d0dce1dc41ac81c105da10644e483e3125e134c4ca8b3d08e213044438889050e218c196894714b6152c0b282710619009e4a68949127e01544a6893f094603cc4a58949049601a40958253029a250449e84eb02561934488859105da134c4fd8895113a1e9c07489410fce13ac071825303e6009c05e872680ab109c25982ed00a903a649e859f122225043bd823704fe0c342dc860f02c61002071c64d12221b9c11d82e306be084c5a74069929225344a5893f0946092c09584eb091203cc129814d01d224f42df80691222)) (q (ReplayFast.packedGroup 6 0xac213842b0032136a040c185025d01ce0bd894c8057252401380530056250449e8b2910ce2534213842b09b6292c1a5857700e500ae4a68427096613a449f802b140211bc24b81a505d501ee127810680f3292c17583c680d325044a1877b0c9a19442aa810680bb17240b14053804e253403c8027129a01740298435086210cc034893d1282250c3bd89490ed203fc1ac864d12220bb41a88aff111a251c159854b00e6134c295889d0ca2155408381ab048209a431c85fd04fd01e64a781a9035d01ce4a08b290a96252420c89430ef616fc360864d12220bb40968a4b0a1e1ecc38387910cae1bac331826303961e5c03986af04fe298c56a40738caa0cb40f485f080d32534029843108661da421a894100ba250c326891112920bb449f812b04a6276c26984890486041c127893c80a7252401382ed00ba01a40398941127a1b044a6835300f202f402987691496193c1b080eb09a60c343bf817505222ea43a440799282250c3bd86c10c9a24444a482ed023e251c594857700f225043608949023e251c59485770a960bb41a8888d056610641a989430ef6193448884e9025a050c525850f133e02043d987070f221bac33181cb04c61e5c03d82c505222b543e486af0d0218e203dc9430ef6193432b86c10aee24440ba8a610baa09fc4da81d680f3134c5d4865102ea1554083866305221d22039c94d12ca24fa034c05d1292009c4a6806900be032407f40699292009c550894680bf250417680ff017a02fc4a1893d0ef61b042a5864d06a62a8420c888f10d2292c1b084d30ca2155c0ba830d052a0a445d487c880bb2534003894880b310042bb4027929a009c1ba40558d321ae444b4033929a10bc49f805f10ea040c25180f309b206a4095825309c9009e4a68033085201544a68033084e25242598941004e252c176824900b2251c4388993127a164402e87ed0b7e01a4313813e80bb250402a893d0ef6009c4a482ed006612cc4a6842700b2251c4c9854b129621c420c84db0aea0764497822915620f8c3138769030e1a0c4014059929225343b2803280ab250c4a68949000d00ee2138079030500ce02c8941127a00ec4a6803311d20ed44a8403392920bb44a08027127a01642758b631b26222444384351296253401985910aee255c20084bb1116175424a8d850942032c02a8bfb015d00ce28c8bb905e6010c17a81971282009c3e98b79127a252402c84eb16c614d45e08a0d044614bc44388890b72364c01d894b0f5a35cc66f8d63129a250c5e78293043a2d7c34486ff00e621c4313803300aa2fea019c17700ba325459486bf006615dc2c085d10d1625a446e809b1212266403d87c119d207346448aad02ca2e2a02ec05912920bb421a894d00ba3224431807982820bb420c892f07c60a6c3b4407399be2ee428c82f300860bd44a080270fa62de449e894900b213ac5b185351782283411181970a5e250c1498bcf043a2d7c34486ff110e22242dc803b12961eb46b9894d1916036464988c100e621843138079018201545fd40799ac6021c6748aad0a520bb44a388631b26358c4a68113029a01e4495810e80e7009c4a48c8b1296253402e805517f5017668f89430526250401387d31772010c5e08b79129201642758b630a6a28345e7821d16be324c28c82f305ea088c66f80d9032e14bc34486ff1b26252c01d87ad02ee021c6748aad032601cc41b4059927a252c02e859112821934013803b121e25344a482ed00b20334071894103521dec28782ed0c9a252c3f38419076a133c4a883af11a22b54357811681c725044a6894b004e00ec487805d0c9a24f42c8894905da0164066877b10e201545fd8d93026a2d8c07180af0b7e189c59e8b290a1e10642df887f12821dec2cf864d121e10ec280860d0472018456a832102da0a3411940e392821dec287894b10e2038c4f685bb129621c42c889410ef61f9c287809b087e227c2c682c90e5209a43cd8663061a254451a819b0af9038e313809a819b04b44ab84d305620862057cd1f19be2b7428c8bb905e6010c224893d004e0bd41ea86f70dfe252c01d87ad193e2f044a087d316f214d43b980dd147a35cc6b181e519d22664578816080b32524176893d129601742c8894100761934487894d128e02bc0718b1f02b2016444e87a7076a03a2057c941127a01743bd802700762524176894b0b2225344a384a1028a143c66f8add0a322ee4179804305ea065c64587cf193e1ebc45a86ff147a1eb46b987d31ac62f045bc8d93015e21841ac85bf0c4e2fec09a809b07aa2d8c29a81550ee623044e38ce9155a14a40e68b8b106e089c5b740af9296009c02e8949129a01546c98cdf15ba14645dc82f300860bd40cb8c8b0f9e24f40138c9f1292251c3d788b50dfe250451e894b00761eb43e9894d17822de45fd813507aa2d8c29a81550ee623044e38ce9155a089c0d9405d80ba250c1da894c80bb337c5dc8add00862f0428c82f305ea1c5c0cb852f12860a4c5e78bd7129202bc0668b130d121bfc4a08027127a170451e894b00761eb46b987d31ac625345bc82ed017e02f41158af10f96030464a8033118205ac6c9896516c6021c6748aad00ba14a40e68b8b106e149c6448113150505ae4a68027015e02fc05e87cb12920bb4066803b02d6252c3d689430526) (ReplayFast.packedGroup 6 0x264056893f0ec6152c09880af124e01bc4a78947127e1d8c43387590a9604c42d281cb00a101be49e88670ec6152c0988383165215dc03740af929e24fc2d280af12790146213893f0a9601440748a5b13a502b64a68965086201d43b481be80df243c538806f148a1e9c0838a608133000c2df893c809f25342e189408063162c4ea402d9292042c4a78003009e24fc4a388670ec6152c0988383127a16fc5d0813b14e2187404c8a15124e00b45d18b29110e1ef43cb862b0caa274c08388b10c8618f426b80c8805b000c4a3804f127e24f44a6886710f2023401680308133000c027893f128e24f42df8a710ec604ec5d0810b129e219c2a58131070602645d18b29110e1ffc315859d11621cfa04cc9470006013c433893f129a00c449e8879011a00b64a0856d12960d4c36c80ed017e00b2037c8670ec6152c0988ba2809f253409584a300ea2e543b481be80632524085894f0006026406d893f129a251c4a1806f03de013c4938d9317f632245e685190e42067c28a84690cca0e441ea86bd1ac60e0c3e98b6319ea21642e1810f12be29c45bc8d7319c202b429a86ff16a622fc51b8c930d7e00c43378a3080df219c49f87630a9604c436a894b106a162c481879d0f3615045268957051e09b424e80fc809f25244a3810b0006250c04c80db01fe253c433893f0ec6152c09886d5129a24442d2806f08da338408985c90cda327c24e853d009e026c0f78cf517f632245e6851912861c840cf851508d219941c883d50d7a1bfc45f8d93128e358c49f87d316c6170c0878b791ae614d45a98a3719261afc6538b5d0061044e36f894e821f12cc2138867127e1d8c2a5813105da03a42ba849513261abc0b781cb14b618e449e40ff90ce24fc3b1854b0262253c36a894b106a162c48185a30f3a1e6c2a08a4d12ae11e413680fd8c6603ba06dc949021625340018099127a03364a78943122219344a385bf17421dec4c780f902560bb427584d313f502664a4894d00af25042e14035929e1fb448184eb0ff5000e4a4894d0b862de45fd8c8915ba146406d80fd08d219940cb8515127e1f4c5b180ff00ae0f5435e80cd128e358c3b18d93006a10d4085894f127a2bc451e8099097e15b41778d730aee252c6708c930b7619b437f80d90276127464f804f194e038c5ae814101ca33a400140ff81b603345b9893c81d30bb426d84b3025a21ba066c94917f6322456e851901b603f42348665032e145449f87d316c6015c1ea86bd19ea1d8c4a38d93006a10d468f894d0216253c2e1841f01d210645bc8887111224f457880cd03de038c2dc8a3d0ada0bbc05f80bd028204ec4f08ce119262a5426d86ff0d7e18f46b9810e81fb253401a843512ca252206dc949128225342e140578a321994205811316a500d64a4893d006a03f44a680db00ae042c4a789470132243c49f856d12960bb43b1841906a2107c07f80e31562278405f80bd028210cc09d8a9509a603d431e880516720cb204cc93f128e15b44a582ed0966076404c40fd929a01d44b284310ed206fa06dc057006a042c4a789430daa254449e4057929a001c02b893f129a042c4a7894701b603f42e180e30866017a07ec057127e251c4a5856d127903a64a3893f129615b449e40db929a036c17680e30966076206dc057127e251c4a5856d1279015e4a6805700ea038a02bc10b129a00d407480f917f6322428c80db008619940cb851500ae102c1ea86bd16f22bc449e8d1f19be1bfc09f8bcf17ae19646c98c8919261afc08a8947129615b45b28cdf1ae628f46b18add01fa085c6c18d85027a2caa09fc94f0daa244407040fd9912045464986bf03fe073c5958a3d19ea32244a38add1296337c2b680d916ca06e40e4849a81d32534085894f12861b5448880e180ea259417680e30862252c3b4890311be26f206dc94d0b85000e68f894b0276081404d80030c3227841e181b7011a0e4a01ac941129a170c4a4402d92960d443e58941027209e425c841f10d200d443c80fd01c20394046802d08be118406d409988561da41a88419058603a404c83e8809b01342bd412982b21b54094413d890222b435140998db202641bf8a6482771614103413592861b54488819113ad042e4a489470032042c09a893f0ada24f209ac4d1129904a6326877b025104ce52d81328217252c08584fb1299045e25884990929042e085893c80df250c2c2871d00dd042e4a18019026a1b54176894b128e04f43bd841f0c9a042c08b85bf174204ec49f87630a9629b45948383129a04c4315861b0c3a170c21784a51162175417d8ba50c062a7a09ec94102722bdc4a6413b89a2253208bc41905da045c4aa813b127e2534142805e827725944a64135929606bc4a641318afe196a01cc039074904be4a186e712a1045e22184450ed20332089cadd0275041e32a88a9020d043e45f8d630136013c0ea410796da1952081c0eb034a2012074c42b0832269c3b485b081c70d4c3b480fe819b0bb42d840cb846e250a064c5bf0556256a060c1390acd02be43f87f716d500664a48019129a170a043ccfd00362d02039c42f0479014e3f3813c8057186435986c6804f04c43758674803325344a4805300321d944a340199292009c029894d003212cc176842b03b21da407f401980a625344a4802700e6)))) (q (q (ReplayFast.packedGroup 6 0x322c01887cf103210d44de86bd01ae13bc3798983179e10fc054849b01b2019c0ae8aad0ab22a0404c863f01361514028802b030206dc18b403b927a25340128941076a2dca00fc4a1003e100201bcb8b017d00d6012893d129e240c487800305ca16fc0958b1d1466218c25d805302022c8c4938921035625344a480c11282013401a8b9d04d2293a01ac09f004900c64a5856d0ec600943f389030006128416e89410b16007c1838ba5092a050408a8031125e000c25082dd036e0f941dc82a10ed100c601280c70ae500a605180e48047337c011894a804b05244a08949000600a4012894d06a60b74023402980b2253c05e893d003225344a489350db61dd40038037147d00965fd80191296162c49e80bd0ada01644a789030ec6000c4a684a112920b7420c806b005216fc41a805d00622e7443087ed026e036c18a8a79025220244a1802506260f841eb8365066a157c22382b5012a025c16a80b10576074402f4029927a00644a5858b017a1d8c02c894f128201ac67a8c9f000625243d787d315ba2bc451e804f0a3219945bc822b015a0c742b68c8b0f9e22d466f83d514222ccc0648d63129a347c01d85591ae600a407f807f01360e9447681b915020854071809101c2062a014c94d00b2253c05e893d12822524001803b1ae633d464f87af0fa62b745788a3d009e14643328b79045602b418e8019129615b464587cf116a337c1ea8a11166603246b18d1f0ab2162c3b1806b0b4a250c5e780a913822d0467e81a1150208540ed80731a12342c3dc88390052026c5b1849b006901ce67a8c9f000625243d780bd12821f4c56e8af1127a28f402785190cca2de411580ad063a00644a5856d19161f3c45a8cdf07aa284459980c91ac6347c2ac894d015227045a08cfd03422a0402c894f007635cc10a81db179e250c2c5876300d6169453a89b700e603b429b8091105e062c5b780e90936361c5b180290e99017e52581f2806b347c4a4805919ea000c06680910316038410a81b51ae627fc01a84b3105e063402f8b6e817b000c4a4893f017a12e426a40bf8a52026610a81bb013102f649f812b127a250405f877b0c9a01644a789110006252416e870f10c6180429580bd129a1224127898f003102f605e894c817f250c4a680bd800e2522023c11f017e02f419440298006252419a894b0b1601644a7890300520db4023406b8006252416e85450f46083c318404780060b7425483ab008e04dc035403780b2253c00389430dce24442d7800305ba2a8420c894b0f12237c4978a8300321bec4de401d9682008400e8109006d036e4a5894f12062e7c0988576818b0444001405d90c2017204cc0e101c6080a004c90b001101ce4788072805310643b1800305ca162c2548059129e043c558887300521822039c0db01da02440c580e91ac6071a02cc94d085e01644a58003129204ec25085f701d62bfa02cc0031292253403981a9128204f44308003129a252409d82dd094210bc26c85ad018a04fc5d2809d12862444326801f0032162c3b1807f12062c5c36a8099150611940de8a4b01ea0d2c077852b00b224f204ec42f09b202741b88003094204ec5258306827f24fc00182dd085e2b8a011c1b90342008c3ed400b801603e607c8670827b000c172894d129213cc09d80bd017e0ca2047c0d5011e1a4c33d41098042006c084409982d2026435440f7979e250c149819e80bb172402e406780ce03da09dc43706de0a6a099c5bf16ad04c64a588610b161fbc40485630ec6162c36981310c7a1c6c382413190c217140be84c88253158c4794125993e270208ac74313be1302087c2db0bb5042e06a822281ff051c09440518a8a014207ec15102b607aa04ac36b034e0252013c94f0236009a073c017024a039a07cc51903c2010a078c03f087203c2076cd8d031d03a66c6876a81c7362c0c740e19b16208a06dcd691aed03366c9819481931bfc0d140af82ce102a056cb530815029621a848c80a7014c4a740a183da24f2022c045128d02660bf8a7c80ff1b5438d84cc80bf0b6c161841906021972028c55500a1017629f895c809f01fc021403589660b740ec841909b6131c0a1892f101a0c141f640039292251c0278019000624fc2b6893c8007000c0cd80030352013c00c80030356250c4a78911006a03844a6404f809e06a4001405799ea07bc0dc404f9296015c4a6894f0006251c071800f014a02840d8804f0b86259402f893e80af000c0cd80991296253402b8353128e219c176894f0032000c02e8019019a24f202ec93f0a961d8c2d28131039601740a1899e80bb02b421a888700ba0a1c5d48957026502b64a685c3127e250c4a7891105da000c0d584d300d224f204cc94d0b86250202bc94710ce0bb400c84b301f2109c49f854b13261d8c09880570c4a18f431d81cb059a18e449e40038216000c00c80ad013203244a7892d129a172c3aa86cf06b224fc33c867704c602bc4a440c9929a250c0038948815f128c12e89d0815b25040a4409992920264085894f0006006436d894d128e24f4056856d127e244407040ad8006252c0a7409992862534003406f929e12fc2bb81008007000c00c40518c320cdc2f0404f89660bb42d381d9005900be161802e805b106447040039292042c4a78003005a251c433894d009e) (q (ReplayFast.packedGroup 6 0x1e4a6801f000e252200fc93d009200cc4a187e1086a01544a6804f004e1b9c012801f165a252200fc9410cd600ac3608947003e034a012c045004a2522022c941165a2522012c067128e24f4022802480cf2a74005405585da2522024c949165a2504024802512790126596800b125a0bb42d78349005a0504037865d036e250439d87350e6628244358947129a150c003843300ea134c4a18ba913ba2444326805501f500965968033129a001c4a186c1025e244437380d30aee009449689f1125e0bb41d684d300d101164a68b2d0cd62ca42ab85d3121a139c003800b129a250c20c89250f1e24bc2694041927a250c2c981f50e2100f6122897d0282181a014c5bf127900660148019001624f401e8019001604ac55181a5034e1e8403f82fd129100f64a6894102562a8c0d281a70f4200cc4a78ab51286244405d89db09462e542698b97014a01a201dc199129100a600c800b02562a8c0d281a70f42273c251894c8033002c00c803704ca251c254806b07fe0124188894907561a84019894f129a00ec022806703561b9c4a18409007a2cc403e804100520c22033c0f304ca24b4095852d0ff2267c55340198066253c4a6800b1292019c4a0893d00e62224443808302321efc00c812a8107253c4a685770d82001a039c033129e24b4041894d129201cc4a180068107002c04187ed129606644a44083929e00ca017c949096600ba035c2ed1291019e5968948807b002c4a685e30f9500ee4a684a301e609941768143024200f414c80b9127a25040ab866b140e1dd401d40518fce00943f6836d13e22522027c7e7004a1fb41b689f112910066033808500960062026c09712821f4c49f80510a0a0254041804d0f4201ac219894c809b002c026804f06da2cbc3c7408381e62532027c09712821f4c49f804f01e62532027c09712821f4c49f80510a0a024c00580bb009e04ac0418033129e095401b82611286090c04384ed03a6088451f40878066253c0058037012e25043e9893f00a2141413089431222025404980bb009e1fec21a806b08c62532035c09712821f4c49f812b0016095405d8093006e014428282611286090c019894f1222013c04181a501ce077408282210e2501464a6805106c6062404b89410fa624fc00584e9129604ac14c84a300d6066c0d281a7133e1e843e5829d0d8901ae005809712821f4c49f812b012602ec0278033129e145c39a806b012e25043e9893f0256002c14c80870bc6002a043c727129101ae4a189110c9a0702028c363129a025c4a087d3127e002c12a803702560a6402884310f96267c464404d812601344968033129d0136026894b010e002a026c94d012e25043e9893f025601ac005829909461f2c24684930176096c0268b96812f2cb44a4406b8016004c03540938016252404989410fa624fc04e80a3035213ac04b40a38066024c4a087d3127e028c0958aa3014e250c003894c814f13ac03940a3813a00cc176885d129d027604e800a813f250c326877b0b261c32004c8b9001102764a581991291025e4a781ab03361a1c4888942812725245964091882e0e5a03fc07f1299021e0cc894880ff10c44f9406b801a00545c9406792ea0212019c369001600dc0d4894d085e26ac0358087128209ac019825501760ed44a1894905da27c444682d306b2033c2d0806700fd021e4a6842f131a252203fc117099501ce4a78911053d01be259810c80db014c092406781a21ec2029c15f12822de43e9805280b7252c151806c80b306942574047977210e4179803f05ea2de44a0893f16c61f4c5a4810a8063067c0cb872117720bca00cc93f0946016a005c01900072524005894d06a6000c16e8046801700c4005405780ae270467a805880bf2d0c0338ac7168100ee03086b6806f252401d894f006e13444a6403b806e25240cc894b05da017c36a891109d6217448187fb09a2253201bc93d006e253401d8374806f24fc49e803706ea253201dc94d1292001c09a4037929206644a582ed00be00dc4a0885d01fe01bc12c8553081e00ea037c05f006e250407f89490332252c48182ed10ba244436a877b0832193405d87fb129a10d4037805f006e250407f89490332252c176885d0176050c0a0805d005a0ffc01d406f90c6134c4a38651080a15542ab832d159e15da035c35d129d017e4a48943000e253202ec2ed0b29016602c814b19ea337c4a581b90342021c3dc405999be03644e08cdf129606e40d081df0749014e5a4808e80a3253425180f3012626a2027c1ab0e6e1d1a026c0df014d010e4a1893d0a02032c509403b9206251c4a0803b110e013c02684a50085013e4a3885f0f7a1e6c0f8404d928200ec3bd87bd09c6143c1964043825a0c1a01dc87d174500de4a685c3129100d60d080368063170c4a6402b9286253c59486c10225002e4a0800b0056252c43080250fc6253c481821b0b16158c4a780250fc621842c5893d0b7e12fc01a893f00ba274c0998a6f00de1034321863d0de6248449381070ccd00ae0128941127a2dcc4a4809d1299002e001894d0942358c4a5803b129e240c01287e7121e0b9468f87ad0b16337c56e8b79001603e40218941127a2bc41158a3d16e6066c1498949037a35cc0158025129e243c06284eb035900ae49f8b630ec61f4c2b680af02e6) (ReplayFast.packedGroup 6 0x2c00083c70282252400b808304aa066c03c860700fa184c3d883a9030a0042015ccfd139600644a480351b0624bc00484570e2900a6007894a804b00044a480170101008e000800b1396127c24c89490032020c0cd8255114e2d9c5658275159a200c01e40158002002c4a489cb075a020c12a819b002a00044a484b3093e12640118001129212cc13d84908047061400882bd001600044a484b302e2178c03c40158f622b3403e880314950046000821104162524048832a801f0004005801904aa022402c819b00ee0d4c5258aa8801b003420c8948801b002c000800f129600640cd80bb001a00a4008806b128e0b94012885b05662a8c0a1801309860fba008c001001600640cd82550176091413d825101062a8c0a1893d001e252c012842110fe20ec4a482ed0bc60024497805d05760b541d88403129a1f2c4a987b110060f4c008400f801606644a4400d909e253400580010032003c4a4800d002a020c01189470056002c05d402b941e09d425b84b105e2066c12a8241090e09ac20c805d125e002455c83f50e2a009e10884df09e211ac09b87b108b602340454023803200144a4401f816e007600580b304622a4a00ac001001600640cd825501760912008c08d0ce5003e4a4800b033100364a4894d05e2005400e800d001e004403c401d9292000400585e30002002c00c8083002e25340cd87cb092a127c0c28acd1006002200bc00104f6124200ac0191292005415d8008802b2524178841906550026000800b0336178c04240058002002c0cd80bb15460ffc02e4001801201fc0058943002a023c05d81ab102e25040098009000a33d40218949008a066417684190002252c50c806f128d0056005893d000a33d40048017003a002c0028cf5127a02ec4a18255010e00242cf80150c1600a44f88948802b002c004801f001624f405d894304aa021c0028cf500aa01d40148014803f27c44a4401d929606644a44017801621fc1e84009801600144e1894d06d633d449e80bb128609540438367002e013c082801d0052002417c892f003d00760058005138625341b58cf5127a02ec4a18255010e0d9c00b804f020a0074004892f129201ec034401f929201ec1e3401d801624f405d894304aa021c0028cf506d60d9c00b805506a2252c03a887f0142005602080fd0659001600289488013002c3e580a30f1e24bc2618103129900160058049127a02ec4a18255010e012c03a819905da027409681390256050402e8941127e00b41ff89471652001425d84b3007619340198045006e027c0e188fc800b002c49e809d025624fc05d82ed009205040168139128201741ff8947165200a400c81b7125e04b40cc894b0832250c12a8087009600140d5802b004e011412283db000201cc3cd83091002087c00a8061126e15444f585e50bbe0714100880e800b2534005819912962bc4041809d025604e40238bcd087200c45dc82f3007e01c429780bb00ba0ffc64486bd19be0bb40248141005a00645fd805301b2025449e893f1282251c5948b6316f22d24096894304aa021c02680750012002c05d809d00ba0ffc4a382ed009224bc169812b127e04e44a0812d083224f44a18255010e01d41618427097a27ac017832b1002018c032834f0c9a143c0e08117065a061c002834c801335cc01d864d12a2019c287800900a2008c45b806d0382358c04d8c9f003e14a400e809919fa2e2c3808038813b002c176893d0176250c12a8087013a01ec1e3894c813b002c4a181ab011e2a8a03dc94309722504259864d097624f44a6807b0076155c328407b928612e44a084b30c9a12ec49e8075127e1224275807a8093002c4a1800d069200440a18017129201a425d84b3097200ec024406985f2050c1e3894c80930a644a6403b927a250c03a8941007601a2019c94d009200cc04e40a385ee1e84525810280a3012c028894280df00ac01380450f3601ba028c0490145005e00581ab011e0212009c00b0026005c0d280848097012c028894a80ff25244f8800a809725240cc800a8087047449e8557008500ce005811d0232046c2ab838d02a6012c1b94019803200ca02fc00b001a003c00880c300fd00ce49f80a5006500ee024809c8067002c4a5803a803b2ee400e805e800f00cc00340a58066001a03fc03300fd0146019805080eb00cc03a40438066010c4a740098066002201ac03300690266019809880e700cc039406f806601ba035c03300d5028e019867480cf00cc033405580660152027c033009d01260198048808b00cc022409d80661c92015c0330055023e01985b2804f00cc01340258066009200fc033003d015e0198a15129d008e66f8bb916f20f2c17a83d519ea2f3464f805701ba32243d7802280af28445dc80d5011e08d402b405380a624fa04bc19b147102560648aeb02b9016e4a5835b00b500de4a0864d1679005605980150d95000e001803680b3020c02c405f80be2522018c03101ed024e17a8449067d021e3bd897f11e9014e5b18052810b292c5514083806e000a003c007129d01fe003894e80a301444a740759222253a004c009129d01ce0b6894e80df048c4a7406b94f6253a033ca3f129d015613b894e809f148c4a740498d82253a022c663129d00ae375894e804f1bb44a740258fda253a00fc921129d))) (q (q (ReplayFast.packedGroup 3 0x15c041819b04aa09ac497841910060b4c0138ab8803702ec12240098032002200bc0010016252400c819b04aa090400f8246802b2524007894a8023252401489491ac6003c0058001002a35cc6448c9f0032020c5788255012e2ee45fd84a300a6270424f849916f20f2c07882f507aa28440088001001600640418255033620f4010801b1266137c30a80bb0489004600580010032020c5dc8255012e2bc45fd84a300a6327c4a48cdf0156066c5a08011090a2a8a008c001001600640418bb904aa025c5bc83cb15e203c45fd8093012a272c24f84991292066c1e38017004600ac67a80110576009456688028023) (ReplayFast.packedGroup 2 0x1c1a9800b000602d400580050b51000e002800b0002000c044819d095e08b42d4400d80b6002a003c00712950026002800b13e21edc4b140059292002400c800480132524176894d0002002c00c82550336006c00089490022005c0a18947002a217c13a827b003a00240058001001a25242188117001e)) (q (ReplayFast.packedGroup 1 0x4c0cd80bb1546050c01640038016000c49f800700160004001893f00be178c3e58008800f252c0068007016a10cc0938962800f002c00285a88007) (ReplayFast.packedGroup 0 0x4a4894d0002001400582ed0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x49000004000000000002000000004000800088000000820000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x49000004000000000002000000004000800088000000820000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x49000004000000000002000000004000800088000000820000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 59, 87, 91, 107, 122, 157, 206, 228, 231, 234] 0x49000004000000000002000000004000800088000000820000040000000 hsat ?_ (by rfl)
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
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1696cb29a)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba15426845))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13a2444688b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b43584d) (leaf 0x123896))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1822844f899) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca31461845)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1722844c889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1b235462855)) (.fork (leaf 0x1ea1d439855) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14ee9628c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1538f6)) (leaf 0x1822f45689d)) (.fork (leaf 0xba16c2a84d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a22c448889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e234467851)) (.fork (leaf 0x10716f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1111a5) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1d234464889)) (.fork (leaf 0xea19422825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c4c859)) (.fork (leaf 0x104a07) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 52 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 3 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1726dd2a0)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1b21642a849) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6789f)) (.fork (leaf 0x13e2444788b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16629451883) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe61ac31823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae34c63857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x79072)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1887092ac)) (leaf 0x118a2f)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16a2744a815) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1cc31833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722c454889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21e434865) (leaf 0x121812))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17e27c4d88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f637c6d89b)) (.fork (leaf 0x18624c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf616c1d81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 55 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 61 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14f86e)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b21842c857) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1da1b43584d) (leaf 0x124898))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1422744c821) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca35462845)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e2744d81b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee1cc2b837) (leaf 0x12b826))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x181efc2a8)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc21742681d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d639c718c3)) (.fork (leaf 0x16a2644a893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c436851) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x112a23)) (.fork (leaf 0x1131a7) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d6334658c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc8589310))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63ac718ab)) (.fork (leaf 0x14227c4b81f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1b23544c859)) (.fork (leaf 0x2022043e841) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1606b9296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(inc h 59 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1776e72a2)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1b616c2984b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe37c6789f)) (.fork (leaf 0x14224447889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1b432863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2744d88d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x12620c09803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x2b5)) (leaf 0x1c634c61883)) (.fork (leaf 0xc217c2b81f) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da394628a5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235469855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da3346288d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x122894))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x11e23445883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(start h 2 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16b6cf29c)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xb215c2a819) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2744688b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1ac3282d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x114a27)) (.fork (leaf 0x1c22844f891) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f821) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c718a7)) (.fork (leaf 0x13e2744d893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21dc39837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x85)) (.fork (leaf 0x1da2b45288d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x154878)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xba16c2681d) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d6394718c3)) (.fork (leaf 0x1a625449883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234466891)) (.fork (leaf 0x1021c43786d) (leaf 0x12789e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b633c668cb)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14227c4d897) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62dc59893) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 53 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1518f2)) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b61742d84b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3584f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ce33c638c3)) (.fork (leaf 0xea1a432863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1422744d895) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c456891) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18bf102ae)) (leaf 0x18e31461883)) (.fork (leaf 0xc217c2d857) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1762b4558a3) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d636c6584b)) (.fork (leaf 0xda1ac3184b) (leaf 0xce595242))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f636c6985b)) (.fork (leaf 0x19224444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x15a29416825)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1646c1580)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x16fed829e)) (leaf 0x1822e45b899)) (.fork (leaf 0x1b21e42c857) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2b44680d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b43284d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844e821) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1111c5)) (.fork (leaf 0xe619431843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x10813d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1762744d81b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43b875) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x5d03a)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1857032aa)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e639c718a3)) (.fork (leaf 0x16a2744c895) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b635469893)) (.fork (leaf 0xf61d439853) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d22a453889) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21a432829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17e2844f81f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f63746d89b)) (.fork (leaf 0x12622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2d452895) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 60 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x179eec2a4)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846c8d1)) (.fork (leaf 0x16224446889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c64851)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a232462889)) (.fork (leaf 0xda1a432845) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23a473869)) (.fork (leaf 0x17a2744681d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1322240c809)) (.fork (leaf 0x1762d4598a3) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2bd)) (leaf 0x1ca324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ca31452865)) (.fork (leaf 0x1b22644b889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1d439865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4e891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x131832))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2dc59897) (leaf 0x167ec829a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 57 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 52 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14e86c)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xb215c2a849) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2444688b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b435865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1de3ac6786f)) (.fork (leaf 0x14227c4c821) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021842f85d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b22e44c889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1ea1d432855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023c460881)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14f69752c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17def42a6)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ce394718a3)) (.fork (leaf 0x12e25449883) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0x10a16f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1d432825) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63b4758ab)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f42e83d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xda1341680d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 53 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1736df2a0)) (leaf 0x1f22e45a899)) (.fork (leaf 0xba16c2981b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1662ac51883) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ce35c648c7)) (.fork (leaf 0x105163) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c456891) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15787e)) (leaf 0x2023045e8a1)) (.fork (leaf 0x10815d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ae2644b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61cc31833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d21a432829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x13224444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x14227c1081f)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x16eed629e)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b21642b849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15a2744680d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21b43282d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e891) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xd619431843) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62744d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe615429813) (leaf 0x5a034)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x184f022aa)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xba1542681d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d639c71863)) (.fork (leaf 0x1aa2744a893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622a453889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b63346588b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x120890))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63ac658ab)) (.fork (leaf 0x14227c4781f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f63746d8d3)) (.fork (leaf 0x20220438861) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xee15c1b817)) (.fork (leaf 0x1722d452895) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 54 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 60 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x152874)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x820c416829) (leaf 0x116a2b)) (.fork (leaf 0x1a224447889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b232463889)) (.fork (leaf 0x1ca19431845) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17a2844e88d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x18620c21803)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x2b9)) (leaf 0x19a324628c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1da39452865)) (.fork (leaf 0x13225c4a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21d439865) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10ea1b)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15623445883) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(start h 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16c6d129c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc21642b849) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c23746689d)) (.fork (leaf 0x15a2744888d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1b43582d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844e899) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842e851) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17627c4e89b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1dc39857) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x87)) (.fork (leaf 0x1da2f45688d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x180efa2a8)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc21742a84d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e6394718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c437851) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x1ce2dc53827) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19e3346588b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc758730c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c4b88f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xba1540e815)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 59 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x176ee62a2)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be35c6789f)) (.fork (leaf 0x10d18f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc2782f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd219431825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1d239c72869)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c456831) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x18ff1862e)) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2d81f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1d239452865)) (.fork (leaf 0x16e27c4b893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a23346284d)) (.fork (leaf 0xde1ac3184b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f636c6585b)) (.fork (leaf 0x19226444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x620bc1682b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 63 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x150870)) (leaf 0x1822e45a899)) (.fork (leaf 0xc21642a849) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x11218d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0x12581a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63cc59873)) (.fork (leaf 0x14e29451883) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x19e324638c3)) (.fork (leaf 0x1c61cc32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021e43a869) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x15687c)) (leaf 0x1121bf)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1cc29833) (leaf 0x128820))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c678cb)) (.fork (leaf 0xf21a432849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x18622c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [50, 57, 113] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 61 0 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17aeee2a4)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc21742d84d) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16228448889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c234467851)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2d452825) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d232462889)) (.fork (leaf 0xd219422825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1d239c54869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b235c64859)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x63e)) (leaf 0x1ca334628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1722644a889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xea1cc32855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622b45582d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15626c45883) (leaf 0x105603262))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2dc53837) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(finish h)⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1696cb594)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc21642b855) (leaf 0xda19426845))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15a2444688b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43582d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1c22844f899) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa334648c5)) (.fork (leaf 0x10aa13) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b22844c889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1d432855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023f460881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17d6f32a6)) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1742d855) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ce394718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c48851)) (.fork (leaf 0x108a0f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1171a5) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1d432845) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021f43a83d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62d459893) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 52 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 58 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x172ede2a0)) (leaf 0x1722d454839)) (.fork (leaf 0x1b617c2e85b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19e2444788b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1da1b42682d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15629c51883) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ce33c648c7)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b627c4d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee35c69857)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2102202402803004)) (.fork (leaf 0x1622b454831) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x188f0a2ac)) (leaf 0x2023045f8b9)) (.fork (leaf 0x10615d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3a472865)) (.fork (leaf 0x16e2644b893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d22c454889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d21a432849) (leaf 0x121892))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f637c6d85b)) (.fork (leaf 0x18628c41803) (leaf 0x130830))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1422741081d)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14f8ee)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xf21642b849) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21b43284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1822844e891) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xe61ac32863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b62744d893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x5702e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x15587a)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfa1742a84d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d639c718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c436831) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15229c52889) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d636c668cb)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x120810))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x17e2844f88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f637c6e8db)) (.fork (leaf 0x2022043c871) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1776e75cc)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16224447889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac2782f) (leaf 0x12681c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a232463889)) (.fork (leaf 0xca18c22825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23a473869)) (.fork (leaf 0x17a2844e895) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x14620c11803)) (.fork (leaf 0x16e2d459893) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x2b7)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc217c2781f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1da39462865)) (.fork (leaf 0x16e27c4b817) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x129822))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1da3346284d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13623445883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2dc598a7) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 56 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(start h 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x16bed029c)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b21642b855) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2b44688b) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b43584d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c48821) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842e859) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13e2744d88b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea35462855)) (.fork (leaf 0xf21dc2b837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7)) (.fork (leaf 0x15a2944682d) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1548f8)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xfa1742d81d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d6394718a3)) (.fork (leaf 0x16626c49883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234466891)) (.fork (leaf 0x1021c437869) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d633c668cb)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc758723e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63bc758ab)) (.fork (leaf 0x14227c4d88f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3783f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde13c1780f)) (.fork (leaf 0x1e62dc59833) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 53 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1766e55c8)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b61742d81b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c4f85f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219431845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422744d88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1ec3983b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622b448831) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x18c7112ae)) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2d84f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1d239462865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a23346288d)) (.fork (leaf 0x1d61b435863) (leaf 0xced96242))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(prev h 56 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1706d929e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1b21642b819) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b43282d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844e821) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1181c5)) (.fork (leaf 0xe619431823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62744d81b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43b869) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x6604c)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x185703604)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xfa1742681d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce38c51863)) (.fork (leaf 0x1aa2744c895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b635469853)) (.fork (leaf 0xea1cc31833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622a452889) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21c434865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1be2844f81f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f63746d85b)) (.fork (leaf 0x14622c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 60 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17a6ed2a4)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc21742d855) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x202384688a1)) (.fork (leaf 0x1a224446889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c234467891)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2b452825) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b232462889)) (.fork (leaf 0xea1a432825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1d239c64869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23646b899)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x15222414809)) (.fork (leaf 0x1762d459893) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2bf)) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1422644a889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1d439855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1622b45588d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1822844f89d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15623c45883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ee2dc59837) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14e8ec)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf21642b855) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15a2744688b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10c147) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844f891) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19a32462845)) (.fork (leaf 0x1021842f851) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba35462855)) (.fork (leaf 0xf21dc39857) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xae15429843) (leaf 0x5)) (.fork (leaf 0x17a2b45288d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e6f52a6)) (leaf 0x17a2d45683d)) (.fork (leaf 0xfa1742d84d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16625449883) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e2344668c9)) (.fork (leaf 0x10c16f) (leaf 0x12781e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca19422825) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23646a859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 53 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x173ee02a0)) (leaf 0x1722d44c839)) (.fork (leaf 0x1b61742d853) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x10a16d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c62ac51883) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1a432863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c456831) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1578fe)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10c15d) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3a472865)) (.fork (leaf 0x16e27c4c897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635c69853)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61bc3686b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17e27c4781f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1f636c6989b)) (.fork (leaf 0x15224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xda19416825)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16f6d729e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xf21642b819) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2744680d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21b42682d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227448821) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x10e1c5)) (.fork (leaf 0xd619431823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x10213d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x106a0b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x5b036)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x184f02602)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1d439833) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1722a453889) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d63346588b)) (.fork (leaf 0xe21a432849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba36c6989b)) (.fork (leaf 0x20220438841) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(prev h 60 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1528f4)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b616c2581b) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023846f8a1)) (.fork (leaf 0x14224446889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e2344678c9)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1f61ec3983b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x12222408809)) (.fork (leaf 0x16e2d459833) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2bb)) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea39462865)) (.fork (leaf 0x1422644b889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21d439855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1161ab) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da3344684d)) (.fork (leaf 0xd618c2582b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x107145) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4e899) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c23746d89d)) (.fork (leaf 0x19623445883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e2cc53897) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x16ced229c)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc21642b819) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2744888d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a233c4784f)) (.fork (leaf 0xda1ac2682d) (leaf 0x124818))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1c22844e899) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca33462845)) (.fork (leaf 0x1021842e821) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc39837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x4f01e)) (.fork (leaf 0x1da2b44682d) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1816fb2a8)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc21742a81d) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13a2644a893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c437831) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1111f7)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b6334658c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1be2844f897) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23646a859)) (.fork (leaf 0x2022043e871) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2d4598a5) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x176ee65ca)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x12223c46889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce33c63847)) (.fork (leaf 0xda19431845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17a2744d895) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc3585b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11620c05803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x2b3)) (leaf 0x1a632c61883)) (.fork (leaf 0xc217c2b84f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1762b45582b) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a23344684d)) (.fork (leaf 0x1d61bc35863) (leaf 0x122814))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1922a444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722dc53897) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(start h 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1508f0)) (leaf 0x1822e45a839)) (.fork (leaf 0xf21642a849) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x11518d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1da1b43284d) (leaf 0x12589a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15629451883) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1ce324638c3)) (.fork (leaf 0xe61ac31843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c69857)) (.fork (leaf 0x1021e43a859) (leaf 0x12c828))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x72064)) (.fork (leaf 0x1822c4568a9) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1568fc)) (leaf 0x1141bf)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e635469893)) (.fork (leaf 0xf61dc39863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d22a452889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21a432829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be27c4d897) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be36c6989b)) (.fork (leaf 0x14624c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 61 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x153876)) (leaf 0x1822f45a89d)) (.fork (leaf 0xc21742d81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d639c728e3)) (.fork (leaf 0x1a228448889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e234467891)) (.fork (leaf 0x10616f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1d436865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646b899)) (.fork (leaf 0x102a03) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762d459833) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11a804))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b22644a889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ea1d439865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21b435865) (leaf 0x123816))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14227c4e821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x20230440841)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9ec5cc42d585aa2e7213bc27717310c360b685a085030a045cc430b90f623ea184c31f0632055a168c32905a10c1e1278245049a09445cb815716922004000874b02b10c160b1872f0ed61ca2180c163048a09445cb874b0e510be61408bfb04f50bde204840502b5084e1098b9285eb248462b892485e32e846338b1e85df295c52c815885cb24c4495815c85a726cc16942d9874a0e9c0ab42d585862654169c9b702b90b461918156859f2cd4592856e859716442b342c9929e254c0ac42c78ace0b161d0839f02ad0b0e5ce8991027e2652160c3950726055a15cd06d20f9077e0ef8e9a856f077c74c42b583be3a5a158c1df1d290abe0ef8e9282fb05f46d542ad82fa36a214bc17d1b4d0a3e0be8da484e305f46d14197832e3672137c1971b35099e0cb8d9884cb065c6cb4263832e36520ccc1991afd09860cc8d7c84bf06646bd425b833235e212cc1991aed094e0058d6e8497068c68c42438346345a120c1a31a2908fe0d18d128473064467b419b8336339a10ac19b19c906760ce8cd8834b067466b4183999206940c18cba841f069465b420997122252103cb890e7d063e5c5818e813f2e1c04f4051970e01420fdc2f1173d07ae4568a9683d31c1c3848bac83cf058432b89590c99078e75688af1d5d077e74780011d2107766c0873b1b05076e406880f1022204c0ae894912962eb20ecc20f172506365c5818b0319073e04b8090804b2e6c1a7802506ad07265c8879918521e5a0e3cb01154106fe6778cf1033f19845ca40bf8ce602fc5cb41999ae6058c6ba41979b22364c0c5cb9303161d345cb41879b022fa46c141819b5a36bc0bfc1c5172505f66cf81671b4104ae6af8d5d17c634ca05ecd470255002e0058d591a8e05ec00581a10346356405e8d091a3234ac00581a30322356405e8d5b1a7e35046998d271a2e06fc683417b9a3a2f7c68f40bd9a8e33fc5e98d008017071c05e81a31a360684686819f19fa066c676817f02fa06040c3819702f6002c83d907918f9002e0058c8a82f705ec64c4197832e328a0c3c187196106060c08cc082fb05f4668417f8332337a05ec1a3034206440cd819d1a5e34c468f8d191a12342c6808cf919ce33640e4818302fe32e465d8cb5195202f465341c99992331436e41c7834606840c88d431a8a34cc0d38d2b1a32342c0dfccf719de2f3c67841a79a6634745ed8d1e834b0694652815f194d06960bf8ca88347343c0b28d10834306440cf8cfa832306840d18191030605fc6658ccd198a32e465d8cb5195202e465341a3833a336a0d0c19b19d1067e0cf819d033233720cfc19b19d50676669800319a9066e670816119c506660be8191199d05f60c0817d197d06060c38181195d061e0cb81871941065e0cb819920f241dc63d4199801632220cbc17b192d06460be8183197905f60c0817d195906060c38181193d061e0c3819120ee41d463c41918016321a0c3c17b1929060e0be817f195505f60c0817d193906060c0818320ea41cc63b4183801632120c0c17b192505fe0be8c9b02fe0604838906f18e506060058c8082ff05ec647417d82fa05fc839907118e905fe0058c8282fb32440bdcb8b1919002e5c38c7e80130024613800a82df0024612800a82db0024611800a82d70024610800a82d3002460c800a800f00245ff800a800b00145de800682cf00145dd800682cb00145dc8006800700145db8006800300045da800282c700045d9800282c300045d8800282bf00045d7800282bb2e345c48ba882b72e2c5c38ba682b32e245c68ba482af2e1c5c58ba282ab2de4005415396ee002a0a7cb59001505365ab800a82972c4400541499476002a0a3c8c1000d050e45f8006828322f4003413f9176001a09ec8b9000d04ee45b8006827322d400341379162001a09ac86d000504c64348002825b219400541298eca001a093c763000d04863b0800682371d7c00341198eba001a08bc75b000d043e3ac8006821b1d5c00341098eaa001a082c753000d040e390800281f31c7c00140f18e3a000a076c685000d0386341800681bb1a0400340db8cfe001a06cc67b000d035e33b800681ab190400340d38c7e001a068c63d000d033e31d8006819b18dc00340cb8c6a001a064c633000d031e3188006818b18bc00340c38bf6000a060c5f7000502f62f98002817317c400140b7800e17bc00240b5800e17b400240b3800e17ac00240ad800e17a400240ab800e179c00240a9800e179400240a58006178c00040a38006178400040a18006177c000409d8006177400040998006176c000409580061764000408f8012175c005408d80121754005408b8012174c00540898012173c00540878b960022042c5c90011020e2ce80088103166c004407f8a9e002203ec54d001101ee2a5800880f3123400440778916002203ac315000901ce189800480e30b1c004406f85860022036c2c10011018e0d3800480c30694002405d833e001202cc19d000900c60cc8004805f035c002402d81a60012015c0d1000900a60678004804f0334002402581020012011c02b000100860028027000d007e0028025000d00760028023000d006e0028021000d0066002801f000d005e002801d000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x15a60b18728859b001c166425d84ba2e5a1abc35717350d561aa8b9a8acb23e45cd45598f262e422a9c8fb1735154647f8b9a85f32c7c5d042b38fbe2e5213fc5691741097e13e8b98848309fc5cc419d85f22e62026c1610c99002600485cc809701340258b9b0c322e42071c25f01c6359c6ae8d5f0dfd05ee68e86a31a3d038e15982411a8e05ec1208d470566038c0ce8d391a4208fc12b81bf042a069427d820f19662f0c65a417b9a6634dc0bd819c81c734740718d1e86d33d4c1b48f5486670ff417b8407080608ac1178baa83df07bc5c8432d865a0ccc0ab4497892e055a2a7c9c5139a2eb227dc4fb198d09061208d5086a30d4481e44df86a240ea159c2411aa506fe0df8cf284af137c68140bb972e02ec15982568a9b23f45cd454b972a20443f14549a0222c0c80943779e020ddc781453f9c6e205471c4537972a203c39987e68a473d4c4dc8f548a3f39d40d38e728a2339147238e371c7238ac5fe8e228a1b3c044998f028a07271c5d6450190022e5a1a9c353173513165cd835717820d4a153c2ed078509e617284c502b9085e10b8b9284a726d44d88bac84872e7c176857d099506be29981af09f908e63b5877102b1069e42a8b99054e2e5c42c41a397320a241f541a197320a2413c8199849e09340ab4197973e124c28384ca8323057c2ff4187972e1d24407880482fb25644aa8158817b101c2018baa8017061c280817d032e066c6c78199048608e400581910342068c6b78d5d1ae234740d380bd1a3e357c3548cf0817b33dc68580bd1a3e357c68086c8817b34646838d171a5a34fc05e8d54847308e46938253025634ea121c2530256090c69f8d57001635c2280c1811b71061e6e68dcb0a0236ec0c38dbc8a03066c6c5826f055a09860c08db68337098428082411aae066c1218d408a0335b41208d511a8e35ac6af8be51ab909060cd8d3d1a76069c0cec1831a45066e0c182391a51060e12085010a06066c0ce84fb0305140e0df8cf48a03137c68244fb998618a466244f99d02001c74144f79d76001475e44ed9d9223a476544eb9f1a28cc7c7447f973e40141fc900686a32e7c1a8903708fe40d21a8c351174113a682e816f20bd092e832800920cd090e11c8d2d0496137c0d08d088473090c27481bf047113a626f8d06830336b40c08b990ee636ba12bc257172d137e67f80bf1a0113766ae8d5f0e2e1c440ae44d99df63c3c7888f011e063bd46078eec86972e6c3098a030695135e0ae84d182ca056a263c2ff065a0b5a07fc02301fd13164418902898711fc58b8570897f204440782e4894b000419084a4896f24fc5d644b5923a249c31284b102ba24dc5d644b1926a127a252c2e105ad128e55d8aa089433f8c26d8fe4893f24ec0ae449d8d16181c2ff448f81ae1236344868b02b10e061c0848b92662e6a086cb95164a1f82082cb95021a04143f04489931e2e72243c7dd172912161c1837d02b512067a98f55077e273c5ce447f8afe2e7a239c56d174111c65c881b90a1e07c2233c7951721118e0bf876f1731035e37680d700e71be40ae402597360d5c0128b9f09a6132c039806102b5117e46d88e102b1117607280e702ad10d6250849f02ad035e37680d70dd110c64c88b9c885f15f42498572884b2bac5778b9f05da0d3a210c70f1759105e4e589d102b9103e61e89f087f3147c5768b9a84132e6c5ce82c3132207ec10443f597320aa41f9c1ab05f10dee1c4837a87df286c5138bac87db233c0ac4391a07e16548204351a06a40dc1a88b2717390db65cd82e502ba21d44804369938226f40ae433b955e2ad45d6431186d22e6a09aca5314a20562093c3a307361a3c1e4403b9bd237fa01cc667100d00de61786f2806b00d401b80390076000c0af831117362e441b68b9b17222bac501834b0676049c1a18135172a194c1c881588207040c5cb4135960204d2188cb9106762e6c5018aeb0d1e1afc46986f711fa23ec627815c827f0c4409f86ba87d709e45cc43e9986e20121f2c4e117550f8654d8c57153d0f7e19c88fc824304845c843d98d9a1b7435f43d5a03a05ac80f43d397ee09e219ecb9905460cf21e7c4930ae10f2646489f0877f3d4c2058f54877b3f8c7f28abb157a05721ddc15d110626621dcc3890ad90ede7928f3a876b3e6c0b48f9c875741141d543b3982615ba1d8c80b172d0ebe2498568826b22a409a8a9c875b049c1a18a9c868f0d1c82843ab868e413a1b5c36b17390e9e34786be874b15f42b84251972e09441cb8b9485e70bcc5cf439d8e922a5a1cbc80f1015045e5c88795022e1e4a093c12717210e563a4880f10050e465c8876b0e561e4a188c0db0621048609081190f210c46188815c86870d0c5c8438b8d1219321bdc57d0ad5049e093811b0f210db6501833b065d0c465cd8311028623e20cac54303290dae1e38c0507910c4606d831086d3057417288c710ea23fa1b2cb930a66084a1a8d0350b0a40da1a5cb9b11f6316c47c4349937e2eb21a3d04902da412a1a1c10502121e421a0c6e918721baa19fc6930d79040e08180f110150cf65cc824504ed086610c8b928677210c5ca40dd81ba04640ae4339925a24bc5d6432f8d7a30e435d431581c2057209fcb9b01c20b940ae813f11f10c4e2678c0509a10c4609f815c861f247c62d891c84f7) (ReplayFast.packedGroup 6 0x9141154675972207c45f381f68ce72e741758405079519963048190836b06d40ab430385ae131c181891c8c17182c0c846638cb61bdc3604397972e1d241cb466182ba0b94451892684f309e45cd40ed973a19742e480ed0b2d193e333881107630ec462285be850721ec2b8422b81d60a0a112c22504560bda24bc495092d193616f82d681d300f407481ad0ad9192e0bb81f48c7b2e6c020863c8c930b8c16b46478436087c17b464585c2055c0ba849b0492190e0c4817083db07b45f681ee8c83086c10f815a8c7f03dc23b84388c7b2e6c176851d069d15ce2be857285070a8c14481ab050516162c28b9e8c772e44023821f03e518e619a833702ad18de31b89ff08ae2e7231bca05173507ee0fd888d173518d67b08f63077e3d1c7948f328c672e744fc84308bbf3efc7e942979f5e3e0c14b45dd9eb23db22edcf2f1e9117667978f428baf3c1c78e45d583c63bc22e9cedd1de113e676e8ef689db13e427645c19c7a394a2a1ce3d1cb115061ea8e268a3f384471345039c2238b2138c2711bfd06060c08dda89f737046ed44f783023752274cdc11ba9135e25b85df1edd12de25a85dd1eb512d615785db1e890abe15785d91e610abe12d85d71e3d096e10a851f1e1108560f184f71de5078e0f1821504b60abc75241e383c63b7a10ac4b5042a175473544b58906174c72a448388fe140c71f447f87aa13ec71443d587aa13a470943d584e212dc700427184c609c46f542638302098c6eb41cf82c2004c16081ce830309640c08dc28067003c006815f00ce0c24019437d870624e44a1837d09ad0afe4308742857b0afc15e40a78906029a02bc48300ad09be2a1854080ab150c02a41938b82064a0c1c18304dd06fe0c18d4d037e12d46b242598306096423f8d4e86a30f541a845e387aa178a2f0c5e10bc518c67f08ff48c5f3f7c7fa462d9fc23fca315cfdf1fe5187e7db8fcc8c3b3edc7e5461b9ef20ad230ccf511ecd18167a78f668bff3d447b245fd9e9e3d922fdcf251e7917e677e8f128bef3bfc78945f59dfe3c522f9c28f1dd1077e72f81de8be339840ef45ef9c6a39222f6ce331c9117ae71a8e4a8bd3381c70e45e79c12387a005c00b1bed0ab60058df484df353412c418384de060c692426f9a4234e2125d05304950986829905881c7038c6ef420f81c63772005c0e3001637820cdc20f1b89038e2f38261055a09bc071819b1b19179e1078dc88bcb083c6e3424ba0aa092a1a3d047068d0d4681983508bc740c41a844dfa05a137a1ead00307a9178680083d4856f3ffc15b44eb9ffa0ada15acf8b05690ac67c482b0876b3e1c1da84eb1f290ed61da8fa28bbf3d5c2eecf410bb73cb42eccf1b0baf3c1428fceef09ef078c76d428f9d560a3a133cea904cd0996753826489db3a8c12d41e3855e13b427b8ea103c63ac227bc4f71d7d13b62768ecc83bf39c40ef42579cde095a11fce6d047d13e67348214855f175415784f91cce147c73b44f989f23a122eace510ba738ec281ce2509f7383c274cdfd096f379c138cdd304c706046df42599ac606fa0c0c4b5030209c41318d851ac209620c0c1811b6112d66a5847f9a4234d20d2ccb503490ae665981a484970ae412584e920c5092e125906a85730ae423f84e920c111fe125906887ab0f5480d847f201d0f561ea9026856f0adc80c847f20190ade1ea9024856b0ad42758f98856b0ed47d342b1856213ac7cb42b1876a3e9214bc29709d63e4a14bc3b51f410a3e147829703c63ae214bc4f71d8d0a3e2768ed484cf099c14781e31d6d0a3e27b8ec484cf13b4769426584ca099c0f18eb484cf13dc761426589da3b4212dc25b04ca078c759426589ee3b0212dc4ed1d9d077e0ef825b0a3e39fa12dc4f91d19095e15b82570a3e39f212bc4f91d1508fe15a823f0a3e39ea11fc4f91d11085615882150a3e39e210ac4f91d0d083e107829701c63624133420f830236d20dfc1bf051e099412d8d86837f06046d941a5847e095c0df8215034a083c27d44b1901a2044409880f096a228c0ae8625124212c425b449d8472117c0ac862709390b1e5d08591058d12067a98f550902140a251c8a3094515c600088d9115221ca263c001098d0f3e5d0857d079d0dee5d083890afa0dec5fd85708ba3057c24e438b82c20e2a128c24504a1171e5708afb15b5071e18181c68577069c15d43a397420e8c16545a78d7e30cc362427d97320fac5f8827c8a172e543f38c350fc905be223816f0a16169c2e3456b974215c45fd856a86270c4c5cf456f8ade2e822b3c5671741173e2b88ba08b9b20245cb45cb900a2e5a2e4c7e3172917163f08b948b871f9c5ca45bf900e2e5a2ddc803172d001e00388668b5b1e6c5c843c387862e722d5c00110e505b60b68b5a8b430014462459f82de171a2cec1650d0d166e4cb8b9c8b33264c5ce418f8316063a16bc00105ad165e4ca8b9c8b2705a451e458b92062e6a2c0c9011735132e2658b9e82e3058c0b843c187822e721e2c3c517390f1e1e38b9c87970f2c5ce449182d212422bfc1670ecd02460b08090869f0d3c5cd456d82be00ca1a6c34d17350c5e002831689a7134c5cf44c989922e7a267c4cf173d13362668b9e8aab05ac2aa421184222e4a0fbc1f7172107c60f88b9083db07b45c841f383e62e420fac1f51721))) (q (q (ReplayFast.packedGroup 6 0x202659282b2900f000c0ae480597362e7c1768024900722ac2d548018c6e27e41e147b7972207cc0bcc179173d14a67768f0b1e1a143476c85d2848f1edc1238b9689ff13fc29442cb9742091416547a3870a03ac23a87a280e71bdc03946ed8dda30dc378407580ea056a1d7cba10afa0eba3ffc6910d811f1e0db81ee8c17189c305476797360d3460583548e33059c0ae45498a921d9a15cc5490f8e0ae47888f231e161c620cdc1dd1ba22e4c5c88dbd0e8e066c6ec8dec8e0f1524383461b8f8e186a14bc2b90f8e0a5a1dac7c7076917960ee85e489db1ca427641e383ba1ca40d281e31ded09963948264890707740d284831cb1099e39482668be71ca42f9420f83ba083a3fec1dd033506060d281dd0301038e0ee80e2855f069439481dd055e3d0a10ac1dd0e52069410a45d5834a077439485d48a8307740d2854088ff07740d2847e896b069439481dd0969096e0d281dd0e52096c78e44f7834a077427b47fb834a07742418e5284e307740d2827084c707740d2826284b307740d28258825707740d2812a87ab07740d283d51c5917a600585e88bcf002c2f345e18a9217821a8c54906a1178e2a485e2856f152415b44eb8a9213aa30fc2b90c3d187615c861c85631f1c15842b58f8e3dec15a47f985723eca179c2b91f6907ee0fd82f317391fd60de81c102ad1f2e5ce82ed08820e141e14281973209045f082808397072c0e681568f7b1ef45cc87b5172e0a8c3e58be104811fa62888e0b1c291f9e413882302b91cf6454873c8fcb16646288596842308445f982188fc72e741c282f706d51f86780837d1e051e0e4fe878286430c8419381568fbf2e74222836a8dff357c37f8d5c8fbb2e7479583bf0ead1f6e5cc81c30fb30a8c12047d59722181c2acc8430ab11f460d281dd1ba209c2310c37106e62eaa301c6210c0606423e7c0490a3a07e23e5c7b50f7a2e5c12382a3050116ee2dd8c4b0a011ede3db8b948f8b204433385ca8b6b16d42de8ba116ce2e62156c8cb15b5002e0ee82ad0f96373c39587c500151f2e107800a8e571d1c6dd42b99f5229547d541dd973e36046c182b903ba2e5215cc1791721069639581a50c2a0ae2395cb910e56069430b82b88e572e6c15c804f03491ca63948b9d0e551f1e7bf84571ef91f160cd80e28d4f1a9c5ce47bb8d3a19b4026479b973207045c882890f361cc2178cba11682293c1784799836e1e623dcc44f08b22eaa325c21b0c951eb623484388deb2e6406f86f48f531d34339815a8f4f2b0455f8aa08f4b21d444f85aa8edb1db454f47a3888a10e23cfc69d0d3e05623cdcb910f3200f41008674860b056409a874b060916fe2df8b968f3300f42b647978dde031c374479597422d0c39340cf8df2033c36147938df2183c355879198621afa3c7c6fb0dfa2eb22c5cb9b128e2b7c2c54789973a07ec3c1c65f0861035e0ae862501ad016e37b86670ddd00d601a805b0ad91c9623a8a3305ca1c94330438b8cda0e2a3c0c8430c260cba3bfc3f9173d1df637d883f0d891de657d814b15411dde41f884906711dd65c8861315d608e408b46af8a9a04f42a943d98d9a1b7435783d88ee7185c309856d036e2e423b7cb991096210c13d81ab1721046615981190b91115e3b78a1708ae2e6a3b7ca151739034e020856c815f034c06786ba812302bc048476d82762a5a3b5c7030e022eb238ccf211e723d2c38c4769972e2d040aa46778cee162a38ecb9905461c723b3cfdd0c621c1c3b2cff11f9e3f5a3b1c8770b551d867eb8fea8463378c1188de48ebf080c33a475d972a204432e81828eb72e5441e880d0a151d662c1859e8eaf3ccc0dfcf471eb9060e5ca85c5187e172201ccb9705ca12fc01c412b830604ac0df4755813619023a9cee11de91d466f187a31bc91d3e5c881ab08cd1d365ce809b08120daa3a3cde30446379220dcf5308363d52233cb9102b61904021867481a3034423347439f863f5a3a0c26104951cfe7068e14882f3d4c20b8f548e7b21ec2d5473986620cac0ab429f853e09ea39bc62512411cd639781588e632e6414481ab04f51cae74e82f31d3d1ca674e81fb1d3d1c9e63882f88e4b28cc17a86248e33186431a861b1eea187415887188e4320343904677985a16020aacb97101e19da096c12d02aa2eb2391c15d05a622844d7472190262eb2049cf4b1ec1024604980908e3f2e64154871d838609da38dc06901d11c663158fb50e0e1c5e7e387119fb63fba384c8ad1602249a383c5e109d60d1c26f82610756092a37acb9905120fd2375c81102b91b8e408859c8d930aac5d546b986620cac0cc46b59c2a38aa359c54d18a21542358c657009916fe408866b0b7d1a0e5cd860f0a9a1a0c06986af98621b0a356c6530099097e5cc827717de097a06ac6110a9a035423343bb8aa6033c2c542d5973a0b54169865d07751aae30786a98df21b0a353c2d302ba220c2cd46a58dee19a437746a1820a094234cc509035d14a629484fc8d1b284430986898cbe210c35e468797320a1c14e819c8d0b062c54b4585966a16145ce468381a6033c35f4681928224f45d6467f8dee1964360464f8c9e2e5a33ec591172d127e24f8823104e19f224fc81f104e20a4411849f175919f649f815c8cf72c1c299891c8cf32e6c2878049069d19de3a485cc8457) (ReplayFast.packedGroup 6 0x24a60bb81f2921b237449445ab82b221142d5426382f6351c37f826284b309640bd47bf9c2e38ac4864247848e1efc5cc43b98b220ee2494ca291251259e3fc8ef892cb259c1d7496391661c5a46bc8d111ae05622cccc1b08e512265ce848918ca166212cc2590dfd257e5d085b1048e218c1d78b9d172a1ec40be48b59732091c45a495d8ce226ba4a9cc6115b5252e54e8c59153d111e36186c110da013c42581ee887b10f422347c7972200f43e34719882a272c38c4949809601242c044859e0212147814943847e390472b48319e0220c478148d590e23f0a394c7dd10e1152e1b1836106a512de27c88c2876b152c46a41dd82ea132a033c62900ce248a016c3c3005a0f2a0d2c807076a077439481a5096e3dca11fc807047d0a3e403828e89db201c2764257900e095a2f8c8070be1077e40381de842b201c10a45d5900e175212dc80704b51c6638c815a927f0e1c17d82d69277125c28384fc924b18a40348a291241247e26b85491f863eea48dcb99054609da07ac0f500ca15b23aac3cb078e0b9c3aa457b8af6167a3edcb990b621f6a013c401004e0fda48cc441070a10e248bc0690ee5245617a86250cc10be65d08b2512a20be2291c5231e7d1cfe72285110a7e1cfa489c5910e962e5a488cb9b05ca09e430886b28fb72e643ed8bd90e391eae6f187ab1bc9243e78089431e0524367218e0b0a3d177e7f68fbb0bbd1c2e7f18fe5157a1c2a485c4cb02f305e45ca4909815a02d4353490793f22402002c00502b901865cf81970a0e0184269490390960aca480ca23079123fe3e087c302b11d867e1876088a3116c22845698e9615a247ecba110c22e542c2857d0f0523ee38a860f0d751c4e38687130779201e732884b1cc5038e0718dd11bb10e3678c8f17071a256c5ce470b9fc6201c7f247058e0a1c2c0ae443f8872112c21f8baa91f3318420747bf8f7e2e5247bc221043a2eaa477c655009923ae5d6881316561722471c199110205c246dcdbd09f62e446f68def0e8e373c27443d397320f4c13d48d582320572467cb4b152d1c96408880f0e4923267ae8f5f0a463cfc2ec434993760d22379c7f70de5231e0cf86c48c3f0644332861e8de71d243f986f2918b0e344ab8b9c8ba302742e84447888e2eaa379c0730de5223606c888c845f196c37b86c2844f089c11782f68ba308e42e848c39e160ddc294461f809e2e6a2f7cb9907d62f7412045eb8bde17ac71b8e391c5e388c5fe8e20886b16c421a85668c3b22042be856a81b31afc06c86bc8c37351c0bd812a85e7186c17942b5856a0bca132c2b50c3908fe11f8264841f083c6f840e381c637ca179c2f30c3d135e1798fc8852f0ed47ac8f72851f0a5c39481a503ba135a133c2670e520a3c77548c184ce3b9a3fcc2671dc90ed61da87f885633ddc158489181f62242425c84b172920b61968157092e20b2076c0ed1729221e4438b948c97192c5c847c58f8a2e5a39ec8c70e791dbe41c876e845716cc115428392aa0a0a1d2ca4f174229541d28b9e839f00340e7487d814a21f2418c939090a250c38c480789ca201a24ac495070e0b8c263482f90622e623f2c7e5173908461088b928f33039c3cc46b38d662e6a0bfc24702fe20bc13b409f833e027a27dc5e509f522fe0d38853033922f600e801705ed16ee2dd8b969177239c472815891732bac35745198a32144c5d548b780fa2eaa45acba10b6209fa34dc43505ad103e4f8840f0d3609ea459cf75056122c652a8a4f04fd22860e0889d80d215b244cc5210b3d225e06286c28f2b1e545d0489597362bac3098552912719240ab479592a22c943da8794912303f40ab488f8c2618541a7488d8d5e0572445cba10b6611ca393c727174122260d3825e910f1cb440785c2910b21f40ac48818932126c0ab485b972a216c159487f88f210e243ec0a101321ec4182487981de03cc0ab48778c361872435ced91dc121a6434886b175521d6131827100761d1c6e748739eba21c63fc8f71076921be6f182331bc921b63608c290d850f0631b89fd14062e741e082ed173521ae78083811e050326064815c90d33c0c780837f10cf14345cd48659e02303c78145dd8bba0a5a431c95b07122e72109cbab0a5a088410943ed91aa0fb2430cba104fe30542b745b78b6e2dcc5cc41f7972207dc5e281f48b0b16145ca467d8cce19f2356c7b30cde1ab242fc69b1a3e04ac6a386ff01be34cc12c41eb960207aa41dc6930ca61ecc41d485d836606dc0ab485b9896121a42ccb971c4214fc7158e408ab32e44309855890ab172c61b85cc8e2f13ac1798716909f3fbc27547838f062e72423cb95108614da422c96112ca056241dc9650cde01320e6c1cd001a0ca401f8826906b00fc1a745119c8e14447108e2a90670e242c8842e906309045ec8276905b0bfc1c386489057210c412482981e615b216fc2df06b1209e0ab845d0ad9209650186130d7d0f967f18fe509420f9239dce370fce38e2153cb91051207c211ec637140627f45cd82a7173908ee11d823d175505e60bc873b1721201e271815b1576201a228c4511755208e1798fc6904318dc35e481f98020f1a40ecb9d05d6206240dc63713f20f1a1fdc3fd180e0fea40ccb9d07962f341e248178e660572405cb910a1e202a40ac003082a056a405c04903dd)) (q (ReplayFast.packedGroup 6 0x9042cc856f172a212c4ad85850afa197c36086bd12160b0c06e82b280fb063c5b68b9910be1a4427784e709e613c412e8a051db22db472785e501c6179c4f58e0b1c3217ac0ef85f3172a197c0ba81791ed227f403c8b9b20522e845cc84ef09ce13cc27a84f10bde09046a386ff032a3cfc43085850aea15f42bc84bb0b8a0acc79488691f763f8c4218dbd11b6279c70a85111cb6095c3fc85f7076e0794580807d0a5e2eac1bf88dd145224845c98ad915a627c431382a302fa15a45cb41e586a6131402780411a661b0c163817b0df22e5c71088591f9e14fc407851f1cae170420b823f09da17f4770887709b213e431589e51e163cdc4f68f4b1e6618d40f2425d93fa1a445cd8b6d173213bc27384f309e2135412e884b05160a245ca865f0d7a262445b425d89e2139c4fe869117362db427a8241172a1f3c1018b9283cb3d1c4598f5d104621c47ed8fc31fde3f5c2f18feb068e0adc3a081e189be0eaa0cacc611401063e4fe869117362e845b68b9909de139c27984f509e22c04219842b04fe159c1ab85750af2021403e852f172a23745d5865f06fe28a41c8892710962e4c457824104060b5c3e78175112101e65b684ef09ce13cc27a84f1048e25ac503824716da2e6427a84f100f20a14120829d172501e634889fd12d62e5432f817702ea05e41238ba116da2e6427784e709e613c40f2884b03c20a2c144826b0d821af41a78353019a0ea4215807900fa1184232819513fe2eac2988085031e1664167895b10b6121c16187e704b9079676c8b6d1c9e25ac70585e91732217c2f280e313d638642f581df0be61a444fe8b950cbe05d41238b9b20522e8427784e709e613d427885ef0482351c04386ff03ca2db412389fd12d605d45cc894d0a8613bc27984f1086622442b383f105ad150e630842683cb3cfc43085750afa15e425d8fbb1e5221a47f189991ed2247c1a984c5008e013c02089c103ca34cc361822f058e1f346de88db0df238847e78e3902f6279c7178e170a3e391442c85c10a86396c276823f04ae230477085f709b213e41db89e51e163cdc4f68f4b1e66186431a8f4710ee22cc31588231fb63fbc2f183470e820eac26f82b71fd63f5c4fd8fc2940f2e6412f83eb010e01b4502c1e1051627fc45bc34f06a601e445b4a0193fa253421349ff974215d42b7808109a527ee4388f5d1ea63d5420d871893332e6c27784e709e62c04219889108560b5c263835711ba22bc03e8a2917560dfc493496b89e2091c2738b6d172a197c5cd84f309ea27f44b589fd174213c412384ef10c215e427384d516da2e5432f8b9b173213cc348899910960a1414486bd13120d3c1a9807900fa2eac2988b9293331a444fe84f1048e139c5b68b95173613d412087cf04062e4a4b5c1a307d6212c4b5824709ea13c41f5884b04be01b404381a3174213bc430857909ce13545cd84f300fa2eac03c834f009e0cba4b5c353009e0cba3e7c7cf03ea07e430a8688923f01f45d084f1048e13bc4308579160214bc5d5837f11ba28a449089f10c4e0e8c4af8b9689ab2e842ba84d5010215ba297c52f0c4121d65d085750b1215ba403c5750af22eaa265c5850995109e3478a2513e10e464d88b9b17421a3c197896b131201f41a78427087a15d413f438d8722247a0bdc99902f621d20d2c38d133205ec0d2428f871a05ec4cc828e8a930e442a442b9871a0e4415c47d1933205ec3e8470787221c1a2ebc38d0bad078e4cc817b100e078a241c17b1332120a2fdc38d0bf50ede1c683b6830305ec0c042af871a05ec4cc8807055d17560bd89990ba915060bd89990a8111fe0bd899908fd12d61c6899902f6201c25a425b82f60e344cc825a89ef05ec27b47fb82f626643fd427182f62664138412b82f604aa01dc99900750f564cc817b07a917a64cc85e8801726640058e071c3d0d1e1c8834687570e441d549ed871a3c824f5c9991c09279e4cc8e0293cb0e3479149c193c22e6c4e0835693c3284430b86bc92d72e6c4d8896b06a5277e4518661185e248a4eec6d30dae247201bc0370ddd275e09a874b152d274e51689cf8c4e24724e5c60f0c12057409a876c93932e842ba85870b9d0ea61d483ae938f22b455049c39742173c5fc827e933f0b0c4cf49c188ae25aa375c80f0dd526f602080329377115c1a749b982ea05c2485c5c90a16161448549b5808203d24d9c1790565020e2658083099d26c65cd84490cf126b65cf8ba10aea173c04084d2842b26641c6817b042a175c4d1825a9357089410b49a98a8608fa4d3cb9100922e440ba847b8a3a07ba004c47b0011268e4328eec87230e4481f8b4b20810e461c88b968bcf266470285e68a2338c4288492b972a24ac49882e50cb2089e4cf89a0844b089411380bc93431b0461586c481bb033406e41b183622e4a39ac6070e69267e15980dd0b91030630480c101722e6c30f851d06a5190e0ba8642933337e41238dfa8fd32e5c7118e2f0fd1265e5d0857d071e09fa4cacba10736264e2c8859893232e842d7838f075d16665d085990acd23567eb8f5d11a9237e4118fda91b3236446f8158908326241a7483588aa20d2412c8411049065e5cf82ed032d06d60dd81b4931f17042764975973e0bb44ba49898c2a013c5c849758afa134a4b5c04f0d7925a617b83890799) (ReplayFast.packedGroup 6 0x22bc0bc82d703de008c0cc41af89de139c27984f1035e2e4a1eccb6d00f204045cb8a1109de139c27a84f104fe16145ca865f07b213bc278827f172a16142b38b6d00f201dc0808b9717321a445a583ef09e213bc27384f3035e2e4a1f7c3ef0d2213bc27887b10f6609bc17d43ef972a197c5cb88d314222c0451482fb16ba2d844f884b102fa17143a5872d0f8a0e421ecc1a304be0fac425885b02e22e4a1d5c6950c121af21c8c2e512290bee4698ad9018109be4af815910f623f2080cb9909de13c4165407797420e6c5c984f109de13d427984e716da01e4080824717422e64122826f05f62c04295853103ca27244658b9717420e444e48ba116922d2c2b58579175611a43d68077080222bc1af820a872328a45ca865f172e284434783ab172a108c392846912162eac4258390875710fc3c983ab109622fc32781550cc10eae5ca8793121619fc40786608753204440786a6872315e42cf435f94a20a0a181c2a90ede242a17dc4ef09ce13cc27881af17250a7e34986ac84df2e5432f8245172e09341238a1109de139c27984f516021a4413680eb11221a3416b84c7115e2e4c46582fb04d612fc4858163053e05e42e28b2b0eee215c137429f84d607d40f786410c2e059436182e513ba0552137c155007109ae4918c2f124d082e4658b950cbe28a418789270c4e12fc485814912b205f409a874b152e058e5a38b3b0eed052632f838b026a05645b0874b0eee2cec54b410197420e6c27784f100f228445b684e709ea09fc2c28b950cbe082c5b68b99174201e427784f1132e159c13f8585172a284432f8995172614cc5cb84f3119609ac5a580fd01f613d45808a2912aa25640a48b9901d61a4430486270d7a0c0c4258891020209020a4c159026a058c489814902ad09ae5cb865f14222c04218887b01722e5c5a588cb0d2228a456c8b5d16c212c406081590f62244c42a420b8346097c1f5884b132a2e5c42d8b9302e30fac42582030f020cbc30b87b682df0a1414e824082932a5c45782d6820305d410581708183189c33240b98f660e2a03cc10113fa01e44ad88dd14521a3c4f8407980f22e4a03ec93902b901e62788b6d018213d40f2868f0a66237429884f109de2db45d0807900fa03044e489fd173209145cb8b951736139c27984f5160205240cc82d7115e05bc080853311ba2db403c807d018227f45cc8b950cbe2e6c27384f509e2012402786bd10961dbc10187cf145205e44f88ad3017105be1a988b7051615e413d85cf034e080c5a587cf145205540bb816e83cb2e64142829d04f505be1be892682932e6c5cc80410ada22dc106828b0339040e4a68a2313e104065d0839b16da2e6c0608b9317422e6427784f309ea13c429585311392040c1458285020104465cc8285053d040e5cc827b02de0a74080cbab087a1eb207fcb9b008215b41af835281832db45cc807d09ea13c4139826d020627f4060895b145223e2060cb6d17422e6403e84f302020444348810313fa03fc0bc807903ca030456980b8818f0efc79440b989e613bc16b88af11ba27f45d08b950cbe09145cb84e709e22c0405c8a27143609bc424883f04d61c84408880f038e0cec0a5815d1246031c44b40b989e613bc16b88af11ba27f45d08b950cbe09145cb84f116020c0c4938ad916ba2d84065830102fa02e435e86c3107e05240f385c50b0a2cac2e78bad16961de20e3c8af153a31140e3426f972a242c15986bd0d822034408880f165e25cc4b780cd02ba079c19d85a083cf20444078721126e0572060c4f309de2db45cc8ba100fa1a4407f8179020627f408881e505ae22bc00084f109ea09cc13688dd02022e5432f8245172e01e42738b0111f2289c50d8ad916ba2b4c180826b101a2044407872104ba079c0ac826f018202e44a0892284df1af40c887d304de0b0c19d83cf1696071a137c6c3018e0572135cb950cbe142c2e2883f0b0a2cac2e783ef09a62d2c5598aa084bb1fc43f78a9683cb09b413984f509e206640af8a2911f22b64569830102f9044627984ef09ce13c40d78b92820713cc08080ff02ee2db45cc807d1742093403c84ef09ce2c0407e889105b20b5c45784c7049a22440008691172a197c1228b97173627f421588dd14520d5c1a7891d124e013c1ec862706fa1b0c0f381590e8a277412840ff81fe14c45c940ff8d222e845b68b9900fa2e5432f8b9b09ce07944fe84f509e60404223826d0f9e01fc126807901fe03cc43c84ef09e62c0436a86db058a23741814101822219e207fc9fd09ce13bc5ca84cb04da1a4432f84f5088e09744fe8691172a197c1228b97049e093427784f31602013c02080ff0d7a0664162810110920b5c263826f115e14e446e8a290cf627745b089f107b2189c258817d0206171212ec1ef10861a243c582b283cb139c2778ba116da2e6403e84cb049a01e427984f5136203f444882d905ae22bc07b8691172a197c5cd8b0113fa10ac2238357069e1bdc1ae804f11ba28a44ee891d124e0f6449c86a101ad05be2bc816e80fb2e6c5b68b9909de139c27984f509e201f40d1825f07d6021c0368b9510960a2c32f8a0709aa27f445b804f065d063e7e78fd70bbd03760c583e080fb1a4403c8b6d173213bc27384f509e227f406e807d050a090414e8b9281bb2e840438085105e)))) (q (q (ReplayFast.packedGroup 6 0x1cf4158838d10463f6c31887071fde3f8c7f28ab3157a139424087e11245225e7f18fe5157a13943f04367973614741278367112e066444084a492470abc14b4357973609341278321073614741ab819911021e2a490cdbd172212dc27685c10a3e1bfc0bd407d9e023c0c487807c857b27f415e40ff97361474126824f061203fc1cf84990f1503fe126819910f203fa48fc9fd05792446162878a896f3b6425b8b9a91ff189437648c3972206c45d08b9915a216dc4888b9f00da03dc12f82a9172501b676c8dbd0ffa038c2f389eb1c1638642f58e4f03be17cc5c88ba10b6e2324699825911b6279c70a85111cb6095c3fc8b95132a216472b823f1dc23bec2fa84d913ca17ec710853f17363cfc6a386ff02f6147c2e084ed09f2230c4f68f391e96186431a8ba10b6e0e6c2cc8b4b0b0e02145cd851d1192197c8148b991db23f3c5808ff713b62d745b089ef1f76099448f806d07d6212c14586bd0d82198c47f8869019a0c6c1de8eed0c56174c38385d71fde1cf47ed82b11045247e5cd851d0cbe2e8407d80fd086e10ac440834f132e132c4c482c30b2e1b0c0398749153e053c48acab10f1d24464fe82bc89ab135435e406f840601ba17dc65f0df620fc17d48419b7a2e445c98dd10e8e210247fc9fd0a720cba47ccb91051211ea477cb9908ba068a294c9ed10ca14a2464cb9901d6068a20ccef5111d10467a98f55082210645d542bb9dda143415d447b9722012423d4401870a02f4200413b828e04ea45bce5b04ad15a65cd80490ad1227e6f689e6912f03f407f46578cae0dba447cf0b13d9215602482a6831339040c4484189d200ea07fcb9b063e03fa40ac04b0092154a3f8c20303e10dbe3d987ba84773d4c7aa84c70832104411d431786de0c5a13cca1104f1062677a8e57047e3b8205dc18901751fbe3a28fe48fcf203c2bf47db8076385a3ebc2b510e20e323e9c03b0a3d151e7a98f550836151a1f0c749157a0f823e7c5d31062175a38ccee31de9151e4e887188a77147c4c740879e1627b4799406f810e2c0403742bd8d1e14ba15dcef5057101be03f806f0a760aec15e85468f9b3f0c7a388728f7b395c11f40758076385c71540278802009c03a43759736011c1ba83528a8334cc6a386ff0a810d561aa8b9a8f170bfc16b435797360c6c07f804108560d3a1aac357178a0d52388c62b10461c4438347638936220419089b48e8b138c272815a84f30b9413c47418bba3f1239ecf351e8e23240638f5c85230a440f8473594a21cf21f7c5c90b8a212c1f746438492190a392c749157a2a62350c7330a151a061cd844901d610e2265c585099609fc0ba82d88cf32cbc5958bac8bab175410a85d706ee3b5a332c5d30bad185643d88028bbf24e41354137828204dc54e45a18f621ecc0ac4569973611241a7454388be274a036c27700da0faa011c0230d1d0976452825c8a6f3c043408f0289df183437c85a689cf227c3b1402396ca008a08bcb910c262bac08b430589a6133c2c289b284bb2aec54c40d1973203dc38f4083957a252a011c0231722020c4218b948107020c123854300462e445ca80d112b2255411c830511ba181c0c8862681a3008c2a18ba101062e441238b950cbe14dc27384ef121620444fe8b0111ba2b645638ad31222034432f8b9111461d8c12e88ef060a1f540bc87d704860b0a068c15d0c1a0344363408380462e4404188431729020e0418b9289eb069c4174083972a197c46e8b6d0a8627f45d08023172213bc27384f309ea13c4298887d10c2161442d81790e66020c5cf857d0af215a42d0895912aa05f439a82390322189a2d0c65f058601ca2b4cb990d8e0bec3098615105e0a7445b4543972e2db45d08b99048a13c427783a3172a2e4c5cb8b99048a27f40118b9109ce13cc27a84f1067a1f6c344888f085614ba011c023173d14e65cd804f116d14be46e84df945227c226ac0cd0d81131e20d815b082b3d4c20a8f5481af016c06b44c59ea63d5420d8815082d0e2e32a838a827704ec13542fb85f626845cd44bf973610f44204465969207aa011cb65004509e6359860f04f10f660b2815c844f28445ca865f065e183c08c82271256220c135813913350bee2d38989134226ec36042b3909220fc5d6429b8f6a2d0439341af90da1b0c30b81ee82e3277c0ae416f82de2e6203cc8ff0c120cbc5c9884b0f7901de5cc828505360902011cb6d174201e403b802302e206bc4698a1105f506be5cc8245172e06bc5c9426f8baa175a0b8c07914222db45cc84ef09ce13d427883d908ca068c12f83eb172a212c32f83ab10c209bc2c282b302e22e4a137c7b10f6609ba093ca29024d1196011895b00f201dc4698a110d2227c451443d997422db427a84f1172e0f6403c807711a6008c50882fa87b30cf45c942fb92b61a444f88a288047008c5c941019ea610447aa402380462e845b68b9907b201e403b8101172e06be29984e709de13d42788b950cbe091c4698a11160228a434782fb13e22b645ae8b6115a625544ac817d09620c14180890b02f2212c3b7820303e9008e5d08b6d17320f6403c807702022e5c0d7802288c32acc55c8bac8847275c0ac43ef82f207d2011c69111a6284427784e709e613d458082fb14522b6456989f112aa25640be826d172a091c10583050602) (q (ReplayFast.packedGroup 6 0x2e5c07c81491722046c37a8b9282370af45cb811b015602b44f180d682372e5403682bd01f22e645c885bd172e05245cf86b70736234c08d8b9717320a24075820b04fa2e4a08dc735172a193c32f8b9701721adc0a48a1117222e6414480eb16022e4c4f1827d0ede1bb4330824f04d2189c0aa803d02b22d2c44084c30235082e35c89e306ae1bb4314879881f32db407c414f8b0a15f44cf41298dd61fb43f5876c82372e5432f8257172e2e5437583b50b8a1cb40ae814f17250436327815502b904165ca8b25020a2a7c08d81290219058e61b8186829f193c0d3876e82932e84592829a825b2d2c5a085c081f32e645ca806d057a2d942da89ef17420e6c07c8a5515a20b2c5cb88d30cae030409a40f9857a2d945d0839b1732186c5b28ba1057a27bc4f18b6116ba16d45c88b99172606ac5ca865f00da2844580820b16ca2e842da8b99173e127c5ca8b5d16c227bc5628b9f16ca2e844f185b511a62e6432f8a1117222c0407c812d049a093c1238b950cae0e6c469843701fa2244440835700020b5c457826b061e030c21181491696130c113412d8c02212c1fa82470f260e6c5c881ab10961dbc45f820300b619d430b86c3025a1d240aa839716962cec05f86cd0f1e2ac454e88af07ee11d40b182f4825b185c03986610d5e1ae4020835681f32e545ae8b6113de2e7c32b8b6517420e6c4f185b5173206ac469865f142216645a5830517420e6c2cc8b4b172a195c4f78a110f26278c5cc865f01ee03ec07e888111fa21844cb888310f616143f280f90f6205641d58609018608bc36186f302ba1bf454f8ab1029e04b207ccb950dd60ed42e2884b01f209040ac81a701860554247430584be0fac0d382a91096016c1d589a10d7a177c3a48a9f156e2452105c953173e1dfc56f84cb048e0c14126824f048e0e6c21b80fd112222041ab800105ae22bc10543058c021dbc10182690c2e1b0c37e83050f1d132e5c88b9903562e5432f84d117420e6c2cc8b4b14221e4c32f843701f603f417d8881099623f44cb87e5110623c42a7815d0d861d243c7814f153d186e5cb859103ca2e7a300c247172a195c508879311a6197c1d586bd0cfe180435c891706ad18063308735110e05622f3c8eb172909a65c881ab04d21d7a2efc07313961e9448981588b832e841cd859889a3097c1f58203109627844d087b70f1e2cac42d449f848a26521f7c53f1c450d9e7f18fe5077a139427184d0860b1c8459583ee857f2e64417819d01ce0662148c0ef01e621e40ba88e284b72e641fa85ef049a21e209dc8a302762a8212bc8a304d6050c09e899a8413228c2ef42079c6e127c71c406d96ca01b20d4c1a90c8507965d082450b661662036cb6d00da2e5c15e8ba1173209142d98995173d071e3ab887082f7138c26940ff843a0a42066c4d71fb501ee23a831b0d0101b65b68b6500d9009e457802680db2e445cd8b9f0a3a2e645d082bd0b660e6c5ca865f00da11dc07b89fd019a29545288a5313922e4c0d582a903ca097c3b78247049e093448583050642203c03d863f123210f404285cf0b0a12ec104885b040e0afc44d40cd857a01b45d08b91173e2c0406686f5172503365d0839b173216cc5cd80f713de27f45ca865f172214745c981ab0552097c3b78247049e093435e86c10ec60c840668305121626d437581991576071a036cb9117362e7c28e8b9917420af42d98b93035601b41b38d3280db2e4415e8b9f01fe2e4c1b08eed172a197c05c8fbb1db2393c6de87fd01c627ac7058e190c36236c4f38e150a22396c12b87f90dfe351c5cc8ba10b660e6c2f385eb03be17cc29f8b9b1e7e05ec2818e411cae08fc77084d91df627942fa85fb00da29545288a53026a0b2c246845f02be189c0c88e210c02147c49085c113da13b479c85d31e96186431a82651452294c528848d17420e6c5cc85b314aa27240d590291f9e3cfc5808ff70dda247437b88af077a129431581990e0e16640b788b11fde02142bc8fdb10d2208c2eb825a86cf03ac024873104060a9a12dc73d056101b676c8e4f172a14fc705861b11b6279c70a8d471b7a2e4437f817b0a06390472b823f1dc20af45cf8b9306c23bb43fe80e30bce27ac70c85eb03be17cc2888e5b04ae1fe477d85f509b227942fd8fbb173206ac3a38ba10b6640a45cd8fcf1e7e3fdc03682451c4224844f68f391e96186431a82651ba2096c39e82b1071a208c7ed86310e0e3fbc7f18fe509ca2af43f084c512450d865cc81ab174216cc1cd8b9b06c60d8429a852d06ce0d542cc816f0b0e10f20e3c1c70949230e780893d1e051fc644089968ad309141dc4357849e09340cc888112210c0e425885a836306ac02482890fe220ba07fcba117322e6c5c88b010362230c123824f17f62e7c48f835701fe0c0a25bc4cf18361322240cfef0e0d0c0e46e80f7172a197c28e81b114522d745b08b9309621d8c18143579db2393c5ca8ba11732230c1228e0b17222e6c5cf851d123e093412783210ad234cc12c88db13ce385442c8e57047e3b8429f8e211b7a351c37f817b0a3e170427684b713da3cfc3fe80e313d638647178e451cb6095c3fc84d913ca3ce47a586350bce17ac0ef85f31df617d42fd861917f606c48148fcf1fee1a3c17d83571dda2d745b08fbb04ca2e4c6e88747042a) (ReplayFast.packedGroup 6 0x18a433d4335866a0fba379c89f1c291b364fe84de8d8f161459289c287df2e640cc88c880db26a41f7806c87ff22bc1ff466185ca198431282f485633d7415846b7836e0ac2359c8c11df11ac67af82b084931a8c12444df8d1e137a356c6a3049328a44f840bb972e164412480ba84c32cfc4e3424b84c2092a34acb9904b2217c3988d328d1721643de46818cba19ac2ce4657863621fa321c12b09d118fe77c861d9e1e1402181c3031e65186e5cc81ab0fb118060d382808bf7223c1e9890f0ba61cec4c7453b972a382c29f853a89e313c402745f39dae168a2f8c5031e9517461b38fee8b7b3d347b045a389f21434447459591aa3faa2c0cb9d08aa1d522b2c0150026238a060c8cd0d1603020e6c011001e0732133c5f104cd077e0ef8266868f077c2f94261868e09822a1c9e50bf5140e4f28f388a03279479b420f841e27aa071c0e313d513b66f789e6896f2d2c2ca8b96893f1fc45d04227844e2e8213cc2791735049e5018126890718745d04435886a2e82230c83517350ee61dc8ba0884302dc4844361812a174214ac84b05290c1e4ac86568353126c0d440f98b4603e205cc65301710b6e16d893e836f1cf43ee4149836e052216cc1350a050af625b8b9e84af11847f2404f96da013a0d6c327035909063a58464847f1fec27641ad835a26d2115c7411fad08363f78fe281d32acc7f240799fc63f9455c8fe5077a1c4c559842080df0af43df406d890608fa027c06d17222e4c027807900de08345cc82a3051206ac11580e9033908365b28ba080df01b45cb806f0f2a2e52074c6a3025101be0368b91173201e4144804f172606ac0378b970ce22d2434f86a30d3a04d445f85b70a0609f43a582470a0101be5cf804f00da2e5c5c8807917261bd43388b99035604a42d98b951192091c3588b49051203ac45f85bb0e961cc41068b0100de0c1c07480ae825327e4082ca25099501e61208b99172604a41518b910356091403c86910b6e09da03cc06d1726013c0948b01173209141518a11172206ac0ca85b305020cf45ca884b01f603f432f87930cfe26845cf88810c86224416c825700f2293c4ca407980022e5432f8195048a28440d58361167e01e408243618b22079212bc65f14220b4c03986a71106265c592899a84832d945d042278afa0b044e1412980da0d840368b97009e28445cc8b93048216cc0948b950cbe089c15480f70ede095a1b0cb970f2a2e5214fc58118ba159212bc29f075604d2113cb9114aa2e5432f8a5114a62e645cb8a1103562c0424680b90f2604d40af8609015e0cbc425822714a6294424681a7144a0d82113c281049a066435c82d90f1504a65cc8241009e2e445c981ab00da2c045ca8129173203dc2d982a9172a1dbc4f785428253197c5cc85b3172e2d245088671017204a4348868b0a061d2c3d887c50b76061c0d389cb044d04a65cb865f017219c45a48a1117321e4c12b81a7025214e4281815f0c1202bc197884b173e0a0435c835684af28443c98b970cbe02e43388b490b760d843a58749145e287c46b85030c2a1824197877d04ae212424f4543972a197c5cb8a110d5a1af430485030e96119229ccb970e961ec42e5449f914a0cec5504361972e19c45a485bb0dde1d2403982d3114a26ba1a7c88104fd09060368194809f013c5b28ba0809f16f45cd8b9117322e4c0d585b3009e0a240758049119206741348b9e809f16f45cc85b317362e445c981ab009e29545278b9f172a147432f834f0546091419e864310ea05bc12080fb01fa0c84425828b05b20794042853913fa0cba1a7c04f172a01b45cb8b911726197c05c813514a62e7c52785bd160222ec1b0849e84a7288c38440af915a150a027c5bd173216cc5c88b93035602bc1518245067a0a045ca884b0cbe2e6c4fe843708560cbc027834f0a3a2e7a057cb950b7a2d944f18b6116ba31845cf8b970cbe01b45a485bd17222e4c580867106c202bc38488ad107e1de412989ae8bbf1a4c34a81588b7b01b40ca40af93fa2d2445681eb14462a84493810f015e051c169815d0cd626ba2dac57d10c11526334859c8a07235c30a8158807700ec28142a597320a94122825e89a328943cf84ca899b22cc3eb44cb98c227c224fc8ad13a506fe0df82b0891f07d45df81f28897212c33a419b8336279a1fbc04b0d650f4e78689ec80f716cc03d430597220a240d989a686073b8420c42bd87de390214dcb931ba21d1c10a427b8642034a12bc073091a1b0a113c76f065d053e0a78b9e84173cfc26287e11ec23c2c45989ed10463ccc3e6854882d307c43db8302829f134c5f384cc829303cc4de406d96da01b208dc16911ed03e628d857908960a4c2cf40e98d7203a41ab8b9e80df2e445cc8289036e00f4037406d8d1e2e4407c8b9905120af407585bd00da091c13e8b9280db2e4415e80f9173216f41058b91057a03e45cc85bd01d601b40d38731172501b65c982bd01f22e645c885bd173e0a24075827d0e6209a40258b91172a01b415e80f9173216f45cb81490736234c14480eb04fa093c5cf873104d200f444080490236197c50886c70dfa1bec37c814f16ca2d845ae856b0bce2d2c56f86af0219082e5cc828901d60f4c0d58b9280df19d4037827a82372e4415e80f9173216f4075811b034e1cc45c9411b972a))) (q (q (ReplayFast.packedGroup 6 0xf640c247e59602117c56d45d7848a2e5470585d68b3f0a342cf47dd849a26e23ecc5bf05c91f5e5d08199075d1f36295853117551f2649882f4892f055c24b89b883f3086c0bb81f88e6f24c439b47bf973221740d1426196020982374c01d0fc108a60d382a304521ba22fdc88f0bf624e478047bb8cd60d244d7410b90e20efc7ae4107820e042c1e147b18e26095a3d7c88312091e663148a2912391e1e36289a10efb26245cd43638b0e0d8a3b6cb9102ee086c2474035806a055a3afca8f15160c3a217c5b7085d1d66425883907d5149623b8918841f083c6f180e30ffa36f46dd8bf51bc912363bf852480a32e6c30b805084e312345cd406d80da2e52037c27100dd173600885cc8cef09c433b40d581aa2e423abc9f90ead15660528558815f0254057471b8f6a1ebc45a4173801e05ca124c0eb049118564a786148a7b2c0429e43b397420ecc2b340918742093c072809089b30a4c26c46bb92da1aea198c3310e3518f65cd84410c7901de5cc824500ed006e00d801703090076010801d030906be360884b035d07b60f68b90898712dc26145f38be62e6a2accb9104722bac2ac473f888610ec47b473d83f60f0a35fc07302ba19a4378448d82b2235c24686090d5e01cc35f45598e5e1562166c21d045a0722057cb01015d0a86309884d0d7d0546150815105991cee52a849316020ab21e3c409078d1cc65c8850f0ed91a6e34d81568de72e841cd81e48b4f23a426f44578b4e1b1435f819f08ae0f0a364c5b716ca09fa35dc7c90f751aa650187928cef01bc3de46559ebe21c2030cb9f05da018231fc80917290c5626a83148c6318a448e45818c8e16020eec1dd173d009601680248c332e5c42985ba89b3116427841db89b225140ed45f190960a2435e43f397320a241f945cd8fea22722b2cb9d103e0f122a5ce150fd238c439f43fd803a005c05882f707f90fe632f89fd0d8100be51188dd115a2472015c02f00560f12082c68f02090f3617683cc87ab0fe457581f483df05e4425804b0f0e07ba037c2590bca376444f8e1707aa01bc5ca40ff81fe2e42036c47f00d908fe711823e84af095c7f14541945a19a44d7448f891e2e42118ced70e7506166f18de5172608c40c2453b85ee206228dcb9105ee191c49444f18a361d6226cc721128e076a16cca110c261aea164c2c905b100c602e803105790f7e5cd88cb07bd0e360d3838c873301cc436432b87320caa266c3b70bf9131632a886c89031d443d5815c88cf0a74364444f8e42173206ac0d517350eee6ec86f2845319c45cb41858452056a0b9c173030a15921d8c67717350e360c581d886eb19c416988a5169226ba1b1c58d175500262c6800881d303a47f1435788ea10e219bcaa1188a2a7219ac7f90c7d020e3a48082802b2c045b6801485f70ec45cb42bb94221cf212dc01904b50ae619b833484b7005c00d846684173c3c2a141e98a82048e4c7853f1729005600a84f112ae16dc5d0404f8a1a3b6200ace4f17222e4c3a38dbd0be213ec44f8b971c421ff40718e1b1c5e1cfc45b804f10821efc3de88c104b63b8c26c800b0bd6099c77d85f50a86008c7fb8123009e27a400a4123973e3eec09189e91ed1048e5cd8ed70b46140c4a68f3f1e96186431a82651f9e255c8148b93172e1334459853510460e347ed88710c6212044a68f3f1736234c5ca8957174231947f18fe515762af427284c51eba3d1c7998f2912ee25ec4b881e90afa3f8c7f284e509c2138c5c88b9903560a24233801701360d9c4b483bb0246113c22c877f11ee0a9a0f4c68f00e61aac375877d077900565cb8e211726008c0278e4f172217c4420825b1fee37445ca8e0b0e8e36f427d889f0f7e1ef477187fd01c6386c717873f116e230426c8efb001617ac13385f50a8600520d8c62503d21bb200acf69172e255c8148ba1129a3cfc632895b1726082c5c98b9f0362197c1bb8b910a3a3eec7b48fcf06c60aec1b18b930362197c1bb8b910a3a2e640d58e4f0e8e38845cb8dbd0572052415487410ebe220412f878b0d46005443c42b98cbe34cc7b48fcf0a7e351c34786ff16ba2d843c982fb03c60ae47f18fe5077a2acc40886670a9e1bdc2ce42bb9db2152c1ba84f913120ae41b3868f0d51082e5c88b9f0a3a255c814894d1e7e2e640d58eed11ba3bd429d85d31db228a4398820b043e1db2105c65f1dda3bd47dd8b9f1f9e255c814894d1e7e319428682bb111e3f8c7f2850309ca2aec55e8f4b0c3221dc1058f2912e21a3c355866100e61bac3be41b197962e4428e8b99060a06c4127830906ad14ee7dd8b9f1f9e0f4c2818f4b0c3218d429d477d8cce1672398cfbb173e3f3c15d8fe31fca0d9c55e80a90cc1013e011804e8d2b2e64075873082ff03dc154817e83632e440d88b988be32e6409586950552351a266cf3f17363b5c26685a30be21812266cb9b1dae168c39d8503036e3d2c31a84cc8edb21545c847638cea1edc48143578f320d5a3afc24d049e0c241ab475790960a2432f83aa86570cac3c547558cd6172a3a0cb99049e03bc12f473d875605f239dceed0a1a19920f3c93503cd1c1e05484168baf385442c453b90ee22cc411838d1fb621c431881b70e0e175c44b8fee84b7388429d8b96802b2e645c8801502ea09344dc825b03fe212c4f081f28cf7) (ReplayFast.packedGroup 6 0x1c46814871091cf1dac3f748e191c238aa471c76b0ddd0be65d08b3f05f120565cb8b4100711f76276867487ab0f5440a44ab9bb21f72254cb9716920552108cfe309560834254802c83d718a40c58210821f22b45808aa1021e07aa470c4fb0e561f6a46dc4930f15125e56f8496918f223c281423d918e08f246cc62111af2e7422a809707851ba676c86e88a033b8428048d58fd21f6a374c6e90bf61d443e946e99db22e6c77a85fb111e1ba43e9403b8fb600ea466c6e71a8d1fc624c87f08a031ef428048c589360772460c2d109f91c565ce82ed0afa0f2a1e1cb9d05da15f41e144d3973e22042694657871e110432b47138e260ef438a825691730bb41ac48b591520b3244ecb910a121db244dcb01005d22662c385770ad5225e21a8e0d0a95018e2498062885f0e24217488d973216cc40e423f97362e7c5ce857d088208fa441cee309f1214e0d3885304ed21fe4ad89570acd219e31b844113e106de79f81b6890b1214433485f84161e1c2a148378fd21f4a280c61d0a021e1e4d18ef48c430c7c0ab43c189da1e1c1e0847886a72e6c310835287d7212c41b83ea87db2e6c1f6830b02b11bce5d085910de51a5e12286968efb16c424984fc8c2f09142fb419782f22e7c2be819689db185c3be425984b213b46e884b8903b2e6407b82a904ed1cbe705872f17291fe63e98dd10c851cbe4a1872f0a7e388c3e9458f8b322e7a2c4c5890b1e18823f1cd470dfe13da3eec89f0e5604aa209c7d30e56147a206c641081a104c47b4095812a23644e7454d89721f4a0f3c1e70dd50e161bf8490862f2e6c3098a030a9900a65ce83850fc619cc014815a85d30ba418b412b825613b46e886428de313ec3ed86f11b7517a62f4885e83bf002c35685eb086a077a0c0c8390301140678885008a073c4428145439e22150a3e8cf0f0a0513a646084e88f7b230477d47998ff213a2397ce430f79038e0718e188d5b038c70d400b81c6002a28fc7d10a3d13ee3e88e1684b3096427d45e584b21792095c12b09f5010e0d5804282a316cc0a844bd814a12f2031c31d00c5186e034879880df0c24397406d80de01b215ccc0d0571186644886ac8c2b283440e45cd8c362e62185c30b17350c6618c86188adf126c3ee4521967e15ba114c2a904510c7e18f85cc88a7114c290455991a21852057c099015d0286050855882e706f40b9486383520b1a42fc5eb10bd077e45b81de90bf217c0ef420f90c6374410748638016382c70c85eb10c60d1a326c8e10c99218e5b68e4e907304ac2f2464d8c4e0d8221acb971c4214fc41c4387858a10d211dc811046507e628e81f8846f0e1c3264235847608d411b84108b2724b42c9463f82c600e223fcb950cbe18fa091c47f024508c61188b9a907b3bb477a8528903b24b43878592847f2e7c5cd8b9d05da0e3c0124123824608fa14fc29f17351b7e36f86dd123910165ce8405103920065cd85510a9a07ec400449791f6179a0dac1b5092d001e41e80068747255c1d1483391d20c944f8453b973a0e2429d42cd859a24723c8c61301b11bc63a38b928a5314a444746978b6e20ca2d7cba1073616bc2e745d390c623145d0445b8d461a5c13b43d3911e0f4c4d185d28527116c1498898818b11e406286f0813f00b404f83c28cf72d244ae43c994520f2210bcb93043219ec10b46c3863a070c03144798f221b0a0a8c47901ee0e3c21c402b80560542218cb9d0862008a2a9c1fb0aa510c60fd843090eb319c26f485f8a9622da42cc7030b3917de5b28ba08a8326dc2a045a7864a169a2fac535001115ee45585aa8a430a2c2d285210af513a62fa85f713463be225eca291152236448e44b984b213a20a2c4b9097a123a058c0b102891526422854883372db40cd85d79732393c2eb87bc90ab376444f44ab9fc612ac5cf484d973a02f440c44c593fa1a4c262476786460b5a022c0450ecd21265cd832908c1186e122861a874f01cc1d348419736184c45c40d59736234c5c88b9b15d6035241fc9fd020520e67178e4488333bb42868418906b1a8c4a68906822f2e743c4802281ab2e6c5018613022e035444647e98f561fa2238cb91043e011c23846bb8ca61aea1d9cba1059630541d9464d85fe193240fc8cb0cc10e2e4ac838a8f9318943e4454994062402166c0cb124d08ce32d854883930b3447b8bab04660722404c18b0fd91fee37e8a1f0ddd15965ce82f70ac90c2e508830a8b1705740fd858a8b6b16d45d044279402280c5ce8965084d0f060cf83c080c7141c29984fc80bb018c02e87ec8fe30b8c19547e7973a0e14339431191520eb418847a9843619d23c5c507004613f22a4c6f7136e1522223c447035e2e6a2c0c8e703210c4e04a809911b2288c48e417b973e15f43a2817b062605dc0ad417b973e0bac0bd43c7973a15f43d442a7973a026c1e3404382b6190402182a683e316040f845fb9dea223c2fd8f028da71b4c17a46479726191c3f6472f9102055c162861985c21e2a23dc1790e5e11ea0ddc1bb0652034a16cc68d1086197c61c82d889eb186427a85ba8d031ccc3f342d38dd60b4c340815c8fdf19742ce461594a218522b7cba1096e2d242b78245172d05c633589b7135d00e63278155007205c22e6c0e7007e17323f6cb93042e2f2c10c47eb847204d44a947e98ea2)) (q (ReplayFast.packedGroup 6 0xab45ce8b6d17320dec25b85b5049e0934705838908aa1c541ee83d10cde3da47dd8ad31fee0b5a0a6cb9b0f9200e44288857186e061c40f88110f8a2a54493809513ba2214328859d030605345ae833885af2e741c484550e2a102c1e1809b033e15f41538fcf11ba28a47958b6d0ffa038c21a8e21172e14fc0058e4f116e099c48383b716023bb45ae8b610962206c76c8839016a02dc3858dd10e2e21542eb42ad973a0e242be840516da2e641bd858d096e16d4126824711ba28a479587fd1c16038c21a8e21172e14fc0058e4f116e099c48383b716020efc09d87e91f760ab45b68b99173a0e242da824d049e0dec22a871507a219bc7b483dd08160f0c0cf82ed1f7615f446e8b01096e04ec51487fd1c16038c5cb8b5d16c212c440d8ed910d620e2156cb9b066a1f242ff86eb0072069c61b8dd10b9621540c585d70fb23ccc2de8265055a03ac13a845d1ed20b8c459881907ba0f5c79f82d71e8e21cc2798350855b2db45ce8b9717362bac2be838917320ab40e18125117d0ab65cb8b9b15d62c041568463024a22fa435cff70a0e247241ccb9d0712115438a840b0786026c0cf857d080a1fa47e78f2b086a2db43fe8e21172e14fc0058e4f116e099c48383b71dda20e45cb86670dee167241cc8310e161c5c2eb8dd110a9206e5cb8a29160223745ae8b610962091c3e48039186e061c40f86f70b390ade4358fc3031e0ada337c0eb0cdd13ce7fb845909e626aa369cb9714522c0446e84b10f92207c19c80390cce1b4c2ce47ad8c4e16023d5c94d02511c86127824d0f5511262ae8b99049e09345fd80eb08920c8434387ad100d1a7620d883089a30c843d643b197322fec7b488770c56178412581e109d63fbc46f88b30126065479f42e79736079c1d8872081471a74051884509a2013440d42a7973a0e2422a82a70036007417347fd8ffa20e46dd86f51a8d1cae39582588f47199c47147398e721e8a49acff709d513d65cb8749030e091c27a492b9fde0ada494cb970d461e7c45f874b0b75248e5cc827d04fe039c072888091932e642d988c8869f15f41a7491f8afa126436448d590a2215c5d64871856e21aa235c98d1316060a046c08d08d610fa34cc32d0d31054e5cd8b97169219c451687c9021a061c42888570cc20d2406d8153030513de27b88708c171a7c305486b8b52247a3e8ceed086a22dc4838967076e17f443b862b0bc2092c0f084eb1fde237c459809311e2235430e4229945a1a7c31382288cdf112419084388adf2e640de824d105d04f60be88dd160222b45a48a2304a605c4166872302ba19bc09e856e8e2f1acc77087371dea21dc447862b0c6a1c5a0b8c8ad144605c23aacfcf11bd107e79988b31e8e107a350c80f0d4110563e884150a1a21aa39ec75502b9107e4398350883b2e745cf857d05620d444398f69071e04921a5c41d083e2eaa012caeb0efe0092092c125023e1cf41a542f3916621cc17980cd0c5624621a8cfbb06a115be09a856e917b11242be838f013622f41e643838706249a402cb9f0afa2012490c1fb0add236618f8b9d058223621bcc37909211dee6f287e90ef61aba395c72b10a9213e0f0870b109d24462f08910923f0784125491d85a200921e1cb9d08aa0f0a0c0c12b0e5606021a8cfc306a123ae2fe809310ee23aa48cc5e11fde2446488824a92270b8c40c47178bc222cc38b824a922313ac0f047178e2e0782318c09312c607821a8cfbb0c621d9427581e104960d44487cfcf0c5d24267e18630920f3bb42fc804f0f31069625a8f5f034918b67ae81a4852f3d7414b44d789ae18b244cc4d71fb9208e411862c8c63208c7ee46059e9a3d8a2f6cf4b0c0917ae7a58f628017002c2f645e3801617aa2f0d0290bc116a681485e283c340a40f0404d833e0132227c64f089d084e1098b92846f0c2411b457b8fda18c22b7c57b02b109ee006827a89f72d945d0404380862e420fcc1ab03f102661c48898812b026404a44bd814612f222cc5a908b106ce0d9856e863f003418f448b84b213ea1c1c383091523ee58082ac913f0b3409d815c8033006447d41818302227a462c3b70bfd22e628e88b88fb32e6c76b89068f632e5c5a484a90fb10ec64fa83b08c630864580863080bf017c10c4713918a2e7a387c7b10e1e1c4a424cb9b05da212211bc2370c41167e03281ba8b0702f448444598a0a160c22c859e9213113438a48fb91f60d9a19aced717363bb4286833491ab007c46a868a920f3b8420c45dd88221772482cba107120f3a103c207131d1eae18f806e800b1d443d580048c6b3cfc31a478788ea0c6c48c46358c6a10547a547379e7e18142fe8f4b077e3ca428044158fa21e1c28143f784b62e6c5c8841b082a131c2a386410eda24c433a877f07ed113e5cb8fe501d20ef4498873704d628845478a91089d146e5c881ab0512146a481cdd1097123c677686b311e11186190846091fb06a416240358e7200d2294cee31dea14a20fcc289009207e2242c04f04dd07c65ce8b91009207c2010c1fb1291007e010801f090923ee05480ab00f902de05a80b700f9006600b8019090923c630e804f0a010016002818490e31f4c47844f99dae17cc27c850285cf14ec1738184836f06dc438451b973a0e2422a80490a3a1c5412d851a91e3263c11848eb9166) (ReplayFast.packedGroup 6 0x7408983890afa126c24c845d11b216dc5cd8aeb0136044c5ce8b6d1732007446e849b093223645cd8dd115d61cec3b887fd172e14fc710800b1c9e3b5c1a38b0114aa124c5ae85b708ba3fdc7e7857d16c20e247958247049e158439c8e0b1ed2038c21a88b70f320edc7dd800508c62e6c5758b9d0afa0e2400f40058c9e005c00282fb102620340ed81150c2218941ef8801121a27544ec88a9009a1faa08ac6eb11460cdc557814105cd026e092827c800b2e741c483bf1e5602fc3388f3f07f617f42048877000a18ac42a85e10bae092c2808630803f049445f401d973e2e741c48b6d0afa00745cd83c30b6e04545cb8b0116da2e741c48113003a2e6c46b8a2911ba124c7958ed9041e393c3fe8e0b01c610d445b8907076e0efc43e888102be115438a840b029a3cfc2fe85b71dda259c01f82ed1fee3f3c7dd809b0efe10941a6832704123da416b8877003e3f941088a8f0705007e31585e1049607842758fef11be22cc0498dd1003d026e0898a5509262db45cc8499093611745ce8389003a2e6c46b8b97160223745ae83c3033e091c7dd8f2b1db2083c72787fd1c16038c21a88b7120e0edc1df887d0afa22040af84550e2a102c0a68f3f0bfa16dc01f809b054e3fdc77689531ba2047442a8f690bae0b5c43b88f11dc22cec0498ef511660d444398f471e66223c7808f03118620c44a088d50c9d045608f8922803b2db45cc81130932126c22e8b9d071215f42498ff716022e5c43e853f1c4229541df8f2b0ffa393c57588cb11f6118c3b88dd10b6e28a43e4801d172e2c04575811314aa124c4658b5d16c228a43e485b71ba223ec3b88b6d173a0e242be84051fee3f3c3fe853f1c42002c43e83bf1e56393c1238e0b01c610d445b8267120e0edc08a8f2b16da1ff45cc8e0b01c610d45cb853f1c42002c72788b704ce241c1db811309320664127824716022bac52a849311962d745b08a29096216dc6e888fb0ee2126c22e8ff71f9e2e742be887d07120efc1e18455054e00fc0cf809b0e2a215420585d711e217fc7dd811d1ed221dc0a68f3f05ae024c59d88b311be18bc2f0824b03c213ac7f780e90e16113c46a866710b1045619a85ff1f76060c7b48877022a18dc3bd88550bae1f6479985bd11660d444398f471e7e2d2444d884512021b8401c4115973a0efc7958e0b01c610d45cb853f1c42002c72788b704ce241c1db83350bfe3eec43e8b011f9e2bac46588fb0ee22d845ae81831ed221dc1238a29096216dc6e883890afa10147fb874d030a21542eb87d91e6616f4459835110e63d1c79f8b490ce2094c42288ad135e04ec4978152803b23bc4178853124616646dd8e0b05520aac25b858701c6351c01c801d086a12ac32187b3116e077c70a87d3022a241c345898f1e7e0edc4788ee30bfa024c20c8f331e8e0ac415a841d173a0e2408f83c283072e741df8f2b1c16038c21a8b970a7e38840058e4f116e099c48383b7066a17fc12385b71ba223ec1c4857d080a3fdc22289e913b61d343bd88550bae1f6479985bd04ca060c20588190fbe07ec0cf857106de1faa0c1ca29172e053479f8f470562237c31785e1049607842758fef1fc63f94074870b089e2ae446a876b0b2505365148b490ce2211445689ae823b118c58089e906420dbc2b682391152186a089cb6516da2e645ce8113048a16dc1d9411396ca16dc0894017973a15f41c48016822b0f741c640179fc63f9438583bd09ca005c3a686110a7618dc2a9401d9bc63794116801c8227044c5cf401f8a0218742eb801f0fd22152089cb6d0ffa2e745cc8e0b01c610d47108b970a7e002c72788b704ce053443e8389077e3cac2da837b0afa3f3c126824f0e4212dc202873917363b5c7b48799076e3eec0518f3f0bfa21dc08980df01ce09cc13a845d1a8e20b41718ff7103210240c281151f763cac07184351c422e5c29f800b1c9e22dc1338ed70f320edc5ce83bf0bfa21dc12387c50316374432388551b76175c32185011dc21f4c0e341158e1618ac1e841139f762db45cc8b9d0b6a09340a6824f0e723da479587fd1c16038c21a8e21172e14fc0058e4f116e099c3908ed70f320edc1df887d06f62e6c0518f3f0bfa21dc58088d315d616347e7857d01320e240898b9d16da2e643908b9b15d6093412787391ed23b5c1c4857d080a12dc1238fcf077e3cac3fe81c3038a1fd47fb895305c620641ee84091e7e06142fe8877067218ac2f0824b03c213ac7f788df1166024c28085d71ba22152089c68702262db4343858d096e091c5ce857d172e0e245cc88110c9e22fc0c1828d0a5a0d8c42680bd0f7211bc171836b0332047408a88a106b61242089c2ad003a18ac1e8832d08b220b427f88a106c6213405e87b9009611bc0fd836b0aa2044c1bc41c78126263c45985f3038e0d421e8cb9d077e3cac7fb85e1049607842758fef11be22cc04985010bae374442a40a3848e2e742be83890ce20f7440c82e30332057c1e880a3026900765ce83890036007443787b9078d0f46469867107ba028c1c6c92110310ab61568b9c86733f943858a890f890ab6250870b0f721d320c1c247173a15f45cb8389034e30dc45f85cb051a062c1c687ed00d208944898198829b16dc5cf88dd14522e745b68b9916022e5c2da837b048e12dc1568a51029a))))) (q (q (q (ReplayFast.packedGroup 6 0x28c5298240820f3bd44478f330b7a035c179403f82262db45cc803f14521f240028b91051217345cb81ab096e041c2b187b5105e069c580803882272d945b68b99173a0dec5cf410796da2e640028b9f01bf039c5ce838917220a240d5825b0afa16d40cc82e3020e1ea429d403f96da00145c88b99051217345cb81ab04fa22fc51482470f92037c5b6800517222e6414485cd04fa2e5c0d588bf14521f2401f40df81be2c0440a40df96da2e645ce837b173d035e5cb853f1c42176c33287f9131d02f612d81450a75026e22e81a0812f2e741c48b91051206ac22981f1068a145c426407b94521a3c06b404d92521e5a022c7c9003a198201fc247096e2c0401c40058b6e2db45cc80050546091441781c10ade0b142c88b650b1d00165cf8b650009007e4e288d480373eec7998f4705620d4446f82970c5e17642f086650496263c0f087d309d6006c2e84017972e19c45a484f4800f28944a68374800b2e5c0038005003e2e6c5b68b9900f6237400b89550d9900de5a48170802f2db45cc8005172e007c5cd8007063e0c1c43e849c800f2db40028b9911ba00fc4aa800713fa0922003cb6d1732001c2d881c3172e21f45808005060e007c5cd8017006e124c4308a2911ba00fc4aa8a510ae207ec454826b09ce22d42c283eb008a1ccc32f885a808b1bac2498b6d173216c443085750b0a070c417829d05562e6c283815d02ca19742438179099e0cdc26d84e50e8a11441be8044807f00145cb83070c9a221201bc24d049e0b4401b40179452124c5808001073e0b8401f8766800f16dc46e8097000a25545b68b99000e27f4124400796da2e64026809700022e5c5288b011152382c04d8749119e16641d087f5105e0aa46a38005003e3b6472787fd145223746e8875110aa385434580e3086a22dc00b8f29116a02cc1de8b9b041e241c1db895509ce001c7b48fbb1fee3bb43df8dbb0c863f3c2328f3f0e2e1a743e8409b802e3ca40028b97003e2e6c76c820f16da393c3fe80e3086a22dc48383b71dda2c0446e809714a22d7451488b512aa139c3758dd10ae2000404e80071ed201347dd8b611fee21f45cc8417027a057479f81650cce026c06f845d0492351c0b989f312fa12ac3f087ef1c2a1c0434582571f9e1c5a04dcfbb1db2083c5b68e4f0ffa038c21a88b7120e0edc2fe88771dda38845cc827d05120a341438dbb013616641d087f504ee0aa46a384ab0c86385434588f11dc2024c374841e8137038c21a88b712ce3eec2c685871f9e21a430e80931166237c1a8862f10e617847a3824b1e66078444784eb1dea3fbc770820d0d16006c1dd4097972e0014183864d1109001e0268005172e28a446e8b61002e2c045b68b9901d61704096827d1096026c4aa8a51115222d42b884e7152e09ac3bc86eb16ba276c4f78749012e05743f987f70cba001c595897f11cd001e2cb80bd0cba165c42d854f01c21e1400340bd939a2b6c0bf87a281372e5c183864d110901365cb804d1ed2005c7948b6d0ffa382c07184350a7e38840058e4f116e099c48383b7048e001400f8ed91f7628a446e8b611fee2c0477680bd12aa294445488b5097a15c42738dd116ba3f3c19b809b077a057424087330e922adc42a875b08ca14dc2eb8716817b2e5c00283070c9a221204dcb970eba193c4c286e10a5d025e5cb86eb160223741358b61096e233c3bc810d0e92214461b89dd02ba153c3f7404d96da2e64127824d000a007c5cd8a29060e2c0443e839b064200dc0008499094a00fe44288af012900de127824d03321fd40af803f02b2209c31484bc803f0c1c1af88dd0472182c442401d8c7e2e5a00bcb01172e00145b68b99071200742d883af09262414126824f096e28a4183801f16ba005a00fcb9b05da141c16888490d361f5c4578001012a108a00ec5b7145223745cb8b61000a0c1c5b68b990afa0e24580887d003a2e6c00f8a550936126422e8b5d096200dc123819902be05f40ac846b0ae100de2398923096e212c14682870276013444087f502be025c5cd804d16da2d741768455000a2e5c183887d13d227bc04d8b0111ba12dc09d85870b1a0bb45148b9716c20c1c2be84630472214c44688a9116a15c44938337119e04344c5898d02961d243fb885b113e00dc0bc87a30e0a2ae426485130a3202f4234838481371f943bf8460812f214c0be8159115222d425e8571119e04344c389810e921fdc297889f0d961fba00fcb6d1732001400e8b9b172e0c1c51488dd16c22c0443e809906f616d425b8247049a093c00f858d173611541c48b9901d619bc19088bd08d20f9c40286490a321fd4343401f812e1dfc5748c47048612c40bc850b10961e3400f800112aa29442738b6d1732093c1268247172e11740cc87f502be22fc0ac88b50219025e51488dd172e2d841838b0110fa2d7425880970d3e1dc404a86030fca228c54a83e90219025e51488dd172e0c1c580887d02fa04d43f584e7116a12f42b8810d0dc2261c297404d88aa15f41c48097039e0f6c1e6401f90fa22143cf87ac803b2e5c1838aeb16ba005c52a873b050608e200bc8dd14521f245cb8b6116020dec2da84b7048e00e44288c37030e198432e875d1656260c369400596ca2db45ce8389000a16445cc8b9f048a16dc2cc400596ca2e7c5ce8b6d1732) (q (ReplayFast.packedGroup 6 0x7f4247404d96da2e64002803f017a037c76b8e4f17220a242e68dbd0dea351c0958e0b1c2a1a2c77087fd0d5a10d445b87bd03be1e6442f802101d61a8c5cb80e5035614fc430824d0d323fdc7e78b9716c21eac79f8f691dae3b843de825b1c42351c5c887471b7a0fdc5148b5d1f76009c47584f9131e1f4c6e88642804f3f8c7f280e906ce2ae40d84021800a2e445b68b990356068c12382890b9a2e5c45f80bd07e6193c126824f0d323fdc01f82ab0d0e393c3fe8dbd0dea351c09581df0d5a10d445b80df1dae1e647058e150d163b843de885f1392096c43283f7145200842c285790afa155c794861d1f76009c4fc8b97129a005c2ac8b490ce2013416a40279e7e3f3c01388eb1ed21ae41988475087e068428a8221065613040fa402181be2db45cc8005172206ac01f828907ee068c12385cd172e22fc05e83f30c9e093412786991fee27e418382ab0d0e393c3fe8dbd0dea351c09581df0d5a10d445b8ed70f32382c70a868b1dc21ef442f89c90a7e1d1c2e784b71f9e05541728fbb004238846a387d31ba2190a010c98f0be613e40108b010ab222b4114842280433cfc31a807b1ed21ae4046833101f223dc0d0867500420caa03dc11d05122e5c45f873901ae3cfc4758fe31fca2aec03d411d91663ca446f8f330239009e5808fe31fca0ef41f284e5126218942378027121904767a3811281af2e5c4a681290ab219c449440bd973e2db45cc811d01d600fc51488351e7e3da42868e4f0ffa00146de8b910dea351c09582890b9a077c3568435116e037c76b87991dda259c10581ab0e8e096c1fb8e0b0bfa38543458ee10fb218d445982b50f920d9c05e857d1e523ccc06b887309ae3f3c0668fef10e23fac7eb8fc31f7502f65b68005007e2e445cc82890b9a2e5c06f8ed71c9e1ff46de86f51a8e04ac3568435116e3bb44b3850d03be1e64105811d03560fdc7058e150d163b843ec8b0101d627e43518b6116ba28a425887c904b60d9c20a88351e7e17f41248f6901ce1d1c43080bd0b9e091c0cc8f29096e3f3c0838039008a3fdc4288c3702ca1974284889d15b214e43a7817d05ba189c2c0890b05ea07bc497892d0cf2171208ecb9f145200fc4fc8b6d000a2e445cc82890b9a2e5c0d581a30336037c76b8e4f0ffa36f437a8d4702561ab421a88b71dda259c3ec84151dc2382c12388bf07e614340ef8799041614fc710874704b60fdc2ff8b010c9e1f24330804506ce005c25b8f3f0c6a0dec2e78f291e663eec06b82650562208c08f8ff70a12047427e82b91ed221cc7e188990eca21c47f58fcf1fad047e1a882970bb208c44c787d31ba2190a08ecb91051206ac00a8269040607ec26083d4822717fc43988771f8618bc7eb8ff11221037e01f8b6d173200145c88289035627e408f811d14523fdc39880df12b60e6c1cf8249081e068410081cc81bf2db45cc800517220a240d5811f023a3fdc405803f0b9a037c08980e701ca2e7c18284c105a2005449d40df823e02f406f411f96da2e6418f8005024a039408f8b9e824b2db45cc8005172206ac0d18721173d047e182806e823b00fc5b6800517222e640d589f900920a242e68b97145204744ad83a107360e7c20782490a5e1efc5ae8b61034e091c58087c90e6a00e432784b10f3e31145cf839105f611ec33a86df04462a3c2bf411d823a02f42be8b9e823b3ca406f8113173e2db40028b91173206ac51487c9007e03ac41a8f3f1ed2393c3fe8dbd0dea351c09586ad0512173421a88b703be241c1db825b03f20d9c2638e0b1f76385434588f11f9e23aa08ac4bb11f1044e2c28b6d000a2e445cc81ab14520a242e68b97007e068c45f82471602193c3308b9f101e23e40bc865f0b89037e5b6800517222e640d58a29007e27e414485cd172e1bd443085cf048e12dc5808b610f92011401c86670cba20440d38851117e14e434a840f0d4605f431386ed05ea038438188ed125e19e424440bd945200fc4fc838916da00145c88b99051217345cb81ab10c2173c12384b716022d843e4804500720074333865d10221f140d388510a721a54207897912e205f45ae80950da62a440b6403f91ba00fc5cd8b6d000a2e6428d8b9e80973fdc48c403f96ca16dc01f8b6d1732012c07380e511022e7a04bc50111d5012e5b6800517222e6414480bd007e06ac34383f304fa0aac127855b012e2e7c5ce8389172213640258881109a00f425784b303d902f601f8b6d173216dc05e80e701ca22045cf40bd9e563bb42868b6d1c9e1ff40028dbd17221bd46a3812b17320fcc15186ad086a22dc15581a703561a1c51487c9160200fc144827d048e066c2ad8e0b0c9e23c404b8391077a3b5c0b38ee1173e3cac5b68e4f0ffa00146de8b910dea351c09581df0bf20edc5ce83bf0bfe0e245cc828903561d1c12d8493078e3fdc7e784451ed2041a01fc5b7007d012e12d8b9d07122e44296851504421db405e8675078e14ec2aa804b0c6e07ec1c0829e807f2d945b68b99007e001406f8b9e814705943e28641101100fe5b28b9f16da2e645ce80991e56393c3fe80051b7a2e4437a8d4702561ab414485cd086a22dc0ef827d033613a41db83bf049e00fc12682371dae140439c8f69048e2e5c0d588bf0c9e0fcc15586871f9e0e241bd8699055a3fdc7dd88eb1e7e) (ReplayFast.packedGroup 6 0x6965cc85b3007a15f41c7825f04aa222a0d1cb9b172202843098aeb07d9068631a82650d6e1c42046cf3f0119060e5c8823901a905fe0b388b282e3194c19f416d82ba1964197410b8bb6042a0b3c3bf0b7905561df85fe82a71bfc6a38d331c2a06045c940979e56025a0a6ca250d49052e0ac845f09cd04760398ab7023905166998d470122104a09ec10f0482117c44f411d922a01ca046cf330c6a3d1c04641138df223fa06dca291406047438783bd10da036c30a408d9f9e3eec5cf88b311be18bc046811281cb11b4072405f843e017a095cb9b11a62bac18b40d383560c6c03480fd01a504a625085dc823b1a3c7f18fe5023a2aec55e8073054104965cd88d10615047e27c88ea823b1c3c4128256822b06941578f29077e0a5a07fc5b101fd041e1f183f10ad503fe24986c281f3038c2f140eb9422196c37b81ae81cf07ec0cf898d0789039621d843881bf001c03940d78ba213aa05fc0f70cad02f645389ae809b34cc6a3804c813708542ec40919a661f8a046cf531eaa106c2f089d1109e092a03fc5291e6501f60ae86bf0cd21a44444834080f70b943d7815c809b1bfc10a40439dda121410a403f8dee268201ec0fb01fa127a013c8730caa106c3e785d88043119c1b240178432076403f853c800b00145b28ba0801b2d945d0400591ba2db45cc800517220a2400685b70b9900365cf803f00862e6c5b687fd000a36f45c886f51a8e04ac35685e31c9e3b5c1a38435116e1e645cb853f1c4200845cc828903561d1c12d8b65001a086c2638dd10c861f6c3458ee10f7a217c00b8f69004e2e5c5a480d6804f3cfc2db8b99093612647e784931fee2e4414481ab0e8e393c0138e0b0fa63eec4c784f911d63f8c25384ad0f8d005e5b687fd000a36f45c886f51a8e04ac35685e31c9e010c76b8347086a22dc3cc87471732008424d849908ba0fcc0068dd10c861f6c3458ee10f7a217c0d5828904b6086c26382ab009a2e5c45f8b651f9e124c7fb853f1c422e6c2d9839b119203e40138e0b048e0cc43cd87d30c9e3bb43ec842d131e3eec514850d1602105433287c9072217fc79a8749002e09442de8f3f017e099400d83331e5100365b68b99000a2e44010849b093211740d58289007a00342db81a0807b2e4433a803d1101010e5b68b99000a2e4414480430b6e1732024c94d006d010e5cf8b6d1c9e1ff40028dbd17221bd46a3812b0d5a10d445b8b970a7e077c7108b99035601240108a5505121d1c12d8493093612640fc88f90cea3fdc22e8e0b098e12b45b283f3117e38547dd8fe304021a2c6e884e90c861f4c4c78ee30f7a217c03d8f6900fa2e645c8845d07e60aac14481ab009219d428e81f9063e188401380910b4a010c206808c80fb20f45808a29082a16dc03e408d85fa0ba203ecfcf172e23bc47582471e7e193c2548b49115a227a03dcb9908ba16cc13d83ee809b15842af827c804316dc46e8b650041009e04d8b9880432e7c0108b9b16da2e640028b9105120c140138721063e09f4072806e804f2db40028b91173206ac0108b9b051217345cb8e4f1b7a1bd46a3812b1c16385434587fd0d5a10d445b8ed91dc21ef40ef879910be2d84024851d01fe096c0fc84c7060a00fc3a38eed1452013407580e701ca11743518f69058a0b844e4801516ba23040138ff700f600845b68b99000a2e6c182804d01ce0b1422e82e11c9e2e4414485cd1b7a1bd46a3812b1c16385434587fd0d5a10d445b8ed91dc21ef40ef879910be2e5c0d58b61160228a4075803f0d462d742588fbb0a3a039400a88c11fee096c01389c91ed2012433a822111f205e407f824700fa3bb45cd80491db216342ab8fcf08a20a4c1a6836310d20dfc384871680fb173c2c2865f0b8901ee41785b510c20aac79485791f9e21a428085ff020d013601f804d12b60e6c366404d96da2e640028b91035600845cd83050a3a01240d183f304d2093c4608ff71c9e1ff46de86f51a8e04ac14485cd03be1ab421a88b71db21e647058e150d163b843de885f04b607e42638eed1c421d1c33a8dd10c861f4c2fd84150bfe2e5c15588bf044203fc01f89c908a23eec03d8b970a7e388432187d3131e091c3278ed9173612dc2ab81551f9e0a4c03e83630cca134479a8f69009901ee2e7811508923f8c7e783b0809b16f402688b311be044a026cf47032a3cfa010cb65173e2db45cc8021007e27e44ad824901be3b5c5b68e4f0ffa00146de8b910dea351c09586ad17320a242e68435116e00841c48f291c16385434585011dc206ac12d81df0f320edc1cf839b1ed20e8401f8b970a7e38843a381a30342157401e86750436131c6e885ff0c861f4c4c785f31e6616f445982b5009a01ec7fb835110e63d1c79f852101ad01365b68b99000a2e440d5828900420e7c0d0803d0cea17345cb82bf0736088c0d1815f048e00fc4fc8b6116ba069c183895b145214bc39a864f16020564022866109621d2c39683970afe1b743af4021973e02f45b6800517320084072807b1fee037c76b8b6d1c9e1ff40028dbd17221bd46a3812b0d5a2e6414485cd086a22dc7058e150d1601342be8f290a020084075803f0d4606ac1fb81df0f323b843de885f172e096c5b08a2916ba009c3d58f3f1ed23f3c4758fba80f72e645c881ab0a121a642b781b302ea))) (q (q (ReplayFast.packedGroup 6 0x2e740e381551e563ccc0d782b51e7e1ca41a840a19fc63f941de84e3014500860108b6d173101a65ca8b9b01422e4442185df030500860d28b9d173e073c5c88b9b007a2fec126824f065a12540e58b95092613fc416857d0712280c5c9853300122374034877d0a0a039c5c98403080e089401041cf807a093c1268bfb09261a645c941c79e7e0efc04941a596ca2e820bfcd331a8e1bfc28f41459ba22e4c37f814482db1d1c2a6412996020cda01ec03d16ca2e8208fc70f08f2183c08cc47909da0ef41b38659043e112c360411789da05a2081cb9b0d1e1aa450188d3012d03b62458e2a81ab196437b86e2807b2db401e40d184961f4c0f0898f09d617cc7f78f3302fe237a03ccdbd096900f65b2803c80b7038440b403f8cb200fa01ec5b7007a2e7c24985b51736016c5c88b95173a1a34347405b8b6e2e6401e8079173e016c15280f309260b2c47e8b9280f32e7c01e84930b6e16d45c98b9517362e6401e81b90b6e016c2f78b9d0eae197c7948fbb16c22d745668ac71c9e34cc2f28e0b01c610d445b8b970a7e38845cf88d30926212c501871f01a21a447b486830d1a27841fc8dbd04b238543458fcf00f2035441d894d0ab22d24164842309960ea44d2853881ab3b5c2808ee11b7a1d1c2f280f9068e1e641db850917363cfc39b886110ee16143158169043e151c04988b311be3fbc4388feb1fae3f0c4398f471e66168c4c789030fa5016e5c98b9b007a16dc5cf88d301aa109c4c8805b172903565cd8b99173e00f424985b701aa049c16540d597262e6c2db8b99007a2e7c2498103037205bc2da8f291c9e3b5c69985e51c1603e41a380e302a6144445b8799076e2e5434587371dc21ef45cb853f173a0b646de8d470dfe388428f898f0be618d44308fbb04ca3f3c2bc858501aa3da445988df0c5e3da429f8b9b05b236f46a386ff1a663b5c14d80ec82071634093856681db3cfc2ec812880130aac00440d596c22d7456c8b95173a197c2848b9b140606e42db89e90c66045c43d877d018210dc3ac80ec807b00f45ca868f01a9025e5cd8613108621040b6403d973e00f404b85b71736040c5c98b990552097c3a080f307120d3a081ca0311962e745c9807d973206ac154888d08b6040a01ec5b7173e00f45cb807d0afa0ee203ec03d172e2e7c5cd868f1406025c4658b99173a1bcc081403d973e2e545cd868f0d52280c04b85b716922e4c02d857d071222c4120810f00fa15240d28b9b14061a3c5ca85b7012e2e7c5c9805b071215f44588b4910762d845ae8a2d11962e644f4803d039e097a03eca2d1736232c30480c10c4e2b14357807c80b71a3c50188cb173a040c4a6899500b5025e5cc85b7172a2e6c04b8a03173e04641c48c150ba60e7c1d08b9d0e6a21742f78757023e2e4a076cb9d0cbe0b0c076411f973217bc4258b9d0cbe0aa40d8845b093602ec26a83f9059e16844cf41199726393c76b8b95173e16dc2cc8591172e14fc69985e51c42002c1a38fcf0b1a2d845ae80971e7e3fdc5cc8b9b035605bc154888d0bde097c3a0845b1ed2212c14580f31c160d3c44080e3173a3ca443084350cbe1a341fc89e11f76161445b885b1b7a1c3c3cc817904b20edc70a868b0a0223ac20882350a2a07ca076cb9d0cbe2e6c46585a101da172408c83b5101a125c13c409797262e6c501868f038e3da409385b7173e16642c88b951f9e1e4c5b08b5d14521bfc6a38f3f0a1a3fdc7278b991a6617943a381ab03021ab421a88b71f7607d41df85b503de374476b8b970a7e34cc2f28e2100160d1c3568435116e1e6437f8d4701221bc43458ee10f7a082c04b8b9b05b2007c6de811e83eb3eec76b8591172e14fc69985e51c42002c1a3879917361bfc6a38b9d1e520b641db8dbd09161a2c77085010e6e1ef443b808d0b4637440f441ef877a19640f741c79726393c76b8b951736049c2db8b9f0b3216445cb853f1a661794710800b068e3f3c3478a030f262d845ae8a290dfe351c79f850d1fee2e640d581810d5a3eec21a88b70f32071c1df803d0eb2382c33f8153077a1a2c77087bd041617f409841c79c9e3b5c2c88b970a7e34cc2f28e2100160d1c6a386ff03021ab421a88b70f323cfc5cd8b9d1e520b6400f83b71b7a382c131848b08261a2c4c78ee10e6e17cc3de863504ca18ac2f0824b03c213ac7f788df05361ada098c6ff1a8e3cfc76b8b9b1a6637440a2898f0be618d4132862b0bc2092c0f084eb1fde237c0d786b71e660a6c0e38f2a81ab2e6c5018b911086184c0b88c611082225457580d50f221a0c0c18ad1026107c65cd8a03020a1a3c4b0818281cf2e6c44a80e70f01047e0f4811e83df3f8c38784a7095a111a0d8c1b1173104c65658131075a05720e7cb97034e16dc5ca8b9b03560aa43ac86710b761fec37787490e961bec03988a50f4a0cec3d38270839b110c14584f080b72e5c5a48b9d0cbe280c210883b173206ac35486710dd608cc29c86a705921d243ab86010b75007e32f8fe31fca03a41de870f1572204402d867d003e16720e3c2d91b790716527810e82c72e5c3da8b4102c61da20dfcb931a6617946e8872b1c1638520d1ce0b0a95063e5c888431736184c50181710cbe0eac0d141299f9e06dc7e187651fae21c47f58129031d06c643c82a904bd06be79f83bf037d) (ReplayFast.packedGroup 6 0x17e4105873716ca3cfc5cb853f1c422fec5ce8f2b077e3ccc0d78a030d1e0ad43c98b9f1f9e006c6e8809080af3cfc0038b95007a2e6402982451c9e382c0a9868b0fb22e5c29f8e211736015c16c8dbd02fe263c1188f351e8e3b5c7768d330bca038c21a88b712ce3b8431a86b70a1a03e41a385f904161cdc7dd8265173e28440dc86ff1a8e2d945fd8b6117262d743478747023e208c7e788df1fde21c47f58fd71f8601666e8811480af2e640dc8ed7000e3bb47278b95007a014c1228d330bca382c0718435116e259c0a9868b1dc21f6431a8b9b0a1a03e41a385f904161cdc5b28bfb173a3cac1df8f33035e0ad45cf8fbb120a3f3c46f862f096e3cfc0038b95007a2e6402982451c9e382c0a9868b0fb23ccc7a38b010dfe351c5cd88cb16ca2e5c29f8e2117f6143477682471dae34cc5018b930d1e28a43a38793008a007433e80d501c2040c08c8dd11b7a3fbc316828f056d01561fa8b9280a72d945d0405190a2215c1a4403597222e4c3a38dd10dfe351c6de8e4f1a66382c09140218cce0352003c0070042063c5ca400796da001a018c389049e066444082ff0c91001e0038b99007a09142fb4007800e00840ca8b99006a2e7c0038f691c9e2e4c69985e51ba21cac3568897116e00f42eb8ed71dc21ef42f183470f32217c7058bfb172e38840188ff70356008439b8fbb10ee3eec5ca8b651f9e3cfc5cd8b5d0a7e1d1c5088d3305b21a3c5b08dbd023e12e43e9898f0be613e447580c7011901365ca8b9b0c261a34575887d024a177a003c021000e00845cb80311f9e2e6401a8b9b173e234c01e8e4f172634cc2f28dd10e561ab444b88b70bae3b5c77087bd0bc60d1c3cc885f1c162fec7108ff703561cdc7dd804d172a00f45fd80f705521dbc5cd802116ba2e5c32f8a11048e1a3c5b0832f0d5600fc1fc80510db21bf436886fb09320e5c2f3858b0655013679f8b9b172a2d745b2853f17261d1c6e88a111dae051416c868f16c2263c6de811f0be601340d040518d72093444889170331001e5cb8b49172a197c5cd8a11007a091c338868f030e1aac06f800705a500d65ca8021172e00f45d08b25048e0bc2018cb930a662e640d5803d006a093c126832d00622e7a01acb65174100c6284877c80432db4010803d17322fec5b28ba080531f9c10d821f0c8200a4058402196da2e6401e84fb172a09145cb8031107601440108b91108607c2010c68f173600f45ca8b9d004213ec0188035173201447fb8f2b1c9e3b5c69985e51c1603e41a3824501c610d445b8799076e2e4c6e8872b0bae14045cf8b65172e2d247e78f6902aa3eec43b874703560aa4770853f1c42091c33886a9030e0284081862b1b7a178425c80d080a300c45cc84fb173a00f41228b97173e2d245c98b95006a0aa407b876f0d7220ec5cd88d3140601ac12386710d1e1aa401f818702ba22943f881991602057c3b9836d084500d601a8b9909f600c45cd8b9115d62e544218613007a09145cb8671048e040c1a181211692172a01acb651c9e2e5401e8b9909f6091469985e51c16038c21a88b71dae3cac5c98dd10e56175c2808b9d1dc22e5c29f8e21028a263c2f98f3302ce00c433886ff1a8e03e41a38799076e05540108ff7048e2e6c01a8f69140620ec4598b6116ba041415a896116920d44085829b1b7a184c4218aeb0256040c11c81db0e66172c084879c806b2e6401e84fb173a2e4c0d58b651c9e2e541228d330bca382c0718435116e3b5c7958dd10e56175c2808ee1172e14fc7108145131e17cc7998167006219c437f8d4701f20d1c3cc83b702aa093412780211fee091c5cd868f0d522e7c5a48fbb04ca01447e7818702060da46de829b0bb60ac446f862f0bc2092c3f881e1006a035a028cb9d0fe22242018ce4f172a00f45cc84fb048a34cc2f28e0b01c610d445b8ed71e562e4c6e8872b0bae140477080f9068e1e641db8b970a7e3884126824f00423fdc5ce8b9b1e7e0efc04b82a91406234c5b2803116ca00845cd8b9d173200f427d8097077e393c5ca82451a66179470580e3086a22dc76b8f2b1726374439585d70a023cfc07c83470f320edc7708b970a7e38847fb87471f9e01647b480a30b46263c3e984b91b7a3eec4758fe31fca2af40814031972236ec3098843112a210425c817103f601a40008b9f1f7621e43fa819d1f9e00c47b480a311d6168c7f18fe5131e138c41b4031972600f412787f5049a21e40cc806b055209140108b9d0d72054401a80f508860144029805500ae064c14c8527052a023c038848d043200c40c6405997322e4c0d582a90bea11f40358389049a093c35c80f702a2039408884430426022c2bb8587080e10041fe82fd05fe190401a821902b6017402c830c812f00847fb8b991e56393c76b8d330bca00f427d8e0b01f20d1c5ca824501c610d445b8799076e2e4c6e8872b0bae14047708b970a7e38840a2898f0be62d940518f69173a071c0aa8f33035e0ad479f8f470dfe351c1df8b9b1406234c34786a9012e2e645c981ab172a2e6c34786a900422d947958e4f1dae34cc2f2803d09f6382c07c8347048a038c21a88b70f320edc5ce8dd10e56175c28081551dc21ef45cb853f1c4209341278ff7173e1fc47e78891006a0d9c0988fba812f2e446dd809706a21d4404d82968147)) (q (ReplayFast.packedGroup 6 0x5dc22341199e522e744398707004f3bb4013411193fa0fe423c884b0fb9040e76c810281c3242448780d1049607840708fcf0e8503ae043862b1e8e03442f580ea821305f436640f1908613ba050c0870212059c078404f918e013c051409b8136013c050410b805e2382084c3bf118904160b5878e81e321dc31580f08207259c30e809304ca18ac068824b03c2035c46f82b11e8e2db40438e4f031103e676c830281eb18ac04980f181a203ae459824b11be039e06b81e080db01b40918ee303c503962f2872b172503867f8893481bf3fbc2d440d79fde24d206acee30f7903467fb85e0818f150c2f640bf876e17b205ec20b0bf902d62a185fc8163150c2ff40ab89161442054c7db0a21028e1e9850281430f4c79a409b911e3cd204cc1191721025e2ea8042811f04d40a5408d869e2e82045c5b3017d01e63508b9480e3104c5c9400f801e09ea01cc039173501a604c8ba080bf099c483405d916e17a44834059973e052428e871302ad01565cf82ed0afa147438981490581014e2768828809b017c5c9403f926622e201ec5df006d00e6193863c806f181c344402f83022e4a014c0f30b3d00764218613140605c200dcb971c4214fc137400796da001c5ca803d1732014c1228b9b11962e5c01480ab0036091c5a48b01003900a65cd8029172200dc5cc803d00a609145cb801b169200ba01bc2e5025500be014801b007a2e640298245172e2e5441d806912c2006c01e8b9900a609145cb866b01522e6c0148b9115d62e5442186131406288c41d8069027e02f2014cb9b000e00a417288cb04a6006a014c029173200f4029824500362e5c4a68036805302d426e801b172a2e7c0038d33007a014c5ce8f2b007e3fdc5b2802f173e2d9401f8ff7000e393c5ca803d1732014c1228f2b173a2e6c4658b93037e1d1c34587d91e6600e401e82471732014c1228b95172e204400d866b173a15f45a485cb0cb2013442585c301e203dc5c981ab031616fc0d38b9b1406288c41d83ab02b2000445381990af611dc03281d7005210a441440399736001c2868eed1c9e3b5c69985e5173200f40298e0b01f20d1c2fc8b95048a038c21a88b712ce082c19a81551f76059c1328dd1016a137400d80a906d22e5c29f8e2117f6351c0a2898f0462176c1588351020601e414b402f9ed2393c5cc82450bca382c0718435116e0cd47dd8b9b119614347768ed701f20d1c2fc896704162e5c29f8e2117f6091c5c98dd10e8e1cac2eb87d91e662c0412987b1005e00e446684f6807f2e6c5cc803d00a62e541228b9d0036232c126824f17f6091c01f81b90a12124c1228b970cd620440b28247168616fc2e581a71726062c5118a4f04c222b40bd821f042d00fe02a8b9b1406006c01e8b9900a609145cb866b000e232c5ca80d509be1a3c5b089bf133a2b3401f877704d501560dc850909262e742be8b970cd620440b2838f039a18e45a483cf144613f42df85cb010a069c5c9818b0a5622b410b821d0c820d2c17583cb135a1cfa026cb9901ee015201cc16711660554132810b06a1006e5cc803d00a62e541228b97048e006c5c888430072211c32980b301562e6c5c8861315d61dd45808a51062100e600d8b91172a040a00dcb9300b200e47fb800717362d942868eed1c9e3b5c69985e5173200f40298e0b01f20d1c2fc8b95048a038c21a88b712ce082c5cb853f1c422fec7dd801b1ed201346de819b1dc21f6439b863510ee22cc1a881b70462015c4c7401b80ba00f40298b99003603dc1fa8b9517f60aa43b78247048a2e5c02c865f1736221c3ab82bb0e6a05641c5405d972a00f45cc805317f6006c15480f70ede01640038b0117362844514868f0cc6207a02ccb93000e2e6401e805317f62d947278b95048a34cc2f28e0b01c610d445b8f2b066a2e6c01c8ff70a1a3bb476b80f9068e17e44b3820b00ba2e64003803d00a609147278b9500b21f640df868a80b32d945ce8b99172a001c01e805317f6091401c8ff71736006c15480f70ede016405580b3077a3f3c79f8e4f1a66179470580e3086a22dc7958335077e024c2868eed1dae03e41a385f912ce082c2fe8f33035e0ad431585e1049607842758fef11be3eea02ecf6901461f642eb8dd10e5501660038b01172a2e6c514868f007e207a01cc03d172a001c5cc8053048a2e5c00d8039173e14242498b9b16ba197c0dc88cb024e1a3c5148b0116c212c402c884b00ba03dc1fa8b9280bb1a3c5cd8a031196014c5cc8b95007a0f245698ac715b203040be83010e5a05e4075827880b300f45cc8053048a2fec0038b95048e2e6c2e4803f0986011201ccb01173a00f45cc80531736006c50188cb16ca2fec3478a29007212dc4828b9e80732e6c5ca879300a60e2401e8b99048a2e5c5fd8007048e011401c866701aa19fc0d386e71726102c3b7830f025e04cc1ff4057972637440b6401b800e2e6c5b28f3f0a1a3bb47278ed71a6617945cc803d00a6382c07c83470bf22e5412280e3086a22dc4b3820b172e14fc7108bfb1a8e054c37f868b1dc21f6439b863500ae3fdc00d82d91b7a3eec0bf8265131e08c479a86b71e8e0d445c9874700b1006e02b8ff7000e3b5c7768e4f172a00f45cc8053048a34cc2f28e0b01c610d445b896702a61a2c77087d90c6a2e6c28680f9068e) (ReplayFast.packedGroup 6 0xaa440e874100d605242f785f51ed201bc10980351f9e212c0ba81011c42135431d805706ce263c06a861d118a21dc31580d10496078406b88df1166024c79f8194809700245cf8b651742295443085750af216145c98b99172206ac0b78007003e2e745288a530bbe004428e89fd060e04d445d804b129a06543c48ad1063617042c686270182187c1a9404b9e52001c00f83771a8e2e7432f8b65001229545288a530bbe2e7c008853f1a662e4c5c887471b7a393c37f8b991c163744183813502be00d4710806d010e12e407285e50d5a02a445b803b0e5e048c06a861d0bc6099c2748fbb035627f479f80bf1e8e1814132804b00123eec7948007003e0ddc7278dd11a6636f425c80e50bca1ab45c98b910e8e02a445b8a5516ca2e7c5cc8e0b00761cbc6a386ff0246035430e85e304ce13a405f8b9d0cbe004429f8307026a057c01a8e2100da021c7a3860504ca2e840d589fd07360c647e780e70bb20a6c76c83ab0eae1d64140889102ea06cc0fe81f680973da4459812510e6009c297404794a6197c0af817d026a0dba01ac8631741007e69985e51ba2039435685e31b7a12e45c98b910e8e02a472788b700be3bb45ce8b65001229545cf80110a7e2e847948b991c1600ec39788f10d66007c12382451c42015c4c7807f0e3202c401a88dd14a2294c2ef8c6d13fa197c1838a29026a189c04a82f511462a5454980cf0dd6043437285ca806b14fc7dd8b9f1a66351c37f8307008604d42ed80af0c0a3cfc13285d91f9e039a00fce4f1ba234cc6de84b901ca17943568b9317221d1c05488b71e52002452a8b65173e2e64705803b0e5e23c446e85e300be2e7432f8a5114a6177c00880070a3a3eec5d081ab13fa21842c2801f103a01f42f78f691e7e3f3c42585f1017e135442d84ed10ee05e43db863b0436131c1b380f4803f34cc25c80e50bca1ab43a380a9116e3bb435988f10bc6017c29f8fbb173e29545d08d470dfe0c1c091813500fe1c640af80af1f9e02c479f8f470c0a099407385d90086218c710401197222e845c98b9903562e5c122891b03522e8412283a313fa237430c8011058d00260048f6916ca2e846e88d331b7a12e407285e50d5a2e4c5c887470152178c72788b704ce2e640d58b9d13fa197c79480070dfe1a3c0ca8f3f006a256c5cf8077172e388429f8075128613a401384cd003e382c02b898f01aa011c1bb80b30c3a05240498d47116601b415a80871e8e21cc0924047832a3cfc7b488f100fe024c7a388b310e60ad4092401f9c16007a013cb91000e14747aa812112de011c10f8168803f2e74794865f172627f45cc8b910356393c6e88d331b7a12e407285e50d5a1d1c05488b716ca00247b4868f032a3cfc5d0803512b62e7c03b8b970a7e388403a894300ae263c00385e304ce13a42cc802706ee035430e8fbb1f9e12dc5b086ff160228a45ae801f055205242f7874104ee04c4425806f11461ffc0d9811d01b9007e69984b901ca179435680a90bc622dc133853f00ea250c27480bf10ee2e846a3811300da007c0754027973a06547e78b611e7e1a3c7b48b9113fa3ca400388f100fe02fc7a38b5d0c0a22cc15a8fbb004e237c76c862f023e012a03bcba10c2e264a01ac009173a1a3c4fe852e801327a40038b9317322e4401a80d316ca2e8400480b3173d00265c98b9116ca00d45b08b9903562e740b78b9f001216145978b2b0d1e001c18d8ba1073617042c388610b1a126c24c88910eb20d5c1fc8105087900265c98b65006a2e4403b8b97173e2e744fe87830f120054003851d173206ac0b7831b174227f432f88dd001217042c38089174204b45cc81ab103a28a43478113000e147406989fd0eb204cc07d88f511e62204037822f00f605d41f084ce81130cbc27688f5097e02241a94133973206ac0b7800701a60c6c5d0884b0eb20a0407d843308560aac440835504fe0dcc1b88806816302c429180c680ef1a3c0038b9901a60c6c5d081ab173a27f432f86171236173403b80fb086610ac14585f109da2e7c28e81e50c8a16241ac403593d228a45b28b9d02662e5c01a889b00922d243388625021e1c8a01ace4f1ba234cc6de84b901ca17943568b9317221d1c05488b71e522d940998b970a7e388403a894311e22e845ce8b6116ba2c0451488dd09621bfc2f1805f1732197c0038f3f017e00d4123824f1c16015c4c7807f1e8e17ac5cf8fbb0a3a09947e780e70bb2010c6a382a901ee06b43b78199110204fa01acf3f173e393c6e88d331b7a12e407285e50d5a2e4c5c88747015222dc7948b6502662e5c29f8e2100ea250c4788b990356207401a807f1e8e17ac514868f0226351c2f1805f017e2e845ce839b16c22d7437f8eed0b32007c7058fcf012e176435882b50c56034412581e101ae237c7dd413f85c2242a073c6b111be038431780e7052d04ce5cc86f3173d023e52782f90f821f0c22f8951167e22b458080af145a150404782cd038a0572098c06f0d0a06ca013cf2900fe3d1c2f588b3004e0492097c87d13fa177c01b888482573eec158882301a2092c0f0875501ad049e4598087024d04664fe8693062a1312059c24d049e01ba013c1190166009a073cf531eaa106c06889d104961c2c07341279e8e21cc092407f9dda01fa092cfbb01c104862a384c70df2)))) (q (q (ReplayFast.packedGroup 6 0x1ad44a185e50d5a068c45b8eed0d66015c4c78719009e071c1df8f3f03be13a405a8007035600c47b488b3056a2d845ae8fcf0d1e27f47dd801911be3b64487811f00dd01c6795807f1e8e21cc092405181660232018cb99055216cc07b8525111a1d041268320801f003c0068009173e01dc0188389007720ec3268135107621f445d8a25001a2d243478007160222b43268113021e0cdc2d588450282219c050815c8073382c01d40319f76003c0068009173e15f437f8d471a66179401786ad1b7a02ac2f18e4f116e099c5c880770ce228945b0868f0a7e2e640038b6516de31845ae85691f9e38845c98dd103561d1c33b807109d2035401c805106ee00c403e8fe31fca03a43878ab90dde23544fb807a80a3289441d8b490d1e02bc38480a3115a04d43bc814d00a2008203dc0c5013100c62d9803080e336f437f8d471c9e34cc7058122801f003c5b28ba080db08f423c400f96de003a01bcb910d1e3f8c7f280e915762af455c84e100e60fe4088811b0565003e0048389077e3cfc69985e51a8e1bfc01786ad0bc601dc29f8e4f1732001c0078377173e15f403680911b76098c05588b704ce2d942b480311c423da4076894309d200dc4588fbb0166382c0af8071026a263c183801d01aa3cac76c80bd0c3a220c43b81c7024d00de04b84b7012236ec72780770a7e2e640048b9f0afa2d942b48007001e00c4036887d06ee00dc7b486ff1a8e34cc2f2802f0d5a02ac2f188b704ce15f42b48e2101da250c27483bf1e7e3cac2668fbb10ee3f3c03d898f1c16147a03dc64d00f5025e37f8d471a66179401786ad012236ec05585e31c9e22dc13380770a7e2e640048b9f0afa2d942b48e2101da250c2748007001e00c47b48fcf04c601b443e837707120efc79f85991c1602cc038815f131e035405e8fbb012d02465c987471a66351c37f802f0bca1ab46e880910152178c72788b704ce01dc29f8b9900122e7c2be8b650ad2388403a894309d2001c007803100da21f41bb8fbb1ed22e642be85691c423f3c1df8f3f0dfe351c7278d3311ba19340848f2b099a21dc7058071131e01ea01bc87d10861a3c4fe8037060e04bc1fc817d117627c427386cf0dae0e54039407b81aa01ea04bc87700f73eec7b483bf1e7e2d8434788dd1452044c5ae81091e5618740e388b3024a237c439862f1e8e0344043805b1106078476c80db01ad01b637f8d471a66179401786ad1b7a02ac2f18e4f116e099c5c88b930e8e374433b84e9173206ac0078b9f1f9e00242be800706ee0efc79f80770a7e2d942b480311c423da40f480d5017a3eec43b8039118e071c459812511be21cc3178f4701a2021c02d8f2b03c2035c01fc9fd16c21a3c514811316ba1c3c04c403997222e4c3a38dd11b7a1bfc6a38e4f1a66382c036403186361e1c07d80fd0062127a007c009173e2e640078b650afa15a401c8b911dda3da469985e51a8e1bfc01786ad0bc6068c72788b700be38846dd8e4f1a6617946a386ff005e1ab40d188b700ee14fc07689430d661a3c51481131c162d740bf898f007d00e60048077173e2e645c9800f16ca15f42b480391c4234cc2f28d470dfe00bc35685e30346393c45b805f1ed21a3c51481131dda14fc6e88b5d0122042c4a186b3007e263c7058144807f3eec0048fcf077e3cfc5b0868f0e32013c05a887700323b6428682d901b601ea01ccb9f173200242be8b650ad238847058038801f1a3c03b8a2911ba2c045c9809700121a3c03b8a2911ba2c045c98b9916ca2e7c3798e0b1c42003c4ed89e9017200e4421864d110a19fc01f40979722210c3268b9f012e276c4f4867f017200fc442409796ca2e64004857d000e0bb4326884311ba2c041c4807716c21a3c25b8c45025a0e941bd824d049e126444087f506422d744f48891017222144548571066e186c09b811d0ada13b422b403f826a22a41ce889e807300247278d330bca351c37f802f0d5a068c45b8eed00ee14fc35a89430d6605144c78719009e071c7dd83bf1e7e178c02f80b504ca37445c98747173206ac3478a29022636f404b809b1e8e06bc0958125077a0d9c14b86f7043e17640888f2a801f06ac0038441096e04b41bd824d049e126444083211122010401c800f007e2492051c8ad160202bc5a4813502790286003823b0042102c38a40199f760efc79f80a3038e22cc46f81250c5e21cc0688f470496026c0f086650032035a044c68f0daa20aa03ec8c71ed2065403dcf2b014101de03d8b9700122d9403b407b96ca2e8203bcb990b220e241228b9f16de1662037c0d101ae078402dcb6f0495012e043807f1e0602dc10340478726247a01ac499073e0c6200fcba101e603bc44088610b0a0b0c42d805b0b2d00463478398801300445ce800910861a3c4fe867f0cbe21b437d86fd006e03c45ae801f173a1a3c4fe8b9f16ca2e6412285910de62dbc2cc85d30a5d007e5cb887d060e2d840be812f026a22ec273815d023a1ccc3a486810f4219e442d401196ca2e82004cb6f17322e740048b6514aa2e7c008801f008e2e8400380b31ba234cc6de84b901ca17943568b9317221d1c05485e31c9e22dc133800914aa2d945cf8b991c1600ec39784e9000e007c1bb8b9d0cbe294452985df002214fc28e8fbb174206ac4fe8f2902de21842bc85750096) (q (ReplayFast.packedGroup 6 0x16bc4ad86cc802f2e4400382e1033201041238b9d0002124c28781c30b6210c43b1895b040a173c0dd84c104da07b2004cb9d059e2e7400484fc802b005432f89fd108604640b88139028613b40338828802b04d42b8812e80271bac0ae86590b85003e4fe8955007a05f2005ca51025d002643f843080032e545b68b010d1e002c00680770026294447280151722003c5c98001173203cc0048b4912c222ac4018aa10282210c0038a970e92005c0e08033173e15f451280730cf6102c1e04001801a00241c4800b001a004c0008b990332001c004800f00ee02744b088e5115629444018b491542050454b8749002a2e44421801701162dbc5b280a5173e15f4239801d0d1e0f7451288670e29005e5cf800d1136094c065815d0092008200ac07700162d240098a5111562a5c3a4818b154225844728803028200040068009173e15f400382ed001e2e645c982a9035614740d9829107ea2dbc3a0802d02ae226c129806501960f640254013801600340048077107600545c888850026295400b8389000e00345cc800902be2e7c2be80b30d91005e0058077107600545c88885015d004e03b800b107600545c8887d117622140af800d00122e7c2be8b93001e2e6400981bd05820062009c00b001a2e64004800f00ee00545c8884310762214303887d1176177c11c81910b8e005c4a98b6f16ca057c0978b93055200c41c48b9f00260092018cb99049e03bc13b40258efe2e445cf857d000e0bb45a484d3110200e41848083048622bc0128179154218dc2d68abb01b20322009c013049a023200bcb6116ba2d241298a23115a043c3118aa1028e057432c80d90d8a275438687ba802b00245cf8007001e2e645c982a9008e293c00a8b6f006100560048007173e0bb4005800d0afa011c52a814f149e2e6428e871300ee20ec09a815f058215ac040824302f2294c45d8b930356114c00782a91692226c12988ad0c4618a4061872516de2d745b08ac10d921d0411381e7048e01340c5821903aa2e4c00381d90432021400a81c9002e11342a280a7013d013612e873c808f00240038b9f05da002c006857d0a3a003c03b883b008e2d944568b9300d6001c5cc805502922e7c176857d0a3a1c4c0d5845305522d2454b818b03b2086429a8b6f0e8200b4269888100720c24241808104860d7447b81d3089a0b7a025cb9f009a08643a281d10579011e5c98b9903562e7c1548b4911ba288c456810f08ca094c16684230252062c0af8147009a05745b781650e821d14269403991020c241608892806b3bb438c804e80632e841c48b9902921d04028401d8d1e27f41fc817d0db627c200cc8430d1e0d8430386d500d9002e5cf800b0032210c347800f00ee00245cc800716ca2e4c3268ba100d60e2401a857d16de007409a88b102c202e4329824d01661fd44ea830900a61af200ece4f1a661794003800f001600245cf82ed00322d945d08b9900ee2e4c15480350afa2dbc42188dd0c9a21f40458109004200b46dd82590d5a15a444b88b703be3eec7108f2b1ed23f3c58083bf1e7e14fc00e80ad11460ef419b8147121a022476c8799099a21dc31580d100b6078406b88df1166071c28089431c161ad200ec007001e002c0048b9f05da00645b28ba1173201dc5c982a9006a15f45b7884311ba193443e808b021200840168dbb1a66374425c8e4f0bca09643568569112e22dc0ef8fbb1c423cac7b48b0106ee0efc79f853f090200e44a184e9099a21dc0188ed915d6280c00e8613074e221445483ac80633cac1df8f3f0a02071c459812510e63d1c0438883131e382c3e9402d97321d0402c400b8032210c03b8b6100120efc79f800f0a7e393c5cc8d330bca2c0446e8a2916ca19345d08b9f0afa3f3c6e880e50d5a178c0058dbb09722dbc5ae8569034612c471088b700be011c7958021099a00c400483bf1e7e34cc2f280770032374407286ad0bc62d945d0838916de068c72788b700be003c0238f2b099a210c5cf80211f762e642be85691c42002c6dd84b91f9e001c1768eed0a7e11043f387cb13b600b40c2819f10621c2c03a8781020500c67b4804b110a22a425e88b5124e02241de8ed9006204d40a3833680971a3c05c87b30cda194c4ea82fb0db221b2023cb0110861a3c183812f07f21b5425e402187121a3c00380210cfe102c31b871480633cac77683bf1e7e120403a894311e21d4c0e388b3056a18ac068805b03c2035c06688731e8e012c70587d2801734cc6e880e500122e7c5b28ba11726003c00585d716de011c2da849b0361002e0038009001e006403b8b9316ca2e845cc81ab00623da41df8f3f11ba193443e81091e5634cc2f2853f173e15f45b785691c42002c70580e3086a393c45b805f099a1a3c5b08b5d1f7621dc7e78eed11e2071c45988df01c2243c43980d11e8e016c0f080d71fc63f9438784e5157a20ac3f080f88033003c0048b99000e2e445cf8b6516de2e841c48b9305521d0400c814900a100667278b6f001234cc2f28dbd04b21ab45b28ba1034622dc5cc8b9f0afa15a40ef80770a7e38840078b911726382c35a894309d2001c0d580311ed20efc79f8eed0d66015c4c78719016a013c0e388b3056a01c40048e4f00ee14fc5cc8b6517422dbc5cf857d0ad238846998dbd04b2003c5c88b931c16) (ReplayFast.packedGroup 5 0x2e640048b9f000216c446e81c3160228a43478b9d00322e744fe80010926001c2c883a3059e20cc3c4878a80332e5c183868f10860fe40058b5d10fa2d84097800f09ce22a408e8336802f2e642d881c3172e0cf41518591017603cc0188386801300045c98b9516da2e642d880071722143c00485870b1a30545cf8493002e15f4176801905521d0400d82d103b9006e0008b99000e2e44014845305da15f4249850f038616c43be878b003a08740b78285033211c432582db0056056a00cc0071732000460a801906520c8c0cc801a8033001c00080ff14521a3c60a8591172e124c2be871b1722114c17685b10386143c58088dd0b1a161c25b878b12ea2b4c5cb81130002001c09d83e1021a01cc0ae81a70dda05943e281eb0c8223dc2268672802f00045ca8b9316da2e642d881c3000e2e442878b9f01fe393c69985e51c16038c6de82590bd2152c45b80090b222e5c29f8e210d6a250c2748fcf1e7e2e7479489fd0cbe23c405f8017055200a43a08023064a0c8c1688f69033205d40b9868f0bde18ec263884b012613544598fbb06ce0ad446f862b00ae2d944c780df00fe00641254023972200045cc85b105521d0400380290cbe27f4249850f03861df43c58b6505c206640da868f0bde21840ff85f10b0a045a00bcf3f172a2e4c5b68e4f1c1600242c88b971c42001c0008b99173e03fc5ce865f13fa16c446e81c30d1e005c19285a710ea009c7e7853f1a6636f412c86b512863ca40bf898f00fe1794071854b116e23c47a386050bd213a405f8f6911660ad443980cd0c5e1bfc6a38b9d17221d1c01f80df049637440f08043125617641158fea802f001c5c98001172a2db45cc8b9f01fe00242c88b970d1e28a40898b9d060e16c40e184931602237425b878b03f60b8400b82470332057c09a813b0dd6043461b853902b205f42b840179e7e2e545c98b6d1c9e34cc2f28e0b01c636f412c85e90a9622dc0048591172e14fc71086b5128613a4794800700022e645cf80ff11e202fc0bf898f00fe3d1c30285b103862e442878493173a27f4347878b1f7609945b08b651a8e3bb47e7858d0b0e1d1c0b788610af2130401b88690c7618ac6e88016803b000429580070b061f3200dc57d0002124c36440199e8e078443987611255005e71086ff0cbe3cfc699801b0bb21ac446f80df049607844958feb0e860a5c08a85470d563b62004c001000e2db45cc85b1173e124c0048329064606642178b9d13fa21fc2d3400980022e545c98b6d17322e7c249800916ca0dea004c001000e2e4428781c30efa16c424988dd173a27f432f8b650046002400b85850b9e))) (q (q (ReplayFast.packedGroup 4 0x8ec05c80a28007000c5b28ba0800700040038b9517262db45cc85b1038600244218b9f0926141c46e8b0100160aa4018800f048e09141268b9705a2004c0cb857d05da1e2c5b2837b096e25d4030801500061a3a00acad30021003e5c98b6d1732002c00085b1173e002438f8015001e000424983890afa1b22007c0010b621a3c5ca8843173a27f432f84d507f221f45b2800f003d00560008b9316da002c5b28016802709145cb8b9510fa091c00085b10926001c5808843173a27f432f878b00f2003c0fd82e10b3606640af801480232e5425183e10025000e2be8389000e000c306856505ee067c4108714801700045ca8b9316da2e642d88b9f0926001c07f85071602237477680091086393c69985e51c16038c79f8d470dfe1a3c514802f0a96017445b8019048e0914127824d0bae2e5c71082d10d6614fc0898fcf028a263c38c8035018e006c5ca887d108627f432f8079060e04bc00780110016139a00dcb9d1e5600841df81c700fe0ef47a381af056a18ac7dd88df16ca0dec06f84b7049601140f0823f12563da42ca4019800e2e4c0008b9516da2e645cf80ff14521a3c2d884930a0e2c0400488430032065c1c486970afa15cc2da8975172e1c6c25b81630d76044c23f802102ba228c251809505dd00665ca8b9316da) (ReplayFast.packedGroup 3 0xbb42be800b172a000c1c48069020e007434d8285043a00a4020803b0ce9005600084930b69004e0008b9f00121a5c5cb400f800622b418980c30fa9002e000800b0b620032005c00d0002002c0e18b92801700045cf80030012001c00588e9064a20fc347400b8002001c17688da80132e545c9800b00022e4c0e180070b6200240318b9e801700040058533000e0c740018b9d174225445928b3f038606543ca872716ce16e45cb82470e3a03f407d893b173d002e0018ba1011e2e72004c003173a2534003800113fa169c2d88b9303862e540ca8b9f16da124c3c580090f122e5c363824508661c72004c003145a)) (q (ReplayFast.packedGroup 2 0x124c46e8013001215f4290800f000e00045cf800900160ca41918b6503320052005cb9f1726004c0048b65002a093c126800a801f2e5400380011722065c4218003144622b458082cd10762d9400a824700222b0c00781348023000424980070a0e00444ba400b8002001c28381c30efa14c400484530926) (ReplayFast.packedGroup 1 0x172a000c0008b6d1731000e0028b928003000400185b10019000e0068001173e001c00180ff1725000e0018001173e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008900800800000004000a000000000000040008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008900800800000004000a000000000000040008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008900800800000004000a000000000000040008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 102, 157, 159, 174, 207, 219, 228, 231, 235, 251] 0x80008900800800000004000a000000000000040008000000010000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

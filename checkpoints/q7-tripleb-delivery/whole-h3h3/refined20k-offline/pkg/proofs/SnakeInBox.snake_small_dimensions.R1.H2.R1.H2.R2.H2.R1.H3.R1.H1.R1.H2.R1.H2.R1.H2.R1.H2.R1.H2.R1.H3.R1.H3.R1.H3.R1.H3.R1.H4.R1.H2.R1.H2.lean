import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c66891)) (.fork (leaf 0x1c61ac33863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xee19c1b827)) (.fork (leaf 0x1b627c4d88b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d432855) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xcdd94242)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23646a899)) (.fork (leaf 0xda1ac3282d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba36c6a8d3)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023e4748d9)) (.fork (leaf 0x19a2b44688b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xd219c32849) (leaf 0x10de14266))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e638c69873)) (.fork (leaf 0x102a03) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xea15429815) (leaf 0xdc5b124a)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61d439853) (leaf 0x128649276))) (.fork (.fork (leaf 0xba13425845) (leaf 0x11d88a)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11620c05803)) (.fork (leaf 0x16e2644b893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xf45e1258)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b635469893)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xee19c2b847)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de33c5786f)) (.fork (leaf 0xee1cc33837) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd55a3246)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1de1bc35867) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb5d64234)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7)) (.fork (leaf 0x340580a012223846010) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xecdd2254)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf61bc3584b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x17e2dc578a7)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x18628c41803) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe0dba372)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13065927a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xc658523e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xba1540e815)) (.fork (leaf 0x1b22844c889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xfbdf03de)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e234467851)) (.fork (leaf 0x1ca1b432825) (leaf 0x131832))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2744d81d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ea1d432835) (leaf 0x140850))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd1d9c244)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f63746d8cb)) (.fork (leaf 0xda1942682d) (leaf 0x138840))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb1d5c2b6)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x10ea1b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1298a2)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be3646b897)) (.fork (leaf 0x1d21e434867) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee35c5b897)) (leaf 0x3403805089e13826048020))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021fc3d83f) (leaf 0x146685286))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xdedb624c)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61ec39853) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xc2d7e23c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e27c4b817) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xf85e925a)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 80 [79, 78, 76, 72, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1b235c2c857)) (.fork (leaf 0x14227c4d897) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1021e434859) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd8daa248)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021c437831) (leaf 0x124e42274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb9d6c236)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7506a)) (.fork (leaf 0x1aa25449815) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf05d9256)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x115623444))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc5d8b3)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13623445883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe3dc024e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ca38c62865)) (.fork (leaf 0xfa1d439865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc9d8c240)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762744d88b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c64851)) (.fork (leaf 0xe61ac31823) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1622b41882d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23a472869)) (.fork (leaf 0xfa1d432835) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x122814)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x10e1d9)) (.fork (leaf 0xda1ac2682d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc6d8d3)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e27c4888f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe75c738c)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21a433829) (leaf 0x134838))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ba3544e895)) (.fork (leaf 0x14227c4c821) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021f43d83d) (leaf 0x145683286))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdd5b324a)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61dc39833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc0d7a2f2)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x12222408809)) (.fork (leaf 0x16e27c4b893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12d82a)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0xd219c23827) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee3d479873)) (.fork (leaf 0xee19c2b837) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x124818)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde19c2782f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x6704e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee5d53a8)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x114621440))) (.fork (.fork (leaf 0xca12422843) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15226444809) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x2023846c8d1)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc7d8830e)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xbe15c0f817)) (.fork (leaf 0x17627c4e89b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12f82e)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x105e04406))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xda19426845)) (.fork (leaf 0x17a2844e81d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3945686d)) (.fork (leaf 0xf21dc33857) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe214426849) (leaf 0x123816)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xe21bc3384f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11a804)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14224447889) (leaf 0x149862))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xeadce252)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c4b857)) (.fork (leaf 0xf61bc3686b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1be36c4f89b)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14622c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be36c6785f)) (.fork (leaf 0x1e61cc31833) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xc4581300)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722644b889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xfadee25c)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b235462895)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xee1cc33863)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x101153) (leaf 0x12589a)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbcd722e2)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2744a815) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf25dd256)) (leaf 0x19e31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23646a899)) (.fork (leaf 0xe21b43584d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1be35c678c7)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1962ac45883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x128820)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xea1cc32835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xcbd9031e)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xda19416825)) (.fork (leaf 0x1b62744d81b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c2344678c9)) (.fork (leaf 0xe619c31823) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xda1ac1682b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23a472869)) (.fork (leaf 0xf21d42a835) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xced96242)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1b43584d) (leaf 0x1378be))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1be36c6b8d3)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x19a2744680d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xe6dc638a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21a433865) (leaf 0x10e615266))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14227c4e891) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e634c59873)) (.fork (leaf 0x1021f43d875) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdcdb224a)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xbfd782ee)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x14620c11803)) (.fork (leaf 0x16e27c4c897) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xf55e3258)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1a433847) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023c4688b1)) (.fork (leaf 0xfe1dc33857) (leaf 0x141852))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd5da4346)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xde1ac2782f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb6d66234)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x4e01c)) (.fork (leaf 0x1a625c49883) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xeddd4254)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee35c63857)) (.fork (leaf 0xde1ac2582b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17a2ec568ab)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15224444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12789e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x2023846f8d9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc758723e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xea1541a815)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x10218428821) (leaf 0xfcdf225c)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ca19422825) (leaf 0x105603262))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x20230440841)) (.fork (leaf 0x1ba2844e895) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da394668ad)) (.fork (leaf 0xf21dc39857) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xe21bc35867) (leaf 0x11de34270))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb2d5e2ba)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e27c4780f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe9dcc252)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c63857)) (.fork (leaf 0x1d21a433829) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ba36c4e89b)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe618c29833) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc357f2fc)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x13a2340e80d)) (.fork (leaf 0x110197) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xf95eb25a)) (leaf 0x1b633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e636c698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x133836))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xd219c32863)) (.fork (leaf 0x1be27c4b81f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1021e42c839) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd9dac248)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x125643484))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbbd702de)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf15db256)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1368bc))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da394668c5)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19623c45883) (leaf 0x14685c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe45c124e)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1d439835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xcad8e240)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xffdf825e)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c234467851)) (.fork (leaf 0x1ca1d434865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x720dc1a833)) (.fork (leaf 0x1422744d895) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239454869)) (.fork (leaf 0xea1942a835) (leaf 0x13866927e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd0d9a244)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be3746d89b)) (.fork (leaf 0xe21b42682d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb0d5a2b2)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x15e27c4788b) (leaf 0x148860))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe7dc838e)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21a433849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1422744c821) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021fc3d86f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12681c)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xda14426845) (leaf 0x11e80c)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x15222414809)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xf75e725a)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b635c69893)) (.fork (leaf 0xee1bc33827) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xea1cc2a853)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd7da8248)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c437869) (leaf 0x13a844))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb8d6a236)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x72064)) (.fork (leaf 0x1aa2744a893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12b826)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x114e22442))) (.fork (.fork (leaf 0xca13422843) (leaf 0x17e2ec5b8b3)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1922a444809) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xe35bf24e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d439855) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x120810)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762744d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfedf625e)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b6354698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbe15c27847)) (.fork (leaf 0x1ba2f44e895) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23bc678af)) (.fork (leaf 0xfe1dc39837) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd45a1246)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f636c698cb)) (.fork (leaf 0xde1ac3384f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb4d62234)) (leaf 0x1de2bc558a7))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5)) (.fork (leaf 0x16228448889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12a824)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae34c63897)) (.fork (leaf 0xf61bc35863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da394568a5)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14624c41803) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x11f80e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xde13c1780f)) (.fork (leaf 0x1722644a889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xfb5ef3dc)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b23544a855)) (.fork (leaf 0xe21a433865) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023c440871)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f63cc71873)) (.fork (leaf 0x1f61ec3986b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xdbdb024a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13b846))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xbdd742e6)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12c8a8)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1b435865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ba36c668cb)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19a2444688b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xea1cc2a835) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x121892)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xea1941a825)) (.fork (leaf 0x1b627c4d893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1308b0)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233c66851)) (.fork (leaf 0xe619c31843) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x620bc1682b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf21d432835) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xce595242)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23646a859)) (.fork (leaf 0x1da1b435865) (leaf 0x13783e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x19a2b44888d) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe6dc6250)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd219c32829) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4e899) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e638c59873)) (.fork (leaf 0x10a17b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdc5b1360)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61dc39833) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xbf57723a)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2644b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf4de2258)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b635469853)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xa213c2684b)) (.fork (leaf 0x17a2744681d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023c4768e9)) (.fork (leaf 0xee1cc2b837) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd5da4246)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb6565234)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x87)) (.fork (leaf 0x12e25449883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xed5d3254)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61bc3582b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1622bc568ab)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13224444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12781e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x10d1df)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xc6d8623e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x13a2540e815)) (.fork (leaf 0x1b22e44c889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca1d432845) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2844e895) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xf21dc39867) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd1d9c336)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1da1b42682d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb255d2b8)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x110a1f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe95cb252)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be3646b857)) (.fork (leaf 0x1d21a433849) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x17a2ec4e89b)) (leaf 0x1101a1))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021fc3b86f) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdf5b724c)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61ec39833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc357f23c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xba1340e80d)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf8dea25a)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(bitC h 15 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x20238440861)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f63dc79873)) (.fork (leaf 0x1021e434839) (leaf 0x142854))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd95ab248)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021c428831) (leaf 0x125643274))) (.fork (.fork (leaf 0xd613425843) (leaf 0xba56d236)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x79072)) (.fork (leaf 0x1aa2744c895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf0dda256)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b235c64859)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13683c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ba354668c5)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15623445883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe3dc037e)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ea3a472865)) (.fork (leaf 0xfa1d439855) (leaf 0x13466127c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xca58d240)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1422741081d)) (.fork (leaf 0x1b62744d88b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c234467891)) (.fork (leaf 0xea1a432845) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239464869)) (.fork (leaf 0xfa1d42a835) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x122894)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1101d9)) (.fork (leaf 0x1da1b43584d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3cc728e3)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe7dc8250)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21c434867) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3545a895)) (.fork (leaf 0x14227c48821) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145683504))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdd5b3364)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61cc31853) (leaf 0x13c848))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc157b2f4)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1322240c809)) (.fork (leaf 0x1ae27c4b893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12d8aa)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1bc33847) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb215c2a853)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13e675282))) (.fork (.fork (leaf 0xae15429813) (leaf 0x124898)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x6a054)) (.fork (leaf 0x16a2644a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xeedd63aa)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19226444809) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21d439865) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc8589310)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4e89b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfe5f525e)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae35469893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x106605262))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xea1942a845)) (.fork (leaf 0x1ba2844e81d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc39867) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x123896)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be36c6589b)) (.fork (leaf 0xfe1bc35867) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb4561234)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc60881)) (.fork (leaf 0x14224446889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xeb5cf252)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf61b43584b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f636c5d89b)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x18622c41803) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe05b924c)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61cc29833) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xc4d82302)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b22644b889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xfb5ef25c)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf61cc35863)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3cc59873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdb5af24a)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61d439853) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbd5732e4)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2d44a815) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12c828)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23646a859)) (.fork (leaf 0xe21b43582d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1a233c668cb)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1288a0)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ea1d439865) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x121812)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x15a29416825)) (.fork (leaf 0x17627c4d893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x130830)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e2344678c9)) (.fork (leaf 0xe61ac31843) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde1ac1782b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfa1d432855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcf597242)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfa1b43582d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e2444788b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xe75c7250)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21a433849) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de33c5788f)) (.fork (leaf 0x14227c4e821) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021f43d85d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdcdb2362)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61dc39853) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xc05792f0)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c868))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf5de4258)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e635469893)) (.fork (leaf 0xde1a433827) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xde1ac2784b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1418d2))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd65a5348)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11b806)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x4f01e)) (.fork (leaf 0x1a626c49883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xee5d5254)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61ac2582b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x17e2ec578ab)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19224444809) (leaf 0x14585a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x2023846f8a1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc758730c)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13e2744d893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfcdf23e2)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x105e04262))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xba15426845)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3946686d)) (.fork (leaf 0xf21dc39837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be36c6989b)) (.fork (leaf 0xe21bc3584f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb355f2bc)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023fc7b8df)) (.fork (leaf 0x19e2bc4780f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea5cd252)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d21a432849) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10210418821) (leaf 0x17e2ec4f89b)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x12622c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0xea15422815) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61cc31853) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xc3d802fe)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xda1341680d)) (.fork (leaf 0x1422644b889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12e8ac)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xde1ac33863)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14167b284))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0x12581a)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61dc3a873) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xbc5712e0)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14b866))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf1ddc256)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21b435865) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3946a8c5)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19626c45883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe45c1380)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xcb58f240)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x7a0d416825)) (.fork (leaf 0x1762744d81b) (leaf 0x150870))) (.fork (.fork (leaf 0xe619431843) (leaf 0xffdf83ee)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e234467891)) (.fork (leaf 0x1ca1a432845) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ba2744d895) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ea1d432855) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd159b244)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfa1b43282d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb155b2b4)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x129822)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21a433829) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1be35c4f897)) (.fork (leaf 0x14227448821) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021fc3d85f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x12689c)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61cc29833) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x11e88c)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x19222424809)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf7de825a)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635c69853)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1021e43a859) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd85a9248)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021c437851) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb956b236)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x73066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12b8a6)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11562326a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3cc5b8b3)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x11e23445883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe35bf37c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d439835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x120890)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62744d893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfedf63ea)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x107607262))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xde19c27847)) (.fork (leaf 0x17a2744a81d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe3bc678af)) (.fork (leaf 0xee1cc33857) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd4da2246)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xde1ac3382f) (leaf 0x139842))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb5563234)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x85)) (.fork (leaf 0x1a22c448889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12a8a4)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee35c69857)) (.fork (leaf 0xde1ac3184b) (leaf 0x13583a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3945a8a5)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x18624c41803) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe0dba24c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11f88e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b22644a889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfbdf025c)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21a433865) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023e440879)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f63cc69873)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xdbdb035e)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xea1cc31853) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x11d80a)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f195) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf3de0258)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235464859)) (.fork (leaf 0xda1ac3284d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x102145) (leaf 0x1be36c678cb)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19a2744688b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xe65c5250)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ea1d439835) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xcd593242)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xde19c17827)) (.fork (leaf 0x17627c4d88b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x101dfc260)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x150637385328a7f13844d942b185620ab413e4091812216ec4d5453d935a106421080b708820a5a257c2b5095d14d624f84a10d4d14ce4ba870e8a630584217452f93661b84296c95f129114961ce8399052d142e39a850590021fec14c44d987d613a226ac3fb0997148426e44c9919223444df44b390d612ca261c8b5115a26fa25bc24b108e12ce43782988963115c22d84af856609f2256c5bb0b6e269406c84ab8206041414b44a989ba129e19a833304f9117e3fa89a8849726ac421824b108d116e4d28457076e09f413582e688af26941db808301a10cbe198832f04f910b6183830d052d10ae71f8e4e86330c646554411863232a2206c319194d102e18c8ca487cb0c6465142c385862f1a1f1c2c317890f861618bc287bf0b0c5e043dd85862efa168c2d117710f6e1688bb687b30b445da43d785a22eca1eac2d117610b7616e8b9a87930b745cc43c385ba2e5a1dec2dd17290ece16e8b928763002c5c54385867e2cca1c0c33f16610dfe19f8b2e86fb0cfc596437b83562c42190c32116010dd61908afe866f0cdc5794345866e2bc2170cae3068a0b8456a4373868a2b421b8c99f0b7909ee13d87af13590d5e157847286971ac452386ae868726a424e829305f10ce607d89a68633327c0008ca0804f269c07b802701f90c56041807a85ef2c2458580938b72024c4d542dd971e0a7c5c842d1975a19bc5d742cd973a27ec5cf42c397760a8c5de40eb96f62de45a689f3169d037e5b180df16c9002e0058b7516c62d940d6800b06260cfc5ba80eb16462ccc5a2800b067e06ac5ba80eb16ee2d6c5ae8b4d169e2d04598834b164106b659b89f081d72d945b18b1913d62c6a005c35701d60cfc59a8313164e0ce458b8321160e06b416682d105ba0bdc161800b1c9a392c54b400b80162a92161c2c315650bde18a8abc85bb0bdc56542d185ba2b6a166c2cd15d506b618c8af881d70cfc18981ab06420cdc5a48b4b166e2ccc5918b2516322c6c5898b0115e603ac17082d115a62b545678ac3035a2b02075cae315ba2b7c075834286af0cfc18981ab16be2d845a68b4f06922d145998b2506972c4458489e316150d265a78b4d166e27ba1a2c345157e0a6c560434585a22b0a1a1c633134d0cfe59482a116550c4e0d58339162906ae19f834306260b841688ae515ce2b7c5698ad5159e2b0c0d58ac086870cdc57a433f86422c0a19cc339066e0c6457b433986422c1219bcaed00062bba190cafb053a2bf218cc2cd06262ba2166c2dd059a2b6216ec2f705ba2b2217bc31505ee2aea18ac3150632392c7248a948633002c551431585862ac2189c2cd05c22b5a166c2dd059a2b1a16ec2f705ba2ae217bc2f7062639247238a928627002c55042f785862aba170c2cd05a22b12166c2dd059a2ada16ec2dd05c2391c7228a9085c3002c54f42dd85862ab2168c2cd156a0b4416e8e431c822a3216ec00b15350b461618aa8859b0b341688e451c862a3a168c00b15390b3655582c393422a9a005c99d153100260048a4300150ade0048a4100150aa60048a3f00150a9e0048a3d00150a960048a330015001e0048a150015001600289cf000d0a8e00289cd000d0a8600289cb000d000e00289c9000d000600089c700050a7e00089c500050a7600089c300050a6e00089c100050a664d1899f13750a5e4d0899d137109fe4cf89a3136d09f64ce89a11369098e005899b001109864c0800a84bf25fc005425d92fa002a12dc9230015095e475800a84ab23a4005425391ca002a128c7c7000d092e3e18006848b1e6400142338f26000a108c78b0015083633b80068417197400141f58cb2000a0f7c655000507b62f1800683cb177c00341e18bba001a0edc5db000d06be2ec8006835b15c400141ab8ade000a0d4c0070ada00120d2c0070ad600120d0c0070ad200120c6c0070aca00120bdc0070ac600120bac0030ac200020b9c0030abe00020b8c0030aba00020b7c0030ab600020b6c0030ab200020b5c551001105a62a6800882cf152400441658a8e00220b1c5350011056e2998008828314c4004413589660022099c4af001104c62568008825f0f8c004412d87be0022095c3dd001104a61ed8008824f0aa40024123854e0012090c2a50009046e151800482330a840024117853e0012087c29d000903d614d800481e70a6400240f1852e0012077c263000103b612f800081d3097400040e784b60002066c2550011032e12980088193094400440c582ea0012061c173000902e60b88004816f05bc00240b582da0012059c16b000902c60b48004815f059c00240ad82ca0012055c163000902a60998000814f04bc0004097825a0002042c12b000101e605c800480ef02dc0024075816a0012039c0b3000901c6058800480df02bc002406d815a0012035c0ab0009019e053800480cb01e4000406380ee0002030c0710001017e037800080bb01ac000405b80ce001202cc0650009015e031800480ab0184002404f80be0012024c05d0009010e02d800480530164002402780ae0012012c0550009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xaa155c0050555108621089ac882f105c4d6441d883a26b220dc41b1359107e20f89ac886310c44d74439887226ba21bc437135d10d621a89ae82ef0a8c0bb4673854e12d2034c00300d111c623889b088d711ac4d8446f88de26c2236c46d1361197e14f865e84b3001c12c42fb85f626a2239c473136119c647f89ac8cd30adc4ca4303860626a217cc2f9135119764a789b2801300244cc465b928e26ca327c951136515564a689b289bf25244d940f981f2269a07bc0f7134d0f0e26f89b286ff00242aa4337888e11344de41ad878606b45c18b8516f62de4075837f035a2e0c0758b7916f62e143238b6516d22d4c19b8b370bed0dfe4d2810b134e2d8c5b48b53066e2cdc30241ad8c9e0dfc5b28b63035a0dfc5b1865d0c9e196c19b8b5516760df431382f706ea0d1431a8373159a2754567465d86fe2d8c32789a5169e2d4c32d8336835b2d345a981ad066d196e59b80c085730ae415d827c8cb32fec35d8bfc87eb0fd413e40fd81fa269a32bc879110226fa31ac63515c10dfe1bf8b6c89f713ec709465589f63842327c37f16dd0bde17b8b0c8c4f189c58e464d8072016c174464593561eb446288428c8705240628206861f34441878d128c8331243918c4a8c7f35544388d568c7b31243948c4a8c770b9c08b82e88c731b240e48299000a0a5a31bcc850f06320a318cc571892284c625460d9a22200c68945bb90f626fa2b9c9a501a227b406744a1894226ba265c293087111a60b0843688670bbc4e982ea876326c41ff8381893e0dee2388a2508d10d264d682770a1a106219fc86d10d226fa19cc4cb13650c4e4d682730882107217fc5b70b760b764d280d913a60352168c94d103226aa166c57313650b0e17f89a8835726b41f8847f0831040621989ae81bf208440e827e81bb269c19c89e90201031e1cd83971379002e166863705860b441908bab05ba0e041bd800b03560c4c19f8b8b16f22e3459b834901ba2cdc5bd8b7916122c2c063860d134903765888b2501be2cdc5bd8b7916322c6c06e8631134d037e5998b2116622d1c5ad80df16e10dee1bd8b41076203ac5ab4381876203ac1c08b5b16e6002c5c6463783062f52166cbe717ca18dc1668bd68c6f0c845d383db07c60f260c18bd286430f2431b837f16e60c841c08b5c8c6f2e241bf8b6d16c62d945c38b7b13ea2de21bfc32116b22d5c1a4833785c22cf2190c2e106f62d0a170c37f0c6e18e419083370c6a0b8231cc2f7161d18de3138b1e8c6b18d44d38adf0b2a2b7231acadd00a62b7a319cc91000e324a317cccb000a3332316ccd9057a336a2b5c56b134e360c1e88d808ad736041e68d828927378c2498de489f713ec70784ff1c1913ee4d6856b1c1e13ec706456b8ad626ca315ce2f056e38c21c2ce37001238e21c0c37b168e0e14313831316450dee1c0862b05ee0dea315c62716410bde58482f7134a023c585418397922f2c0c189b08c5332fc4d78295197908c662482311895189e58c80a5163518965bc8b7b0c9e193414c46239a16347468f8d111a2634145148cfa8c430a6415082968c3f0a3415c82648c3b1eac425461b8e3e1c74282444b9b8e112c6e446199356185454188488c2f184439b85568c2b21044d54613839626f2308c73b0e7e1412307c32506360a5a2ffcd551aae160444189aa8bf707240cb45f99366251c541894e86af26c424e835689f713ec2f9c4ff1359138e27189b28a8b26a42168297008e15122f8c38901ea0e3a2f7c9a9079617b602682f889ff257427f89b28bcf07340e7827c8bc71d9c3b589a50076034a2f0c9b1091205fc23545df93ca081a2eec17d028a06cc0cf45db842e051410445d989560a5c01b80da8baf26b424083f3083117562208443052d174e204840704f917464d587ad1166207c4ac85c8857b26c43ea82bd1351173e4d5884714ee21222e6c9af015e031421a45cb885a0ba22e4c8431355171627b83f109d1170e47b89ac8b83086414b45bd811a03422dcc87f110a0a622d9ca5b115116c610189df040d120e24189b08aa3051c2a845ab935a110c0a3841c8b5326b42218147083d169e4d7828b0882169621c89ff086515c619485708b2f232c46a89be80a7014c2cb89a88b470a2c1d4838a8a8f20dc2a3459f8dca1b8c2cec7cd04fd15ae7068e0f0ad625844d54593893a164a2cdc72f137d0bf617e89a88b33300460b421d98920874625459385260c1207fc0ff134d16464d883fb093a161a2c7c84b13551636336870e8abf25b42af45898cc6197a2c3c469136116166fb82a71bf116066aa839f1aad15fe08089a689c30ca4270457d92da25cc2ab40fb934e279c07d40a5814a17444d3457b9a5e35022bccd8d054a363a2bace190ae915de1fd84dc8acf159c71145758ace38821e6c8df079a26a22b9c4e7141e13722b8c4f709c115be27e81d109c515b635a86b9137d11166e384451b9115ae706850f1c1d15a63fc8a470fed159e70e82a91c3d15963e688350f3e1e722b1c49d135d158637886ef04fd157e4b989be8abb1f242a4455b8e3229bc38845598d4e298c35445578ffa1ffc4df45538f6e1fba2a8c41d1436107a2a7c549136512de25b89aa8a9b10d451084368a9320ac46788a88a8f20d413f454593520c0450f82fc86030c044d445438dce26ca29bc2a90a6d) (ReplayFast.packedGroup 6 0x1a16342868304fd202e09e815d07cd1fe60bc83e68fef26ac2d789690feb26ac3d6879a8f4f1e9c37844ff89fe13dc2aa47f388020fa41fd89ad12b6137a049c09313491fc60db80390df51fbe27e84ff09bd1f862358a0708e50fd61f983f48b7b269411c85bc8fbf09ac34b47dd85221a5a2b7c56f13651f6e0ec81d704f91f5e4d28239010203423eac0330b49100e202840304f91f2e248814b0f8f065c50181988f8b06cc0db82968f8702341b045a584ee1244173450f8b4a26ba27fc4ff0a1e26b23e0c2390f7f04f40cc47bd8062061c33a47af91da23bc13f47258aae1c9428247a391da1edc37843b991720ee44d5479f917222cc45b89a5091200ec174479d9abe35842c08d491a6634e23cdc9ab116617223ccc67f0eca1d623cbc22f03fd14664d7843f0a3210e23cac9a501b22784069479388fe0abc2374791935e14a40af842e8f1f36a46dd440b9b3a35e4205478d9ab235a239fcd371a951cd669b8d468e5f3454694437586ea3402394cceb1a0118ce6758d068c5b18cc3164723989e318a388cc4f18d11b861ea8c388ca7309461c4639984a30fa192c325182d060e0c18bf28c6f2f6c5f9462f83062fb2314cbdb17d90f961eb86371a2d0f5e1ba862f1a050dd6314837507ae0f9465a46298c5233b21bac63906ea1cd463d46398c421cbc632462187ba1ca462843dd87aa1c8c61d43d587aa1c4461343d5864a1b8460c4325862a0f74601431583060f545f7429d853a004c197831483070ecc0c18bdc8057003c006829b009a0ac4015431b864a2024409831b0c4118ae36081c10c7116164c9888a89f7264c32942e185c21cfa1a2c2e116d20d143158b8087670b841d9858516d5124e24984fa8e6f1cdc27d473b89261cea3c5c7370e751e266e28dd48f0b370c6ea47839b8a374a3becdc31ba51de66d18db48ee7368c6d947719ae210423b6cd531ac91d8e6a88d648ebb354c6b1475b9aa2358a3abcd2f1a851d566988d408ea7343469047519a1e34823a7cd0f1a451d361f08cf6863331bc18c474b98e20c623a4cc4718b51d1e6228c5a8e8b311c62e4743983e30c2005c00b181d1d060058c0c8e7f2da41d942e18e7e0b8459f473f96762d521c2ce2707090f8e712838487b7389c71543c99c4a38aa0d6c1ad17ed0dce0d68bf4801706b40058bf886430dcc5ef41ad8e7e0f241f183db035a0c845d4473f86e62f8a39ec37317c10e1671483848acf386c2b344fb9c1613ea39dce0909f5195670386548e73381432a44939bc2124a39bcddf092518d66ee86348c4f376c31a45799bb2189a208cd7f082110366be840c8ad735ec2bc856b1b0d15e62bc8d928c6f33fc317c62919d10f8665d83e087bf32e41ef43d9996e0f62316ccb307ad18a61f2862d0c5e32c43148cc08c5f18bc667462d8c5a337218ccc8106310ef663f83bc86fb31f41be463398f20dd21f2c73507ca18cc63b8637190d18ce3198c948e6b3184397cc4d0e5330dc391cc230e233054370cbff07bb2fac1eac18317b10ece5bf8344830718ac0c183dd07aa2e845be83b28307060c5e6462b96ce161659d8b5085ef2b3c17b442b959a0bda1c2c42b070a18ac71a4385870a38f2215c42b0b0a18ac7194585870a38ea249c5851bea124c6f545858b0a37fa31ac6351be6124c6f446358b0a37f2313c6271be2124c6f346278b0a37ea208c4110ad6362a208c5791b2d1036206856b1b1110362bc8d948817102c2b58d84881715e46c843e187c2102c3148cc8881718bc66b43e18c5a33921efc3df07c218a466343e18c5e33521efc62d19c50f661ec83df0c5233121efc62f19a50f663168ce087af0f5c1ec862919850f663178cd087af18b466f431986320f5c31b8c8e87af18cc64e43bd88220ef431b8c8c877b18cc64d437d881a0df431b8c8a86fb18cc64c437588160dd431b8c8886eb18cc64b437386e60f840d68ba507b10dce0c18bd0868b0d141ef83d7077a2e8a1a2c183179d0bde1be862705ee0dd41a283730c69100620089ae8c3f37b42508dee8bff23bc33286e10cbd0f466bb8d7507a235d41dc8d7687a322e44d543cd879a0f444d342d189f2144428682d0895326cc28f84a88bbf26cc29184a88b7735546ab85ff0b750f061db89ab07822054423407b853a020403d4589935e147c26543ef8002187a09bc29f07de04fc09b409f853a02f404f807a8ae3085c0a285df0bb515962b889b28aa300e42fd44d5853e16221f6c9ad08861542132c00104da0fb413244b58002159224cc9b312b623b44a4444789aa26ca1bdc37b13610c4624c82a7088e0c4425a470d871e28841c8470580e6019c1c64703872627a41c6470194b222a237dc19b13ee067207dc0fb01fd15a62b489a881770a8405d44e589ca26ca26ec4dd1365139e27389b2885f10bc4d74007800e1e3a1b0c36113551bc6000879c8ddf0a9c49346ed91f226b22a5c7ef13510ade15b854a81ab03544d245e58542179236bc84913551b5642289aa8d2f0004132468f908e26aa2d0c0030b411a1e3fc89a88d031fdc4d4467b8fe626a220cc41913590f9e14f813686bf0d7c4d5436386c626aa1b2c36513550da61b489aa854b0a941f3436786ce26aa33cc2a30cf519de14e807a819f033c4d240d981b22692068c0d11349034e06989a481af035c4d246758536))) (q (ReplayFast.packedGroup 6 0xec450862b0c0904c6378892b0b1e0eb41d28997137a08dc16e40d78bea269406b89c1135d035e2fa89a5138e180c4d3860b052e12ac01b82dd01ae04ac1dc8131075a058c24a89ae82c708d44de41318bea2694304829f0c0e09fc4d5881f10e6058c4af858f04f210840a0813113d226f24fac04301b927ce1f38427083d27c64428003053127be4d7815307ce272e05b81009383006c0a989c107cd058e11a816290e726ac3d489590b1d058e4d681430406107c0b18872938f04640908432938304e401d82970232048417545f1899a134c2f889cb08c627ac4e389c107cd27a630189a70bea2694305823512fd272e24485f1099a134c4e5846713d127ae2fa860b1146274a4eac8ed13a927a62fa89e90c16228c4e949e99382271c1f349e7827a278e11c820093bb0edc42249d7828610624eac7cd0f4d274e4d28037076e035a4e7c7bb085d27360e181c7018d272e0bf846e8483090410049c98f7610e24e3c52502a626ba4e2c5f50c16228c06c49b98ece182c45189b8938726a4161830313b6180c4d349c182721492451c5f50c06228c4d244b58f6212d24ddc77b0f3126e64d2876b006a034a4dbc7650ed6066a302c0850ef61e640ce45f18bea02344d245478c12151a013c9a3004e17c414b40c1818218144d349b599f626a468c8d1b0c1a339c39449a3934e040c04d80fc9343034403780d2933f2fec5fe81c103920a5a4cec3cb1337028c1c440b3833202cc0cd40b5840202d410249998cde04024cbc107021226f24a7c13b02a60f9a3efc32705221f7a478c127052d0d264d6847f0691236e07583b311f22d8a46cc4f911b50bb61728a2505d921864d5808d129e143451583608e370ee41e688a88c5f0a8c14c461f8eb2296a215c7af0f4d0f464d588f10da90c962158be9134a23645a7862f0b32245c19242f785ee0f4430f8d1f1a5a346438d477185ee218239bc2f70e6d1cf61e887708817187c1e8840a8af30bdc2bc456b87a215aa316c42b0e791886440862c87b322041ec403f885600fc3108c6887bf22041ef474d91021d321b9c42b06e50c862158320830700fc2158182835b10ac0d643d78856220401f83d686eb00fc215888106e91b86215803f0dc10f76215803f07b90f9601f842b11020f946944995807e10ac3174993807e10ac3108c62932310ac01f8324862b10ac01f8314876710ac01f83b281d710ac01f80ea87ab10ac01f83d5187d1d0e00587428f170bdc3c5449385ee124a39dc2f70e7518d617b86348c4f0bdc31347798c3e1de23b9c61f0ee510361e8840c88230f446b98410930f187c6cf49818c3e36824bfc9a5020a00d406c497d82be0f9a4bdc2910711013e0cc804f033d25e64d682970baa09cc20d497187d226ba14ac295135d25ae06b89d101a9258636a8a730d1d1f2e01d82390f952576688831b1a252546624822f18950eae1d183ab1379253e4d5808d0a1a0d7a4a6c9b30dce25d432d464796f6191c5bc494b9ba236e46de49499b8e23fc6e4494788d628dc236494384720342184c309061626f249fc08d011e172249ec9a501a6277c06b493b936212240be846e925f052c49745bd934a00ec1db85bc925f00ec24881a2924f26a41878d1c924b159c39c857512451d0622a89ae801710ac3a0800b03762fa2005c3730015187e4d88d990802366a215cb9d029a2e7a17bc61f136100fe215803f05ed248e71683849233127423a49178cb22f5a486c9af0526242e24e842e921300bc240890782960662481c66b0d821aba480c9ab0b6a221430a48ff921a242c14c48fd87721c0247dc28b07321c0a47ccb7b02162de247bc04d11eb00bc33a48f19492163a475c49f08e9120e48b8483135923a6147869691cf00cc33a48e58baa1532471c42f086e0a2c061829691c31acc335834a8e3734ac69f8d4d0e35237e337834a91bb128433d48db8a4213a223bc47713791e8635982988a0f1e84378434598921cb462542e18a0e0ada075c2e101d60d1246cc42b007a0bda466ccef1a091b3e5fd86cf17f923266e3890d1b91012606a804901a106ee5fd81bb17f9231e6aa83af1aad23162948293071228c41ca48bf9b5636f245ec0870ba922c65fd86c917f922ae6108c28914f052c10048a581fe17c425548a3820a269a398cc490e62312a2dccd550b72355a450c1ed03c21a3a44fc14b083d08363358719041a1aa244ec58f03ca172244cc291085d225604c80ba912326a433d8a7908bd21965fd86c117f9217e21f885e8e4312ac069471b8eda1e743b88d6d0ee6103443241258e361c82048c0910b6e034208fcb7b16f2047c09282969117197c13f47218e4226fa444cd4d1abd22066568279195d21d624e847290e704c44de48679352141414c87b58f6a1a1a432c77d1b422184431cdaf1b7e373a430c78b0c4e159c39c83c90aea0f8a42fc43d1379214638f8298909f19bc217484b985230f23f0c7e113612126000827e908f19ac38e87168be726ac3d689690b91144628885f2902326ac2da87f4901b204440689be8c8b26ac4b4864484f309ec13c89aa908b122401d82e690870a54432838890831004413472b9366148c16647258a0a1cac392483d8912052c41e8181033120f6244814b04da206c0cc482f8d161a2413f48278d1a11aa40dc17f04f9205e48e86b90d55) (q (ReplayFast.packedGroup 6 0xad43de4469935e1484234429d801a0a723efc2b307fa1f7a4b0c8090c1e204c3174451906a27521f9cdc71b92112c228426f87e60c9c13783ee8d0725844d546618db61984341865e86e3023c1b846378c5a18da07ec9a7013203f252ec95f0aa929664ba855494af04cc4de4a5587fa0ffc13e4a538dbe137a527c3fb135d29364d884af149311fc235440d9ada1032474c40311d1291602680fe9487257c36c87b88bef0fdc1fc827c818303042fb89a493b3269c07e89d901fd290639e8772863f0c7c19189bc947f0c544c8859903762fa251ec06700d6081251cc9a5010e0b724c3cd5b0ad7261c6b5856a946701cc03c820480df01bc03a82048f431adc3d04a31893e26ba372c6e50dc609fa4a5c021003e00642e088948223008400f8b7b16f2047c08889a50c8e269a3c4cda51b5637043c4878b0ace248c2ba87391296189a516c9650cd10c8e68883231a2528a63d486f0863f344c18f8d108f1b34445148d1288171e342054a218cfe1dec3ac4a1f90460ca44d54a1d9362122450e459d8f9e167250ec68d08dd286e4d983c3145e13923dac9a9119e1ed250aca530eb11c4e38a8a610e2525ae4b589a4941b048414b4a07840201c41034927986a190461e8c5291b726945a788da90c7260443146238c46249a501c035036e068a44ac4ab1129170610b85c0905b269401d8239019d20a627e84e8821f10bc08784368e6720a4416827e8c7b3124625863d0e6626fa4ffc03105cd27ee13f860688fb041c0848337095511de23e84768c6331643188c3518790bf64d482c3143a0bf24fac3fd0fb927ce1a287310531114622889bc93e304f40d149ef85d6285c17449ed875a14da4f4c47f0251278602a8059019d273e0e181c7137927260508676938302f405f827c92f30ed44de464d8c7619323ddc05b052d193632682968f67357c6e78d6d1b7e10343cdc9811b5d1dae14987028ce3028c2e5460b8eca1dac2b1c17f025515063b489110cd1133604685d086ef285c1b2420d935e127c217415b935e127c21b40f988a626ba04bc097134a17d207bc6090c0e09fa066c08d011e1e6a065c0f713da03e2064c3b911660d9204bc13d0c1205fc04b84bd099a134c1f386070f5e26bc4d681ab02a611fc4bc85f50c16228c064846313e5032601b846f058224f204bc0c9053e12f426284d10a8e180c3048607134e09fc06585f11352158c26884c501920a7c2a38603134e182430384cd097a032c04b8609053e181c13f84d1098a133425e80c90196151c26985f5134a180c4d385f1135219c42a086f1057a26bc26884d3099a12f406489a7131e14e429d89a90dce25d44a98377041a25642d889ad04e611fc20f80c502b6175421e842d09561514023803700d20f1c06645638e060a4c4d740cd819a26f22a0c5630f661eec3378085015226bc4f7897512fa12743bd89c90a821b9c08d85c70e2e0a5c00182990e3a1cb42d8467189a2131425e898f01920a7c2a38603134e1824303827f099a032c2fa89a50ab6025c33881ab12b21b9c3dcc97512a519c62f889a90e060a4c4d74097853e09fc2f889a9012e02142b186f1057a19c424e89ae8ce3122423745638c0a158c4e74605852a1c0a2f8c7d10de21edc3dc87028197182414f860704fe17d44d282790ab61ea44d681430195172e1c78a1d0719156e4d5836913c20d8a1bbc9ab076e02341b2416382c626b21b7c0a3071d024e02380fa811f023c049412b891204aa13dc8ff00060a5a106c6df12be254a0b1c6ed14ba19c2098c00307520a5a095c03b033104a615785ca819709ec0d540c9819217c44c785390a7612f426684c509a6134424489af0c120a7c303827f0c06269c2fa89a50c1626ac40f80cb0f5e1ea44ac836f02a604a436f87a9135e207c04280a902a61dec3cc8377024e0a5c11c804e82530ddc09382970956058c04789e6819726bc30189a70bea269430589ad0196023c10686df0252021405481530ef6107c09381410baa10f43cc84ab009e25ac11b812a825326b409f817f07cd032e4d689af0c06269c2fa89a50c1626ac40f8143083e106409381410baa10f413d8129088612ac054842f02c6257c2d880cb02621862094c141024e182414f860704fe180c4d385f5134a182c1f3897d0cde054c3bd84290dce12ac23782bd000626944d5881f02c6257c49589290b6204a4378436f93561ea440f842f121a0dba1bbc4390b120dbe14a89a9046b1f44378412b825626f2106c9ad135e269c4d28143083e080409381410baa110c21e8235095626f40958037127906be0ae842e819721c41d2837706de26f4065802682531c3c38b80a5035e1cb41138299137a1ecc094838882c726942e481318772035e01b893c819317d44d285f1131e14e429d84bd099a131426984d108c6118422c80d7011e04c4304829f0c0e09fc30185f5134a182c4d5881f0ba21ebc3d48959138e172436a83b911261bc414a83ad074a269c4d289af13de125414b84ab137a00dc06982e9019227d2098c9ad135e050c4f940d781ae26ac40f8609053e181c13f87cd116616cc3d28603134e12842fa89a50c1626bc24f849d092a26a42a48131079a0a543f487b10712029405186e70ef608340b189ef135602140a18101135a049c43989f1052d058e1f3866f0d52156c387892913ce) (ReplayFast.packedGroup 6 0x1d564fe8ac0865b0cb4567875492472b3c4914a3f93fa2aec51f4789959e1e2217bc32d159e0bda192cabb13fa0c923b8cacf0ee11cbe196872e807f2aec4fe803e8eaf0cb43ab457b865a15ea0c1cabb03050dd655d89fd06e91b8655d89fd0dc10f7655d89fd07b9265655d899493272aec4fe899293232aec4fe899081d72aec075459993fa16621eac9fd15760f523a1c9fd0e85002e4fe800b183e30ca2b3cacf0acd15d6567857495f70cb46954af993fa307257bc9fd18352bd61968d2c95e7144427c84de9187230c2f94617829613e4211450b8c2e142c2ab4af1808219d2508c9b309ce28441e148518e3a21421f2c13f07cd04360a584f9083103f6123810d01f90f5e4fe832d15760f5c3978ad107c92496567873b12492bbe10e8c3495db02e410348ff81f20a8447f4aeb959e369439f8d61081a1e6c4f2878895d326cc16681d3094d2b9e13c843295cb31546108652842308442af4025804a0c12571c959011a26aa106c52904192b8611389bc8e231c441be4adf91ae29ca529c9b312b6294a56ec4910331298e2aa8a8b14c50e36148838c95b7049c062829695b301dc02c8a0c95af1eb455c415382a604e609c83e695ab12441724ad39366207c52e4ad199f61e3467e4acf935e38542958e16845f310c318422b845e08ac14b49fd98221ba460947e1936212243f0441d884227f420e4acd8c56065a565c03902512b263cd8dbe8fa71f443e9827e8ca3042c32849ff876e27fa562c3b71589206e0c0881a958f1ca4391c7230c4127a614b803713d12b1601b82f088171cd42054ac38a4a0ca41b54ac19576267c0888a3e957f13e41034abd934a02241db896a91b70fc427c889e90c30edc43043159576269c5b288f906290ece55d83b311b52aee59b80c094eb30ac61e8a7495031b0c684489f935a120444f456f8a460ca427e853f147615ba36ec6db0dba09fa3a4c3f10e91089621682250611191e4d5861515021b521d9c3b301d6191c5b24ab9935622cc2c74ab7891211b218ec14d0296170a089c113063a0a92430c9ab04ee2182553c9ad04e60c4c4fe842090ff026c553462f875221fc3174ab5806a00a40cb4ab3934a0414548499b8a52266a4cec2930a522672558c39d01361c32557cd110c1e344a556c37d18a6319a555cd11155325846894aa7875e1c322d0c5a105312a96193827c95470ca454f4a2b871228ac1c5407580ea0a5a550c9a5127a03641dc893e929f02cc4a7803304f92a7e29288fb071e026c14b4a35827e1062440c36100e60da209bc15f026d0df6440837c8c43220431043bd91020ef23a5c8810e950c66440831887af22041eb437591020dd21f2c88107c9105e4d6850d0296105c51a84188e4326940598720953b26ac4af85c8953726ac14b852504e20d9a317c62f052d237624e88dc85070a0c34b4a99876e26aa54bc38f071a0f3414a8686952b26bc1498589016210ba15bc4f3056d2a4e253853e9523269401a8794951f19b42ff47cf93620fec237459f8f9e167a3dcc82b0f712a364d883e9151312042374a8582c210ea541c39300da0e22431c51f0a5619723aaccef1a16188c3a78d2d0eaa34f43ad8d4d1482357c3be840d10c61dc2311cd0b0c4514b64d9881f0a5929fe0ea8335014201ea53ec9ad0292110c20f49239a72353c3b68a410efa1e2c2b389230aea1ce43138dcf1b7e1e6c2068d5f0f3a29ee31f8d449157315c3188641115529e646385b90006175207cc0f90e820a5a200c401136129de3bd86e504fe19b438c46d197f61b445fe48139a22204c6894a75843a314a413c9b10912209a13dc74104f520ee27a82b6907320ec41c85c294e722cc3e485b290eb1b4c4dd8a5a8b2326c443a8a050b2129c635886af00a6128417c4a6d8ec21dbc4df4a6b877222cc42244c98d6a1ae42644a39800a0a6213dc0f904f501be0378a388c9726bc325849d129702c421c490b935a06ac23f80b7084119f6043894a8c97242c4d7416d82da05c433e86630cda192a106c9af02c20832534c21b042a26f24e5c9af02b2272a4edc23d0eb10b0e4d4830313b60b0a533c75f0eee1d62532c9a5020628e24bcc3bf12f1298e4d989810cb5220663a823d18e506b644081ad14162fc20d6c1ad1811282e5fd8bfd14162fa2196cd271a4a0cb441189aa8c971ebc44546498c92192c14c4a61839a0ffc4be4285850a1a5a298c9af0a4214c243ac3fb10e9210e0c0884294bf26941db803b0ae50a764e0829c947b0a5c2e0808b146701bc5198a3d0175290e5eb8637180a301c0dd8be90c51286e4d588b90d1d284e3d280df0de127962b585959ab6357431f8d450e69014e2ca8053134d2756046820093030cb440f89aa8ee7207c3b94971989208ac625477993560d9c4f283688ee725643274749936613e450d47458e921d146248c4b1882284c61a464f9366137c537864e8e7b1cf43bc441188221de21ecc4110ee50df61be83d886e70dcc6044881835a302a3bcc9810ef10f864c08db087bf0f7c44083e119f124be1ef8cf48d870f7c67945bb8b0226ac2dc86c70d8616ea471c8e3135d23a600a88e8912b008444a442b82e610aa490c81914851f0e4d5850d0f8523de11c892e908702fc47b4831936224844b88472901714ac42147a390621e8a0bcc17910151e4e3c989b08f7b)))) (q (q (ReplayFast.packedGroup 6 0xbc56780b3153e34cc307472f94e6233c28f8e031ace13846998af71b721db21d0cbd706422fc45a783b30c522b6c4d288f9147e30ac610863916ba2c8c11c8cf10b420b5461a8a6517f62ff44cf80a3038a0a2c1d0838a8c4723d402985348c1f36e43b645a1934a23e45eb8b4f147e3084329832117e20ecc3148adb185618e45ae8b23047233c453285a0884b26c424e89a90bea26942308603134e28f4060849f0a721174250845908c605a421284271602188c4d28239005e23d40cd80b300a611f43558aa10d961b14307462384fa129c34b460f92c625942cb431797ae0c840d6849f17d22fc45a783b30c522b6c61789a511f228fc6158c430c6218bc610863916ba2c8c497800b0e8a0f7c24e8cfb1a121d3c11c849519ce211421989dd007604ac5328cef076a0b4c69980b30296188c682866700b628342bd8af70c1e369414b8d550eba344c0918a41168234e46a78aeb0e5e1ca416a872317fa194c0e28c35025a148418b84ef0a6d21e66a78d5e90ef2fec0e28bfc85ab30841ee872315de0b5236bc8b31572292c36b40cb8132032a3a5c2470cf306f412c4225844a088c18446679892312c1188ae08b432f5c39182d50e620a765a28bfa84f7371c13d8dc884af199c33c425590ee095443c82570b41004e009801505391bae3e68175142505b60ba86eb02d90f7e3a583de86330c641ef474d8e961d322b3c3190e990f6e2b383da8793159c1e4475795ea1d5a57ccaf51a7d2bde57a8d3c86e70dcc57c41ad835a2be21decc6d07792b6e6038af68a5714ac4d74a71869629c254bc5cb152d29fe0e68b4689c313844d94a75962a26aa28bc5171365083610689ae94c7298c4d9456f8ade26ca3b9c7731365225600f8894885705bc215402b817e00aa2dbc5b71355236e46d89ac947b02f453f454d8a9a26ba4c9c07915b51ece53a87b2914f00d408281b7008a01a2324cb0104f9024e4d38105012508060ea808104011886040809e87872dec5bc8649023d0df611c88a6850313e41e1409585021a5a03fc09500fd0b564c9862085a70b4c16a40fd81fa269a18bc3170b8100fe01f837c8ae315c427e8a3c914f13e44534b6d8b3218e24e8c8b9076e173a0cfcab30a4906760cf89d10339290e5218af695f7346c57d4b6b8bc61d625b4c4ab13b12d9e3bd8a1496af1904629412f825e2d5a56ccad909560a2c3814b6185160a5a08acb7b022a2de24fcc3cb13ed10864d6842113f2106a456c8ad119622a25a9c9a90712009c14a82a30a0a117a324c0050c91051e0a38b528f7b017c06841b5836a1ef24dac3e11b7d1d5609182968c4b2d345eb86250b3200143aa481399ce26a467e830f161520266888d13102620223c6cafb0f1a26d25afcd0516812d763d9821d18a52d6e26984bd04012d666aa8d57074b0e945abc3ad13792b7601d8adc96ab070414b462f98d60ef207ccdc701f237221d3c3af0c5d0e861d383a0957f052c55f4b538382065a4bdc51f04fa129c4bd4a0d80b628325a8cc0515ed18965a689a517ae166451f88650c49248e15888e88f3b13bc274476d9b4a35146a6876d148226b469c879d1a9210346d289230f36371c6e488c90f1211540988986969726b41f5810c93ef0cd44fb4b4981360ebc1c54b47827a25f2270c4fd09c12d163158bfc9687124430b48e9894e23a413e4b419a322bea18bc31714d12cfe0e981d504f92cf61e685b2967722cc38043a1874226f2554cd551aae2c141d683a5139d27de0508388865b34243a7857b19ce3514677832d1a0a35546ab82f7110a3444684874f0af6339c6a28cef065a34144638aa905ed1dc66a2895d026234743ad8af5148234f43be8d4d0ee1080e10189f704092ce62cc8c2a966f166432946559aaa355c463862e8aeb19542ba4ac7958e1cba59ac72915561cba599ccf11a0918be442862e9663194c3914b2f9a922cb668c8afb1a712cae4d48287060e0c02594c22b000a27ca572cbfb17fa267c15086c08f6730ac57247718f661dc2593c37d1856319c572cc35124e30f45724b2592b2254a591cc6706f919de2cc8c2b187901fe03f867691e30e4c54188f096430a341c44b1f80720c34175483b851a1a5a11dc23b10752c764d684f9029612442fb841896371b843914b19935a12440864b178ef6238245ec93d134a00d445e896a962b1eb44ac889c9627371c47f8dc896230ccc4fa4b0f8b161aaa586c1e303d210623dec2370335184602580bf0f79142e308850a94af295c13e402b806200aa11fc23f077e20ea4ebc9ad09f2275a1bac375061e1cba086c10d1359145e28b84ef09c92c2e394872e961327f44d648c3934a10cc16e81230955032e06589a68f63050c1f345078f62141a406cd11101a344a32fc66d0cbd107620e89ac8c2b1eb430a435586760d54508415197d2054216ac2d50df505464ca81508b6f16dc4614b0794821df2582c8c7052e2c0e6aa83a91aad2c060e98afc82a3166448b8a3e826335546ab88c7026216e209cc15102712bfe3d485c88d831b04364829894c304f4530422b989208ac6254afd827a0f9a578c2a1053127f60a589fc9143092c4508298959f00b45784ac186ea1cba404c8090531201e38f871d024a201c14c4a57894e0fba39cc7390ae904b617382eb025a295a55dc7b70ad127f628889590831) (q (ReplayFast.packedGroup 6 0x1b1e25986c7067d002646889770f0e002217bc2f707c626cc4c586e712ea25342aa840112b226b44fe848113610d164ac8b0885ef0bdc4d285f485ef26c417b8345135a1164231803b0b5708e4483434587c60bdc4d9898d0ee623bc47680f685ef0bdc4d7432d9a0a2cb217bc9b107c6127451b8e0117ae0c845f48bf11bae359c2fa8b4f076618a456d82f71366262c3b988ef11da03da17bc9ad1b4e120422285ab1b720cb44d684810b5611146d389a90bea359c53988d7134e2d9417b84171a650bde4d288f9135218346dc8b4f1bae2f5c62f82f6865b0cb420b8d32865b30d45eb8321035a30bc62088ab00161d14673874d18be339c67d89a90c5e1b0c684832d0e9e2c8c2bd87b30ee221942cc42f799f60c845f48bf1076618a456d8c35035a30bc62088ab00161d144c887b3077a0f7c3a9857b13523514591892f1a120bdc3b88d05068a219458d8cf087b7260c3b48758870b0f6c1c248c38a46129c27448919436178a445c6e90dbe1372433c07301b11aa636486a8826f075c09b44cf8ef61b4c267412f820e04ba423c81b08d51efe1a784e88f7324bc684471d806a1bea12cc24704b10766253897b013f076404f466b847a25fa15bc243056d133e335871d099d1eae2e98a5685930b2416385728f1326a428288670b1622423b6c82f11150b4e27a82d28e33294438c472f805e15ca35fc17f14c11af625782c90f7d0dbe291836e8c93075c22340ff934e02f407f463181660a5a1f1c3e31362122401d863108ca1f042578a3d134e180a318c3e30c6226c40968a6b0b6619244d8849d135d19264d488d7134e28f44d78489146e11ac2f08181094e27d413e46458182180c53289a686770cec1a3838e87c726942fa43c987920f8a318c9af13620af40968489146e11ac0c085e1094e27d413e8603134e28f44d285f48c2f262c4ac87b88c1f147c57484a88b4308dc3ca44cf8e322944423445d924e2c8a215c6bd0d7e26fa213c0eb0c51109668e8af6874313f4046820485a713bc4cb41698e7e2792096c9b108ba1164086812d09a2134c25e84c513621b9c29c84a108c611840b4898f12b226bc24e8495135218242fa89a514d603043018607134e1ebc3dc895313ea0b4c3d687c9167a109418b842b0be20a544058a83012e27dc01d827d11ea03841d08237018e0e9456b442593521f244d389a5047228f449f897f016a279c54f827d14ea00bc47a8aa100a6038c0708b5285a726c4230812d12b226bc268898f0dce18242fa89a50c0e1ebc3dc89f50c06269c06084d3098a117422c8463108a0b4c21943a181b2034c3ca808f0c890c5e30380f7105e2a3a169c9a5047228f44a78a6505a6283402d8b610e050aae4678a7281ff028407f412d825a26ba0f8c04700d107166108c290c722d72096c9b108ba11640868e03062e04b44d8849d135229cc46784610bea269453587c9167a180c4d380c1092a14e422c846302d208e428f89a5007602cc0e2832915662a7a0e2c7ad0be61b5c17f84ad0122041c23e812f05160b5c155412d936217d44d28463096e26c42fa89a508c227745358603134e25a430380c1092a14e422c846302d204b441787a90b92023c28f89a5007610cc422823905a6299409580b31542230c50681f1084d04b64d8898f093a26a42fa89a508c227746998c5f17ae0c840d6849f17d22fc45a783b30c522b6c6178a6b0c06269c47c8b65147e30ac62186310c5e339c361800b0e8a0f7c67d8d090e9e15ec01d86d30c0e03043bd8dd71ace14e4250845908c605a430f823d136e04ac059890312ba347457b83a11a8a147c5548d4d0eb6357c2068425047a269401d8bd706422fc45a783b30c522b6c47c8a3f18560f545fe86ff03f207c40e285cf118627b409644258e7a2d5c5918cef1a0a2d0469c8d491ab6109225bc23903f604aa213c537132d10962b583e10f1211143c1878b07b60e1439c86271b9e36e46df43a1893e1dec250890312d212744d488cf0b661f4c33685350d5e162c25984b70b1e16d43d586c0862f2f5c19081ad1362127c5f48bf1131e12744d485f5169e0ecc3148adb185e26942308a6b0c06269c47c8b65147e30ac621863100161d1462f862f07be181c0608cfb092a380c6eb8d670a72117422c846302d2308411c863916ba2c8c4978d090e9e0c5c3e4860d14e61eb459e8d1d119e1d5c28f83a11a0a2d0457c8425134a28f411c80011b72133c30b8909084e1922267ce030eda16f46994425905e109428884ef132e00ec5504425931e05a44d8846108c6116429c8d671bae317c701849d135217d40608603134e2d9418b87ad14e61dec22e84250c2e26c424e89a9131e05a4230846308b214e46b38dd718be380c2fa89a50182180c4d38b65062e29cc28f87ad0c1a2f5c190849f17d22fc45a783b30c522b6c47c8a3f1856308431c8b5d164608e43bd8cfb08ba10942678b411a0a33c42d082d5186a29944cf81d114fe0a2c29f84a71332188a267c9b1131e12744d485f5134a11845358603134e05a423184590a72359c6eb8c5f1c0603045b2831714e6233c51e851f17ae0c840d6849f17d22fc45a783b30c522b6c61788f9147e30ac62186310c5e308431c8b5d164624bc005874507be33ec684874f0c1a34743ab87c9167a08e422e872f15f2133c0e989f504fa) (ReplayFast.packedGroup 6 0x26b409f81aa868f0aac2fa89a509a212f426983b7068e02241ce836a868f025c25786030cca269a155c5f5134a0d1c15589dc868f28ec58c8347135617d44d28a6b0c06269c060807509a2134c4d7859d04fa028403d459d931e26ac40f8603134e181c268829f012e1f4c07b8549167a21fc43943479356207c0c08489147611bc43a812c85571db430189a70bea269403a84d1097a131426985390a7628ec4a1817502e617340b7817302ea1f2430189a7134a060405f88f5159e278415587a50b3a26bc5b087770f5e1e9c2f8878106a20d1c070896a93c3060430189a7134a156c4d7839b072e168423d849508dd17362e68665107209f42ad80970b3a2d824a1c7c90eda180c4d385f5134a1b7c03a84d1097a1314269866510361bf42ad8a6b055603dc59e80c1053e1a241c7827d005e23d446880e10f29173626884bd15d20edc1b088810b9920e62698665073a16b22d0c9a5017e00bc4de89970b411e0614a87b714551dde4d684810a791bf603a84d30bea2694332881b0a7214ec4c7839d0736025c4e0827d005e2b3c2928607134a1b7c41786fc8edb17d44d286df00ea134425e84d30a7214ec4c7881f106a20dc4d5855b0c0620bc1ce839b134e025c33289c1103609f40178acf0a4a1bf63bd87990eb208f43ca80b308f6265a332c0a10025173604185ad812e09f203ac075135e0acc588407580ea09ac4d542078dbe09fc3d786650ed903a62fa80c1134a08e405a897f052d01d600084bd09a628ec4c7881f16de09e407380e904d6099c13689ad12b22dd403a85c9011e16b424485f5134a08e410389a50c06269c25582dd018116b601d89a50b5a1b9c31342cf8bea03044a189a480eb122445b88b90f3e26941678239040e269411c8075010e0a5c02c80d30181081e2cc814508c617341034075934a08e405a8203105a278403a433f8eee1e0419f425b8b92163c37e883904b61bb25bacb6f04da26b4000831696e70404337876c96e3127c49d4b6f89a228ec00b8015095e1f744d74b678472170451981450b61175e4d6814b0bad244e48981c493db28f44f64b15962a26ca203c98f131628421f7c23d0ece297a170c3bb05c10dde20383ee80cf01cc033838e86c726ac1bb8362915730a462188aa96c3007c00c809b0a4a0e3a038c07900e20d8a5afc32705221c0a5aec48102961f140be819c96af09dc1b543d585262a0a01fc3b30c5a2fc45a88c2b07aa2d5c01f420d935e0a441fe820c93370a444cd4627905e2d9a180cdcf0c4e0c025a9c9b31316207c26f4b4788f611b25a2c08113c52cbe4d38b6511f22652513c9ad07d2175444f47278e4e1c92492c9b107d2127c23843018e76249439c898f07910bee4d482fb144e0c02410ca1f103e147c27347f7935620843fb490993020e642ad448f84722422170c48f05c1188e31189b088bf1ffc48e845e95df2694046823914bd2bb64548a2d8fa203da388cb4f134a269c5b288f905a916660a28aed0345071645a8a2c807f0ecc3168bf116a218a42cc81c518420f7401f8aef0e212c6e40d848908e90b7e15782de962b148429f4b098baa0a2421c4a958292110c20d42df952a0b7c1f489ae86870f2c1a14af59366256457a42df952a129416f4b018b8628ca4f1c14b13c52bd63d784de95d7050c2d84ad395a609f2574c81505552b4e59f89c100fd19d605f86748f2f021c3cb4a95935a2b4c4d98a9511da23bc07b4ab7860e2ada3adc57b0eb505562e0815495a712945698a3b12752b8623c830b08652b4e2528a50847f14e411f4225860e0c34112424f849e0dfa0d8c17d0f8a06c2334c84304f908a63b78668844b08a41124ab7850e0c0a28ec81512c621b456b43d38a3a0f4c1bf4a959366262c3b94a8993661b7c4c5852c94671704519829694b326cc3738a589183046c5444669918219a2544c0f1086129764d986df14b926362b58b2f1ab5255e0be8a8c8cd3260c4ab866885c702dc0ff421f843e0c2216fc17d1511061e0c3898c84831d94120422d85be0b8c49e4229845a08a414b415582aa084a0bcc1d302f10bce4d7851f1529032e4d382f3019610b2549c7750eb10a9608482a494ff375c313415b82ae056a53ac08701b128ce0438a3294c326bc28f890c94af0744291853e94a305f455b448583a6075415c423f890a08fa525c52315251676459859d167928de4d681490b62031420f47b1830a074c0ae87b08c2f1b9c3d786168b87085c2e14a1381e2045c161405d934a270413e807b00ba02d44fec4ab05b927b6308827c93cb0c3417e498d830a09f22e1c1490b6107ee62983bc83cf07ec0f3853e83df07bc2e1432d9a9233c419642f793620bdc24f89ae92ef26cc4c58ad2894312844d84315934a2d3c18a494f9a3a1d5a493c7230c820b52481c9b307d6147c29f46e185aa1b8448149078c1a339a481c6410e45235e3d6810c8fc71eb43f142f785ee26ba3d9c2390255188e1f88a4c85ef0bdc31186e3103a03da3c3c68b01bd188e3c387b30ef60bdc40e8821105e030446b89b1131e208c2318461142a18244fa89a501be28f414f866d0c4609f2403c73112a20a72402c805100d235e4d3860291a31dec11e8a5b0eb11ece3d982f70f0e208c28f82cd146e26c23d9c81f05ed1e1e17b881f13651dc60bd85b88e9b26a467e830f16bd))) (q (ReplayFast.packedGroup 6 0x269401d848909a601ec25e82390b3202d451d829b0cea11bc05a807b00262bbc4d5881f134a00ec244805d0472134c25e806f052e18ec1dc86070f5e256426884c51476009c49f82790f520bac096856101ee03cc091866316e5009e3038603134a08e406c80e301ca038430b8026819328f413e405d80f6269411c80b500ea134425e84d30032007404b805d1382060415a8ace816b269c30140718912006400d8aca802701d4009807080ff016c17d40718f9a1f244d485f50c0603dc4d289a7053e06aa009c07b097a134c4c780710bea269411c817100f6263c03885f5134a08e403a84d1097a13142698a3b011a02d40608603134e25fc009807b0bea269404682390182180c4d384d3097a02d40cf401381922cf4103808d0192180c4d38607018218244f3855d135219a403f80e90dce185c2ad80f1023626640094207953e26ba0b8c9ab0ba2256445987ad011e2ae438085b3113a1824303820316b6278c12989a70f5e0dc40a686ed0b7e094413085850c2e221c03c83a901d101c60388603134d01c60b8827900e220dc4c78945106a189a038c81f135601ec26884bd09a6269411c808d0742242405a80710eed05c6415881f135624b44a0807b00ea134425e84c509a6180c4d38171131e251441b88350c4d05c64d28239011a05c451e89e7016a0c7440d827d1382122c48a802f0f02067c37e8908835728f4334419d8e3a0a5a0b8c23913a901ee244807a81ff0584124821280f717d44d280c1040e0ee40d589ab046a01d426985f5134a180c4d38171035626ac332881b135e134426288fb040e223c07f89a900f609e436f84bd0a7214ec51d898f020e12ac3d180c70ef612540df84490f3206740558436846b02344b541ab840e224c446888f0772180c4d385f5134a181c0608609135e03fc4d4807b04f21b7c03a84d1097a134c51d898f12be1c3401d83ad0bea269410388b30076224c446888f0772180c4d38607018218244d780ff135201ec13c86df09a212f42628a3b131e06ac0c082b50c761e7c33a8235020614cc25580e501c20d1c3d1880b110a0e9211ac9a5007624f20d5c2070772180c4d385f5134a18244d7817101fe26a403a84d1097a13142698a3b046a10a4382807d103609f409e829f07ce06ac155442980ea180c4d385f5134a025c51e827c875b1b5404785b5139225ac11a881b020614cc15a83470f3e19d44b080e501c2202c2b443a592c215a2155c429083d08d630189a70bea2694060807509a2134c4e4896b04fa040c04b42078c06269c30380c1135e05c407f89a900f609e403a84d109a60aac40f895f0e1a2a742c7808f13921e9403a84d10182134c30189a70556207c03d82790e1a2a7404789c91036257c2c785f5134a181c30489af01fe26a425e84c50a7214ec51d802f0f4e0eb441c85a90f5e0e944cb8495089210dc21c866f052a08d410343a5934a03644b58237074a12540df8449059619ca41cc3af02320a5c15a8ace8f4f17d44d2802f02e213440608603134e0aac40f807b04f21c3454e89af01fe26a425e84c514761c0c07887a3047212b23d2c27d053e025c3e98b3d10fd1e8e30189a70c0e18242d487af0be20c5a386c81f0c06269c2fa89a50c0e030430489af02e203fc4d4807b04f21b7c03a84d1098a134c51d898f0cca23ec1ad8353069a25ac08184ab012e0fb413e87af005e1dec2f880d1105e276a155c603134e17d44d28607135e05c407f89a900ea134426989ab0cca0aac03a84d30bea269430189a702e226ac332881b135e134426288fb01821b7c4c7802f0ef61e6411c878085570aac13e8839053e1c342a387d316791e064d280b309561e5237ec0f10e05187e044896a82e3187c07f89a91056233c4c7817115da17d403d84bd147603044d783b9134a00ec24489a904f203dc44987a30a6624f230fc9a70c0505c6244877b0bea2694304882b00f609e436f84bd1476263c0b886030d12269c060861f047a26bc37e83b9142e26ac54e82ff0a661ebc50b892113551bf64d786df0d1203040ba89a509122dac18b8533935a16a413984aa81ff14cc07f89ab0dfa01d426884bd09a61994334800f012e20e404483628a67269c30140138026027c052877b0a651dde2558075012e0a5c4e08a9081ff1e0403d8a3b135e12742c4811b05e60a4c4af8777105617d437e827909a2131429c853b079611f407f809b072a21c4039839d0b1e0ee44b580c081ff0f2c03a8097052e19a402380ff0c051e064d386028eef1bf403a84d1098a1e041e589af052627e454187768f03269c3014777812e19a615c86688dfb17d44d2413f894a0abc49d407b827e26a426884bd098a134c03d881f105620d44d58603134e0f2c5b080970bea26942ad866505721bf22d6c68d08dd01ee2fa89a50c06269c09f89a90b5a210c03a807b10361b7c4c7877709121e043bd87988f0328ec1f1846e8eef01d426884bd135620e42ad45cd935a12042ce407b8c06269c2fa89a50182134426980a100f516b609f82af1351167651a89ac868f256c3d789528557026c05085ac827f0aac1a389ab0bea134425e84c50eee0a7c04b813f0b3a0ee42e6459d8b3a26ba3bbc5f5134a180c4d38a3d095d1db645289a68b9b180c4d3860903572694081881f0182181c07b896b0f5e1ea403985f0827f) (q (ReplayFast.packedGroup 6 0x293c53046618cc2151a4ffc42d058515de194857693df26cc40c8a5c93c326c415785908ca7120432949d599fa26a4187875293a709cc14b49c983960eaa180c79b0601235e24b8b468c3326ac30c83e286ff09341bf468f828a235a1b0c3b706c1186613c85c8868b26ac30c868f04f20d124c8c5db0955252e5f4865912ad14fe455862e89c7138c51d853e827f26c41dd8a3b027d1e9624a849b1379194e1f887a481171494045829682a3054432944c7898e28aa386c2af0e1923c602182968ea323c421c474f84c21f6a0bcc40502f118a63a7875115a23422312c51f15450c9619289a70c050c9619289ae8b3709f42538b2084c30f2c051828d04c10c962cd8bd7064a2d341d98a431296189419289a50bd118965b286250c522fa40be89b0864b166c47c89b102fa0c945b28602864b03ac521894b064a17d24b1c3b30c51166e2cd80eb16ca0ecc5a785e88e4b26c424487a68b372f5c521894b12c62fa4314860316ca189447c83250be9098e3ff87fd04c6166c392496392c626c424f896513620ad44d882b3167d25964d8848908dd258e4d783fb136116de4d580df0b6d0e4e07881190725255e5f88b50929b037c539494b83a2317c593469785661a5a4a2c2b513fd0f464d5858f11720f42263c52b1302131c53144cd811e13324a1c4a1093e19fc35549418d1a2a32496c1811519248635f827c8d9726ac40a858e871f310462b407982a22cc2035c06b00f20e3a362cbfb17fa1b1436589be914b1b44452491b95562d021ddc9b1094a0abc1dd4829885a0c12089c3c5022515de28f8828836f15dc4d94039807206dc0cd43619356023427e83608b4b02b40d1447d82962b72227c3b700761692224ca4913610d9623e8449089e265a044c9ab01120d9244cc899135d24264d2823d007603420d9c48903661bea180cdbf0f060c02475c3b915d919464d6826d0bad00ce01986510c9a066a21ec9af092a10f425e4535893a128429a882f11cf1f4405a48e58286005c59f84f9140d218643089aa90fb22742c7887d053116264d7849d07f616222fbc5f704fa129c41dc26d1075136628f84d88513008401189a9055e10b4144849d058515de28f857691b7060415a88e691b326b41f5885f083d235e0e885b0914b1b3c578899e816b02d44d4488f934a040c55e488782fa1eca13ac9ad04ea110420e4331866226ca440c7af14a5210e28f832911f520e619484de904b26cc4128af486631ebc4ad8330884314142b443ed87da10820f7c1f503dd1de624484af0ef1202e240892487cb09f41fa83e48fc326cc40f8af48c77122401d863a8fab26bc1f488e487a31b541e8808f01a11f0e2c08d5a872b0a4c1e58394884326b414b85d508411ec617b84708f4f26c424f83fb08e11e9613c88d68f4726b424083ec8c3f2694255861f052d1e4615a87d48f0f26bc14987908ef305f44754777934a270453246fd935a29f450c86fc85030a044d942e7943609e41734651806602ca168c4f905a226ca2e2c0130b890dce1b98bfb035a0c845eb8a0917f90bd64d386511349096e12d89aa81970bd406546bd944a1af2393c1d111b100fe4c8803e8e3b292c4d9460f8c1e26ca131c2630e4d117e22f89a88e332dc44d8470d956e26a21a1c34313511c1624f89568dfb2a544d646ed855e2b82375ca5713651b5e20287b08ccb1a243c343bb94a226c215bc3bb056d19162fa86448c9319244d9466395ae26aa32ec40503ae25f2198c9b30cba2a1c26f429b86620a6a142c2ad05090b8612182e0827f04fc4d8464b8e321c5a1bbc33306ed08a648d82288a3b14744d54621839e188215dc2bb1085189e0b786ea8117022c1b145d1803a00644cf45998046007c4cf45878a520e2a2aec03b0f810e664d5827107321de22adc6d71355154e1d3888685f30a2c0ac84aa80870c0c02182f88a7b26c42c38a0508e50d861b089aa8a6709e449f44d392c625944df44c5857a1f82141c267050512f64d78439140210d2210c2750841122e36f895b0cb910be4d582770f850d861358360832719b432f86910d5d06460c9819101a1084e24489ee80db01e40368212844312ac110899686cb0e741b243ad875a26ca132c29104c910a606085f50b790da64408a0d06d10ff64d9898b10560eb652c8a8b12990e964d883b107fa09f21d0c95916a50aae4d8818508120dea14dc083013d0a16147826484c3005c00884a70a460e22129cb510cb2290a128c94b085d08d624a849b132d081e4d48a13060e10ca0d5c9af16120a5a0b8c9af0526192a0adc267050904b64d6829704e614f2074c6df0f3103964d28037020a034a01fc03f1645038e1e688cf071d03264d782970baa056a05ac8cf0aa5025e6ae856a80f72694135827113820a5c25589d280eb26b413b890a80df2b3c14b405d934a0edc01885728053116421b401380f6004c4d684bd09a601bc03d801311b628ec4d68481021a046c03a84bd09a617d44d28a37010e0a5c040881b00ea006404b80b5002626b415a80c9005a052c2408239034600a402e40c9934a17d205ac27d010226942fa406f93c626942fa405d8cea269c3014013802617d2013c297085a0a241614013816a01d44d2801300f612f42698097010e279a009c013134a28f42574013802628f440d4013934a02d403a89c10192) (ReplayFast.packedGroup 6 0x26b427c8a7c9583241c5604a938ebe2a4a396cc4b0e5a3122404c02300422aba0d4c17b031a20220d2c1a503522022568c01900362aba419c9b310660cc251cc425120e10f245dc9b30dbe0b8c1d0406b9472267a033c06700d602ea1b0c9ab03a60cbc1b0454191761502565c3290a4a172a1e1c5990785288e01d83b704ee113c5118ad4957b1f7c13e44d995e6136255bcb6d14a12aae3948d3894af2fc452b4aa9824a192a542c29b0cd1283636f89b2906f2d0449747918f722a1221eccef08790a064d68a17050115fe59c8b6c887b283421e45799362295438c438193620fec1c04575893e1f3a182c9ad04ee1e4418244e79366147c1fd84e68adf15d46eb857888eb12bc23a448b9366122c2aa88370f5d0e2e0e8856e8133269c04c81030afd0466078811907152a964d287c10fae09f2036c06d0cf92a8e16283e306f52a7625787bc891f09f440d848e884f109c4d94a0b935a175450545e98bd21dfc5a7879917ae0eca4a9c81f12a516960a285a4952b13e45804a85861e109253ac6591672196462f88750b29294610e8aac860335343ae8d5f148210341804595984224b22b5c5950ad5146e28d85131379290e1b28436946b0f345394a31934a040c53a4a2f87d226ba501c63f1a8a3522318c9a7017e18c2440c881136527264d7849f0fa9268e5fd8bfd10ee27244cf45ed935212742f64967871e308445545c599de259a2b2c239029612041c8c17d14050e2e1c58a2f0721090e19483f10b8a159206dc03b077e090c06d466b8eb22854335494b890206044a3478d8cfe2c5a319ccf10c650436240810c89bb208c40f84dc8b2b16543c648a586562a92171c40106f628c44d840c5818a0b8a41fc49f1509013e240804e8fe305f424487f087ab147c1ea480990120c3c4d445fb8766252c5eb45cd81460e5228ccbe9148511de4528b36887b109451a8ad11a090e8e699883f1a690c1613e83f50b990bae1838a5082cf0ed44e7416586120baa07ec30704e60baa03bc047060901ce4d7829307d227e403985d5093a180c4d383cb008e0abc186830480ab12042fd402580aa0092039c603055e269c1e58073049a17d406089a3134901ce4d7849d05260fa428c843d01fa2a54039807707460eac23b847302ce05942fa80d501812a5654a89a50be92a5633e89a681fb269c1e580fd01812a461e688a8950f207c50f81b694d71a245474a63936607443a44a0b935a0fa420e45cf9356037c2e743b387662d4456d8a0b12c529862d4812c93771b4c4dd4a598e46267c59b492d96da2ab44968847843a211a52bc1bb16a1293e0dd8b3693f326bc24e84bc90db26ac4b486d4855726c424f82aa8d8f147c14989f8885721b421586c686ff0ca41bf4a198652147c59f8a3689c326cc28f84e08bdb0a4c1e585ec8caf195c3d045ed93520ae42f6827c86ff14840e88a3683db0f3c1bf41e183c207b43234625879a233c3124805900a21423c4c9a9119e1e22423cc35166d1ef63de89b08e1f1dec38747bd8912211a20fc49f0361106e20f8a190835109e59f874880c7018c3de40eb81d62d4456d8a0b084d290e52e8bf115b6252c5eb84268e8718dc59c865917ad14fe3a1853e947f21f44758745071e290a0c1ca5d030528d668f8af6925f347c57c47579a3e1d5a314c92f0c5128364978d0a8d871b0c31449678d86342a1decc55077924b662a8b2286e70dcc616490986e630ba005c373001506b60d68c2c91d706b4617487d835a002a31cca3f0c7118de51f8c2a87670ecc31b462d876618b2075c0eb0c6d022e04589aa8807005420145f790fa26aa158c98f11d5061615885f6829f053c4d5413b830a04ea46bc8d7136123960bf8a0c907724b44d843a1874226ca412c7671211122e24589b2855b0ab441d454192ce15023a4c749136505ce0b988248e4f0fac39345e58b8e1792271c4e313651c1600788e486331c144d8425394b617d45a7860318be0ecc31681ad134e2d9451a88f904a6293c18c86d30c5e296451f89bb17ad14fe3a2853e948718bc18c453f8a7e0c622b3ca4318be159a521ca5717ae0c840d68a4f148603ac5b283b3169e17aa52bca57035a18b407583b316ca2d3c2f44a578016295c616874518be159a52ec0eb0c5929666178c2b045d295e43a8c20871f30d4320838e94a309cc2194a4f801630bc3a24a35934e2d9447c818293cf12ac06d4927955206f40df8b588b1b1dec2c647dd8942127c353479d8f4a1532201c4030fb9145628a879c87bb0f7449349d9879a276207dc04d01f5170e0e885c293af074c4f343f987f2275a006c015001a2cfc5a2473f818a16c22cac73f0b290f9640d83e490df26b41f883e30b9a12bc58d47bb82361062318c9a7052e12ac02080fa8c2b0aec51a43e781861eea0a7c9690c2904ee09d814f08120f9a138c271091218c23e1c75914b51a1e250849d0d0d1e3669a89ab0e7e1f0a3c4c9a90f921e222f2c5b50e3e21bc2f246c997f62ff42e886c916251d363a6878d168124864d7820d1241287e50f8a4b930226ca524c9b309f20fac0e88b14946f13f4274c4e300260fec274472996822bec5688728885f26ac1db842e86c326ac1b08b3e946b0f2c2cd4903936613e44814a17935a075459f826d1639284e28f8388941b102457e4a098472176a502c66f1403))))) (q (q (q (ReplayFast.packedGroup 6 0x160444441bb8376165226ac66d09a9196e4d987910cb506a658980f90352254456340c7803a031a3dac9af0f3712744a0468584f605ec34240ff814614a407f4791951615523c7cad103522c4a3c1c783161504565b289a70ba2045220bc62d076623ac0dc822f0c5e10f42128417007d0e560dc8c3c8143147c050839482ef06fc0bb47138b8e1c7c389451389da144c274478b8d1a28523c1c80915c91d963518da48ec7160443c446d894611b23a8cbd703723084171406b92a201aa321c9ad029613e45038643163112462488aa6818f0064063474d84fe1b94336864a8e8f0a4c28f843a8e8b26b423f8a0a804f009c4d4406b8e6201aa39dcd4915a22cb2321c9d3135a052432183008e4b1c944d84739808e0c342c942ef88fe0abc139830705dd1c9624e8a8c80af015c0cb47099842231c5818a590e5a25c409844179012069457243bd83f6211c1de435386a6105a368c66d06951b3e3a68d3887bb1ebc4a94115822a0f72343c7b70d0d1a864d285f48d0b30843648949166e1cc439142e38d0a1a8455b891705c51aa667d89a915820f5a352cdb90f091a8e22289ae8d43294434246238302188a34fc987012e231c59a87348d33162c3544685986a30f45568807125917ee31685fa871b26cc41a8498849f26cc4ba824e855709f4452838c849f20642aa408b81163412033c8050f6900e63018039135a1f2c03387650da62882033c067049e02644d88039135a26bc1f489a70c22262c4c782ab0c1d02664d9898b0131198627b8b568c9f26b42488a60849f180c4d585f5049d18e60dd89568c6f100c1c243419a9206a459641838376060a19ec341067a1672298cdab0a61176667d89a90ea6241c36145758f1e37321f0c3e10f05152e3cd87828a631e6c6e0452d9a9e3582293cd4d0ec5142e6a68d60891721f43a3446990fa1d12005c00b0e891176700878a8897380439d442b9c021ce220fce030f15106e701873a8807380c39c43fd931626ca1fcc751135d0a0614089b2879f21a421543bb8da62a4a1d8c94b13610e962ba89b0821b04344d6438b8666100a15bc539056d0d9e1c589b283db149c0f6433187f226b2180c41b13590b964a389b08277074c09d42e3837218e212bc1d311c905ce0b78172841b1e4451c41b9876618da0dac0810bb1060e0c18b50836715ec3ae4121923634e204cc9b312ea27ba01cc039136101ee3698aa8807300e4033813f07f900e64d7849f0072019c4d488cf15d21f244d586030182296c3048607134e04841fd807b02c21484234853104920a6c08782950ad2200c1e788a7013226a43e48067119e26bc1fd849f0a620a542b481610a42043c4d3824908d205f42a086a50d32247c28582570a0a0a8420f8297009602dc32e820d04f902662a58053013101ee03380391352181c3e4807b0da61dec3e186f90c961a9433680f70d4602d204cc099083d04864d986df066100e64d8806707fa04fc4d7806707f60b8c303803900f720bc34f86a1016900e64d78179135e127c1fd893b056605f424481210da617d429c89a905c6019c467803b0366184413e89c110ea1dec46881b50f8602cc01c819b00f606e40d388150b660ee42f187210212146c0874121935e05f4392407b807626ac1db888f065e020c30f807b05ca04841b342e3857a1c62127caef134d06ce4d3860282270edc54d40db84ee2512063c045083d019e43a88ff1316019a045c03f19dd019e30186cf11fe031c4ad89b102fa019c4d78529134e036c17181131176193c4d5898111f6022a089c9af01b626c40be838081b723fc4d385f501b6207c57789aa81b726c447f8013018e1b7c529849911de03da063c9ad0f961b3a045c03b02fa12dc3f881b30115019e30180c71356019c3b289af11fe1b7c36789b1134e262c304811312b618443ef80db143226c206dc48b0c0e22043d780da8227093c4d889af135a044c405424f82fa26c2089c067131e26ea06dc8350cc21a143848758818f23fc4c589b111fe1b7c4d7881f0fe6031c24f817d06f5031e4c789bb00cf23fc4c58603136205f43678489007606d4129852d1b722f5c19081bb135e127c47f86df18be35144d38b650c2203ac36888eb16720e3c22e862f018e380408989ab1a6a16043ef844b12b60b8c4318839049e23ec6eb880b06f60eec1d88d671b4a0e944e083010106371c6e480670e8212ac06d444b8a5a24944d74113936205f424f88ff0dbe207c3f9837a818f26c4296817d070226ba033c3b708960fcc03380c7022524964d8817d135a12044924751852e0a2c3a8452d8c06269c29689ab15de17d256dc0a1145514b64c788ff0dbe26c4009881f0a5a2b6c3e586ce95b726b424c88ef01ed061e0c3838091ff21d447f4a97969e2cba23bc4770e4523fe47f860280cf371c22583f301f20d941e2809b0756019a47fc9b1136626bc0be86cf0a3e0fec4d38611091226cc3d9855d094e079a3d3c98f0f4d1b4618a85f4879f200c40088a711fd093e1e7824e8a8326142a042b7890e0ada367c9a50be9087e10f842c80d71b3c368806a860318a451c857b060110162ab8a9682a710140a9494d8c12253256bc9ad09f22b5c09643ed935a124444783ec947333ec4d487b9147120e650f883882d705ac42f43c3987a18dc1e18b388e9b33c4682874c95af) (q (ReplayFast.packedGroup 6 0x30416e42758efa107c1c2840310d22b242068879165a0c8c11c82cd0dd614ec0fe80c105a60b72135c62f147109965eb803917d22d3c47c89b30a42317c192803f09c6111c5fd8bfd10ee07f4277853b039625e4169882c844326bc11089ad10ea0994159860304d6269a132c275135e08844d6887504ca09aa13ac9a70c0506364668d45031909ae35f8621091d08864c586df1216207c110860915ea181a110c98b0dbe26bc485881f12be14a43f98603134e088413a8609057a08f409985f5135221d4244803b0182181c3d7826b01ee0a7c51e84ae84d71ea42f886f10caa0f441d4826a84eb088411e89af135221d4485881f0dbe262c3f980130c06269c244803b0a5217d429e882707c609e430486070f5e2a3c060813301ee28b42f886f10caa271c135c2950a1612aa110c9af10ea1b7c4c5852904420acc15a87db09d21dec3ac868d096d08864c5890b103e1b7c3f98013104e1dec3e142138a7a0ec41f1826d0826063e3ed84e882e726cc05185231276172a099c9b10266269c3014133935e05cc48589af13660a6c0c783fb0a420edc09982b3056a12bc23084670fb6057c0a98b15021e12ac1ae8194826726cc48589af0536063c29d83fb0a420adc01d83b713ba18ec109826b06b20d341ad881b09c6075c3ed89c1159e17d4068896b0c3e08dc084836502b210dc09987a5044214da0cac0c10bea25aa0c7c9b307f628443248359095e27720b9c489076e242c36f898b0bea207c3f982751216207c4c586df02e6180c4d3818f0dbe262c485881f0fe614a414d819482e705cc29780f684eb26b43d1844f0106180c4d380c113d609d430f41958026122447382b3056a1f6c40d84e9106a11c20c7c90b103e17d44c586df0c06182404689a70c0e2bd452f809f0026063c0ca88e70cba12ba49dc34f09c5242e4d585f50c062bbc4d348e793ba09ac35c45bb96660c3c59644798b7216ec5874069839201a2239c9b108f2125423944f7935a0edc27b827713d6242c561485181ca2684013450b935e05644e581010186065a069c71b01a5016e219805b0e8906361a0818d0a15202e47389a880cf26a403388508b3b202c4d84083935a09dc244808306ba1674257452f91de14ba497c1310e511cee38d80e48cab26ac17f80d307721faa0f8c10503e1142e6a28d3313562224285873b0ca907c601b830d03e124b6201886d1b7222fa492c4af0c99223e159888e91d31b1c47446af8d761aba377c91d0ddd12f6144854485f326bc2ea83e90faa0be425e48c793320d2a3f6c9af118e04c42dc85bb0036162c1a589430cde1f52353c7ed0d4d0d06699843d119a34cc4d588890a160d042dc46778bf62fa44ca8676922f233c3e488b311e3205445448dd824623c2426cb650a322fa45978676898f026c2638ab08cef0e5448b867687870f0c43286768fe30e3418b47b193620fc44d884810fe21ec2265c9af093a132a2d7c8dd04a1047645985af109902ee08e80ba8a5b21e4501852c9237207c59d43c396c603ac1e189a6851f0a3c334480b855e1274405432d9a660cb44d5420f841e0f9204bcbe917ae025a23bc809034a1b6423b4765965a1b64391475790d221b43b288be824333ec54088cd14721d5c520877d08ba0f242158869159204842064907881a1c2421541a19a661b3c6a481a08aeb372c3b285748c6f3524296840d0c6d1cd64448b2d081a352431bc411130e0f844da863686eb26a402389e4812f261c04b8d551aae231c39a8885053a0dd247fc40d0e132b2443444dd935611c426e8618865b222428587090659002e43e800a91f70dcc005487d8c7224223b8c87d12110486444850b1aaa355c4638d49110a04820aac02300360744124852301460552394c95d13191b664048ad10455068669981a08d3f1b644d5463399f626a4599872887ef18cc55542ad87ee0ccc156422f845e29ec3ab41a18ee2068434f46cf99f61b3a3b8cd331356261c3b8869f99f61a7c4d448eb855e259241ac81f106918de434841b0c6d1e1e3c384a691cb22146ab4729906e241c39447438d52241c3a146359b9618d226ac6e509a922ee61082e2914f0ca4273488f866609923e5c27b0f9622fa31cc62d0c7217ea43ec51914ba295a249cdd1092521b66e88a7e8c6b374431a444b9b9e112a20dcdcf083521a66e78a7e8ebb36b46de441f9bae107a22ecdd708b91cde6eb87368a4f253c29347578eae149a2bdc57b0a4d08be3ab875c837306e411747298e5224ba3a1c7291a751aa65a08d3a86eb0dd435442e38e860b8a0ddc743037520161fd880485cf1a0c17342ef85de27a2050c3350141218e5278150871700441c5474383061d0a423c3df0bb120e6317853f0bb120d61ac83e290670abc24e86c71053206c4b24111984204444a880789033062433947eb935625a457f46a78fd61a9a26ac4d504fd1e0e4d783fb13521b1c130849d0f0e17b236cc7a910d9184e5fd8bfd10ee184a36ac29514511ae64d8848910360b921ebc78307ad093e4d9895f0db2093a173c2e70da901de1498b49085a01dc14b46b595ca1b8232bc6b50d72195a0c1c1830bf5055e00f801b135e055c4e4480b94aa2592403c3cb00a20abc414480593660fa43f988331359200e4d9898b07191fc6240841503311f2e46389868f230bcc1fc45959a8a) (ReplayFast.packedGroup 6 0x4bc4d885f5169e21f41c7862f0d8633ec5408d33057e34442128641186a23e415e89a90c06213455688cd045e0ee403d818d1ace10342088d4516ca25a443a82c105ee1b4c3048bd7056636e44d786070fc20fec28f80f308ce004c085882f0cca1ea438d889d0b1e21fc13d877d04d5042e43a89b10da623440f3812a81e726bc1db89ab0da6182430387e113620fec1bd8a3d103501ee46788150b65018e301812f136221d451282b300c61a3403d855d138101ee4d885f510ea1a3401d8a25056a0acc5524067935222b43bd88cf00ce16cc48f891d0d3a22d403d40a78e6e042a033c9a90ef61b4c467880b001216cc2c5869b116a019c325406399ce33ec04f864118be00e409789b10bea2d3c61a88f9109a2ab44668b6517d221f41c7862f1502094c36186d30c1221d401d8bd7144a0ad415989af0ef61f0c46883bb0182181c5b580f30fc2018c4d883fb007615cc04f835b08ae12c415b82ed05ee206c3058471136e029c29d81350a26265a031cd33082e08bc03184671549018e5eb8b4f136226bc30386d30fc20fec4dc80c1134203e42b9808f056a0acc15e82210baa1ec4232817f1036018c28f84a9150e10e43d786d5062d08866738cfb10fa0e3c3178a811a66105c30386d30fc21da46b38db9135e26a46d28a410efa08844d889af0da61f841fd86170a3e0b32110cd45031a147c206826b103e0d1c3d78317044222b43d485f10d3e22342af83a7123a203c2c5867a84431da44d689690c12181c52d86d3103e1ebc1a38a6b062e25b457687a904c903ce43a803b018226844dc89af0da626ac22b84b11036295414f860b010a26dc39080b304e203dc05382ed06d2200c289812301e613cc11a8434825f180c09741759a6610f44d5824f08ba06344838132825f00e404f887517ae33ec6738c5f17d22d943b8838f0c5e2a0412986c3134e23e44d88db9135e26a43698641186a030452d85f5169e19dc55688cd044202446a28175076e22e41df8d331ace105c117818d081a104411b83e9088a1df4135881f04ea18243038a5b13621b4c3f08013025e209c468412f94b6182430386d30fc2147c2fa80c1007626c440f80130f5e0c5c43984730a7a1ea432a849b025e17c213ac95f1b4e2b244348737026610ac2b780131b96209c29e88bf11a20bdc30c81a104e60bfc3708103133d08de6b385f5169e18243038a5b10ea2f5c4d88db9135e26a43bd86d318be26b46d289690fc22b241fd86a5046e30d4673886910da1b2445f86e1034108de39b81330806207c00987af068e29ac18b882712da2bb43d487c307760f6c1324175813e26bc4d382210122339c67d864118be00e447c8c3516ca17d45a78677155a2334304860714b603044d88875091200ec5eb8be90ee20e3c3178a8104a61b0c6dc88450c76359c0ba844f04da11146998417045e063420684110efa09d44d789b110ea269c36984130fc2147c2748239046d09d66d38ac910d21cdc09984030856004c51e86b882eb26bc4d889a7013e08840488d6710ea00ec244863b108a35142fa80c11b7205d434682390e4105d66d28ce719f6190462f8039134e23e461a8b650bea2d3c33b8aad119a296c060887500762f5c5f48771071e18bc54082530d861dec36987c311a22dac4dc8825134212ac07c835b133e0a8c69986e10682105c0d0840d045e26d445f84110a9605d2135cd3319ce33ec46689a9186a107c099840310d226d40d086e10ba216644328b0512ba1cd2132c25b0b2d08de3908063103505d643484931b96042e2b78132812318243038a5b13521dec3698815119e133c04888b915da05d4344866d0e9a1f0c37a86f70782215c42c870e812326c452d86090da620144d488cf0c0e0304244803b0ef6211431d82e9012214444b485a9135a12ac18d8b6b0d12250441787d30d0d02462fa80c1136221d4244803b01221a3411c8720812309e44d488cf102a17d452d80c100761dec36987c311a22dac41280911342042c1ad82e70b9217942598855112625842c58680844310a44d5402b830200aa0a0c869080604ce1e4898f0709027e4d88221135e027c4ce89a70c05027e135822100e626bc13289b30a420fec4858815044212741578133135a25a401d8489057614f44b2817f0a7614e42fa80a30796132c2e688c502820b9c047809f0f5609e42c788b90f3e08dc2b9426b934e180a11bc237061109961108073135a242c40a89af13161b7c3f9852904421274157890d0cde14f450e80130bfe126407b4221936208844d38602844308844d78a49044226cc4d7852107f609944c782cc84cb17d443a89ad1b4a088413a813304ca2d94301426580722fa45a7887d17ae23e44d78d3318be09940dc826b00722fa45a7887d17ae359c6a288f919f626a46dc89af1a66242c1298ce718be09940dc88cd0c5e1b0c0c6857b081a0f645648785083e0e14201886910da371c6e488c9117e11544974275935e08844d9852107f609d44c782cc84eb08844d78a4910ea2f5c47c8221135e04cc699803917d2317c2fa8b4f10fa180c5b281b904ca09ac01c8be9121617d45a7887d1ace369443a8bd70c7e23e44d78221136614841fd8cfb1b7204cc699825319ce317c0dc862f0d8606cc5208265119a09d44d789b307f6371c6e4845308aa12ac11c86eb03fa))) (q (ReplayFast.packedGroup 6 0x110c4d3877b12ea23441e584ab01821f0c03b82ff1121016e301812f1362122401d80db00b6119c43a85aa80b7017c02d806100ca269c077812f089e21d45eb808b136600e42fa8b4f19ce2d9447c8be918be34cc67d887d037218bc540841704a61b0c6d38d67024226bc2228db9131608e44bf82dd0122269c08180db10ea04bc4d8848900760be423185aa812330d40488641072a03ea02dc9a701de04bc43a85f5135e26c40608239091200ec0a58a31107a016c0cb40fb9a8a2ab42bd8b0702e903be04589b300be260407d40db80be03bc0328ce704a6317c04589b3007217d45a789a711f22d945f4887d01b626a40a0887517ae06e431786c3028e359c15e8da71a6604bc09089af131626c4244803b03220ee416085491a8a03f401f85d1047228c4505419181de17d401d87d681df21d402f814713620ad4077848904fa206c2ae41478182339c1298c5f011626cc01c85f5169e269c47c8b6517d221f40a089b101b6048436f887517ae06e431786c3091226bc1728d67151221046d38d33025e10044bb803b12ea23446a280fd007e2fec0c483131462267a0a0c08b1366017c4c080fa825f022c4d981210dbe262c02f8981135a0e3429780f68243048443089ac81b7017c4d8832b024226b423f80db07ea180c4d388a5076e0c9c170881b060a0cf42388501135e08d40ca4121811626cc02f898101f503f64d48ce7135e36e4222812081f726cc4c586091102181a045c9b100be0cd4199808b055e03ec51d8829093a26ba07dc08b13c226ba031c43d00c503ce4d383cb066626bc2c48a0106ca057c25389c101f5018e4668889165a10346a48062814322242068db901422b246e380f2811726c402f88750076122419a83331036050402f812f065234cc43a89b101fa17d430183350666206c6b3853b0a721344244803b0b56369401c8be9169e21f443a803b17ae33ec1298ce718be269c5b288f9037218bc3618a81082e35142bd8a4117ae33ec4d48ce71b72022c4d88489124e1bea0a0c5ab135904be07e89a90c06269c30380c1135e21d44d8805f066a0ccc40d88cf147617d4244803b0ef6287c3d981f90df615740c884a7095e0ac433a89650cda014c29a410b935e36e4222812a81fb21d44d8805f09120cd4199881b007626bc35c87c1095d022e444840d15921a9420f8133080621a46e386c901160282079c6a50215027e4d8833506661ae440d809e80c7261c03140b19286213a050cdb9135e22242068ac90f0a107c099840310d221b46e488c9117e1154394409f826e12ba04cc9b108121782041c595031901f641989b080bf020c03e89b31362017c4d7849d055e122401d86d3013201f44d9898b00be1b4c51187f1135902664d58a8912ee02644af881f080214ac50e876b099624341e58293018223444e380b1150601dc2568a1b0251020e4d3860280fb26c402f89af093a36e41578039013e21d4244803b17ae1b4c3208c3504a6339c5f48c5f13c20fec3e785f50a7214ec0098a1d030205fc3018d67169e0304468845b134e2d9443e89ab1a6623e41c786770c5e2ab4361843d010626bc02f86d313620abc24e83fb143a03042fa84890f9e060401d88d102fe116c4d58603134e25a405089af00be278436989b1055e12741fd8a1d018217d424487cf030200ec468817f0c06269c29d853900fa26bc02f803913c2263c369877b13620abc24e83fb143a03042fa84890f9e060401d88d102fe116c30189a7135620543ac8769077614ec29c858907960a4c502836514e22dac17f83b913a201ec1e787e5001101f6144858907960a4c17983650606151442882dd059601f43d540a191d20f2c28f82f304f20e4c03b84ad0c8d020e4d68da701fa0a1422288290d8e18fc0d98a410efa107c099840310d22b24206887907ee1b844d180a080cf30d45968aab1012069435a4063882226d41f0810a80bf050403189ad025e26c443a803b144a017c34685aa80bf018c4d6812f136221d401d8a2500be119c2d5405f825e26c44d78063135a0fa415a805f13160a0202fccfb19ce317c04f803917d204bc4d885f5169e21f41c7862f1502094c36180671a6623e407989af00c626b42228da710ea2f5c6b38a251b72190461a860316ca213420b8aad119a08bc520877d02ea017c1608b4a80bf339c04f8cfb1b7204bc4d88d6718be00e45f485f5169e21f41c7862f00c6369c4d789ad088a019c3208c3511f203cc301884d155a094c3618a8110ea2f5c6998b65082e23341178a410efa05d43bd80c10da623443e183e90076289415985731372178c4d085d50c9e041c08484f109d61e94238881b00be020c0db4141934e180a095c77d1592042e20f814081071b4c01c887511a226bc4d4877b097210dc21c866f06960a2c0a384aa80cf03cc4d789b100c626b41f4809f025e21d401d82bd0ef61b4c1db87a304ee020c56a82f707de1f0c346868b0d120dec06f898f0bea030407b89eb032a0fb403384ff0a562b62079c063085e26b2031c063134e180a031c09f025e26c443a8a25056a26bc031898f131626cc1fd80f3076e0b044d582f708e205fc30740f3936226bc031898b131e21d4079868d096e139a079c9af00c6263c4d8898b00761b4c2fa88d10ae607f4273406380c60edc4d58ce704a6317c04f803917d2) (q (ReplayFast.packedGroup 6 0x317c0208aad078623e44268602808301dc0148d3300b626a43068cfb0072002c43a8bd70642317c2fa8b4f0bf628fc3a980091a8a2fa443e838f0c5e28e42bd89ab1b72369461a88f90082004c30186091ace2d94520823900c203a436786e1053a1912020cda50082002401489ab00b61fdc4d489af0a3e0fec43a8a6b103e182451a827f0002114414a89f70f7a206c55140418082296a03bc9a70c0501864d589690f5a1fdc45981e1102216d440e814f03b629da020c8f9001200e401489ab00b6002c4d489af0a3e0fec6dc87c90c1a33ec4b487ad0a8222cc6998d4510ea2f5c19086d30c8230d45f48c5f0bea01043018b4f121228fc5b2884d071e1d4c0fd8a390af60b346b38a1f148220442d988ad01d2235436786e110ca22c42fb86c4805317d43018aef134d00264d88009005226bc24e83fb0d1a23aa014c00b0da61dec00487c30df2281432540098016016c4d488cf0f921dec3698a5b0c0e182401483bb0f861da4004891f123a018445787fd115215a4399885d10b61632030c9a9099e1dec3698125137e1d344b787b70e261082014c9a9119e1f243bd86d3105e1edc2b4861b0c961a7434d80b4801318243038a5b1352233c3e484cf0da61e2400487130b8e1c7c4b78a770aae2aea005c9b10016269c301400b801619fc34680930052024400582bb0d121a2c02d89ad00c222cc06f80770be6023c1e589af1402057c042406193560244291800b00520aec14d85d3065219c4346874f04c22a1409c852500c2180a049c23908f901de3a7852305360ca40b985d30ce2004c3df4061808e0f2c051876d018100a6005868d005219fc4d781370d1203dc0008a3d091d010628c85e916c900a602080910146148c02d89a900161a2434580df146a26bc4d687ad00c2156c2d188b30be6023c2db83fb0cfe1a3403b85390a76030411c8a3d0d7e25ec01780d9095a0d940ac8029016501de005868900b61a2c02080df135e0fec33f868d1546209a030c9af07f6016c048800b0d121a2c06f8a3512d21eb433f80a30a460ca415b8b6114560cec421836f13362b7c14a839f069e0d341a8811d09d20f8c41787db08a206543188a1102b214ec521404193560dfc4d7403f903623aa005ca5b0da61dec00589af00c21e6401f83350666206c09b848e807f29244d7400b80b61dec07780770c1222cc4d6800b0db61b7406f80db0fd5002e30189af0122027c29c853b01c61dec07789ad00b601dc459800b143e036c2f9400b947a03bc3bd860900b6024403b8783135e030403089ad013e024c06f829f112e17d45a7860316ca1e645eb853b0a721f0c4b487ad1ace1f2430683fb1b7234cc45985230082240400582910dd6036c0fe814f0cd60ea41d783a7052e20042c585ae801708f45a788f900722fa462f827d103600bc005810310cd002e0058771037218bc4238cfb1b4a26b46998d4504f60a7401f8a390f72149c520877d083e04cc2018869159210344448927091226da020c03917d2002c47c8b650ee206e462f862f108e36944d685231a8a016c6aa836f0c0a1c0c3ad83c50ad20a441458a410ff6200413e8ae5007e28e4444840d15921e1420f8133080621a46e38b1307e60d94020824701b903a62968d49081a2b243c2841f0266100c43487cb10d9038e079899c8127299c4b4854101821f2445980a30a462cf42f9866314e60e241b7808f052a220c3358092813f1dec3e1823d00b626b44d780ef00ee17d41fd88b3013e287c19a83330be6023c16487bc813f26bc03083fb0e55024e2cb83a70b16117a030c77b0c12181c060805b012203bc03b8783135e0fec45980a30a461b7c009881f12be03a43e18a6707b628d411e80610902024c36f87c3047a03a440f80130bea0fec45985230be6023c04f82c90425024e39383350666130426d881b0b5204dc23884dd094e0f8c0178119095901864af881f0dbe016c3e488b3135a1eb43d7834704b6018203bc05b0ef6148c03b85410ed226b43e186e9048501de4d783fb00b61dec04880ef012626a43e482b706520a6c051852301c6263c4c58989080e222c32484ed069e1f0c1b782ab0ece1d7c1e2807681c726bc02d809101de024c4d482b70652028c29180fb0bea0fec3e483290146148c36f8013103e299c5398a3511aa038c4cd839b072e0d3c03b818e81f703f437486db01f613a207ec77b0182016c0488093135217d44d7884307f60adc194829b0146148c3e18799047a2acc090853b01fa04bc14f81d702fe25340a98624825f26bc155827d069a067c14889f508c20942090c0a3142219241aa834f06ba1cbc15540fd935e060401787950f0212ac1b2845902b2153207dc34f01c62532049c0910536028c29182bb04c20f2c30a874f0ba6206c09c8acb0c06030404940ef93560dfc4d7409181de26b403980911356016c57489a881df148c04889ab00b620543d6855b10e226bc1fd80ef0576173424e878681df016c04889ab15d226a206dc6f30dfe1f0a048c37f135d022e29d84a307a5021605181d880ef0604051807703da11c423d85a080ef128424a849b0b420aa41cd840480cb19a450080850ac50186454858f04ba165a02fc23d0f85016e4d88489011626cc090895f00be260436f8a8912ee26bc200852b025e016c15782eb14461ed4265849d0c06) (ReplayFast.packedGroup 6 0x273c21f889e80cb12044d783e90d4222642a6881b11ee11c40e1816a80bb289c50580550a2214242818279046a00ec550405b935e0a2c2d38441118d01564d783e90faa032446f403d807a1dec5378603134e262c50a86070c12001c3d783a115de26aa01ec77b14de180c4d3898b0eb208f430380c1142a18244d886a10a5626b40a58645007a00743358035009e01545ae80810696206c3368848807b26b424086a1135e289c505850d1356207c02d83b90079016e4d689af144e120450582790a061424288814b07d208f4350893f00760c4c16e8197052e08d405688e2807b00ec3eb800a80670abc51c4007800e0af404f89a9126e1a844d78a6f1362004c1fd80330c06209c3bd89a7145a1f0c51e829f0cda197c11e834b029a191434887b30302206c01d8489094e056c0cb855116a900ce00389b1135e0fec00984c4800f180c03286a1000e027c4998929126e24e44ba89af14de14ac4d38a3d1362004c02e8239006600f423e888f103500f66d286a100b630845b28a5d035a2f5c07588ab1352269c62f88390c5e23e46b38ce719f635146dc85f5169e2bbc18a87511a6628e42bd818d1482103456487850182339c350805b16ca2f5c18a8c5f134e23e45a78751119a2bbc6998da5047208fc4d783fb147a30846a28db914ca02240e881d3186a12bc3bc8be9104e019c6a480930ef6122401d8239011e078c17387b3032e206c00082910079024e4bf809301f208c404b88bf1b9618d405340898d4208e45328aef091200ec11f89af07f628f427485150126023c0fb87b3110e158c0cb868d103612bc00082910ef600f41734033891208e44d587ef0fbe0edc50c808910360ad4019403d81ee1c0c442803c81271224350803b135e25fc16e80d1046a1c6c1fc825101660a4440d405d935e26c41fd80130d42269c51e8065013e26a44998929126e24e44b9896d14de14ac30485f5144219fc11e860701261354000805d07f613640e9881b1499017602e876f0cfe1dec45687a914da15b40b186f1120a0a5428788c680bb26ac046805d1431024e1fd8a3d135a223c26c81d310362932042c6d7111e09f2032c333066a019440d89b080cb027c350800700b6308449c89331352180c5b28a5d035a25d42fa8b4f134e23e40c18c5f115620e431780c1065226ac4568d3309ae134419a8d6719ce33ec4948d451b7225cc4b68a6f00ca13441c089ae80cb2fa44d88b2f1176233451c818d0af6103420880650f6608e401d8489028a04f43228475094e12bc1f188db159e00cc13c82970e362a84070811880cb1dec62f878d144219fc3b0876f14da20342b6891d165a0d2c23c8d490e161c1c4c38c35189626d40a8872300931e14585840b00c9001e0608933126e24e44ba86a1135e29bc2958239010a0ca43f7808d000e26c41fd82b7146e060459f80090c06269c5af839b072e024c2fa8048800f1a84042808d126629bc49c89370fde08e44d789b107f60adc004800707360e5c04985f50091001e00386a11362021429589af12ea08e430189a710862d7c50c802f091217d43c040498a4a067c4d388fd0091024e3508239135e051406281ff015e088c3ce40858d42001c11c80b5013e26a44948939135e26ac33184cd0c06269c51e8a350126120c488890f1362004c1fd80b714de18243bd89750d4226bc295868d02fe060440d86070f86129c4bd808500020a4438180a510f6084453b40b78d7a11aa049c939013e26a44d58603134e1a8451e8929016a1fd433181e50f5a001c11c8937063a00ec4d884890f8e06640cb868d10361dec2fa8001146203dc01ec62b0da1001e05a80b7135624a449c87f50cc624cc30181e5116608a404f89a9122a26ec49c897312da22b42fa86070c120dc42df84fb0b0a001c35084cd0b061a8401e809f135224dc4ba896d14de1dec33f84d5012612d42a940078fc61ffc400857d04c6141453682f50eea1b3400340b7935e02d449989b107f6004c3508a6f011a15dc30189a7144217d40b6823d01ee000402e8b3e816b1a8405a8861135902d605a86a1011a26c44d789ad07d61a8427b400d89f2003205ac9af135a027c4d48933125224dc49c89750d4229bc48d85f514e6269c1e68af3016a26c426d86a1001224cc49c89ad126e29bc57989e3135a24e435089290ca6033205ac9b1135a08e43298ab9019a21fc4bf8a26813f027c15789b0813f26bc4d880130b21024e3e1823d1389024605b873e80fb0b0c2fe89a680cb1d744368575014d01864d68da5119204aa020cda519f628e4444840d119a2cb46a489870a621a9420f892d026500264d88009134e180a005c239001500260048875135a0fc411c810d147a002e01d883c801300244d386028013002c004804107e226bc2c4840f06ee01f2005c05b001600a4032860900c2004c43a8041090226a40a580910d1a1eca048c03910ea052c11c89ab00b626bc30485f511661dec06080db0be6287c06f89030cda07ac1a582dd0076040c5664077961606941eb406590ea010424083f1005226ac02d88b30ef626bc11c84f9029620842f980db0d1a00ec0cc404181220104004805b00ee14ec29c88750bea26bc2c486c706ca08e40328377018208b2048c9a70c0501de02089e1135d010601c800b10ea2f5c5f485f5169e258c2fd8641186a)))) (q (q (ReplayFast.packedGroup 6 0x206c12b815d13e219bc3bd86bb0cfe0d2a02ec66d14421a4c1a5405b87f60ee411c805d036a26ac574823f0076122406b893d0fae0424083805b10360acc17488450c76039c0768297028a019c05680c3026a146c09c8463087506d611c808d14bd01ae610806a835f14fc4ea41ab97d2265445d4133826610ac0098402800f001c4d9406180260182050c013014103a600980e88217004c085404180260102031c01300c5069600986368343004c20f419f8026106a0cec013114d06660098366832b004c27041938026298a0c8c013084d063e0098902831b004c524417580261d220b9c6e7136505b611489b282d7004c38e416395c626ca0a9c54713650536009872a8283004c19c413980260b32096c01309c9043600985de81e7207c4d940c58bf614645a78b650bd501fe40d88f6809f120401a807f009e0a3440d4013802626c2054c27d15a606d2042c9c113cd01963888b0a8093040c082812c8027004c4d386028067031421d40138bea004c57789aa8027004c2fa89a48027207c37380071316004c4d680f312b2254c47780f68027004c51e8611010a26ba009c10d135a1a8411c814f021a1a844d683f10026180c4d38a3d08fe26bc44780a902821b9c009810d00121a844d68861103e0fc44c58603134e28f43bd89af111e053403288f918be2fa450a8b4f165e2d9445d8c2106e614644b3862f08fe08e43228ad709f2030405a83b71a6600cc01b89c5011e0ee429f8629020a000c61a886314fa36e43e186091ace369c00388e1026206cc520804912562a8445082330e2e19b44fd40498ec226b423f877b0dce0d5c024829f032612bc418404999f6262c35089ad10c2001c373895312aa11fc53e877b11c204c411c8645155e181c0608d6701ee1f4c57685070272165c4f98d45102e1c8c19687e9081a189c6738048815326a42f682af140202a448c414f8d1a19fc23e414d935a13e4350800b10dd02963bd8715135e0294509410d8dce262c3048007085226ac0868606825f26a40608645025d05060a089ae81fb0744186830701f9051e21682fc8013002435041418d42180c4d38a3d02821afc25741418dce004c3508603134e28f40a080010d7105061fd801303a215dc4d5898b0c0e18244fd829f0282001c086414183a226b427c84490302230a024cd3319f606844da8048827317d403d83b9016904de1fd89ad08fe2b5a097c2af093a0a24013873b0a8902d653280b4825712841bd412584ae27c433786ae814f029c4d74121803e006c4d6826d0e8904764d5886b0c3904662b089b28227073457540d7820a035a086c95907b902d64d680e50dfa02d207ec5c104721a3c519407f832e2ad403f40fb8b9222dc55040f391da2c92077c487047503ae11c817d0bba0672071c9ad0902052c3dd889e81c3144429940db934e2d9447c818281b3044c4d540d5811a0edc56140bb892226b204ec03b10ee2ff45fd81cb0b32184c4bc864d010e086404e83ab017503362888a26816f20ac4d940b588fe04b2058c98f1316004400a89b30ba6005c30789ae814f19fc14c87a10b1602c41a5409f919e23c2048c47707ed015e043803b09de07dc4de848d032e015c0df8135052e099c178407d820e0b4c28d84e880d715fc035405f935a02440a48300808722ac41c403d93661b9c003881f1316196a01cc0af015607fa011c0390d41001e011898b000e027c4d68773135601f44ba803d14de14ac4d88043134e180a021c9af1352127414983cb098e017c2f782c30086295412887550871027e4c5807d007a29bc29589b10ef626bc4d48293093a1e6c1f481710c061d644d3823d0c8a27fa03ec03d13520abc4d8405f87962b6a011c9b1007a26a415780230a5600f42008a6f135205c44d7849d05261dec06089a9138617d421682d905b60b5c2d6805f1341008e03e8245007a26a4157852b080205c44d7849d004624c453780f704161dec3ac823d0c8a0a5c1ba8603134d01f6350852b007a26a42008171135e1274011893512620a4c537807d11de23b407b407d935a218403e87930d1a1dec4ed864480fb26a4157829705de010c45c8a90804710044d7803d13520a4c295801d0046008418389b1093a0abc14481ab00fa269c4d687af0c01025e4d7849f07fe06ba035cc2103f601ac1de4093891611a43208c210359015e11c803500ae24f2044c67f0d1a1eca033c4890076065a032c9830ede288202ec0870206035202aca650e8900f600386a114de262c304803d0cfe1a3411c80551356181c3f0847d1359016e11c803b0912157405989250df501562fa860315de269a019c03314720f2c39c403d8ef629bc30189a713161d643038a150c1226c400389af0a5600f4349805515de26ac3f089ad07d2016a02aca6f0ef6262c50a8759047a180c4d3864515de26c4537898b0c12001c3bd860713561f844d68481029626bc40f8759007a1a4c30189a7047a030450a86a112e625b4295805505461e341c8829680ab017424089af07d226ac40f898b0eb21a5434987610c06269c06084a1148e247453684c304aa0d14047866b00a9017602e89ad0902052c4d783e9134e1dec3ac823d0c0e030450a86090d4204143358035127a02041c886ab0696014c337866d01ba09fc1da83bf11b6019400083e504fa126c40d81e913e2) (q (ReplayFast.packedGroup 6 0x308452e81ad1156060c2fa8b4e806f1a8451e89b1006e12bc23f83f100c600dc3508a3d0ef6016435089b1017e28f401b84af002226ba031c00b091e08e40a5843316860ccc141864507ce019a008c011103601fc41d88f50d76014c4a14059936209f444789ae806f339c35085671362317c0048c210c062d9452e81ad037e17d45a780db115618bc36184f903a6050c2d8801710c228f447c83f10d4635146b389af1b72065428f86d7031e34cc5f4878d03562cbc21e80fb00b236e4351800909f21a846a28d670b8608640398aaf026200da02ccc3500b200fc04881a480c3050c00b81ab0ff2069c03f405f8ef626c416f8a050d4d01664d78d55026229e41b680af020100fe6b3806319f6127401f403799f6018a015c6a102961eca00ac9b1036200244d684f90d420fc411f847f00b214ec30189a7018217d43228015135e01f405a814302260ed410a88d8802b359c4d68c5f0012308401b8be906e60314455862f002a34cc015860316ca1a844d388f90bea2d3c0d58a39165e33ec61a805f19ce06040cc840d1b4e26ac02180fb1482042a02fc9ad006e00ac4d48c351b4e359c00a89ab18be002461080c517d20dcc0218d33115618bc3018b650d42269c47c85f5169e06ac51c80fb14822cbc67d860d15d23514196840d021500ae01589a70c0500ae4d682ad055e11fc00486a107e206c427c8a3d00560f2c0c28b3f0e0a0cc402f842d04e60a5c0238593135d01664d6817503aa061c1998190806f1a8430189a7001206c4308814c806303040724015935a26c41f88349028609dc23f841d09f201d435083b7011a06c400a8011056a00c417886030246021200ac9b1135a0fc41a4814304ee11fc20e84f900ea1a841db808d03620cbc3308127006e00540548060806f1a841db808d135a26c41f88349028609dc27c807508fe06c425780d5006e2b1402c85f5019d06c611c86a0833314b43b189aa832f10cc57489c283033084431815d119a1d94073417b887209440bbc8dd060505664eb8668822f03c408b82fa82ab052c044414d935a0fc40418a170c85050600a82b3002215e44d740d186c200c44d5808d076e17d411c80d0826f021c1be412d83fe283c104410787960f52082cd45160a2222055c0ab015a065a034c8710cfa10b201ac035020a01a207fc267052d03ee2bd8a7b0365034e06085f51279031e1dc88b70ae5028e38085b301822762041c6a10aca26b203ec9ad09f20fc40e88a3d02d612bc4d78181159e04da030c9a70c05015e0a68333147a2a72009c6bf03a2148409684f50282004c02b8335095d015e01d8489047214f4239846b093608d40c582dd127a07cc12c8978808333ec4668da5135218cc020822f081a29045648785024a21a443680f9117e2b44585874303c205a2020c52d03c22aaa016c02d134e180a017ccfb119a36944d681a103ae28e467d8083081a36946a2857b148226b40d0806101d2371c6e4817b054211542dc8aaf008100b60ed89a90bea269451e88f9033234cc6a28c21169e18b40d68da5135a26bc62f85390a7628ec6b386bf0472031c2fd8043115618bc02b80010fa2180c3d4827d138236e45b2802f146206ac51c857b148200b400e8b0301f222243be840d0371015e02b868901ed015e3bd81db131e17d451d81d1135e14844d28a3d009608e435f85390a76030407b866d00ae0af4449803b01a605ac253827d0a22056c1c58279127e264455040578bea269435f8a3d01a6269411c86bf014628f40e8897b02d609f41e2871b007612bc2b9893d020e277c02b402d934a1afc13e802f0472270451881d10a7214ec4c7802d003605640a282170bb62d9c0478511097603ec03e836502ed00b6016829680df269411c8011030202fc3bb806e818f028c29081d102c203fc0aa8249018e01b410a8297051620fc19b8127078a161a069c181091212bc46d87cf00a61f72025c9a90bea2694069849f02c22484124804b021e01b40d840d381ee017633f86e30ef60172016c9a7095609f44e0802d01a618c20f0c1991a65027e4d484890d4200ec23782bd095e030404f88b90fad06866a28cfb1472020c2bd81a083b700240ed89ab000e067a0ddc40d0e7a06ea0edc5f50c062bbc4d341bb9b4e26b44d78db9088a06ea0eccd35135616040d941d78f1e2cb20e6cc5f1559072e0e88a94828f26a41578146810b02144d34167807612240948167052d06fe11c813d0ac506464d7851f07f604e20c3c9b1135a05d40c881d30c4504ae4d7818713620fec3508489047200ec35c881b095e04ac0844187830e26c2058c5d301621ef20d0ca41034106ee3be81b883431df40d041b98e1204920d0c8ff024904be2fa8a5b025d067e0048a0d12ed04ce099819f0895049609981a108b902a64e080a8821305fc092407d821201f207dc0fb1355012602486a0836f129440341b5905226c202fc05f0d41035e06b89a4805700ac35041a391d626c20aec1bb035504d63d383fc81df14e4077408b849a022a009c1d10026145a073c5bb0d9d016e02d83b9047206d44d58ae90076122449e87d701ce04d433f860707f60004159827f0e321dec372805c826b05140838109091200ec11f823907f6206c2d281a304ae030c0e081bf095e09f428d88f500a61dec4a1843681cf12ac31d82b3095e) (ReplayFast.packedGroup 6 0xec11c84ef05a6031c1848087048e19e414b40378d42004c4d889a701161224157823f006e28ec012802f044a170401f8013102a005433187d910a616ca01fc43301e2046c4fc40379362269c15d8037147a174a01bc9b1055e17844d889a705760744086402f8012074440a89a7007228241578489006e009451d8239007608fc0458015040604b425d813d0c4219a4017827904ce1b2c14b8871112900be04a803f005e0a5a01fc9a7055e10cc0b28697048e032a01cc2af091200dc11c803b047e022c00a808f010e24fc3fa82790dda10cc0b28997085a087c3a540378012074400a84ef043603f4101808f127e1fd457340258116122415788150012074400a803709de086c101808f127e1fd4012403783e2071c0e1830d003a006c00c823f102a00544e7816712f20f1c3318871054900ce15d8009047200ec0458489055e07442e980810c4212fc07e8b67040208141748433043608544bc811b092e206446b402f912a21c4331402d936a1e143ab8124802f28f400b402584f22c7a009c013135d005e157898f057602c2009c013131e1a8428f8025134e28f401689b107f604e41998016805b004c4c7851f13620fec3508025134e28f409c867f06661dec09540258a3e004c4c789b107f604e419983350d42005c009898f0efe19fc0954017936206fc54e40139362004c15789af0026005c4d883fb00561a8430189a705760f2c11c849d0526281428f877b037e19140db842d143a129c3c8803514e1005e35080170472191200bc67f0026180c4d383cb13621dec1578a05135e0a4c060801713560b7c53886b70d6616e46a28d330bea2d3c3168009184206b423486a101b622ac32c8be9165e01ac1ef802519ce1b0c3ad86bb03e22ca400a8b130afe28f4187849d0a3e0fec6dc87910666073401f40258c06269c350867f079626c43bd82af140a0a4c16f8a710d7607c401285f50182127428f83fb005a0b0c16d82d7127a040c0bd402d8cfe017c5394025879626c424e851f07f6208c0838790802f004c30189a7079617d44d789b1093a0a4c28f83fb0d42002427e808d0652065442184850472005c2558a9f004a1e5200bc0390065004e4d889af07f61a8400989ab032a030406840138c061a844d4804d002608e43224013801230842fa8b4f0c5a06b46dc8c5f19f626c44d783fb002e36946b389a716ca036c47c8a3d15de22ac0218d330c5e013c5f4805d0f1a06ac597802f1472339c07d860d148200dc3048c3501be03040168012806f34cc6dc8d45002a00246b3832d081a2b24352812510d2371c6e486850e822ccc01b404f891205e40be84af074901364d789b1009a1a2402780f700a1013e34686a1047226ac27e808d0652067415b853b06c6122401d839d033602cc4e680d8809b26c44d783fb0ef601840048c2117ae0c840d686a10472317c67d89a9135e147c4d883fb002e36946a28d670bea180c5a78315134e2d941d988f9147a22ac02182e30c5e014407b829f095e19145778489009e34cc199829102b628e4381899f009a03ec5f48a4105aa1b3c5998db9002a359c07488e5014101864d581950dd2030450a85bc80a30004027c0090d42180c4d38a3d1362206c62f8c2117ae0c840d685f5169e0ecc455862f062a2d9447c82e30086030411c8db9002e36946b381bf095e19145778489007609f469980b3159e28e407c810501f610345208ac90a9621a4099404d8f8a03aa023c60d065900d60238034806f04c40504017802e269c30140179362002427c86a1147a00dc4d4804d006e26a41568017136200243508149147a13e40278037136226a43508a3d03a619a2027c5b1017201fa026c9ab011a09bc0ac402b935e147c0b84017806e26a41e586a1147a26c400b802b002e00dc4d489b1140a1dec33f82df009900ae11c802a809b26a402380190d42051c0f884a10d5d00ae4d486a10296013a00bc061006e26a41e5860300121a8451e84f91362005400b86e903a608e401581030136018c2cd8b3f0f56129c295828d082a1e5c052402b936200dc4d48017090a074c1e586a1147a0a5c03a804d1655005e01b89a9136228141e586a1147a0fc427c8017001204dc3504017852e0a1c03e80170286021402980510122206c01540918ef626a44d8855909421c32042c11705f6048c240842280fb26a41e586a1147a0ae403a804d165501d63d5826904f9018e05f8a4480c300dc4d886a11352098451e800903a208e415d820f157d00de3508a3d1362018435089b1006e0ad405f8a3d135e1dec0084061837e123c44789ae80b309cc2208422806f002435089b1047e0fc427c803703a217d40c9816b0a76050c08980c1043208544d7897d02be118c2a687d510be0ed406b40378d4228f401b89b10d42002423f83f109f2023419483b704ee0dac02c81d3028616c421189eb132500de699803710c213e461a8059053e074c0a1894d00c21d843b78241011e23544658015122a22cc3d68609112e173c49f825f11e6134c2ab856d0ddd018600486a110c226c462f88f90c062d94031862f14ba30840d6846907be0fc451e81d30bea2d3c030862902aa00dc14f894d00be28e407d8cfb11aa232c3bd847f002a1a8c6a28d67122636e44d786d70f1a05443f681a501ce1c8c11c803b0212247431e40638012))) (q (ReplayFast.packedGroup 6 0x127c0b0801d0d4214a4087800908020edc01f89aa80431a8400a8a99009500263508013021e2304200803f00121444018835f024e03d4218401d804200744d682730e89012e01680150731000e001854e807b000c01e40078006001a021c0030cb501060018006807f000c1d0403980061f8201bc003075900d600181728067000c0b640318006058a017c00302a500b60018a4a804f000c2fc40258006046200cc003016d005e0018542802b000c079401380060ff2006c0030aa9002600184de800b218435040038006269c30140038006147c4d74003800a26c400180130d420e1c1c189af0c060a2c14889ed018204ec5b44005800626c43508097028227b2001c6a10c06317c0028ad10ba2000c01785f50012009457789ab1a66009c6738c2117d20dcc5b28519115618bc21e85670d86004c31f81b3047226c400a8d67135e36e400689b107f6006c00c8013102a009401d8489119e0abc24e8591085a04a42d6803505621dec368400d99f623345968199081a10440168169161628f43888bd70ef619fc01b8c4918961cc4118822712921df4092886915923694447812b00fe14ec0e389790061001601785f50012009457789ab1a66009c6738c2117d20dcc5b28519115618bc21e85670d86004c31f81b3102a00ec4d88489119e23e411f800d0e5a1cc44a88971043a1b64115829d186a26bc3bd8b29000a33ec1578591085a04a429d879f076a0ac4333807b0cda0c443f28698800b26c41fd8db9000a009c0128ce7001230845f4837316ca1464455862f087a00ac5a78d670302066420684110a3e0a2c01680a702d22f5c032400d8bea00240128aef135634cc0138ce718422fa41b98b650a3222ac317843d0ace1b0c009863f036608e44d88b4f11f2359c00b8bd7037e00cc00480251362005c0df8bd70bea2bbc4d5802719ce30845f4837316ca1464455862f0ace1b0c11c84890b8a08fc6b3800d135e0fec2908039001208e427c814b00b2072a01ccdb9147a015c257853b0c8a0104388899f013a271c277821b089a14da019cc3502a21c8c1fb8199081a10446dc802d02d201dc67d82bb1ace066420684110c8a03e43be8125147a21a456481851b49005e01b89af0bea00240128aef1a66009c6738c2117d20dcc5b28519115618bc21e85670d86004c4d5863f0366359c1fb8199081a10444d8867f0cb200bc01583fb006630d43bd878d166e36e451e803919f60abc24e8017036a017400080f68073147c4d883fb004e009467383f7047e004c00a8d67005a05a458581a912ba1df400f812510d22b246d284f9111e01fc2ea812b015a06f405c853b02020c7c1bc8536806717d457789ab005e00340194037801219642fa8aef18422fa44d5802f00561c8c59b8c35001a00ce4d881d1002626bc35f852115de26ac40a83fb119e28f402b898f00ba012c576816f0182016a017c03717ae19640128be90bea339c013800918420dcc5b28519115618bc2e289a9061e33f446688370ace1b0c0178aef1ace34cc5968199081a10440198813135626c424482af00562d3c11f800d186a2cdc088872312e208c401c822b03e2062c0b3853b08d900e614489ae806f00945f485f519ce009c0048c2106e62d9428c88ab0c5e17144d4830f19fa233441b85670d8600bc5778d671a662cb40cc840d082200cc40989ab169e23e438881151162003461a8b2900f100ce6998027004a339c67e88cd13520c3c3548d670ad636e4016402f845e0762013c603134e26c40098489004e05f42fa8aef13560b7c4d783fb093e05e409a809e80572a5c4d240278c062d944d386a111f200ca012c025135610a2012c429135e1dec0098ae91352180c4d385f5134a08e43228a5b005626c415788b3102a0fec24e8a1d0346009c2fa89a50472191430189a714b600ac00980150a3a26c457489a9055e0f3425e81450382019c48a8024804f16cc2cf87590d2600bc0a2818903e2009a017c9a9093a1224157855100ce07040134025804a1322015c9af002600ac57489a9136200bc46985f5134a269c01d82391136122440a83fb093a04bc0a280ab00ce030c3a3402f8026205445985b30f9a00bc34480f6805f004c57489a9102a04fc45985b30f9a180c07b89a70ef619b4358805300262ba44d489b1055e0d0c4d7402b80262ba44d489b1135e1a8411c849d07f6122415787cf0c0619140c589a703e200ac0134025802a1dbc0e2400d804a26c44d38489055e004c00484f907e2003407e89af093a063435f828f006d00964d88025134e28f44d889a7007e004c40a82bb135e1afc491804301c200ba012c9a7007e004c40a80090472074400a8307061a03f42b88511004a00e43318a0900d1010e00481d1141226c415d85d3007612241578239093a1afc14781b5032e19144e280fe806f06d407681968067317c00481ab169e17d2017c1d1147a174c0b540258bea26c44d3803f006e004c40a8015023a00240458489055e07444d2823f007608e401c8573076a0094183843304f203c408d86cb113a010c044820905be29a41538497040e19cc467807b0fce1b043f286ab0d5a0cfc0f7898515d900964d889a7007e074401282bb055e1704017809900660432021c31d080227e201fc08b055e002445c88b3116e1e7c0778071134a0c1c18580fd044a) (q (ReplayFast.packedGroup 5 0x152000c0050296009c0a7877b000e1a840028be90032308447d8373002600244d880230bea2d3c31c88ab0006180c01589af0c12181c01c814b09020fa418982390c8a267c2bf83bd07be10a401380c1122e11146b3801100021a8400180090066005400989b1004622cc2148027047200140a786090c0e00e453988d5135e0a7c13e81210ca200b42888af3011e1a0c12581f50cae0d2a000c0f70002206c13e87250d7e176461a8c5f14ea0082003c47d0016019c40d85d700aa07240008af3069607d407b4003800617d40028be90056180a001c00f135e002400a80131362000c00d801f000e005c01e80cd0019003e4d3860280071a840178da719ce159c00c8c21000a2fa41b980131362008c2fa8b4f0c7222ac0168087003a267c2bf83bd0d8612ac5778d33004e00ec4d784451b72359c30380d30772009414f800f037e05fc3e980030b3a29d40d040259362002400a80130bea0074304802f004e12bc037827d000219440128511000e0032017c03d001100764d78009136200f400e402d8d4200ec4d889af07d2002411c89c50c8a175414b803d0175009e4d78013001200544d885f50c06269c01e86a101020fa40a5823909020c4c0168a7d0a22009a016c6a1017a27f2013c035000e0032011c9af136226a415786a113620fa42408009007a005400b8013000e003428885a90032038c08f889f000a1dec4d4849d19fa359c5f48c2106e62a3406280c10f16317c30188ab169e00ac31781af134e2d94255815d117a0d4c699820d01f606ec0cc807305260f2c0738c35022205da00cc009000e067a004c8610d4100163508005135a00f44d5808d076e00ec1674005935e0c6400289b1007a020c35080231842002461a80130032001400a89b105be17d45a7860301b6212c31681ad115600f40ab8017000e009c20089af001a144423f89a700920af4222801d1b72024c6b38da704560a5c0fd809b07be176405183a31166339c0e681a0804336e46d38cfb13523514699820d034215ec67380470375006635089b1002e001c0098019006e28bc1688021057a180c15789a7135203042fa8003135e0ee411c80b480430c644d74009802e1a8400989b1001226bc06085f50c06182430389a70c2200b401081cf0bce295401786a11362180c4d38611135e00b401087df0bcd00be4d58039135a048423f826d095600bc58682dc805f07740ef8418805b1a8430189a7136200b400a802f0c4226ac14f8abc8043004c01886a1004226bc0b08603134e092403689b100120fa430189a7018226c406488a3008a0372018c9ad0082010a010c529135d00264d780211362) (ReplayFast.packedGroup 1 0x148001135a00f44d54001802e1a844d882390026002400a80230bea26bc0018603134e030430486070072000416282c701ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44008000000088080000800000000000000048020000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44008000000088080000800000000000000048020000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44008000000088080000800000000000000048020000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 77, 87, 90, 155, 175, 183, 187, 219, 230, 234] 0x44008000000088080000800000000000000048020000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

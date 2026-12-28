import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xb9d6c236)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x126645274)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf3de0258)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x1616bb296)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xd8daa248)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1428d4)) (leaf 0x1ee39c63867))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x10ce12422)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x2b3)) (leaf 0xb215c2a853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xc9d8c240)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x134e624c2)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1308b0)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x14224446889) (leaf 0x151872)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1288a0)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14c691520)) (leaf 0x1ea3cc59873))) (.fork (.fork (.fork (leaf 0xb615c29843) (leaf 0x11762726c)) (leaf 0x1c2344668c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1622bc568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 33 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 11 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(start h 1 (by decide))⟩,(cycle h [41, 42, 43, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 44 5 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xc2d7e23c)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13d84a)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xfbdf025c)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x1696cb594)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xdf5b736c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x145e84286)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x111e1c268)) (leaf 0x1be33c658c7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1be33c4f88f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xd1d9c244)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13ae6e280)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0x18a19422843) (leaf 0x106e06262)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x1816fb2a8)) (leaf 0x7e0dc17827)))) (.fork (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x12a8a4)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x1488e0)) (leaf 0x1fa3d4798d5))) (.fork (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11ee36270)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xb1d5c2b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 27 7 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 9 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 50, 98] (by decide)),(inc h 24 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x11d88a)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12a64d276)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xf85e925a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x13623445883) (leaf 0x1656c3298)) (leaf 0x2023fc60881)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xdc5b124a)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x142e7e284)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1348b8)) (leaf 0x1ba344668c5)) (.fork (leaf 0x13e2744d88b) (leaf 0x2023c440871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xcdd94242)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x137e684ce)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x103e00260)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x17a6ed2a4)) (leaf 0xea1541a815)))) (.fork (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x129822)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x15069928c)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11ae2e26e)) (leaf 0x1ae354698c3)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1ba354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 20 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 51 6 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 41 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 38 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 45 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xc658523e)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x132e5e27c)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xfedf625e)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x16f6d729e)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xe25bd24e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x148e8a288)) (leaf 0x1de39c678af))) (.fork (.fork (.fork (leaf 0xae15429843) (leaf 0x114621440)) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14227c4e89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xd55a3246)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xd219422825) (leaf 0x13d673282)) (leaf 0x1de3a473867))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x10a60d264)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x1568fc)) (leaf 0x720dc1a833)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x12b8a6)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1021f42e83d) (leaf 0x15b6af292)) (leaf 0x1ee3cc738b7))) (.fork (.fork (.fork (leaf 0xee1642b817) (leaf 0x122e3e272)) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x14227c4e821) (leaf 0xb5d64234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 37 3 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 54 5 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 28 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 10 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 40 3 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 62 [64, 46, 30] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 32 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xbcd722e2)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x128649276)) (leaf 0x1ae34c4b857))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xf5de4258)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x15226444809) (leaf 0x1626bd578)) (leaf 0x1f63cc6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x12589a)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x141e7c284)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x10de14426)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x2bb)) (leaf 0x20238440861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xcbd9031e)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x136e664ca)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x102dfe260)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x1776e72a2)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xe6dc6250)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14d693524)) (leaf 0x1f63cc69873))) (.fork (.fork (.fork (leaf 0xe615c29843) (leaf 0x118e2a26c)) (leaf 0x1c234466851)) (.fork (leaf 0x14227c4b88f) (leaf 0x17a2ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 34 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 19 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 50 7 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 41 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(start h 5 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 15 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 44 7 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xc4581300)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x13065927a)) (leaf 0x1be36c6985b))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xfcdf23e2)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x16c6d129c)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xe05b9370)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x144858)) (leaf 0x1da3345686d))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0x11361f26a)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1ea3545a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x123816)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xda19431845) (leaf 0x13be70280)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x10960b264)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x184f022aa)) (leaf 0x7e0ec1782b)))) (.fork (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xee5d5254)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x149862)) (leaf 0x1f23dc798e7))) (.fork (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1398c2)) (leaf 0x1e636c698c3)) (.fork (leaf 0x14227c4e899) (leaf 0x11a804))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 36 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 28 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 39 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xc0d7a2f2)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12c651278)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x12e8ac)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x14d8ea)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xdd5b324a)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x144e82286)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0xda17426845) (leaf 0x110e1a268)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1762744d893) (leaf 0x17a2b44e88d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x122814)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe619431823) (leaf 0x1408d0)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x105603262)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x17def42a6)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xea5cd252)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x15369f28e)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x138840)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1f63cc6d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 52 1 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 27 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 46 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xc7d8830e)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x133e604be)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xffdf825e)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x1508f0)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xe3dc024e)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x149e8c288)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x115623444)) (leaf 0x1a233c66891)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x17a2d4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x124818)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13ee76282)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x133836)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x1578fe)) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xf1ddc256)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x15e6b5568)) (leaf 0x1ee39c5b877))) (.fork (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x124e42274)) (leaf 0x1ea3544a855)) (.fork (leaf 0x1c22844f891) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 55 1 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 43 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 40 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 18 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xbbd702de)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13b846)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf4de2258)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x15224444809) (leaf 0x161ebc576)) (leaf 0x1fe3ec798bb)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xd9dac248)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x14167b284)) (leaf 0x1ce31c53867))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x10d613424)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x2b7)) (leaf 0xbe16c2b853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xcad8e240)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13666527e)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1025fd260)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x16228448889) (leaf 0x176ee62a2)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe65c5250)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14ce92522)) (leaf 0x1f63cc718b3))) (.fork (.fork (.fork (leaf 0xb615c29813) (leaf 0x117e2826c)) (leaf 0x1a233464851)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x17e2ec578ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 50 6 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 41 4 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(start h 3 (by decide))⟩,(cycle h [41, 43, 45, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 7 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 23 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 15 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 44 6 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xc357f2fc)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12f65727a)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xfc5f13e0)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x14e8ec)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xdfdb836e)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x146685286)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13583a)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1b627c4d893) (leaf 0x17a2d44e895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd259d338)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x13b66f280)) (leaf 0x1fe37c6789f))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1328b4)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x15587a)) (leaf 0x7a0ec1682b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xed5d3254)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1576a7290)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11fe38270)) (leaf 0x1e635c698c3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0xb2d5e2ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 9 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xbfd782ee)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x13c8c8)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xf95eb25a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x165ec4298)) (leaf 0x2023e478881)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xdcdb224a)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1438d6)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x110619268)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1b627c4e89b) (leaf 0x2023f44087d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xced96242)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1386694d0)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x131832)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x153876)) (leaf 0xba16c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xe95cb252)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x14785e)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11be3026e)) (leaf 0x1ae35469893)) (.fork (leaf 0x1be27c4d897) (leaf 0x1a233c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 4 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 20 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 51 7 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 27 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xc758723e)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13365f4bc)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xff5f725e)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x1706d929e)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xe2dbe37a)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x14968b288)) (leaf 0x2023c4778d1))) (.fork (.fork (.fork (leaf 0xae15429813) (leaf 0x114e22442)) (leaf 0x1c2344678cd)) (.fork (leaf 0x1422744d895) (leaf 0x17e2ec4f89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xd5da4346)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13de744e6)) (leaf 0x1de39c71867))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x10ae0e264)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x188f0a2ac)) (leaf 0xee1cc1b833)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf0dda256)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15deb4294)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x13a844)) (leaf 0x1b23544a855)) (.fork (leaf 0x1c22844f899) (leaf 0xb6d66234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 37 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 54 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 43 6 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 10 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 40 4 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xbdd742e6)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12964b276)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xf75e725a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14c8e8)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xdbdb024a)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x14267d284)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x10e615428)) (leaf 0x1da334658c5)) (.fork (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2bf)) (leaf 0xda1ac32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x121892)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1376674cc)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1035ff260)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x152874)) (leaf 0xba1540e815)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xe7dc8250)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1468dc)) (leaf 0x1e634c59873))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0x1378be)) (leaf 0x1e234466851)) (.fork (leaf 0x17e2844f88f) (leaf 0x1ee3cc5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 3 7 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 41 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 26 7 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 7 (by decide))⟩,(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x11f80e)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13165b27a)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12f8ae)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x14f86e)) (leaf 0x79072)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xe0dba372)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x148689288)) (leaf 0x1e23bc678af))) (.fork (.fork (.fork (leaf 0x1a214426811) (leaf 0x113e2043e)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x17627c4d81b) (leaf 0x1be35c4f897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xd45a1246)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x141852)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0x109e0c264)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x185703604)) (leaf 0x1622b41882d)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xeedd63aa)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x15a6ad292)) (leaf 0x1fe3dc798b7))) (.fork (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x121e3c272)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1822844f89d) (leaf 0xb4d62234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 36 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 28 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 10 3 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 32 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11e80c)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12d653278)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xfb5ef25c)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x168eca29a)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x12681c)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x145683286)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0x11161b268)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1762744d88b) (leaf 0x1da3345688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xd0d9a244)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13a66d280)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x105e04406)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x154878)) (leaf 0x15a29416825)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xeb5cf252)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1546a128e)) (leaf 0x1f23d4798d5))) (.fork (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11de34270)) (leaf 0x1e6354698c3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xb0d5a2b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 52 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 27 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 9 3 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 24 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x120810)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1346614c0)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0x1005f93f0)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x16224447889) (leaf 0x1736df2a0)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xe45c124e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1458da)) (leaf 0x1f63d479873))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x1368bc)) (leaf 0x1a233c64851)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1de39c578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xd7da8248)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13f6774ec)) (leaf 0x1ee3bc73867))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x10c611266)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x18c7112ae)) (leaf 0xea1942a845)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12c828)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x15eeb656a)) (leaf 0x1fa3ec798db))) (.fork (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x125643484)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1c22844e899) (leaf 0xb8d6a236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 11 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 40 7 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 49 7 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 33 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xba56d236)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x126e46274)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf45e1258)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x13224444809) (leaf 0x161ebc296)) (leaf 0x1fe3ec798db)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xd95ab248)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x140e7a284)) (leaf 0x1ee39c53867))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x10d613266)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x2b5)) (leaf 0xba16c2a853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xca58d240)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x13f84e)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x101dfc260)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x1518f2)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xe5dc4250)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14ce9228a)) (leaf 0x1f63dc79873))) (.fork (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11762744c)) (leaf 0x1e2344668c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x17a2ec568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 33 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 6 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 41 3 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(start h 2 (by decide))⟩,(cycle h [41, 42, 45, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 15 3 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 44 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xc357f23c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x13d8ca)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xfbdf03de)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x14e86c)) (leaf 0x5702e)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xdfdb824c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x145e84506)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x111e1c436)) (leaf 0x1de33c4784f)) (.fork (leaf 0x17627c4d893) (leaf 0x1de33c5788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0xd1d9c336)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13ae6e4da)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x107607262)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x1aa2744a815) (leaf 0x181efc2a8)) (leaf 0x620bc1682b)))) (.fork (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xecdd2254)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x156ea6290)) (leaf 0x1fa3d4798b5))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11f637270)) (leaf 0x1b635c69893)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xb255d2b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 5 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 27 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(prev h 9 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 24 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 74 [78, 106, 10] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xbf57723a)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13c848)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xf8dea25a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1656c3584)) (leaf 0x2023f478881)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xdc5b1360)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x142e7e4fa)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x10fe18268)) (leaf 0x19a3144684d)) (.fork (leaf 0x17627c4e89b) (leaf 0x2023e440879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xce595242)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13866927e)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x103e003fe)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x17aeee2a4)) (leaf 0xee15c1b817)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1298a2)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x150e9a28c)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11b62f26e)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1de39c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 4 3 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 51 6 (by decide))⟩,(up h 128 [126, 120, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 41 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 27 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 45 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xc6d8623e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13365f27c)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xfedf63ea)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x16fed829e)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xe2dbe24e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x148e8a512)) (leaf 0x1de39c6786f))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0x114e2226a)) (leaf 0x1a233c668c9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x17a2ec4e89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xd5da4246)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x13de74282)) (leaf 0x1d239c63867))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x10a60d418)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x1887092ac)) (leaf 0xea1cc1a833)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf05d9256)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14a8e4)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0xee17c2b847) (leaf 0x12363f272)) (leaf 0x1ea3646a895)) (.fork (leaf 0x1822844f899) (leaf 0xb6565234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 37 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 54 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 10 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 40 4 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 25 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [25, 26, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 32 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xbd5732e4)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x128e4a276)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x12d8aa)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x19226444809) (leaf 0x14c868)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xdb5af24a)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x141e7c4f6)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x10e615266)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0x1b22e44c889) (leaf 0x2bd)) (leaf 0xd219c32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x121812)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13766727e)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x102dfe3fa)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x1776e75cc)) (leaf 0x7a0d40e815)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xe75c738c)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x14685c)) (leaf 0x1e638c59873))) (.fork (.fork (.fork (leaf 0xe615c29813) (leaf 0x13783e)) (leaf 0x1e234466891)) (.fork (leaf 0x17e2844f897) (leaf 0x1ea3cc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 34 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 41 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 26 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 76 [68, 92, 108] (by decide)),(start h 6 (by decide))⟩,(cycle h [49, 50, 51, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xc4d82302)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x130e5a27a)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12f82e)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x16ced229c)) (leaf 0x7506a)))) (.fork (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xe0dba24c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1448d8)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0x113e2026a)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x17e2dc4f897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x123896)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xea19431845) (leaf 0x13be704de)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x10960b414)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x1857032aa)) (leaf 0xde1ac1782b)))) (.fork (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xee5d53a8)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1498e2)) (leaf 0x1fe3dc798e7))) (.fork (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12163b272)) (leaf 0x1e636c69893)) (.fork (leaf 0x14227c4e891) (leaf 0xb4561234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 36 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 52 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 28 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xc157b2f4)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12ce52278)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xfadee25c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x1686c929a)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xdd5b3364)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x144e82502)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x19a17426845) (leaf 0x110e1a432)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1b62744d893) (leaf 0x1ba3344e88d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x122894)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x139e6c280)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x105e04262)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x17e6f52a6)) (leaf 0xda19416825)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xeadce252)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x153ea028e)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1388c0)) (leaf 0x1b635469893)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1ee3cc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 52 5 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 42 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 27 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 46 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xc8589310)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13466127c)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xffdf83ee)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x14224447889) (leaf 0x172ede2a0)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xe3dc037e)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x149e8c516)) (leaf 0x1f63dc7a8f3))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0x13683c)) (leaf 0x1a233c66851)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17e2dc578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x124898)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13f677282)) (leaf 0x1ce38c53867))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x1338b6)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x18bf102ae)) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xf25dd256)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x15eeb6294)) (leaf 0x2023e47b8b9))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x125643274)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1822844e899) (leaf 0xb8569236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 40 7 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 18 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 49 7 (by decide))⟩,(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 33 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xbc5712e0)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13b8c6)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf55e3258)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x19224444809) (leaf 0x1626bd296)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x12581a)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14167b4f4)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x10de14266)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x2b9)) (leaf 0xee1cc2b853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xcb58f240)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x136e6627e)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1025fd3f8)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x176ee65ca)) (leaf 0x15222414809)))) (.fork (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xe65c5388)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14d69328a)) (leaf 0x1f63cc71873))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11862926c)) (leaf 0x1c234466891)) (.fork (leaf 0x14227c4d897) (leaf 0x1722dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 41 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 26 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(start h 4 (by decide))⟩,(cycle h [41, 43, 57, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 23 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 15 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 44 7 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xc3d802fe)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12fe5827a)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xfcdf225c)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x16bed029c)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xe05b924c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x146685508)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x1358ba)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x17627c4d88b) (leaf 0x1ba3544e895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xd2d9e33a)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xd219431845) (leaf 0x13b66f4dc)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x108e0a264)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x1558fa)) (leaf 0xda1ac1682b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xeddd4254)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x157ea8290)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0xbe1642b847) (leaf 0x139842)) (leaf 0x1e635c69893)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0xb355f2bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 53 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 9 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [21, 22, 53, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xc05792f0)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x12be50278)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x12e82c)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x165ec4586)) (leaf 0x2023c460881)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xdcdb2362)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x144681286)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0x110619430)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x13e2744d81b) (leaf 0x2023fc4087f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xcf597242)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xe619431843) (leaf 0x140850)) (leaf 0x1c237c6789f))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1318b2)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x1538f6)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xe9dcc252)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x1478de)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11c63126e)) (leaf 0x1b6354698c3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1ea3cc6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(prev h 51 7 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 27 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xc758730c)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x133e6027c)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xff5f73ec)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x150870)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xe35bf24e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14968b514)) (leaf 0x2023c4748b1))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x11562326a)) (leaf 0x1e2344678cd)) (.fork (leaf 0x1422744681d) (leaf 0x1f636c5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xd65a5348)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13e675282)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x10ae0e41a)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x16e27c4b817) (leaf 0x15787e)) (leaf 0x1722d41c835)))) (.fork (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xf15db256)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x15e6b5294)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13a8c4)) (leaf 0x1ea3746a855)) (.fork (leaf 0x1822844f891) (leaf 0x11b806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 37 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 43 6 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 10 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 40 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [26, 28, 90, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 18 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x11d80a)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x129e4c276)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xf7de825a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x164ec2298)) (leaf 0x2023fc78881)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xdbdb035e)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x14267d4f8)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x134838)) (leaf 0x1da374668cb)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x63e)) (leaf 0xea1cc32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xcd593242)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x137e6827e)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x1035ff3fc)) (leaf 0x19a31461845)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x1528f4)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xe7dc838e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x14fe9828c)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0x11a62d26e)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1be2844f88f) (leaf 0x1f63cc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 20 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 5 (by decide))⟩,(up h 128 [127, 120, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 41 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(finish h)⟩,(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 45 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x11f88e)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13e84c)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xfe5f525e)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x14f8ee)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12781e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x148689510)) (leaf 0x1fe3bc738cf))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11462126a)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1ee35c5b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xd4da2246)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1418d2)) (leaf 0x1de3a4738a7))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x109e0c416)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x15687c)) (leaf 0x1622bc1882f)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x12b826)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15aeae292)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x12263d272)) (leaf 0x1b235469895)) (.fork (leaf 0x1c22844f89d) (leaf 0xb5563234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 54 1 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 28 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 10 4 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 32 5 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x11e88c)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12de54278)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xfb5ef3dc)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x1696cb29a)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xdedb624c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x145683504)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11161b434)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1b62744d88b) (leaf 0x17e2bc4f88f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xd159b244)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13a66d4d8)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x106605262)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x1548f8)) (leaf 0xea1941a825)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x12a824)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x148860)) (leaf 0x1f23d4798b5))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11e635270)) (leaf 0x1e635469893)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xb155b2b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 52 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 27 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x120890)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x134e6227c)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x130830)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x173ee02a0)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x128820)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14c69128a)) (leaf 0x1ea3cc718b3))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0x116e2626c)) (leaf 0x1a233c48851)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1ee39c5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xd85a9248)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x142854)) (leaf 0x1ee39c638a7))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10ce12266)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x18ff1862e)) (leaf 0x1a233c2884f)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12c8a8)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x14b866)) (leaf 0x1fa3ec798bb))) (.fork (.fork (.fork (leaf 0xc21642b855) (leaf 0x125e44274)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1422744c821) (leaf 0xb956b236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [122, 113, 89] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 11 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 33 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3414627855f0d0d34de1dd87b1077134d63908d330832106c6278c530b0a15242cb4d338e42118c3e084609a6309ec3be827c9a5b1cb40618d2c9a5f169c3ea85a49a2f147c68b4cf799ee1ca2696c2d1058934ae6828caa9a5314e42864d278e4a12d437884cc9a4b17a46274d23896a1cb2690cc6b05dd347e127825519561cb268ec2c10e59346e2be8d198a9a165a68bc63f07420eea68acc531a06155c2d64cf3831233ca689cc59095e106420a4d118dca1b42687c723084e11d2686c20504023142685c6fd0dc61a9c3854d078e5a1b7c3748d069a1316a43e985ac9a0f1cb436b87d90da53416335866d189d340e2dc85b318a53406377872c99ff092c1644cfd84b60b9415e4cf58c1e33d267dc237044633e60e681cf189933de619860119eb184c6294cf383063132678c4270cda1052677c72308fe1ef423c4ced8eee1322675c2e7057933a62e885d5189d339e15e8ce5839607246264c338e5217f4619860099c706ec0db8c4c99c306146534cdf837e06f46264cdd96fe2e3a64ccc9913e5336e64c89f099b332644f74cd7993227b266acc9913d53226644890899a732244834cd199122412667cc891205333664489009903320447d4ccb990223e2664cc8111ed331e64088f4998b32044794c7398e62372661cc7311b5330663988d8997f31cc46b4cbd98e6235265dcc91119932e663f8882996f31fc4404cb598fe21fa659cc7f10f932c66458860990b32144284caf990a213a643cc87108531ee643884097bf20cc5ef8c7b104932b65ef882099571bbc2b18686995305fc14a4ca78462088a652c72308fe1e8c23e4ca3838a3132650c42108f9327e241841b08d132761fb83f90e71326e5028565140d32664f38c5b13d1325e2e385cb0e71325601d803497c3216442d8c7786c6011c3944c7186ee01343924c7391a231644694c8191de23c463ec42d0e4601ec217872498f3237c3ae88e098eb242c641c08f013a1c842268722991323f463088fe9927230445f87591139324664888af117932466488c9318fe221464688771912219c6428857190631d463c8c7d190231cc6388b8d17161f9a638cc710fe931ce6398802990332044064c7d98fa206a63ccc79105531d663a883a9907320c4244c9398fe32346458c85190e226444d8889110621cc43a886b10c621444218c9318f631dc4118825103e204c5f08810992720cc1e9882e992331fc6468c8b115622b444e8c8f112a220c43a886110b21d3c42d4c8f913a221c3ab888897bf2f7c4078c5510212f7e63b881298ff21e462f887a991b322c64488649917322c6468c7f18f631dc41a8837105e208c412881f10262f7c4084c8d990e2112645cc8510a532266448c871906211a644cc8510a9321e41e8c5d107d32164258c571099320e63a8c7f107131d663c8c75105131e663e8c79103131f66408c7d101532066408c8317162e243f24c8398e21fca640cc73100131fe63a8c7b104d31d663c8c75102d31e663e8c79101131f663e8c7f17122e1c3f14c7f98e21fc263ecc730ffd31ee63a8c77102931d663c8c75100d31e663c8c7b170e2e143f04c7b98e21fba63ccc730ff931de63a880518ee31e45c18b810fb931e663887ea98ef31cc3fc4c7598ea31dc5c28b830fbd31de63887ec98eb1fec639c71d0fed31c638c87e898df00243cb800a98db00243ca800a98d700243c9800a98d300243c8800a98cf00243c4800a98cb00243bd800a98c700143a4800698c300143a3800698bf00143a2800698bb00143a1800698b700043a0800298b3000439f800298af000439e800298ab000439d800298a71c7c38d873498a31c7438c8732989f1c6c38f8730989b1c6438e872e9897002c38b80089893002c38a8008988f002c3898008988b002c38880089887002c387800898831bec0054c3f8d6e002a61ec6b5001530ee2bc8006987315dc0034c378aea001a61ac573000d30ce2b88006986315bc0034c2f8ada001a616c56b000d30ae2b480069853159c0034c278a8a000a612c443000d308e2208006984310fc0034c1f887a001a60ec43b000d306e21c8006983310dc0034c17886a001a60ac433000d304e21880069823104c0014c0f8822000a606c40f0005302e20680029813102c0014c078716001a602c389000d300e1c3800698030e140034bff8706001a5fec381000d2fee1bf800697f30df40034bf786f6001a5fac379000d2fce1a6800297e30d240034bef868e001a5f6c345000d2fae1a1800697d30d040034be7867e001a5f2c33d000d2f8e19d800697c30c440014bdf861e000a5eec007061a00125edc007061600125ecc007061200125ebc007060e00125eac007060a00125e9c007060600125e8c003060200025e7c00305fe00025e6c00305fa00025e5c00305f600025e4c00305f200025e3c00305ee00025e2c2f100112f0e1238008978305e40024bbf82aa00025dec15300012eee0a880009773053c0004bb7829600225dac07f00092ece03e8004976301b40004baf80d600025d6c03300012eae0188000975300bc0004ba7805a00025d2c02b00092e8e002801f000d2e86002801d000d2e7e002801b000d2e760028019000d2e6e000801700052e66000801500052e5e000801300052e56000801100052e4e000800f00052e46000800d0005) (q (ReplayFast.packedGroup 6 0x121c6294e619cc220c2732ce65116d35866b08b529d1b35845a84be197c22172727ce4f10d93a2e044809119453a2623b87229d0f016c0648e489d0b03cc3af80f69d07295c0d28a589c93315c0dd8e489d03263c27189909cff2aa430a8aaa9cfb124405d8c5318c6314273dc9cd1916272a73cc99d133e263c4c889830ef225ea73bca570b76296273ac61f0e7139ce638804b1ce313343924e6f84421d541144e6d8a721422735c3ab0a1139a628d850a9ccf1ca40d7823103c538f66818e3d18a52f7e37186df0e71321e0d782269977059c16d8276991f1844306873898ff058c143827a991b1b542e98728991714f439381470a821c92648c37507b535e66bc872c996f1c8c2158dee9973084c30a8728977f31541894bb197622efc6264c738e4a108c26e84d09903176c2eb8c4e9913080c0ff873698f3295c0d48a589cc7398c63c8c891902330c4768c73197232dc6488c8b191a31fc46688cf191e32ec44488c1076a216a65dc86110ea32ec44488c1078e21aa65dc88310e2220444b88a7115e22e265bccb7112232ec64988a2997332ec6498cb9114e22ec64888ce98f3395448a4e639252249c731891718f22462731ccc311d2332c6698c859caa244a661ccc3190a399445d8e63197222a2642c8cb1cca22bc45b4e659cc622944518c8f196a2232731ccb5196e224a65accb51cc639946428c871cc22f7a732cbe110bd398e727886e9cc320b419c882e9cbf276463289da9cbb284c6318a149cb728842c18a229cb32b543338ad69caf2c8c6f88b249ac335845a782d3169935866b0872c99632dbc6368b7098eb2ddc6378b78997332dc44b8cb91c9e32344394cb7996e31d45f08cb098eb393c4384e559caa31d4393845312153956390890b01261caa729c0fd0e493946392842b0a6a1352727c86918e221aa726c8bf118210141ff8c529c9729445328a6714ae2964525877f1485349e392842b0a6a349a724c03d0069391e6298e4598be3142721c171031a055a720c31d08d538fe210847a9c7b15442cf4e3b8c8e190c39c4e3989be13746814e3798b606040ae81569c6b0d6c2644dc9847208c46e483be9c672c2c1468b0c9c630e4418b83129c5f177c1ab834e9c5b31f463884cb01f938ae1c78391189d38a61ae8c570bbe0d946b74e27985a30a47114e258e4611e470f8bf118a5388e3948e210fae180a602cbfb180a0f72710c5fb0e51387e3918def182a11e270ec7230a7e10946f74e1b95522aac6cf86250e51386605d80a89c2f1cb436787d70dad328e0e08ca29c2b041c3924ca98e560aac6544e1385861cb2708c3ab0a720f6a707c4650e41320e64184530e4d38361ef8dfd1c170fac6294e09817e03046264e07818200d2702c29d04a209da701c28705123142700c05100aa31326ffc26304c231326fec3df17ee0f6a6fdc5fd0e5137e6167824f059137de0868c509beb188c3138c529be703c43a580f49be30a7c3954def88ea1c8a6f6c6510cba1ce26f5c40708121ce26f4c3570775379e24c84950e71379624b849d0e7134962f58d249bc71c9c22784bd0a1537862c28c4e9bbf1c946d8842b0de234143434ddd96aa0bb45ab4dd38e4e147c6e94d61969a2d3c6b086e70e5136f61558dbc9bb711f43cf847a9bb31c9c29b84b50a1d375e28f850a9bab186c30c8c529ba71c9c22483930a7235426e8c54f1b9f0b6c0ed4dcd89da1ce26e5c6950d361ce26e4c35d0e51368e1f48da3078135fe3308d7e9b8f25144ad4dc5931e04444c84dc3888e343a6e0c3ed07de35f26dfc65f0c6d36f60bb81a29b770da42694da9885236a26dcc7a107c936de39384490a2536d630287289b67158c3588d2e9af7092c6bd4db18e4a14fc1b784bb1aa936be3908483088e105c2334dad85ae03d26d5c28f0e6d36a63788d0518131a2c3e9868e981b30346044c1d8e4a1c846098c1d09a935fe2a18d7e9b4f0f241e983bc9b3717046cd4da5966e31a459c4da397ea2ff41f34da1849e0b1a6cfcaa9040e2aaa6cecb0b161a1a843518c529b370fbc3344d9998a615443024d399a721c926cbc6d30f9e1b626cac2250f06088269cc42b1a71364e53d8a909b232b7c6338ae09b0b2d646c24d8f8cbe36360e182209b17135c3924d89849e0afa6c3c72707421c242874c6b98d62d8a6c2cc6b16c135a66b487289b070e541de4d81888e109c6894d7f8e061c326bec6eb0dd21ce26bdc2cf058d35e61638773057935d66ba83e09aef147c1c983bc9aeb1e7c1f14d738e0a1bac29d870c9ae31c842328c1b08c5307e60f8720983b308460e84609827304c3904d559aaa1c926b7c38f069d307e6118c1f08c135b616a80c3058535ae16a82c29aa71bdc6a94d6983be1df40f04d678e42120c20b846a9acb121424487389ac72c2c1458b0c9ac32d3416e8b4e9abf165c3ea859498d72d746358b5e9abb16142f485490a8d356e21586869827304c60a84609ab312fc25e8c4e9aaf34143674d558de2354e21584cc9a87179c6a14d518a1a1f3c2894d4f8b6e1a942cc4d4d87b61ec41ee4c418e4a35042668c410dda1ce26a5c4bb0972313a6a4c51f07260eea6a3c785044535161cd83ba981330242314d438bca313a6a0c72509ae1f342674d3f88ea1f0423b4d3d8b6a16dc39c4d3b8aa2165269cc7250de21ac426684bb0972) (ReplayFast.packedGroup 6 0x3aaa654c29b0e5609246544c6d8c7a31b42948d0a9e7f3cfc54f4f85950a2a7a7c1ca8515313e0652e8a729eff396c5234d619466291a72eca331499397e72f8e5c9b3726544d54e55932a26c279ace6112fd3cf64b4897e99ab25a44c24cbd997a256a666cccd126d334648e893699af33344984f41923a24c27a2cf431e8a2aba7a1cf3f1e862a6a79fcf3f1e822a1a79fce7b1e7e29d273dcc9b1cf6297a64dce5b1936292272dce5b19ae334466a89fc9cb7396c51a4cd79e76335c79e89c29e773ce479d89ac9e733cdc79c89969e6f398479b89809cc3398479a896a9cc332f4730895c997b331465e8946998b33346628932992b315c5cb8cdf192933366668e55123d39a604d872701060284734872098cf19146338d9a9963315c028803b01aa00d2723c1ad0b7a16fc0d58e469cfb123405c8e7c9caf1c9c22b8539074e14226b7c5e706aa315c25883711add36a65e68bc91b5132d615b816c9987330c65a4e4f998622cc7278e57118d33366618ccd196222d26d2cda51ac1396672c8d609e9336947a44f7d9cb23d227bdcb09162d3de65838b169eef2c2458a4f75960e2c527b9caf115f93dc65788afa9edf2b1c6574f6d954e2aea7b5caa515753da65538ab89ecf2a9455c4f6594f62a4a7b1ca7d15213d865298a689ebf29545344f5d94aa29aa7adccbf147d32664db8c989eb326e464c4f57931a26827aac98b13413d4e4c689a29ea3258c4ba4e639cc6254a7a7ce6312a132d64598ccc9987330c65a888e9987222c4504cdd96ce3372660cb6519b9332e5b38b6a99a72d945b54f4d9e9a24ea642cf4d1271398e7a68e631279333e66789209e9b3d346428cd31996330466188ea9e9b333c4924f4b999e248a66ecb6919b931ae5ad8c6a9ac32d2c6b04f4996923582746cb471d193d1e5a28e8c9b4b2c846d24e59963e3692656cb1d195931ee58d8c7a995f2b4c6574be195a22f826c8cacf1b22396456c4d919b222b8a7a2ca971e872a0c7a0ca711e7f296c73dca451937396c5184cbf940632fa663ca01198d33264ff8cc89cbb27ec6684e5b99aa396c72e89f91936282272ece5d142d396e72d8a249933272464c4cdb938e336a66cc9c519b1397e4e08cd699ab3cf466a8e5f137e39ec4e74e5f9cbe277279ec9a91e77264c79cc97d1e6f259c79ac9591cc3250c65ec92f198b395448d4ccd918a393a72ace571caa333466288e3118632f272ace551219395e4588cb19116227a659c81f196531d640e8cb299bb337463a8cb116e931d663a8b7c99bb337472b8cb116e5395e63a8b7a9b4b369459a8e57165536966d28b3e995b32b45998e57165132b66d28b3c98f731ec5988e57164d31ee6d28b3a995f32bc72c8adc995f36445734be197c2396456d4be19b222b9265fccbf17c2326c5084be19cba287a65fce5b1459331e6638cbf1936283a65fce5d1439331e72d8a2a999333246638c9b1419331e72e8a1a9993396c5144cd199a2332464d8a0a9993397450c4cd19cb6289a64ccc9919a239ec4eb4cd19cbe279266dccdb19a239ec4ea4cd19cbe278a66cccd919a239ec4e94cd19cbe278266bccd719a239ec4e84cd19cbe277a667cccf19a233044738cc8999f39544884e4f9c9e333c6638cbf11c9393e72a890e996732cc7278be1195e31ec6568e609e672cb43598b2e991b0b4416f82db1919339e39682e319cd39d65548aab1c3639d2798cc5b0b12157c2a34f2f98ae0d4c1a74e3f8e46120c71f4f2d98ae00e401a4f2b8e4e14e47354e4398b6390a720c721090e3902794c7270e1239aa717cc571c5d368639682cf1b4138c662a8e309c331c840118e189e4f315c02580349c0f315c7034d7f98ce18743344de9873237a2637cc6f1afd370e6e187229b1f199c6c74d5d98b63572792cc571add347e1248d1e9ae731bc6b94c9f993e1c82678cc5919e133f667e872c9e4723041f888be9e430ef43d383c29e3f1c9c3b48126981b30343904d818cda36026a8cd510e4d3c7662f804e9e3711e43914f1988fe1c8a78bc2c50e593c5615e872c9e270b1c3964f1189aa1c92787c4d10e493c3626987249e17133c3924f0988f61c8a783c47d0e453c1623587209e07076c3944f0198b6151a634cc690d713bfe631857a9dfb31b41794efb8a1e1c9a77cc50b0e4d3bde62f838c9deb180c3944ef38bfe1ca2778cc5b02ad3bbe30087289ddb31741a54eeb98ce19a2774c1d90e513b9e0ee87289dcb077c3944ee383c61ca2770cc6108893b7e62b80349dbb31a415c4edb815a1c8a76cc0a90e413b5e62c84149dab04043924ed382061c92768c0ff0e493196632814c9d9f04143924ecd852a1caa765c4670e413b2623487209d8f118c3904ec598da1c2a761c6d30e593b06637870c9d7f1b3c3964ebd8a221c9a75dc6d90e593ae636a872c9d6f1b443964eb5857e1cb2759c1270e4d3ac662b834e9d5f144c3934ead8a1a1c9a755c5090e4d3aa663782f49ccb009c19387209983330473288c9117e0fc44604e65915e39926eacaa91baa2aaa753c7270a161f142874ea58e4e147c6f14ea3831a06446264ea18e5a1bc425a8e169d3f14741b083be9d3b025c3914e9b864635da74cc70904413a5e49f848b12813a560d78d0d03c93a4e1298c4c9d2331542c0833506253286391848319413a3e3918cef1c3e))) (q (ReplayFast.packedGroup 6 0x1ca40b38231035e3c0a736ce6d0e4d43fe6418721011a1caa87ec729189e43b42a68dfaa1f7028c0528c4ca1f337144ce4e0d97ae0cac70650f789ea13cc62950f584820882879c08d0e4143c62af9046a1df3bcc3e88eeea1db17742ef8c4ea1d71dac76d4f9b8e4200940998f9a9a1b1ca40d78d0d1ad1391e52b8e4714b143a604f872aa13f18ec84f50e7866e1ac42d24ed3991614fc76950e5931e04644c84ee98e52011416d8ee8990f08cc6434f1f8e4e04bc78f50e38e4a1bc42158f10a1c31ca41198d68a1bf23041f888bea1bb221c1cb888899271ca45408d9f1925436e39282eb00f23b4286cc727096a1c9c6ec85370f86142286bc09b0e4d3b1e2938ec6a1ab32cc63a8cc51b8e32f474b892ca1a7162c868c6590c6d433e2a981d718ee37ea866c03f021a03da836c2db20d9432e3938ead1d7a0e9c6ac50c99d06292c863ca2f146d42ee7998b0520e23dec7a48cad18d63d1c6c290baa18b3c2c3e38e70a18715f42c08c4e9cc701640978f1ea173061411b8d479a8e0892860c6670cb236527a7cc751e9e430449590bf2172398a860cc851cc542fe8308916a07b1cac574825515d531d646f807511c132ce659832518e940ee81d903d0e5142f6566864f159542ee5b68cdca173333c7a65001a0021ca285bc3a506de3ac285ac3a906623ee2859ce97123135ee39682e31af542c62d58e1f1a0542be1d48331177d42b62a485551e0130be617868ea15708cc11550a9874a0ea462750a787d60c7c80190a58f4a0ef2851c3ed07de1ce2850c7290aa6427e1b08dfaa13b1e9c6da509b98ee0d846b4509998a60cb4706509787d20da41f04f2586de3c9284ac527064634da6d3c5630d25424e0af9092986316646188596a01b0f241e9900d1b4d424e0b98ef09a9b0dd46a64d3f9a7e1c8a848c55f189d423e391848308423a22617cc2f0d0d423616582c8a1170fd41f98738a11302343955087831e42161208e6e9e331c8c241841f1e3140d66819034a04329dc5478aa12041420e39286f1206140ce819859ea08316e48205081834e314283fc2e5059141f639084830836327c3ce8f04a0f70a5c39b507981361c9a83bc48318a541d62428f1aa0e72c147bd901b20e32c445898d6315fe2c02837c54b1e0141b6022904ea0d72ff45fa83dca0d324fc05b89409c9f3a5c4968f4099272a246ddca9d156138e63928d031c7236ea661ccc31926393a833ca371495419649f84931281418e3948041040a35a2830c93f015e250282fcaa9041e2aaa82ec72308421a3c6118f06a0b72bd4580505989de314a82bc7290aa61c640b550378e4632dc2159036a0ab24fc2488940a0a725944b650518e461c9420f8f1118423c1a827c07301dd413616882c89aff300c2738d3d1afe1ce2825c98f09de26426facaa91bea2aaa603cc0717fe3bba824c07304f9305e7868c171ce130066da8c011bf5411e2a68f00a08b034c06a8c4ca087031c0648c4ca0830c843549014a07f24fc2468940a07b27d40b489f6a07727d42a989f6a073105c76b503797ca3c1a810cf6d1f1e3dbc5618f7117c2408281acc531c7a1544819c79d0b3940c639284dd1fb940be76b8c4e9dbb02d476e502d98a633d42ab860aa057320c390502995422ad25f3cbf117ce3c62813c2ab1d9940961198222a0471ee470750219eea2bbc80d901f95ee40765818b10997332e4628501b9efa32b46358f4719a63614660501989be314a80bc4470896313a7d4cfa90e5540562cc87d10b35404e1ac8eb0a0230cdc6d9500f8636313a806c7a50781402e1aa8eb0a0131c9c3b28eb2a00f0c545df50058e4a107c26e8f109b33309460c8f1097d7165c5f5859e99ef1ca467b8cf506be3662801c31f07d60f02800ccf518a6154477a4fff811a1caa7fec3e906d60f827fdc72d01963fe616a8eb49fef026c3954ff586e23ac27f9c64906460d8429383ba9fe3026c3954fef86563c6c5f683de9fdb1c9c095813f1d653fae392842b06ea1bdc7384fd98a3e3f627d7cfaf0e49372611b83e91b913fa628d8db69fcf3c5417387249fcb014c02b8c4c9fc73b543b08ed29fc3313c7e18bbe9fbf036c06c8f929fbb108c7884fdb8a363f6622485149faf1ca40b282011dc53f5605180a519453f4e39682e71af13e4668184e91f213f4622c808d1d553f3e39682e71ad93f3675587c31df53f2e06880cf1f253f261b483e907cd3f1e18c8bbe9f8b1c9408580771d9d3f0e22b8455189d3f067d484590e453efe0448c4c9ba337443944e258e461ab42448f1a985716942d48c2b1c493ef6228844f189d3eee3918cef091212146be4fb986362efa703c1c500a6381a7dbc35d07d20efa7dacc531a0615642d74fb38136020c390851b19063aba7d8c29b1f513ebe1b484df1f5b362c3df8f0c9f570d947974e158136020c3908c831bad3b3e3928ecf0ea638527d4c76b1d993a4e1288e929f4f01cc151816719761e2c13a4fa582b63bc27d1c1751de135ee6bd872c9adb35b43964fa18e5a0b9c78a8f9f81b603646264f9d82be3bc27cdc721054601cc3b18ed89f3301147814f97859e0b22703c04b0072381a7cac3a31d613e4e0c9819518993e4669e84e51a053e3e55a8ab71b3e2a747c6ca7f15113e2e0af81611f131ca431c8dfa9f0f1c9c224851b1d79342e39384570766) (q (ReplayFast.packedGroup 6 0x2f6c80051f7865e121c78d51f598c6314a8f9c37107b547c619891baa3df0a8439051ed821e042439b51eb88523b5a8f4c09b0e4546de8db87991f6d479e1fd84011b393d364de91ad13753dce7b98f4d23ca24d27a6cf4d1299479649f8941125a1dbc49551e394de071c5365135961644d458651e1873a3f1a8efc1b92049477687f84590e4d2ede0778bb701e1476e022813301de47663b880eca3af08ac11d822f0e6d401e2c39006a3ab1cb466f8ff8a04f096c81351d387460e9c62751d186ae3ac28e7c6670cb208a28e6ca8d16222a845818ab5230245128dec1af048246f28e5c92b1e8147263918c8b066e3c6a8dec17d23793b0637a8ec0a38f1c9437884a52062406478851c58e460cdc8dd51c3872614528e0cab1156639fc54a8f82a37f08d439b51bd846208a28ddc7230a7e32da8dcc059217146de1ae83e9078135363318d4ca36b263c08b89909ea71cb41688f169eaf3d5c7a9898f1322261c4bd877912f146ce6ff8f14999318e42ec863697fb0ef45fe83ba9b871c8c3588dc2a213295c2e68a589aff13b46bf4caf995e44227b8ccaf1ee1336666c8cc8990b32144a64f739e9a253a884d1091ee546c68848af8997f36445568ac0998f331c81d8cbf148146be6638a3ca217331c51d4d919b22442a5f0cac517c145ee02d917aa35b04d42968720a29b3a8c6268e932299424e0c581b721253e6639482db1f313576335855b1ab940f63938539207942d622590b49c1b2f5470650f18afa43c28d5c08d0e5546a61c9852f07da0f7a6e8c54d1ba1469e7f487269f833f043954fe789561cb4256849f1fcd469625483591f29468e12681751f393ec639581851f6132565c88c94a233060c12e91189c630cc47184ff58bc63fd2748c31b1d2144d61499134a34309440d8815f1c8543be8778728a1d743ac391519f81aa016c0e28f26a33b09340e081751c6d3f367e68726a337129c20c844f1dad4666254836506a23e52654cca90e55465e16986bd1c2533467a58cd0a18b431439251958dde3aea8c9c6e51d71464612e825f1899463e3968dff1d69463602e8222a31737fc778518981da01cc39051878742461629a84b51fb1460e0468720a3032b0c5f0517f866e37ba8bec335185545ee02e8c4ca2f3174c3965177985e314a7b7cf6f1ee145d66628cbd1b8e41844955173956245c68858abf1b21379649f8de512813f8e7f18724a2df0efc3cc83c0a0ef121c83b516d94ae1dfc52c4de18b0e378278bc72d1d6a1e1c78b516b8cbe45a619b85a8a2cf197c1ed51658cbe18ec31b51638e4e3aac3d98ebc9e1f3c343dd8f0ea2c3128c1b9900aa2a70e6c1aa84a322a5457e043808b1899457639289791d02456e4c189989d8f1c841918ec6a2b3016c7c9501fa212407a84fc6e5213d37de0858df69e131c8c21086b11d121f1478451578e4e016478f51558e46120c20f8f069aa7354c39251538bc60dcc75851518e4e1c246278d5907623aaa83dc29920f539e64cf8e7912f2260a5f3c59918622f9c629514f83660b9c6fc514d82e206c47ce514b8a4e45227d1c25d1f452efe19a844b062e2efa748c44b1d21452631f8323077938c62258e309a5334a43934dab96162c347198daaa1ef263c87b8990a25334148944d21841a348289ac29118a21a8489a5147956a2c445618b0317c245168848af6a2871ca40b28ee6a283011463b8f88a2731c9c1d991389dcf1ca4771874d1dcd375e3938fbd1bad44e65e58bc722721c9a89fc5371ce144f634887bd0d1544ee28e8361077544e628d8fbd1df144de62e820b18a144d662e8c52a26701bc898c13301dd44be0388276a25b04e40774cab8d6232aa895c6410c723c0a7c3cf870e4d345e1918d16a2531bbc36d4f878a6a3e1a893ce7714c12fae2cf8beb186e314a7fac3a51fe944963788ebea0eb1c8c2999074a2471cb406b8ceaa24319243278729035e08a288fc1af00b20904855511d927e250405c80bb18a1382e1f48e0aa2370cdc1ef5119836205d47d24fdb8a723f6a6c4c72d059e362288bc29b1975445604587209aaf1cb43788d56a22722bc661507f85a241fa888cce32049443e1d3845106663ee2848c7230d62343c8488d2e9dd31ca40228ee905b61e047814d29875634a2630cc6118a54086322864d0e71428639486e521413bce88290c31e014276394909d1de541ce39383a10e123a9a799cf3320e540f61c98eaea17b3ccc85e903d14ce29e45309020a0373ccc80d4e599e6639627b7d0bd1edd31ee7998c7a9b2342f46c84f4b98ea3d2a72fd03b1cbd396e63a903b1966396c5264cc9a076332279ccc7519663ce44d84cc7a076331a7add03b1eb5321663a8c84999f31d46674ccd996631d46664f4d98ea3d3264dcc75207632cc64d4f7f996631d481d8f7e9e6b31d46598f349e6f31d46598f369e8732cc81d8c751e8539ee6598c75207639ec5394cd7996631d466b4f3b98ea32cc79d510d996631d479c89aa997b31d46598cbc998b31d46598cc4998731d46598cc29cc331d46598e6113093d467a78f509e7f31d481d8cb31e7d3df67998f7c9b4b3ccc6d24f499e663d22656cf3319593dce81e8f729ee340f47b84be1a17a2f82657d0bd159232ba885d03d15d9442681e8aeea20f0e641ce8c4ea20b154c0b48728a207025404c8c4ca203) (ReplayFast.packedGroup 6 0x37be6f78ed4a5cb298494c8a88a5c703e407d81f6a56b24fc4a0911d18be4ad2970ca4b21794a164b79284a28f451c80d528592f245744c19284a5bf26bc66c52dd9b8e25bc4c152db913a22bc86f8f34a5b32a848b88f6d1f1e46046579222a5af05c47784f3b9e76397a8bbd05d22ed407680e901aa5ab0a441498c509cb715940fb50159a0640528fbd1f70e4547065458a9d2382396c55850078652401a897c2d1225d4b4e1b891a4a5a314e473687c91d594b3e7d58c4e9f03474c6fe4efd84763bf26b0cd611f014b3625084a3189d4b2e6b28ceea5771cb40dc923ea4ef263c93b8990a57f4afc3c292ba9b871c8c19b8dc2a5934b14629879f1c7d498e9319076a58f0c741f58f20a0df15548374ed7884a3b5a962cca10e46314c1958e8e99d7070c67552c39c163c828e8c4b323a14b063908487063a383a95bc92b256e1c8a5f4cbe9077d4afe327863b044547461b991d0a57b46b40968eaea56f335c95b52bb8c9e18ec11252b99552082c55552b79b8e42cc93a513795522aac82f91371be93c961ab8f24a56b12342488c52a56714e484c509797b62f6470583e50f42425a958ce0b1c1a0cac3d683e49c7b2f8c5f68f1a9ff31cb40dc8ff8a02b405418f8e3ca55f06bc67052ad9946088287ac1c70bb243d2603cc33180e314a955c64921f94a469488c529eff3dfc7c052a98d321a7c39c52a78e460cdc70e52a5873e0c641dd52a38b561e842d752a195162a7294fc3331f8d4a763508c52a53716f46294e5b9b3e29fa7a3cf471b0945d66e58e0aa1bb0b2c16687369ec70b7c13b4ddd8386421a8f1d1e31bba3d8a911cddd244549d693a90dd22e936468f1927521ba3642799cddd1e6542ee6ee90baa17b478c6ee90bca1ab49d486e90d4a037377480d4f81a3c63e027a6d27521ba3d3472d4f39a1ba49d479c4f65a3c63d926c9d1e31b25333686e8ccc9937437493a8c9a9eff437493a8f7e9e6b437493a8f349e6f437493a8f369e87478c93a90dd1e9a3d0a66bd0dd19ad3cee86e92751e75443686e9275221932f686e92751979331686e8cc4998743746614dc7a4ea371a730d27521ba39827a8d2751ea13d3e93a8f4f12c625da79fd1e324ea43747a68f3e98d737746354d859bba361294cd1e314ed4a5e93a8960a52b49d44af5293a3c629e28dfd1bf0e6e08fc11452918ab23ed43d085aa9b7336e41f0528f8ac61a42789c72d1e261dd475a501989ba4062946c07305a209da84cc3930cc63ff484c4e7ba4ea478c86e8c9b1f0245b473d528b9b8a25e2944d239234d4a1e3968d79019e3392942c99b12ca3cf2941c3371bfa30aa72ace5519b137be63e8deea40f01c49035281848a3aa293fc36f24b949f66fe9220a3271cb42ec9192a4f701cc903516da2da290a6eecddd16aa1be45ab4ddd9bba1c9273cc9891cf149e61df879b078549de27181150e493d4e0658f52a4831ca42a89240a4eb25549388956a1f31c944bd898721f149ce39682cf03723ad2938c0cd0e4e12dc0628724a4df1cb40e182e7247549b639681b91b1148d639692351ea53c5652b85c514b148ee396923b1e2949ae13f875f04f549a66fb8e84a4cf14e4865526585ce4132931c46d08de30ba930ce911ab1497e8a28b02a4bb16242c58c4ea4b7428c29291489f7f02447df52599b36397a658c04b036a32c25dfc39f0b162efa92bc5590b5549560fc875303f5494e4c781131321433603990cca4a3093c1689048987730b461d913ca19b04cc8665229847a48a2927c72b049e3ec2918c3a12461493631f864f0451492e86e88af21be3312889d0dd222549264b789831fd130a66148c352279491e19b86630b61491632f85b0a487442c52752418e5219241b08e20a47f0b3c1278d890eea3c4a824c29d209135b617381b31ad948f6626804b03ed413612781c3209948ee3c78e12a473129c2548c4ea46f093c7a95235819612dc39352338632161c31f859ca463147c75650b58b0e42d2917c3750c1533e604b809f19f148b6048808919f13fae392853f1fd548ae0468726a4531ca40b38ee898ff058c63f875f04fd46fe11691be98c3082c3118c609e8b1c9c28e8ea699671c9c2558ea6a07733644cc89ae9d773aec75f4c75992645c284fd09f0e5136467a68d9118ea40ec6598f45158133667a68cd89cbf3d3472f4cdb9e9a336a7accf4d1eb132667a68c9899373d3464d4f7f9e9a3dfa73dcf4d1cf53aee3e58ebaa2cb0e548b25227872a18fc31b4c6198c23142912c16f1de1488e8d88f3315e62bd2910c65f1855487e39384551e552eae5d58bad1ca5487603c8284a43708c40d7822aa43337c414e8c31242f0c8c39052158c920c8c1dd501f8e5a1b942e98ec29ec728dc5288e4b1eba29e47b18a8d1ece2a847b78ab51eea460480f901a9a231cb42ec8d10a42701cc0969043007a03ba908c3930a3a1452907ce7f1529414e4ce8e791d02414a906c2e708521c92905cd031c7a0c8480a520985a20b8c0e180cb0591481e16d80eea40b0954395520386624782900c08d0e5545f6391858b22f947fe49f849b128147f639183370a72387a8fdca570b7e29627f4cdc5133147be395844923de3f027c3c49f0e4e14d47c387b71fd144d65858b0d0d4644d2840ca5714b231e484050278e561d9c8134ec99e0a1e7476451f997ae)))) (q (q (ReplayFast.packedGroup 6 0x2c646564f2d81a23cb29cbd397273e2eec0e59398a73f0b4412783930a3e3c4c75a87250a6e320c785d27101963aba612cc19184a3c2a68ec0c305ce3472751c0cf01a23a8a91cc51b24723be29cec96d22b7456c96f4e4f99a24bec7279294992314dc6485039883a40e29cdc09f18994e668748e3aa64f4c9c58553979fee147c64183931aa214dc93287249c77025c6264c8f848208aa5f8c4991bce2fb45f88c8f1c754e56255851b27214e4e2ec81c7210943c633590f09d6f3ae43ed8eb6a7233be43da8ebca71f14741d08ef8a71b266466d538b9f864d6a89fc7250dee44fa99dd10b26754b8652792e0a7130c7c1f583bca5c32a54970513b873a44ea9c1d11327053eb67d68724a70f08bc11f8226a3271cb43849192a70b460473f8ab4a5b3299494952db913a22bc96d90df253349647408f64993739ec64d929925b14b865178e77146e299494992e0a707334497d51f1a3e21c8a9c0c7230e4a10ac81b8d999ce23664788537f83164b5a9acd03f20aa4d626b0ca431cee35829bec7250de21c8c2158d5521c640dc6cccbf91b314dee8259379a1ca4be29bbc7230a6a0eac19b8e1d24fe49f29bac5ef15554dce16880cb1d694dc62ac8692a6df45ec87a4d998d1e30bc6cc8c52a6db1c840468726a2cf0cdc8b34cdd830a47ba77ec2d91df9362e1b48d8a98d731ac66e4f898a9a3e229b5c2e719ca0b229b4c7091b7d4d9e393851d07424d029b2c721049e0a74946534f9a064d3a802c7250a6a127c80253638e4a127c2618faca6c30dbc1ed50118cc640429afc5630cc6439a9aec3371bf947ce29c84551f86474c8f9535b866a47829accd0325212fae6008beb1b694c6618f9318a5632f549584dbf875636fa9abcd031f6a0cb46844be195622f828e0d1c117c149f639185390cbe49f29aac08d0e4d4d4e8d78a4ea6a32acc5f0534f865e16aa802c725083e13748025349a6921c8a9a6c7230a6a115c1988cb6a05f3f0c8174ec18e0e1984760534b8f5e362a6f5c8c11bd622fa96cd33323824b629a4cfc32692313a67ec0db19f94d2619a8535196d330639185390e4a349c21590370de20da48bb528f8dde4a3a669ccd319814d1e67a9254a68b1c9c255851d20e54d0e2108688a6831c9c24f85351d5d49fe93f916699cf0d5c6fd528785c64a1c6734e3d9c7a314a802cd8b0f5e40128aed15d25bd44ee324831922754cfe28e903ca67b330c7a0533b949e4ce653292969ad706e46b54d4d866e14fc6a65337945e4cd2982c96512da33549824eeb95462ad271dce3b1dd54cd672e8e7725ed3d964b28f3724b24a2c8864cc78f523bd28e8c39923a14be697c893e9b1b09046c64f1b86563c6a909cb991722484a890c63f22414a7e2c08391253d3d667ac8cc6993332646634f5b9eb23d6a665cc991eb531ae6358cca99a731ac6695293a5263d92999d293151d4a5e9498a8c990b321494b4f739ee64a5a66dc9b519b54a564a59294a6631be41768724a3c7478c3924e9584663a52981c57f26054cbe87d872a99bf337c39651b3a3661cb2735ce6b0e4d4b469688726a47f48fc3964d6d9ada1cb2932c0c324c947e65ee91f8a413092c904520388ae480a90cc29b2431397e10282eb035e0904024817703f947260a191c89de72f3c5e88ef2a50b46b409d52fda5fa1c9a85bc5db216d3e1e7c38726a1270934849510f8b02443a8d1c1b123452ec65d89284a38347046495249a4924a126cdcd9b1cbd4bae5448aa3156a3e1497552478e46198c19b924723fa4cb66fe8d029aa71c9425983730a6a354a8f1c97b21f249244d989af19b6478a89fc429227d4aa69548b0ca27f1c941ba913ea6570b4475a50998a6e4262886d10d1cbd4ca60218f1ca5ab4b5458553278d322c32992c535093e1452991c9991ca92ec65d89248a39b3dd4532901b25264732958cbd725614c866318df699b306e46534f399e72336266fc2cf19be3c4a98dcaa326362a2298fc2cf1e2d413e168904ea03b3dd480e531d9b8e33526cdcf351b8a366a862c7250dee0dd429f842b218936ee6dd8be0a533298c94c52fd872614dc97e4bb19762266298dd1bd14fd4c667058e2b078145ae681916aa62f09fc3ad8278a34b0dbc8d253158aa216cc2ce53139f5e40c462953118f5631ca5f1cbed17c63a225d8ce8112f54a6e94d8e5e9c8b2c2c5868d9d05260a447224fa18e5a070c9378fa101b62ec291dc72d01ae48ea7f4cfe90e4942ee85d8af315e939ae29b8e6aa61f46c4581529b9b0a366a8fdca5714b247ec94d530d8abe439a985c69721452fa65f483baa24f449c94c530994964bda983c3ad00b23aaa982d2851b8a2662981c65f21523322980c209041a1cda970ca431cee4b827a9cf530e594bfe4d98cdaa5fb127c28e8efaa5f7252494a523d994648f297cce7d128142de1ac90b6a5ef298494c4f2f86ce3cba97acf411b8d3a560228e94a5e7033c0688c4c98cb050463251e3a21633648f150b7894642da978c627226940563249014a5df1dc476852d5a5aa2c32975d18115624baa723ca951c8e44dc8a3ca651ece4a4c7b78a8d1eea2a848a352ed9b8e25ba975d17124454ba629c917e9b0b371c79e510994ae296488485c90e7131865548aab20be318284bc369212d3a367468d84a5cf012c7434c618c4e318276ac1af0451) (q (ReplayFast.packedGroup 6 0x30407753e38b723bb29efcbdb27bd476603982db23b249ea65ccaab20be32e29f0c5571a5d4f7e7058c5306d60f8a9eec0830e4145668ac805b00ba45ec7498f9ca7b71c8420c8ec69e071ca4119803b1e054f668538c52a7af0c8c29583bca7ab010c1028ee4a7a71c9c38484ab227248e29e8c0970e554f3e395829b049e3ea28c5d18b18993b0629b86af1d8130de38491bca4771cb40e1923a985b30b461b85a6a79b2c4458191452302367c55a53cb9e420f0c1de8c770c9e3c0a9e4c72707263d129e3c08d08b21c9a8b5c57f22d54bd649587230e42245c74b92f4a78b42d49e1cd81189d4f0631f90a699e312f46784c639cc24b7a8dfcc77008a345a940cab322e13b7601e8fbea76f34146278d251e61427e39485d9213d3f460418fd10e453cae3938fc31e55415e213902e9c0b01cc7024cb58afe3322905c57f2415390e1308e42a0a725b487c898920a542061cb82209b8f352404187209763020c3904e61a2263d2c49a92fb12de39845d88dc6a50b2c44834ccad20d1478e2dd85aaa6eb020c3954bb78e42112483e536f8e5a0b441258eb49c2331c47084bbd9c0e02247c952c38a5e35425fdcbf517f643ba970ca43235e4b82990c7210e46020c3954bf797ee3eb2975c6212145391e70393baa21b25ec88652a9a5522c2a9d5c66306d6182a761d205049e3b0a898c03922614a2e3248de89e730e8c7e653af89ce3e426b0ca2f1ac141a67a48f4719a53b7e01e8edea23b24fc4a0911d0e423a5c3919069275d462628e82db008646b428f9188a24b1cb425a91249da312d475f4bb59fca08cc0d7822297672ecc5da8ed0a60b1bc41b484d89b8f444c7a5893525f63d046e3930512ca3cdc79c928b1ca94c6e1d680591aa14e7e3248323077135266a4872d273e4c6c9d54de59bc2489a98dc72d097a443c876539fa73e0e4c70a4dc98a723f6277ec299026e3bf2898c0732261352604b809f19ca35241689271049e3ad425a92650e4947ae68291ea9a934e7c64191c30a6e49943924e4b874238527e2ce0b22dd4dfe0e0937e9937364c7b352499bfe3f4a9cccb9717364e628ead2f323a93b162908ec4a77f3f941115085a0ee12029cfd39f21d2025c6514e4fa226393a896d1ad22593b2e2438ecaa73f4e7c39687cf0e0a1bfc3849085277e48140c783930a3e22748898f4b1ee63d3c58c8abd16821cb496390df19060944124809f0136020c71d8aff134a374c9d48917115e24b464585371c9e43544bd897324923d5c87c8cdb25be3d648d78c9b1d063d7c7e28e83134a437c44e90d50e5a4ea429b897b24924b7c3928dd3125a0e4c28f92c7157a2d0473f85d30dde2bcc80f8ec312ca1b746e28f3d24b228e472592931a9229fc94b8f691ede0904114864f1b9236747ba901b16222c0c8a29181156a4c6c97b8f4d1bca0fbc74d4fc5848246f4110822914fe2eb46e48d931b3a2bcc7f9897b0e4a25946e28fc51c8d326e39693a90a6e25ec39290df113a43546458dd3125a269428f8b41145e3fcc90a83230c923a6c51b896507de392c5288dc51c123cf47ae925925264cd472e933319362d043968e7f0ba61bbc7b48af31d863dbc36e85f91bca4baa64dca95193624fc834906501564c849614e47952a435479e92591472294485e8f4d20ca391a6a4c5f90bee0c8c6a45321a6423b3a975ca7f25d54efe0c790850726147c1598c83276a020c7d89215064619241ae8d711c1e3c845f68c530aa2357a842d39f0e5a1c240c7908499ef1b9467b539f849e4e7c67c90e90e124efc9bf9397a5e64caa9dacdf11d994e7e0c7939f1b1a0eb428f87cf19063fdc757853724ca1c925d3c3930a3e35c4961539f83864e7a961c51f25854efe0c793be9a231cb425587091a214efe04d93bf174e4ed49cb872d0726147c32483231bd24eac8788dd6a76b4ed41298bbd272e1cb49b793970e5a0e4c5d38ea5221e43b29dfd3b5277e1c945de8e071c752e9e12093bf0e4a37144bd93b5177a4e5c5a0872d05661c2455e8b190492094c135826904ce09b46418b0b15e6027c04d80831c76328c70489a5122e381c74c8229199e22741d68ba7115e074c3278f730a3e437c9d68dd32226435453f91b71e9e4b1c7e2892d1c9e49247aa897321f2336c96f8f59235e2edc0e98a7f15fe174c54a819b145e48549ba91e2976f42844b28bb701de03c479e8bc5021a043c92c9285210228e409e8f5f1c9632d46c9929720ae4edc0b18df71dba4a048df5057a226393c86a924925be3cf492c8a3914fe28bc82b933518c64ae46298f6920ca3dbc975528185d24a02975ce7b25d54efe29b93970e5a320c04d93a8a76f065c9db8228a77b1cb42558eb78dca3ada90ec2eb24394ed69cb872d276a4eac9cb872d276a12f488790eca76b320c04d93b50a3e4e4290ec17724394eee04b8c4ca77319241918d5ea76f071471d53b18a3e4ec28e1c51f23854ed69cb872d220a0acc38490e91d9a090404b8df1194608a40cc864f0646357a8b2d25d22c937ce6f980f118ee48529d9d3a51c1d4ec68838ef8a75f02c462853ad9916050c9d44ec58c8e3b129d5d10f21e23562896d1d922593b1637f86e11d894ea628f83931aa14e9e1b08d16a7470eac9d153a59be23b32663ccf719ea331a9d1c49f0a6e3eca71dc09f1c754e8685f92fa9777) (ReplayFast.packedGroup 6 0x3ac28c8c2ad232205d414252b7a56e3cf2a1bc5190a461ce27afc233277d3d767ae8f5f22da293aa1ac3370d6211547e194338cbe157c92e85a4a86344142ca4f918d6247127a0d1131e81373633183e6988b16dc2da8c451b9a3e42a17cb9317364bcaa16d3311af150ae0c9819525e5451e8858f61149e364c8a34fe99fd24b7aa14cf931cdd472e66191caa84f24d497d5361a3a64d846274defa5fe032c4d24fe39fc637ba60acc15184630226c1ce0b1b054da62bf9368a84b02f40978eb2a8471c9c29c8db698ff31fc6fb5421930e2672984ca431cee4c226bdc72d036635ea842c44921093cee4b28dc51e75507e1b083c4a83b160c0bf90e6a837132c1ed54199b3e1ca2a0bce0b281950560c78dd0a82740849c4541199d61cb275fc32d1d7d503e32d87230a724d7c8b383370b1616241b891f32012313a857c587215d503628e9406a817314c80c836d09b1305e392853706ea305a770c4f11dc1395629c92b09e6b3cd46e28e54a4fb1c8c19b927c9a33192468c517fa2fe1c8aa04c66b0abe3bcaa03c35b24f14c7e98f872ca80b185c77f5403859e33faa00c35507754ffe16781b305ce0b22733c1671ccd4fde0af937e9ba309048904fd78e5206bc7eb4ba78e42113c9ed51959a0a465268dc7210a3e0c8c94586492772346c2a88fbd174d3cc61208228a44b05649124c018dba3002738c6b327e136d60bf91ef0e46020c64187209c7b47f471e4e218a720eac8b34c21a4ba19642d24c1b9836308426450f7989e430c9ad502ba7e240aa725c09b1c961c9a5f7cdfd07be2fbc6294ed7a02e3b5a9e9c5e90bd61c9c7de93d2a4ef49dc87b528596063ddc9424c3d8b4a30f42d6506b8cce197c1135229a4521ca2602cc0520d63882648c663192130066008db50c42314a96bc15d25ad33fe1718cfe97f33c445fc8e70a763026c3954d3380ea01cc6994f9783723e5a93dc05900be3fca767c0bd1d9d494e7498fb0a73f3fcc29383610f624e7a9f6d0b927da3f9287bce8121ee1c9462e925318a14c0e391832b090e33ba9a1c6a3268532e67d790311c724a42731c0cb1cc54d2e39284250a6a40649a54dd59baa317465c53fb8e5208cc68651839f2644427dcc7230cce0e9c1d1833721214e2e682937c97933e4c6a34ebf8b723422729c18f1b19406e2b28d2ea08f430c82353cd95122a8c7b68f6f1eea4f3480d53d58e5206bc9ea52efa5de394a8cac6ef232a1f2c75f50d3a1a61c9c2c5872b179218d49c583331f72460a9c5d0d30e4e029c39553f9835e42aa5e4c5e10cb218fc2c58bcb179242a431b50d38e1217841d9863f21a541b693884ab20d94ca602493289ea71cb41278f529be7479c95452218a6a36da91ec2eb24794fd63958ba11c23352439050098e460cdc3588d0e9cb746b408e8d509ae71abc6b94cb58cbe32d293ad21f1a4935ce3328d729d53090c754506d826641b2758c35106ca3ac295bd113256d435686a92750e414cae995872c9f8f16047e3504b9b8a412c3924e4987260d7432483e9275f0c8c28f83c4991b0b44646872c9fc3313c1988fe09cc3199c0d08d2e990b321449f8f73199e246448b876d12812fc624a8bf0a0af2f2482b4ba7974e1c82663ccc70e5141fe061907e997b32f473051eb979247aa631ccbd18c5371e6e3872aa72f4e5c396534f97aa4d3a943d2870e594f569ea8728988b31149d7521d856a4872664c09b0e554e669cc872aa72b4e543934dc98726372268ecd1d0e594ea69d48726a71f4e3c393535b88ae4d6a99fd33f0e4d2e86041872a99fb33f43964d6b9ad61cb2787cf0f0e49365e6cb872c99e31154678534b8e4a4d2c7884e438392390a762c6a71d894e469c88726a1e3177487851d18baa4742969c5d525a532e665c8aa8a32b46543964b9f973e2e7488e4ba397462e8488e53fda7fa1caa7d0cc8b0a6e394a9fed3fd0e4641e40ca81931f4206540c98e09032a064c9fe872319922e5c9dd4cc9843e160c7c9804b0e12197c1d58cc91c921ca29fec21f0b061cac0c9819527fa411472d90090e120cdc32f83ab1c223324394920318b239247c952038e12480c9fa50099cb64ff4395818f032a064c10f858320f21ac419b865f21ce157c8048c8b014e197c9108d0f215237f2804d04520123acc87d8721235a315c025919f278a3a1c07480e701ca1ca41ca8df29cb71cac0ca93fd031e086410d85830e5a448c1738dff0096197c8088e5b21cd4ff6395819503263e84393858327fa19ac33693f90bd64e2c69253f9a7f21c9c9fe866b27f61cac0ca81930e4e1c2475387db0cda19ac70492651d72131498191ad0e5249ec39384491d2235649d8527b8e423b7676e927aa7f712fc9fd53fd8e4e1cac0ca821504364ff42f490f10abe3cc47798dd11f324fdc63b8d170e414ff6393870927fa17ac9fd8f2aa7fb1c9c2c187090c7e36fa9fbc29d0bd243c4394803d00e63a4c9fb53fb8b064e2c6ac53f987561c9a9fbc5e917962f3c5e890f10abe4edc3948ef31ba21d4413b53f59a4a489a9f9c073054632ea9f8c72b0ece3b329f7c72d1a96355a9f6c72b04a23ec297ac3e922dd3b46768872ca56f4adc97a4dd786ae375a634c5c318d14fae1f48bf507c54fa63119254a4731c9c7de9238a4cf499c39353e7a35a147c7594e0585b6057c70253e5807a))) (q (q (ReplayFast.packedGroup 6 0x1ba43758323072a360c8a483ed07de37046b28dcb0d4a31a27fbc18f1fee374402d878d21f64dfc8829216a2470c8c85a8d199bc23464627523b8e5a0b9c91d4ff79fee1c8c14e87210482063c7ea82211e6a193c3c6912321fe0cdc358857f20ea38fc7e2829b0afe1ac46f8878d031e4fdc9bf8729220a43d4a258beb0b6e16d437086dd1afa52527e2d0fb233e31dc703829d0e420e5490c8fc4a92b31bc39c549381ae453a8f2d19f21f542ce97690b319a14a5639680c3246d31fe0868e0318fd49ae124926aa53b1a249a1929ca227444c97d929523ca3d0277bc4f51ded3b4e7698fe299670e4c6595491a4b244746c2548fa63a40ec96f948d9b8a51f2a45c2331f31522645790df19ad521e97d90bf198542ee8d890baa90b361485f8f3ca3b70b6c8ed54838a3e36daa40cc4b21f151fe7a08d849cc30cdc730547d92f23612a3dcfbf0e5551e6191863f0b31376639383ab1bb136b639b91ed1b5951de392897b1b8a260c9c652aba5561ca2a3ad2f3246d49f61d5927c9987330c97d929523ca4cf2a1cd469126a4a54a1d891926794e0e39089171d2e4e0aa21ccd125da246474b9443122d3d467a89438a8db33546258f57253e51b2a39ccd518963d5c87c946ca0bb41743914ccda8d2333294bca67252d4cce5339332a527299c9494f5d94ca4cca8d7d1af1eb93b5e8d78a50a217442c7ae4cdb9336336a96fc99b25bd321664289709a7b32144b94f4f990a3d3a7b9cf7312e1312e7b9897299ab3dcc7a750d5a1aa335279ed0d51e79334686a896ea227444c6684f4ba2263d2a661ccc319a1310e6f886b31d993ee61208fb8a3232e648c84f359faa323a65eccbd1e69311e6238c43189634f42bf90329833481460c5103a2061c9a908c4a72421470e22791c2a32b465439652cda59a3b5a8afd15f0e4d50ce5e89432a08f2f448235289a5121c9a9a5c4a726953f868e98fe0a0af2f4482b51878e12461aa32d4650e4d2f963368be4a42f0a6c90b547181061caa7e4c3951f91447e0c7911ea8df020c3954ceb99d61cb2a12d4250e4d3ac61d28eb0a5af05ec96b54038366500a91bd2370e5941fe125907ea69f2f4c9a74ebb9d761cb2792c5df1e493e561b784b31f29396e1d68e5a9cc31acc730535b8b024d6a71ecdfd1c793e2639490b519023e2462750d18afe43428b0c5e722c150e67ab9438a8db4bfc64c5439a8723262a35c72512f637147aa546999863d2aa10c72512f63714a10529f8e4a25e47409420a3d7127c5e6844f083247aaa33cc8512ca3d3c4b88f56a7bb35249ee5299a4ca1c927c8c72b1f224a64a3390ed01061c8c22b929ea8cf3e4494c872b0106518e391845528c5519622a8e6ca8c71c8c29c9008a2ef4c4465c52998e563e4404687269f231c843958c831f224a6404d872a9f231c8c9328f910e49517621390790e454a6639086cd0d92177c2ee87271f7a147c9c84f379e6e4a6268fca431496449a764cec90e4130661248c191a3d30362138c0d28ba1c8a60ccc19251d2f962138caa9e0f1c8c68784271e0e2f948bb54618d821af48b1545f8d664e940c98e3a9abf1ac404187229c23020c7084bf78e461ac48fb8ca118a544363588e3b0e4544ce02282d5019e44ca897c259225d4a6694c910c99f7061467d513197322e449799130a89f070c84351df8386477c7ef944ea287450c3944f0d97ea2ffc7864fdd9fba31145fb52179be20a7490b8d5ea28708048a1512b8b361664882912aa6931c8c3589348a8bb37c47d4545ba1e2313aa2ccdf90e512f065e082769bdb34f46f685aea8af1c9c7e1933e9fbb340c6228fdca8ab3e44391545387561c2465a4fa18482321a67ec125075a35428f4cbd717a614d42159084a8a3070c67f4ebd9d7a1edc757544b9be20a6c2cf503586462ff2a26c725093e14dc7d75443a0c21c8a994c10d040a4ca2926d24d1d35329e5cb8b9119c6329a76bcc4f08323b5a908c4552421511639485d321413fbe81090a6a0bb41747f78c52a88f1c9c6e98d490e45459e1d2836f22cd3c9625d8f24a89f064c7c98fe500763c9a917c6f7245d3ed62c1818f1f6a1c8ca27809b0e4d513ea278583031e340ca23944528863ed43918d09065a4d5c62987d30aa23bfca2681850b0640d42f685f11b2e0b8c7e5904ca89f160c0c78fb50e46513ca258b97032a1ca46718583031e3ed4391945123d233f4041872119061c847da872300f21ca468194431a120cb49ab8c530fa6012c1758ba91f4208cc3278e9b079a4ea2a28c583031e3ed4391809b0e4a1ca42c1818f1f6a1c8c0418721190614dc9d48d7aa89f026c3934fa18e5235a41038eff220a373a5d4cba91f424ea2a26c0830e41373e394803d1b9d512e2c1818f1f6a1c8c0c98e3aa8930b7c1678d96a88f19f434085aea88b19e433a85ae9f6b340c68486b1065e3ed2a21c6730ce216baa20c6670cbe08a28c9c35b1a2d34463968d110fb6464aa1fcd050e59468e0c991a2a38712f429c91c2a14b42941e0536589d604443924eb583a2174c75a5285a28a4a1268ec2d11a3937ee6fd9364a87b34946ab4e639cc61c9a6e6c3371b9937ee8828dfaa19b49c48668c509f9314fc7e44c6798ce372a7e4c3370cbe3f22777c2df1ddd50ee391892b1d2e509aa1cd05325fd4eae30993aaa5d34ba43914eb18bd6) (ReplayFast.packedGroup 6 0x49943925231814a1c9c0488721278e027c39185351e0248c4390824f0e4e1c8c29a87b70e124a5c9389482a52f0b4478b529b8e4a25ec6e2929a996732cc39351e7a3ce367420192a8a1934ce48649296a73b37149ce4f99930634a66e2903aa50b2a847b48ab51ede46049424f01814a1c9c9e38f010e5a1c2404f8d290e45304e0b3819e9e03029439380910a3e1c82a2fce7f152a2a72886c72707564b42a2cc0890e5533de67b872898471cac15993f0a83f1474a0f4db7824a0eb46db4df9836637e26ecc7091bb1522ea458728976f1c8428d8bb6a5470db47874c3b8e4e12ac99f4fdd9fba026c61d4fdd987615f42af8fdd2546493c3558c2328b243c439482cf0372093c3358c5b0e4e0e4c8868b971726517c78091050a92304c2af824f0afa43c439494591876308c7ee92a3221a2e4c7809105037208cc7cc4c138646147c2cc93cb0c9a382c6e092f31826307ca01868a9e0319ac62d8f010d9241343928f9f27fd443639390f10e520b3c0dc866b0abe316c5e58bcf17a2443498280531e06441477986c9209a4edc8ef8724a60b0e4c927857d0cd6157c9828f010d921b3470a53058a3e0c8c5c8839321e21ca416781b90afa093c3358c5b220a15249e58e0b25e60b2499893050c9e373a982c5991be209dc13f93c700ea0a0c60a8ec89fbb516461d809b24ca1c9c6b990f10e5206e42be866b0abe1c94378904d096a14dc36486ff1fba3c04a04859129163a6a611c0831875516661d80830e41434631f90d0a09b1c9c1c990d8987730ec82694590e4e0e4c93880c30e4a1c8c35883370a7219ac2af86f108563a243498c230afa4a8c6818369260a300c6dc54598e46316c61d945901ba037c8bd8f931b1e49eaa2cc1c321e2516261dc2e3187549ee19b86b10abe34ba71bc29d2519356e3788d5a98771c8c3588bcb0abe49946ef51a78e4e12ac8d34bc381823c9a859d0df1e794f1e64180a10e424f1c3914e3d866e38f488d5483a9061c9a791c8af1e4642ca74cc18f05563b32949d2d922da4a4a973c3931c2a1c8c29c8dc91fa21c82a1dd11328762462a1cc92b287130a699c929722db45b45254edf809606d476f4ff79fee02343904ce78e52177c6734ff79fee30a40c78ecd25ce29fc04689171852026c4958e99134e2f0c4578c3b113a1c8c74b90df18c63d2ca1d8c4b1e824bb473c92ff1faa028c8bd81711c6e28bc51b8ed70e5249ec7b28e5d252e3d3c7ab8f592216364c99a8a8915463db49328b4100be19248db937f220a063c9128121023643fc91d82410d660aac57f8b19217a17642e98abd24aa49a463b90031c46188c96450bd95fe29fc94b8f6d00be1ca432491b724f64dfc391923b217a0c8c324910518b6017c391857f216a165c35286a71f160d5c6b38c4f08be31a27c5c64922de3e2c1f683ef1b821b74a4a50bd957a49a463b90cf200645bc37086dd1b3a0fb457990bd1e2a44242a192c4a4d33a14934810d18f244d457990bd9ede42f480e8a95270a4512634c4271bb52f0e0528fd51852026c87f8c3b1d324b9c394923b0482063c87a92bf04422f0c3598c690dca4284293836118664dfc87d9045233e4b2c64583951f6e4b12965c0eb1d6531a65e182a718d24b2c120818f1faa088479a92e70e5230ec95f923b21ea02f47fb8c2901361c8c87f8e99178a3acc6458323215e3b341ca93030d660aac8db8ca1258a389c0b8900118ee0d5c74292e30dde3414783906ea0031ca42a8900127d2388a713c729072a46dc87d8c57233e341463b8e2722dd2f0e0c78ff718523b32634c2e9028a0abc75452cb831e4b9c3948c3b257e48ec74c8ff718524b2c120818f1faa3cd4973872918764afc05e8ff71852026c87f8e992476316c0b8937f220a0c8c76686b3055631a463b835d06ae2f0c120818f1faa088439492bf21ea023439190ff235a04a484e83230e46090498092550dde183c30890771c1e1a94353839518de475a84ed09d0dc2359a5e1ceb31d0a03e407d91ed178607f2634c0bd0e52388c6348c8b027e32849809303268d31a69f38d36a59743ec8cf8c77259646b41918d36a59743ec8cf8c7718ae09040c78fd504423cd439492bf017a026c87f8eb3072a45bc8db8ecd07de322c0c78729257e43d439186b305564b147138c330fb6341437086dd18de0cc49654d67864642d46278d051ace109c6348c2f1b05475e851914898773a6461492e71fee48ec120818f00b230ec327823b045e3b3415782a71faa04bc05e8e0723da43ec9bf910523ae09040c7805918523f54110923b25ce1ca49c9809b0e461b94a2e8f88a3af3a1463b8e231fda47b48eb82e105ae36b41388d209f13360439486e51f124f1463b8c5b23c9517662b835921f63eee7c5937e9877063c02c8f349d3348ec973812504823f5474c4c2984a230a48cf90faa0df37848378c4e985330a4128825322f6063c79a4c29817a31dc32780630482063c128825322f63f54110839522de4b9c39491b71852050c91d90f50492481471386b10e45389e1f783ed02861c8c645864f0e5243fc87d811f258a315c6198e2718761b8437586bb1b963eec34683cf28ba3792614c06304a2094c3278c7722f64f9c1918d369d33063c110872921ea352474c87231b92470c25f9164987730ec6148ef4a5cf468497390fa98d3)) (q (ReplayFast.packedGroup 6 0x3b3c5d48d1d0e5222bc94b93a11896437c97991391ba624b466b8bb31cf233547ab89a525fe3d640d78393186e367c5408b190dfe1c1457f8abd0a3a2a547d8924f02ce2d04805832327960e4c28e92f3227214dc6418d50a7971c944bd8e9d27962bcc94253cb9616479c13293caa2732e843904d1da73e347292acf6f24aa39dc97b4d1d9a3a1caa5d4c72b25e612ac9734e9d9e9624d49d08cd717663a72767cecf12f61c9451792f3243a2af444e8f4b134a1cac54a8ba91ba6437c9cf892d0e522a0458c89351b3e4e84a40947325fe442c6c98f6722721c1437f88af19ae2ecc4c18d29146e50345508ab5230232bc911939f0e5206bc58c941715fe1cac0c78241276a46849268e3b23ce2bcc5d69145229e2d0480e5223a612324c8b8922324ca2d0289cd2f309564b9c3955085884242125d4c72b01061c8268ec0830e413b3e97984ab0e5614dc76752f3a5e61c94395872d0386093c68e52f3872614dc24f8fb30e55487690e872d0956392c395521da43a4bcc5d491390e121cac0d98da12662093c7f3923f0afe0e84764862b1a1216e42d991932296314c63983cb206144e69d3872897534bcc5d493a70e512ea6395921d25e6093c1d0851d175244e431f94011fba4aec97e8724a5e71cac0418720a43b0e8428e921d25e61cb438484ab1b0e4f4c75287090742345c31f914b06aa37841e88636a5e71cac1d092f30e1212ac73452f3a43a1cac6a48729234206cc6c490e925e5487639080830e5547d683291ff23e9505e1c98bd9282d3e3e54a8f8e9c07380c90e516d848205f490d4f8f9f1e45b45505333952a3dac7b38aa11b3e29fca06516d9eba45b49995285a35e33b46c9928498c331848a352579a06495c629525595fe2a545448f8f153a46048a29223203a42f68b88b0b161a2ac43518293226d4f365218e771efd33b6521935319d9402e1f4835b24f1343629b9360a34b177c8d2539b9472292c8934d1f9cee3dfa9b2c99126ca263a84dcbd317aa47ea93dcc8700a650a27b2c1ed1ad133b673b9338a08f411c62753a1a742444a8fad1f5223938be6b08f829b17137c6c5536f99f24dba764c3931d914ebe39686ef203d4f769ee872a9d933b246018725093e3ecc3954ec99d924ebc932872aa75f1cb48788333066e4c842558ec90c920d8460193af079238bc6828c4f23d633b2764c3930e56300c764872d09563eca9dac241276932e639286f119714ed60c78d949d930e4c7644ef784663f940c78c8e9d933b24392849f18063ecc3954fb597f2314a764c72b0e52030c8a751cd95fe47ec89a91cca7f724d4a4350db8e4a1bdc8184ba9a4e212ac939541797b6505a767c3931f6531f6255872c99db1c9437284ab06c214746278fbd0832344c6a893ad19da31f47674f9992f63e643924d8d82fa04946c64bb399a242fc97650eb915e330c86f924b1edb51a4a4091df20c2245c6689476a28f5204a3992ff228d38d680c8e34a3bf4bb4a3b4c03980612ac24f872524e249ba74ec9831a51308e0c78c229c6b38d462950d18742434267bc7290ba633da868c70921a13e960c08fa4a1934d4c864540d946e30a27ccd2ed1f31392e3848e4a9de74bb498e4c299dae30a2601c72b010622bca34853708e624b449a94872902300c27f89a525fe51cc27d897b0e4a0f5c1ec83cd21be1ed4297853b16321cac7798abd1916147419c8721122e0c8c579941f0e522a040d7876b281a1cac3b58097013e300c77987b5079a1c84191941f0e5206bc29b8725247e1bfc6cf8a8109f62bcc239892d115e51a449a9487290213fc4d292ff28e60f5c1ec852f0a762c6455e8c8b06723a74521832d066639dc7b08d9323be3db43928729012e06bc91f87210a3a468c03c82eb176a38ec875804b17662ea43934bb39766436c87093fb040e02dc764841b1f6a0d6c77b4f6d95fe3db4517924326723da47b793b5168240748a29181156a2a8454a8f6524f5503644e8e9b24f250343278c7721360814100911d18c6366c8d78a391b263b5c61494131a3e1ca43908725234601e41758e3b21d64e6c0258bb31a8e34347da80b72015347e57f94150e52347c19993cd276a2d02805c41b1d914ed60d7923f049e489c3648fdd276a402a7b6d3ed0e553d960c98e46a4f71ca40d78e6f204a07b403090e0a017402c5d38c4ea83f1924a0f4c03a5ce1caaa09cb0b161a4c9c6ce869f28253a768d08fa11d3a3f9291cc72d21da4ef2a00c323280248e270ad1a31c75477e5858b0d264e477c34f9020a44f3f7c9ff4c7b9a0a3a82779c57f1de54f363948a8127993bce779872d0e120e84734872a9de73bcc63d85370e4a0f643958729036648fc29b87250e420e84384922729264f4a8efd2a91b3a0d6c1fe93ae9de718ec1b08c7b0e420e841e693ae98f715fc63d8ef30e1214dc1ec87250e5a0e8431d8f030e56093c68e4bb9853a1cb4127947517724a32781c1c70c6e1c240e1872c98f71ca40d78c7b1e061c247e7872898f714dc3924e8d9d1a2c6463d4ef3810a02049c74f03810a02049c75305934e04944d2504d8c7e34949b44d1d9a3a1cb2868c5e121a1500e7df8720a8eb51d43964c1f838608a288dc53922354e6e3918e9d17564e6a70bce171f221b6a791c92b0e4622bc44e90df19ae3c8a94bc89d21be3332918cf012462) (ReplayFast.packedGroup 6 0x1c94a2686f7093e305c89f83750e56160c8878ebf285648be674902ca857198c2b18729046606bca158d43245e081c6b4542b8e521cb4a15926c9ad301146b453bf9e8e334a6d2cda51dcf3de48a28d6315fd42ee8b98cad15ea41c28a3caf520d14e4604d8c832721489e5218e771ec1479e51791e698d73dd48c08f7d24be31ac5888d909bc740a47bdcf6f2302418e7ba925f290f3df45888f7799a636466568f469e873d0c5598d90997f2ac465f51b1a3623dda7a7d1b1160945168a28f76a0d34514582523995462ada7b5caa11ed53d565508ab699ab33547aa4f5799aa3d5a7becb411ef93d265a08f489e8f2d047a3539596863df297dcb431e8d50ce384872c9c7b38f43914dd99bb21c9a696cfbd1a5947568ea872c98f731ec3964ea985d23aa277dcefb0e4d4b0e9618726a44348843934e679cce1ca2611cc230e55362e6c58724988f02443954e999d321caa624cc49188d484629c9210979f2f3ca195057979a415a7d2c1b71f493b7e0608edea1ab334486a4eb189623ac2864d0c919d933468898cd0999b333497d52299b263da2929c55d2321304e1518c129c2b28bc70a52c38a2e4b0a77dc7050a763bea92ac6631a5d464633185aca5c335bca2b51e7946e4c245444fcd875614dc7e64df39be60ff48f34ce1824a3382767c12527693b8e394815f1f3a079c77151fb9be20a7476353ad8e56026c9d6520b853637c490550ab835e42ac9fe8c869d53052475453ada75a1cac12491fb00f20bac1568ecf012e027c65192e11d9a391c8c8826f1f454b86395809f23f63b3c0c98e46a75b4eb4767872b25c2495438490b900ae014c9295255a5c249549148ecea4ab49549d6939508a2113c970872b247206149e752559d9e3e6c970d2e123f63b3c395925507563ba292ad3ad25c247ec767872b24aa1c247745255a5c21ca46cf8a951502495473b8a43134a28bc834851b275a12aca11892d1e9e47ec76788af28d224d4a438d3d1eae332c7b08d931ece08cc0d7906315e62c6457f872b21b225ec87c92ff26762a8455a8f711ef641a428d93ad1bc6443c8264f7b957a46048a28b031ef6489c5a0914725aa2e7c85d8083122d307e98691d29dd31ca411981af1c0e025c7748f9302be3d7a913c729046606bc12782cf229e489c06c8c1f176a3e740af81e71dcd49563958ecf25c21ca48d081af012e3bda970caf307261cac8fd92e124ca2d02970d3ad20d21cac6a49453157a4b8453f8a431cee269451791a50a3612aca11892d115e51a449a9487163249549df933d18c14efe041891698c331845cf8f9898c3333c63091ff1e823e62630caff152a3914630546b9e9e51aa92acf4f145e34f487c8f5725fe3d6c92a52e1a5c24dd448b52e1a0d21cac6a48e77148626949d691a51d9e47eca2988af28d2146c2559423125a24d4a4394731ec2520497f8233035e2af458c933d25c21cac93291faa5c32d049708f991c0e025c16d8b9f17463e4c9df815f1d294b8657f92e116162c3435186a10646382ca0f5069a0d21caa92aca43145e28dc5258e771ec2364c54a933b26662a8492a506981061c8285dca2f134a2a5485d906922e22c446498b0b161a4c2414886a1146e49dc7a2915a9bb33f0c73651fba75a1c948fd851b1bb21caca2787291d9e08cc0d788af28d22af458c85371b3e2a0498f84ab134a2a54579824928e2418c48b8cc3189651b494f92ff1f62421c517933b22162a846c98f6b156a3dbc8c091451e66513c39493ad0e4a47ec28d8dd9035e3b3c3959339210e1b1c7ee914323a610a48cd5143a75a1c94395853709563eca799cb411e6647ac57a917119264c2451b915d05b6450c88e92ed267a24b46d886b1066e430c8f48cb8a6734bf4392533b945e290c73b933aa89f4eb439291a523f751c4390531f8e4a4eb4767872b263e146c6ec91fb2172015c0299252a3f71cac9d68725263e46943948d9f152a2a0428d8dd91d9e06bc8438a43289a12ac29b908323f626945178e8112f222bca348cd51eaa332c7b08d931ece08cca278b41157a2c648319375122e330c625929f25fe490c99c8aa1156a46046578af32399513e39593ad0e4a4c7c28d84ab0a6e3b3c1c990d91d5e1c24364944f1fba3ef41b793631f2946968f591a5221e516a98fcbb10e5534b67e19320a41718e490553ada75a1cac396824f1f614eb69d6872d05ce1cac1278d2ca75b4eb43948ecf0e5a1cac0d9824f1b424c7ca1787250a6e127c39593ad0e523684998903125e638e432f857f1d923422979c72525e63b3c396872b093e14dc6ee851b1d7a114422783ab1df64eb43948ec91bba06cc9cc862b1dee316c9b053ad8e4a4eb4979872b1d9e1cb429b824f216e070c88790150b0615f47d48e6f1be2199c78150158e5a1cac392849f0a6e093c0e1944d246e3f2c6bc8fa9266237c481890149e073b245d39360a85f50bca15927b176a07cc7ce50b7a21e1c9429b849f0a360eac75e8639216e197c2bf844f189e3c0c2a690330b7216cca169312a75b020c3954e15946e4c2290ec72d1fbe49ba979d3750e41368639681b31b413d1666192ed267a3d144964ecf9d9e1ca49cf94710e413b3e76792f3243a1cac70a92f30e560e4c25585371f65385639282eb00f2028470a93ad00964bba767d4710e41487644e8f4b243a))))) (q (q (q (ReplayFast.packedGroup 6 0x344392853529061c847028fbe9b4b3e943958f530e4d3e967d28da50e561c8439481671c0a08c46e78fbe9b4b1cac4b2889d287625b45408729285636940928f4b1ee6414c4d292ff1ea2489c6c98fa50e4224ac48c8f412036367c9b88f6515fe4cec54a902915e63dac7b8872326b62c6493288af21be518c82690d5157a484c6c84f65934a2594391937b1ec94dc67d287212856369409287290e464dc416d8073024a0e5c62693e50a7246b422c8d50a03740443914fa5a856369409283970e46147ca1152a9a55237cc32283bc9b4b1c8ca1587271b4a1cac65dc3370e5208c402e805b053606147498cbb0d6201c48bd8ce31f4a510480d4da58e5650ac6d287271b464a64393912f1256227445790df19ae2af47a589651ee650ec82989a725fe290c517924315023d449138d9315e61ca44b687231d2e523c70a8a3715122c648088a9526663e3c6cf8a9d1ede46048b98f4ea25f023439052139a524dea94ccd3f2531368e04687209b4b1c8c2bf87270e52085c10f821d2882439c2b280a322b14bd65798f4ea7d74fac97a4f4f95ea3d3c8388cad1e8e3694669542b8e5250ac6d1872b0e46484c396824f27e61c8428f8167053644bc66c83a11ea61cb412792210e4a48c466f4cd9830a3362909cf530e4d445639082db222a484c7494da39b461caa6e7c7290376373a6d1d42b0e520b6c6d193f31f4e486c9c08e051dbe3efa90dc08d0e4d368ea158da30e421ca439192af0e1237226d1c7232856368c3908727017a1ca416d818506464abc880921b18ee199c1ca83370d6218fc6978d37078215649f383e920ee43fc8e453818e461ac490287250de214d49e39380a2331c9c3948edf223134fe391842b0d620cdc29f8d3e9f931c8c35891dd066e14fc1ca8fc90cbe387493f8c2a9b471c84392942b0e524abc31f83230e4608c40d786b120d60cdc29f83951b46469288cd11921f546968b5841f1a7d50ae395942b0e5a093c39491a51c0a06cc0489396a34b1c8c390872b28561cb41278729234a06cc28f84491ff640f28d2c72b28563d4c393542ba8564694860872a9b23460470a925f15123de454e8f7d22e6334c57a8d90a1831ca476f8c4d9c0a02246238c4ca2bf0b6c393921322bd46968d28aff150250ac6e28f4b12ca3dcca1d90531256245c7a0896d0e461c8474b931d271a4cec3958e77148628bc7ab8f5b1ec2364c57987292182147c83990110e4541ce54a8d9f1ed640a47b890730e52367c540949317f941ce4d2907320762af470a926523022a2492f8a9d1ef245cc57a8f4897fb1c8c29c8f4b1ee650ec829892b122e3d044b687230e423a5c98e938d267639dc5218a2f1eae3d6c7b08d931ed62bcc8148f7108921ac48fb8bfd153a2a2470a93231b0a51544bd4bfd8e422c6428f832315e62f8492f8f79290e3d246ce8af522e62af431f83a117f9430639186b115fe28bc5218dc51e9625947b9943b20a624ac48b8f4112da1c8474b931d271a490c5408e771eae3d6c7b08d9315e61ca439389a72076385451b8a8920222a549998f8f1b3e524c54e8f7117c2497c7bc8f4915ea45cc65f8abd1f06358458c929b290e2c2c58686a31f9245aa7a4d0711e92334c7a38b191959469639087230e5650ac8d28dd29b67158c358832f269e36cc2c190c0a34b1ca476f91a321f550ae3958a811cee290c5178f4b12ca3dcc7ab943b20a63d6c7b08d9312da24ac391942b0e4e26949ad92ff234a4dc4358938b12323d049bd8f64a34b50ac39387230e4a1c8428f839324413d965178a4324863854391872726b62bcc35893c70e4a1bc439187270a6a10ac5fc8aff1632458c81b937d0e1236743638d05157a354c67c4d2b8e4a10ac3588d2aa7171c9439187270a6a147c910844907324e2a9b8c7270e520b6c12490490516381439287230a6a4d6c358842b0de22fe49e38fbf206e414462b8c531a0a4dc2695cd531a5550ae39290ff28a943e66cf8c16a6f725e44c1872520764deca47543b9e9650ea80fc72d0de6407a69ecd3d21f1513653f933a9c2f1b9425286f11c2d37567bc94871efa2c2c5868cd3052637547a34d91a0e2364267cca3726663e3c7bd521d97c23dc483153918cce197c64351779d7e4d5c8bb8724993b327462950bfa17e444a9decced20513d7673b8f5ca74739dc96c4ee99f2608aa969d2d3275a3ba42e793a30e5a1c249de53a39dd21cac93293a30e4937566ea90baa5a74b4c39080830e554b4e395851b25a612ac7748709272131ae6cf8f691dd63dc46354c179ed23bac7bd53519ed63e0c7b8935120c542fe85f9426a1372a7484d92e4999b330c85f8ccca5a71ca4774872b25764e8c3924ee98e563ba404187209dd34eb477492d30e56305c90e84ab221e341467c93aea43b305c0e1872c982f4eb43958ee925a6305c90e84ab221e341493293aea43b4eb43958c170e5a093c7899411243a036c7378fa903ea09cc7788e3aa27f057c0f24ee98e563ba460b54879ef2521a7bbcaf5236241a48388f7d1eed305e392849f0e5614dc60b93dd031e1ca404f80971f660eb48884c178e56305c0418720982f4eb439286f7093e305c89f8375289a50ac7b292d3234a198c395824f249e3ea48619041221e48ba8d2d1a50e593d96a1593ad0e5208cc0d78229008a3d92a15d3ad0cc6) (q (ReplayFast.packedGroup 6 0x25ec4c187251b8a40ec9a98f571eb2489c9d1942b125642cc51c93091eba3e3ca2d8f6b21762c2c58693271c8a2a7434f8deb173e4f327eccead25ce1caa95fc721122e3a5c28f8449258e3cec67e8a3927364afc7ae8fb71b3a516c55e8bcf1fb151fe39089171d2e51fa9decf7b14fe4ef283fd07f245a1caa85ec9a516321c8c85e943b12da260c81d8ced1e963dcc8298f571eb2489c6c98a951ed6290c9a98e15145e28dc7c78f7115122a74495872323023ddc8a28d611efa49646698f47195a2c448348af522e62aa4555905f0c46189c97c8d851e8224642248bf6a17b2af438491dd22c548267c78a89153a42ea9e6d3cd1515516e54a8f8f1ed63dea9bcc4bd097e43c487b51e3a3c64de2687c7230d62343ca2d521d953a4872847c7230d62423a8b2c5d922c93ab6756872aa6a34ae488e50bb9ede460492f8f791ef63df45858b0d19a60a4c3518f47226e42ea7bbca9526663e0c7b792811eed3ab6756808d0e4d4bc67b58af3153a48e48f68f7b15522aac82f92f09d5b1c8c358942b1d5a18ec3908337072a46dc9a893c71c7d4d46358916aa3832a247c2923915e62a549998f8323824d447b8913525ea417c65f4d1f9916370a8f6d18115e63da48b98f7125e93ab6393808d16321c9c55e8af3113a3d2c4b28f732876269c7a8905325fe489c7568a7f1b2650ac521896d12561c8c39089171d2e3d04a47935319da47b402d88af066e437c79b8a391496449c5448d1f163248248ce932e9a3f2bfc3588d3f0e4a25ec6e28d1f1f0a477493292391c7e42f48c08e7f24be3da47b78dd4a3db3ab453f8f4b12ca3dcca1d9053134e4bfc4b6892b122e3d0439187211d2e523c6768a4326a62c6455e8f51244e364ca1591ed15fe34fc392929b1472292c8938a8924ca404485ecaf3152a3e3c7b58a9d23023dbc7bd90bd25e947b639187271e9625947b9943b20a6269c97f8ead14fe3d449138d93163225b449589171e821c8474b948f0d62092419b8d3f0e4a4a6c05e92090536061476691dd054a0aa4175919d1a8e4cbc11a822d009647b4769520994724c245448a4326a62af45798a2f1ac240447c28a9526663e3c9048f831ede460494092f49d5b3ab439552a19a3e4a82756d42b0e4e1c8c3588ead222a0cdca20863b27d61c8c358833721fe38fc8b55441a55e06bc0c2823100b60174a208e93222e01c48ac85651a5d355e1cd8d56a22b1c8488a93f29d5b3ab444e8f4b12ca3dcca1d9053134e4bfc5218a2f24863d449138e7725b250ac3248edd15fe367c393896d12561c8c5799493115e437c8088cd7152a3d9c8af8e971a7e523c94d8e15146e35847c78f71238232ec55e857f0cbe4fac75f8b191b3a418a65dc89d1e9625947b9943b20a6269c97f8a43145e490c7a892271cee4b64391901112da24ac45790df19ae3ab4393915f1d2e523c70a8d3f253635845459493163236928afc7211c0a457a756c7250e461ac419b93c723754de649593790e4534662238d189dbb1c9c8d18edf0e4e1c940468d3f0e4149f60de81bf21f54f9e64593e69b9b0e4c29c8dcc9fb31c241d08bbf1ab23f62901c65f0afe480a90fd35b0e12413425e921e99c306bc6704dcd86d60fa46e64c13a1be39ea859c7251b8a25ec4b2889d216649629bcd2db26f249628f1d04b24b1491e99d8e15151243e276fc0a321f645ec76f4d1f9486347a941d2830e4536261f49278a7d70cdc1ca865f27d550ae3958729285649c4936942b0e46362425f84bd248e478c395872902ce08c46e78c12a3c750ac6c484bf097a478c92e87230e421124358927ca2031ca416d91bf2201478e394924702ce50ac6c484bd097e1c8c1188dcf23c6304c39551e38e52491c6c487230e421cac6e98185046204946a34c138d624fcc11881851d26008419b90c321ee304c2af91e2a48f50ac6c484bd0e464d6c8268723285636243e784bf097a43dc395924724e2316c39483930a723b7404684591d593b768d68edca48f1c8c4b2943b12da3d2c7b990532856362425a947715023d5c7ac92271b261c843928dc512f6260c49589171e823a5c6c293231c2a2a243948dd3097e12f439190f70abe1ac470a8b190892430c3958fdd157a290c51792430a0213e49238da49b131cac79f8d890e4e1c8c65d8f431b121c9c39491190e523f2466c5119a9261c927a1c7231b121c9c65d8a811486259444e943b12da24ac48b8f41134e1c8c3908e97291e3624a158f4322321ca49578bbf1f4a4a6c9cd8a8912f62bfc6e28f4b1ee6414c97f8ced1ea2489c6c98af31cee404454a8b191b3e3dac8148f71153a2f8492f92f5290e32fc5858b0d1f061a8c3508e4d115e3dfa7d2c4bb1f4a352a7a1cd890e4a3f2495787289b1336243954fa58abe3e92718ce15151236926c4c7270e523cfc6c494931e7e36247ee942b0e4a12ec25c90c30e463cfc3908e311a953cfe04687269b132a044b2889d287625b449589171e82269c39187211d2e523c70a8a89145e28dc7a58f7320a64bfc52192431cee3d449138d9315e62c646c48dc5115e437c69f90111e6e25ec54a93331f1e358479f8f431ee2470497a4d898e4234fc3924fa59a0a1ac46ad4da5946e2bcc54a93331f1e367c54e8f6f230245cc97a542ba85636947d2872d0e521c8c0d9872b024a1cb41cb8d89247e) (ReplayFast.packedGroup 6 0xc8c29f842b0c76448c5e88daf27de18cc5f3521d952a2a247c7921ca46348c47ea90fb1d264b5a904d2091c261cac85990f5230e1ca431d8395236e437c58c8a7f113a3d2c4b28f732876414c4d392ff1ea225b44bd89830e4a371481d91af1b262bfc3918e970e5624aca449265253628e461488af23822a5453f889d1e9625947b9943b20a6269c97f896d1306371481d8a3918523b5c39590df0e463a5c495808d122e3d348938a891f1e2a745798a7f1e9625947b9943b20a64bfc7a8896d1306371481d91af1b263dac7b8872b24ca1ca431d8395236e2c6405e8aff0e4643fc91880a31faa4de41288e9322f63c9c63b803722de44d41f5906317c237d435892b6a6f31cac7ea80a30e4643fc5798a7f1e9625947b9943b20a64bfc7a8896d1306371481d91af1b263dac7b8829b1c2649940c78729236e2c6405e8aff25ae3b3487d917b0d663c9c63b803722de44d41f5906317c24adc6fa51c1945e4cdc8e08e7b011a245a95bc3371c7d48268598d3f157a22747a589651ee650ec8298e130e561ca485990f5230e269c97f8f51152a1c8c74b8a7f12da24ac392897b1b8a5224932898320764a6c8d78a391b263b5c6148f6b115e437c58c9209224e3d340468916a30f1c8c0928ff70e4a461c0c782411faa088287ace130e5642cca238728a1671cac709872121660924155818f27e142ce39590b3278e5152859c72b0e4242cc0468726a16742cc394863b0bb24da2859c72b0e4242cc709872b0e4a3fdc3918919115e437c55e872b21ea093c58c92b70e524de419b866321e247ca9bcc7230e52174c902824f0dde365c37083930a724ac46a893790a321c143588c190cc64a3c9598cf518cd42ce0468726a56f29fc4b2889d0e4a37144bd87290e56384c7fb89a51cee4ada87ac7230a720e4c39287210e521cac22c90f51ffe35448d690b31c6e030ca30904f0c92433a859ca7f12ca2274a1d896d1e963dcc82994771eae3d643928dc5115e246486f90d512f6336c99191af1b261c8c3908e131ffe26948598a3918521ca43958b1908b214e41c98d51235a3b5c8da8e7f25622af457f8af30c924de43828ffd182e2a2499b8e8b25ae4d6c19b8e8328f546d60c78abd1b8a29fc3948965152a49941208f6b23693a0e62b8d0ea6f31ca4391937922c543d63918e1308b21cac0c787210a722af453f8965113a50ec4b68f4b1ee6414ca3b8f571eb21c946e288af1232437c86a897b19b64c8c8d78d930e523e4487a85d3260a396c54a90b3048228e476b8c291ed62c648dad2b7236a3a0c99b4fb784920aac0c793f09a6703c474291ad1a653ff61c98b0b161a4c9c6ce869f1ffa3edc32a9436a8ff24aca3f872299b7227466d4c13913a22bc6095489913a522278ccf190b4645527d3c2db1f4d4d966cf93650e5152464b2905f25724d94a48537b92ca50ec4b6892b0e461c8448c8f4126f5478e48c872112f2478c3925351a0be4d42863d2d925263a0c863507195e62bfc8c0925f195e3de47be8cd31e8e32b48388af5217650648b951b5957a482453f81af23b207541145365a6ca46d489b52b79e963dcca1d905325fe3d444b68983207646bc95b925914723b5c9498aff152a2bcc495872318523dac90492f71e9a2e7c5d19055207e44dc6f1520995fe2a5457992089c27384c756872d0e4e032c91b872aa6ef4ddc8b39434a0a341447da4cdb915e437c95b4e138e46116470991c58e461ac48e24e139d5a1c9439682e701860b440e18e12a91b4e34a468cda9d5b1c8c75692bf28563c949d190f11f854e8ea2a92be9bc739146f152bf8e4a1cac932872320223ab495f942b0e464d6c1c9946321e2313c1ab93a309ee48548448720a7471cac3928dc512ca50ec4b6897b27463d2c7b9905328ee3ab495f8af328560e4c324872326b6518c8788c4f06ae400c3e78e291b3a315c29c8dd30e42313453f90bca57f50ac75687230e564de497353a38e464044395942b1d5a290c4b2889d287625b47a58f7320a651dc3928dc512f6260c86f88af256e4c8c9a98f571eb2489c9d187230a720e4c19b892b152a4afc39089171d2e147c2248dd3258e3cec51c939b1eba3e3c8b2870919c229fc5448a9d2339459654a8a4326a64e6c7ae8a391f1e1cac3918dd3089214e419b91c31b9212fc8b28ce114fe2a2454e919d957a2c6439191ed0d62387c6fa52bfa8563ab495f8723066e1ac49bc8073233a1cac12487232356374c150872505d614e41c98c4719ba51ec7048cef257a012c70c8c7f1fc54afe39186b115fe1caca158ead030a290c4b2889d287625b47a58f7320a651dc3928dc512f6260c86f88af256e4c8c9a98f571eb2489c9d1853907260cdc58c892b15e64afc756872328564de45218965113a50ec4b687251b8a25ec4c190df115e4adc9918fd92736496484489a49fb33ab46b98aff152a290c4b2889d287625b47a58f7320a651dc3928dc512f6260c86f88af256e4c8c9a98f571eb2489c9d187230a720e4c58c872b28563d747ec87090dfe2af4a4192f119c23e32a41ca951486259444e943b12da3d2c7b9905328ee1c946e2897b13064adc99193531eae3d6491393a31eba3dac5798aff285624ac39189a52906496448c8a3926123e3c82a92a121754c2654a8aff1486259444e943b12da3d2c7b9905328ee))) (q (ReplayFast.packedGroup 6 0x3da41c982db15fe2bcc79e8f7b0a6e425c5ce9134a4b32a548144ea5a21e0e4c3848ea520993cf65408a2f113a3d2c4b28d271ee642cc86f88af199a414c7ad92ff2216364c3948d9f07260b6c57f8af30e4a25ec6e28f3d24b24cd46358f85173b2e74722504ba4ca412c39253b5813642ca8bdd1a122f64ed28bad0b301361c9a9f1c32d27c5375e1c9851f221e48546ac8dd69b53026c9e393a89aef3c948788649096a35cc191910f1f7a35dc7628d05189e0fbc1f68da9207245d2635ca8115121cb46358c170e122af2786c5b31a06382c78692789e27093c789504b8e4240ec85950e596162c3472286a118ba314c7058f0d078531ae5408a891ed21ca490e90d1157a31aa76ac2311da9496e1ca925b0e7133164b28917222625b439090d5198a439281dc72b27624f1c393853727514d969b2903aa1cb40ec872948f92ca523c81d904b23e9391672292d5173e4e22751c0cb1d4539ae25a8e6a9bcb196c2f08de49d471c9c06187250a6e1cac78582b31d46093c8154c13953a39dc9724b9f8c92193c9ea4f8595fe2bcc4b287291502367c5448f691dd6305c83892d5226a3e145cf904b18253506395817f279d4df639284b50e461c9429a937c9a4f3dcc7ab50b39c261cac8598d271a8235ec84980a322f64ed26bdcd411a4e1cac70990b31af63edc8498ede9f6f384c39590b31a4e35047db8723216a18fc84990fb18ae34147394dcf8462373a7dbc08d0e41356e6ad8c4e97a30e7c5e84d419a4e42cc3958d411a4e42cc3958fb7198248141288253243e384c8bd93b5031e06bc64786411ce5350639680cb24d939ce39190b506461c9429f83951b6210ac37890ff21f64c0c7438c711ce6350425c8d4b1a4a37848568bff090632925ffce0b18a62ffc1e0521f8e56349c04687209983384c39590b31a4e3edc660921f2342377c02d90fa9bbf1c8c6d88e1322da42d46828323031e06bc647864123421c9429f842b0de20b6c87f80a521f64c0c821803d1d0e31c473984b91a96378469290ad1bbe309c65285970906117c6c14ddf8e4a14fc2158d411b6234143788ddf227a310c61290591a65355e31a839f1aad487e7ff87209983384c3958d27216647569da805b234243ea7dbcd270e563fdc7094d7586d635d2693d0b31a4e35ec3918e130e56349c7db8dd30e41349e39590b30e4e0e4c3918d270e5a093c8ea87210a3e33043958d2725293306392923524414756702872d049e516404891d49a4f1cac693824f2166384c39383930e46063c6e98cc10e41349e39590b30e46374c39087270a722bfc7a589651ee650ec82989a525fe3d44709839315e6063c66092051a4e1c8c393921f27c9349e39289791a4e4dec25a912506ea0da48d790e316322af466d91bd048244848f18a2f14724cd476b929319f2367489a9389023246229f2c7231ba61c9c29c872121661cac7098e0500e61c9c16d93b527ca1c8c22c8726a7cb396c9f28fbe9983381403987230e4e14e416d84591ce235448d68fbf18ae4f943928cc123e23412892c7270e1212d429a91251a163aac22a8d24a1671cac8598f530e5642cc8e28726a7cf023439051c58e46116494a91c50e4942ce395872321664f9c90482d11ba6032c6e98cff0396072487d5209a4121cac9f382491c260aac39190b30e52063c7db8ca90c924e947928f190bb20e5468c91b722453c6639192090a7e42cc6e98e130e56063c9f382ab049232a49d283230e521924120902b01463f5478c9081044246dc8bd8d0328624dfa654ce1319524f9a904c7251c261cac39190b31fee374a9f3d3e70e46482439593050d9649947f55305a60a1c8c8598e1327ce19ac3368e2b24121ca4395931d0e46374c8c389a6a63b4c7485a8d0506ae3fd43628cb4a63b42cc9f387231ba6384c3959205263a28bc051818f04823f5411092d722f54c7655e87251b8a1c8c8598e9712ca50ec4b6892b1ba63ffc48b8f41263a25eca3f9323146e3d2c7b99053291a29fca068f571eb246bc6c98b190e52482473f8c971cba449c5448eeb23da304c7c253059a7e42ca9f3d3e71a7e42ca9f3d3e70e4a499439553e794fe259444e943b12da3d2c7b9905328ee3d5c7ac87251b8a25ec4c18e1327ce4c1481d91af1b261c8c8598dd3072e437c39492091cfe2bfc74b872b15e624ac02d9489115e4a6c51c8c291ed22c647ff89171e9a449c5448eeb27ae3dc48318c1717c22af47c28e7b246228ba64bc9651256522494d53d78c9246dc1918b0b161a367434f848707d60cac96392b127ae3bb42928543192d4f9e39593e724ca1c929f3ca7f12ca2274a1d896d1e963dcc82994771eae3d643928dc512f6260c709872b0e5242cc90493e7134e40ec8d78d930e46374c05e8f3f122e192486f8e7f15fe3a5c579892b29124a6c51c8c291ed22c646d7865b072a46dc4578f4d224e2a247758f711c1a29fc709872b0e5242cc90493e7134e1c8c74b896512561c94a44929b1b8a2274a1d896d12f6260c81d8a391ba63cfc48b90df1b5e22bc7a6912715123e14609904718ae48c45174e0d97c238326d7ce130e5642cc391818f1ba609047ea8220a7cf1c8c8c38dd29c1b418c6ce8e0d27ce4b1a5e8c39b1a09411e2e98be5177e158c8234d5b8ac2356a68cc32308963462904d0b31a7e4822891c723216a) (q (ReplayFast.packedGroup 6 0x3652728c72b23f21ca47288e110e4533de3948cf706c219245f4503b810640ec390526da4de349c77791f90e5633fc9368729227619241b0824f0a3a1c94604853519ea0cbc18f8be90772140c5f68eae9813349c395926d0e521c8c604839323f130267f980830e413abe21586b10901394639291f90a6a349c394849f0a3a11647288ff31d5e3ffc3904e51872647e267fd3ad246e1c1436386c324ca3666391824f03863f9c39285351b32070c1688cfe9b3336641c98e5108561ac418f832f09c2136c6048be31d1230fc81090a4a1673ffc22c9340a7b3505c9ec51f98e5649948fc87210e561c9c392809b1a7d47e6393808d0e5536261ad8d889ddf3bbc69391f921661c84734872b049e0e4c8c28ff30e4a4ffc3944e699dde47e4693872309561cac1c98e68a0733ef47e3866d20713f1e7de8fc7189d47ae8b091eb1f7a313c86191e0a16742cc7778d2723f214748448cb2a167349c8fc90b30e464eb43958ec90ac6357c92a51f99a4e47e498887210e564e7c8a78728a62348ac39551f98e4a47e4988872b011a1c9a988cd3f0e413c3e392836d09be3c3a67bc7290c9233da8fcceef1a4e1c9425291f921661cac29f8fdd2622438c70b82cf28e21c846c08e2a9c2f1ca41b086491f221b9470b8c07186619b498c54078b66340c7059406a3f31c8c393809b0e554c4639284a50de24c44841540b8dee10ac29a940a99eb1ca467a91f919d23ad49a582df24813c5e69387290c920d84392849f0dee3c5c63952fd811a4bf28fcc72906c219248fc8725200a4d2c8e88cc70a9a43da777d2370e553c5e78b86090c0e3bba6ddca951b3e36ea859cd27216640649d390191a4e30c4255851d0e563ffc9e383931df14e9e39083931fe530c6618872b049e33aa80ccd27216640649cf8720a0333ffc3934c31a166349c618901922764e9c39284a50dca3e445e891d122512f4639284a5275a1c8c29a872b1ffe4bf29d3c7211fe60e5c9d38e530e5540668598d2720321c847f98c310e4a2f4495152fda78e458a5e8cbd11c2d4a8e7f983971ca61caa80ccfff0e4d30c691b872aa5834eb439150b38e521cac8a790b2993f1c8419185270e4a454c81593a5193e4f6c9608de1186240649518c52a1671c9469390b3094a1cac0c7872925fa440429f94150856362c8ea839527823ffc39085270646452485a8c6d1a8a34d41f683ef2762093c3528c431882477480691baa203349c39292fd0e56026c39150b38e5649b43944d4586aa351269ccd9f1dd53fae39284b51fd53666392853508561ac46cc5451913a492a715c7250a7e3f747158e9128a2313c1b78d389a4f349c39693b5249e42ca985ce0b0d3a4c2a993d05f22393aa61588ea8a6174c2c7054f539f6209243954d27a166349c7a94dcf8e52059c6e74f538e423d4c8599327220243c46648dd6a20342cc9da8fb10e5609249938d7315fe06149278b190e42440473393d4a64f42cc66487269ea73d4c5d090b29a4f020c3954f539ea6481444e8f4b12ca3dcc48b911320a625b4390832321be39dc9da90b315e6349c3958b19249e092457f932707261c2438286ff0f9e147c8878abd21aa468c39050d5952a22bc92590d527aa39246bb93f521e24b1c94592151e423674392897b28ee290c6968c4f07de0fb46e294851eb2489c81c932318a6340c6fa93530ab215446e592d91dfe3d9c2fa93bca64f42cc6648726a7ab437c44e8965122e22bc86a924b157a1c8428f8f4b1ee6444c829896d064639dc9da8af30e522a0416d823119c246f49ea93271fae26946e98a43291e44747a892ff125a3d849a98ced1e6e364c51c939b28b5468e39586ef0ac6198c28f87cf0e120e4c0c283231992399c2e990f1251648547908ec31a5a17cc9d483cb0c15399e39482db046206bc73381ed04513d4e9da8fb121654ed685993b51ea61cb4125872b012e027c9434f53a16651c47a991a31bd21c828d1d0b328e24ed48598f530e561c8439481af234636a471d8c8b0a6e00f43928bc300f20bac5d54f538e561c9c04d90b2a76b4ed439550978726425a9dad0b3276a3d4c85993b51bde37a404187209ea73d4c68d872d049e48dc7e58fa89a3737c414e8d1a9ea73d4c3934de99ae643c432483230a3e443c7248ec51d3637a46ac8d05189e0fbc1f68fbd2072340c70585590aa2372c9dc8eff0d4a4baa6f7d0b301361c9a9dac7291b3e2a04517889d1e9625946938f732166437c4578ccd20a63d6c9da872d24da37bc8858d930372093c6bc9331019626948ba92bb0e4a14dc7e5927107260b6c57f8af316323ea46f8829d0e423314191851f281a3a8c60e8f691c2a3c348728a891dd63dc47ba939519a64bec6568b1124be460455e857f237e44aa84bc537212d4c9e5858b0d0d461a84705869f264e0e4c72283bd24f231746dc9020a76b4ed404190b29b7314bc6dc8bf51b394ed68ba93b50e423a9455e889d21be22bc4d28cc51e9625947b990b3199a414c97f8a2f146e3b5c6e9892d1502503428f891716321ca46cf904b24b2412c44e90df115e4ed44d28cc51e9625947b990b3199a414c97f8a2f146e3b5c3908dd3125a2a04a0691750a3e245c58c90d1157a3cf4390903b2165496692c8a81145e22747a589651a4e3dcc85990df115e33348298f5b25fe442c6c987291b3e) (ReplayFast.packedGroup 6 0xe4c28e82ad04924e947d98ba71ae2300c62790c3280e494aa2bc72d09564b9a767c9a51a51397e72f8cff0e5a3ebc9da84ab1fe61c8c76786e522763c949cf87210de234146cb8fff0bba515a767ccff1f5e4ed472f8ff30e5a1c8c1c9851d0e523b3ca2c917b23ba4d02767c3930a3a12ac3908ecf24413fce1c9872d095614dc7d94e5f92f61c940c78cff0e5a3ebc9da84ab15e62af4517889d1e9622bc86f8393282e397c3248ff322763a7c853872112320fc46ce911319a2312ca4089831eae3d6c6e394771632442c9ee8cd712562bfc77d8ff7134a3fa451b8ed7218e33e499992f9266d371e6e387229cbf3ebc9da8cff0e5a397c2558e9d1d9e1ca274ec459267d3bee3968d6f1a0a4eba66bc2ab04924fc272fc72328de397c57f8a81145e24b4a3588af113a437c3918ccd1a7a3d6c9da8cd71eda442c6c98faf0e52505c1c9897b0e4a063c67f872d095614745798abd0e42245c58c93b1134a3bec74e8a37281a320c04b809f2586328ca09824121f2493454483f1266e366c99491f49cbf4ed47d7872907261c9467f872d09561c8c03c82490566063c1208e5f1c0600a46de8ba51db6322c7d94faf9f5e349a956c24125593ebe7d790712022362439153c1a0221c8a838ccff0e5a41c47d7863f0e4e4f0464f943d0e42149c1918d451bca1c0c636872d0e421cac293863f206a0c8c6a28d811bc23a62636c63f0a4e0c8c6a28c6d216a34148a54de58e5a1c846c08de49d33092439083231d324ecc90c9076a87b3ffc393514b8dde452ca1e8d5d0ac24c2c89e4c9f872a41c29e0c72727621c8a787c7211b021c9421583230a4e1cac37984a51e1e454c2f093c1193e1c8439286f3094a3c3c9028ec3278e130426390e324c63c1264fcc9f0d66356c225900720fa314c2ad8689187230d49194d5b9a0a356a9e0c72b04920aac64fc72b0c7e063c64f4fafa0e23ebc2bf8cff0e5a197c9e087211b121c8c986943c9b131cac04d8726a78342243934faf99fe1cb48388faf0e4218fc29383231a8a31b41ca93c11b12452c1f791030fb21c0c84a93c5216a19ac2c290ad1a6a382c83b930b0d4a108420d8ee124b54256838872b1f5e1c8431f909518ee467c8fc5103a0e23ebc39083952296149c6c493c119fe1cb431f83231a8a31b488193c5216a19ac2f48d351d761a946e05103a0e23ebc31f872123f21cac84a8c77233f1c8c9cf872923421c9c8cf9102a5f324ac86f88af113a366c99492f8a87b18fc29383231a8a4f127d7c727011a1caa8fcd0710c7e33fc3968725094a47e47d787210a4e0c8c6368d45287a1c0c84f857f177e353c2158d810d624edc6828c4f0a92309c683934f238e37b284fccff0e5a41c48fc8faf0e421cac392909f1b3e50f43818b19134e28bc4bc8f4b1d023354665938318964a7c97f910b15e631b474b8917152a1c9c31a93b127b63fcc8a5892b15fe2a046f98f411b264bb47b3915d146e3b5c90e92db2669471e29891c6a13f18fc3908527064635142528729213e0d8437285510a9a4a9487e9017259a302c83e8e40a87b41c431f8faf0e42149c1918d4523f233fc3968725094a2efc6c0943d0e594f6e15582490c7e1c8429383231a8a063c9d9902b1d9a4e9424193db1bc248646c14e419c8238d27d7c727011a1caa8fcc7230e4e026c39553b38e56063c15590ff27653e667cc9066a0e341c48fc9011134e1cac7d7891723f24e0c3908e9728a24bfc54a90711cee290c5178f4b18963d5c6658f6116322bcc55e8cff21be4e7c3948a811b3e364c7b38f6f267640a48c092f518ea38544d3889d115e318c83c892aa8a33d2c6258e7928a24bb26aacdb12186420a7d7c72b011a1c9a841c725094a438c27084db21063ebc68186f11aaa0cdc65c9177063e0fac776866507aa123c7f74f8f9c2a3e3a838c72720e247543955071a0e21c849cf8728a66728bc9998a371dae33e47bd933721be2a54517889d0e5229fc9cf940d123240a49a88d9aa0e33ffc3934f8f945e4ccc51b8ed715fe2a545798f8f19f241c46ce8a9d063e0fac5448f21150147e6391872701361caa67fccff1a4e47e47778e51176e31cc6cc900528221b1c83f8421195550466938eef23f233fc7288c731b3250448024d99a75a070c99587050d8e1b0c39592651b3131ce127872a9ca333fc69391f90a3a3bbc3918e510e5631cc61186c70d86305486d80830e55436e390832308364f1c7824c23a4de349c39191f91ca23b247778cff18461cac9d68725093e436c27e92731fba51c48f58720a4e71c8c7288d2719fe47e49d692731e2d4c867f9932098e7349c7778cff23f2308c39594710e4231cc1728f970e520e4c7f94c73a75a1c9424f86f718e6436c1b984fd18064dbc7ee903898471cac611818f05664f1c39093a508363b1a728c24f0e553efe7df872a99ff349c8fc8eef0e5633fc728903b1ca2349c77791f90e5633fc936914f0ac63f747648fc7010633da7e3cd271dde1cac12791f90a3a33fc936914f1d9239442b18fdd0d8e020c3908323206a0eec68183551f8e466c6068583232140ee808872299ef1c8428e8d6f280e46447e3858f174d453e1c991f89ca347e4777926d1a4e1cac67f851d1ca20e4c8a78cf69ca31cac0c78eef24da47e43848d270a3a1c94728903b0e46116429a8cfd0482)))) (q (q (ReplayFast.packedGroup 6 0x36745d78ff10e5a434455e8d4d1a4e22bc72f90df12f643ac65e92469d934ec47649011175d3b26764872d1f5e030c6a64ec98e563fc469387231d92020c39093b1175e158c6938ff10a3a0e4c6b794071ae649548c8910f19061aac2be90c31a0a33dc5d38d1327b23a6c353858d0cde50148515191a7622ebc2b18d271fe214741c991909a9b2ebc3928d4d203e349c92587291f5e1c8c9d2939f0e414e96395824f053a3f2c7d4524b8e561c945d78d4d1fe2349c3918ec9203e093c3928baf24964e942c1857d1f5237c45d3910719214e9692587210e46407c1278d27274a106c8e78faf1f96407a8e7cfa9278e47ea9d2d24b0e421c8c7f88d271d92407c0d9824f0e4a3ebc3b58fcb06462ebc9d893a5239e2ebc7f88bdb2131473e6818d090b32193c8e7524b81061c8a80fc725175e349c7f88faf24e21cb480f872b0e5a3fc49d88baf24964d6c69587251a4e09243798faf24e21ac42158d531a0a36dc6d3829d051634c403a9057205e350ca04501f8e5219241b0901f22764744372872b288a481487e8c11181647ec07180e104ed5026a049449262d492e7f883931a4e1c943918baf1fe23b246484baf975e349c7f893ad0e463ebc9388459267d2ebe7f881231f5d3fc67d7872701963fc45d78d27273e1c827f8c72b011a1c9a5d7c7271f5e02f45d787251a9a1c8c7f88726975f2a049d88e771486269c517889d1e962ebc48c911318963d5c6658f611b261c9c7d788af2496437ca218e7925fe41843588b19017a1ca49d88a81145e290c921872d134e349c392915d0a7e38545448da5157a15fc84150618e4e3ebc05e87291b3e2a549d88a81134e22747a58baf1232444c62590df115e492ca218e7925fe4cec8148e77148628bc7ab8ccb1ec2364c7b387210e4641844968c631c2a2a246dd8caf153a1c944bc92db1ac23e0c65f8b1925e92ebe3938faf017a2ebc39686b11aa92ebe395872301361c9a6aacd271b021c9429f93b11aaa349a9d8d3b11a4e2ebc9cf8720975f2ebc7d7872b1a4e3c047ff8efb01861c9277dc0830e464f1c28e839326812ebe9d88baf1a4e3c0489d8faf24e23bea5d7cf011ffe349c9d68faf24e21474391872b278e40f2780cfff0e4d4ec639593b10e42349c78087270a3a3ebc938839328462ebc3948faf0e4643a49cc8fb301b645327d9cd270e463c043938faf24e20e4c7d985370e494ec66938f010e4e14745d787291f5e0e4c9d890b301221c948d08f9ea76351bc3914f01975e032c7d752c18e4e4d149604ff3952a367c8144baf975e3fcc6938faf24e24f1c99f4ff38e523fcc391809f1f5e46847044ff3975e1c8c3938d271fe61c925d7cbaf1e021ca47d793b1271e034c8bd538fa18a349a9d8d3b10e452ebe7d78baf0e4e349c9d6872324e2116499f4baf8e523c047d78baf22f53c063968d271f5e49c47808709271e048c7d7538fa78e4e3a780c7271f5e02f4393872d1e02178431f8d271f5e49c439293251aae02343934d578e420c8c2938d571e1e0eea992d3b10e453c063968d271e020e84384851d275a1c8c9a28ff70e4a47749924f018e521c9c8d08faf1e02410a7d7c72b1f5e505c67f872d276a4d0c384921124053a1e7438f92a6871c8c7d7941719fe1cb486893ad1a4d30662b186ef053a1ac460c934300e634c26dbd35b0e4236046a18bb70956147429a8db71b66502c88591611a0a42b487b510b8732441c68290ada18642b2666d0f1251643da8c8d4072321505e67f8faf276a505c72f872308b2515272fc3930a6e1cb42558fb2a82f4ed47d794170726437c4578e5f1cee290c28e8abd19fe28bc44e872512f6333429c83371632442c2c19011275a24aca1d8f2328d634f47ad94771ec2490c96c8f8f1cbe4ed47d78cff0e5a33349c19011275a442c0c981950b0614741c985390e4a505c97e90b108b2354297ecccd276a3ebc67f872d270614e425592fc9f1f3e3c3589359197a2464224908f23ee495a858c3370a721414358808721624a0c2b286672479442e9c1829d1f5e4ed467f872d199a2c6428e83930a72397c4bd94171cee290c55e8a2f01061ac4495943b1e4651ac69e89831eb651dc7b0924325b2442c66882491f1e3fa404689a499a342247e08d50a2170cdc29c83931ade198c92a85570aba3f0c71e53839f5e4ed467f8ccd163214e44bd8725282e0e4c86f88af1cbe290c55e8a2f113a3d2c3908917176e4e0c74b939f2496312ca4091df0e522a047ab8f5b2216490c6c98cd10b0638c419b92b11a2938c69d6892b197a38c2668ca2f113a3d2c666938318963d5ca408f5b122e492c3908e9723be442c9da939f1502364c72f933b1486490c4bd88af21be33444c1872919fe1cb47d784ab1b921bfc3828b190e4a2af46b8892b197a385454490111b4934563318d14999b33340418722999b397c73b8a43145e24b4a3588af113a437c3918ccd1a7a3d6c7b093b529123db492192d912f6510c4c18faf275a198c67f872d1ade1c94a0b839309561c849cf910f15024ceca2b87050dfe35c42c18ec90dde158c6828ebf1a1246a461e8d150b6a2f7c81c85e51b2d35c658c93b50e424e7c54087290646397c7d793ad0cc633fc3968d6f072612ac28e8af3157a35c457f8ec923524aa487c8a8901363b3c70a4d71a75a1c84641910f0646) (q (ReplayFast.packedGroup 6 0x1cac02c90d30e4642ac3338539066e1ac4a318d2f0abe15648e98e3d0892465264ec72b014a1c9464e872d01ae33ac7038dfe993b1cac02c8c9d01460294658818f255932c6392872b014632c47038f9299631cac3928c9d21a61c8c8088cb114fe269c02c808d122e333c49587211d2e509ca398d3d25fe489c54a91b92676364c3948fd5270e28bc35883371cee290c05180a521fe2af46a382210476199c1218d2f115e156499e92dd1eaa419c8c092e5195e2a74579930f0e461ac43908e3f066e386c6fa8487064216e498190231dda150c35286a721154c3e8b9930f228e035c12782e7211a4dac7738fed21ba36ac83d8f6b1d9a39641528cd315fe3a32658c0a3014a01646589182993b1c94395808d0e42434c3918c9d223e1ca437285d91f763e2264ed0d321fe1c94395808d0e42327439490f10e461ac471f8eb09f77029462b835921f63a4c7dd4c9d8afe434c39186b100b242ac3338e3f261a3ac6758916a9c5b322ca12540f8756503a6edc72320ee4b146ed8c8b1c59422e8458c9c9eab2a548148f5520be4ae454e911d1f31342632f8723066e4c34873855921523422798cf6f1e613426684908f17dd40b61ba86f320593c6e39184871e354b764bd872525ba34a2609ca9514fe304c7aa540d94fe50348338a7f0e5240a47aa909b1be9408e3908321090e408c7654f1da67a51f2765cecb0e4146560468720a26b2c2c5868e33226a0a3c0208205232a3c740328736a32b01041089194a6bb197c9ae4eb19d624f12765c3211d9546560338f1ca5bb50e449587230e42245c74b933d25b9434e04d872a9d6f1cb42ec8eb721a64652775ceeb28be48e2798caff1b3a37d479853fda7fa1c92922cd0324893ade39685d91d6d3cc68148f30a32b12c48ca4d638e52358c9cf8720a4bb46c439190c524ca1caa5f2d1b117ca49749af516da2da016c99751b1a3624b7c396935b2582349a9add1b10e4e4d6c9d68d26a6b74d6c6668faf26b646c439193c9237a384a666cfaf0e4646c439392df0e5a30dc709845918754d6e8d887230e4e518c69392df0e5a46c4393935b0e5219241b086e50a3a3ebc66692ab0b26339a8d8d1b101361caa8d8d1b1177e2f3c392872b23423b7a5e7c72b278e51525dfcd27177e4e7c3944bbf8e42023439551b1a3621c8c04d872aa363349c395808d0e424b7c3968d8123622efc3588337179e35146274f319eea3cc28d8d1b10e563ebc0c281af04623b54653918d277e0b6c7498ee3265d4efe9cf872b011a1c828d8cd270e524e7c8d84d63811a1caa8d8c72b011a1c825f0cd93153a40a47b7917317c24c3e8a3930e9e633df48c08f3119a54c3e98791b11ac62bfa9e4d2df27921cb28d8d1b1277d4c3e9878f791efa334c7a38bbb15e6416a798ce531e8d4f2639384ab27914efe7be8f6b277d4b7e7d792df1e624f3a96fd2df1ec634fc3924f63a4ca1caa96fd2df1f5e3d8c9e752df8e423ebc395824f25be4fcc39452df8e461cac12792df1f5e428406880cf0196030c67987270e4a349c8f79366a1431c84395824f1f5e4fcc39592370e4201cc96f90a11a4d3d8e39581851f5d42867c8863b1f5e1cac14d824f06c242847b18dfa9e633ebc0c2872aa7872efc9e152d7a302394e92f8f6aa7871cac7ee93c29d1b416c74653778e4614d43589376a5bf3ebc96f91bd0e52394c9fa872325ae394c28f84491f5e4b7c3958f31030a070c12090810a723c2c91b52d78e563ebc3908f3125be4b5c04894749ca71cac79892df1ca6070c39393b10196016c02e91b305ce1c9404d8d3e9e633ebc96f91bd0e523cc46c693f50e46374c395824f1f5e1cac0c292df27be3cc43909027237a1ca49fa86c71b6a39c4932937c9e631cac96f8e531f5e3cc48de87290e4e016c9ef86c90c96349c39590a11c864cba9d8c72724021c8296fd2df27624eb469353b1a5be1cac04d8726a5bf4b7c9d84cdd9c261c8c0e1872b049e33729d8d3b124564eb4693522b8e5648ac39053b18e561c8470993b1175e070c391824f19b94ec639092010e4d337628e872b1f5e3f9c66e903c975f023439553dfa7be2ebc9d68d26975f1cac127872327be349c28e81c31f5e1cac1c98fe719ba14e428a53dfa7be1c9c04d872aa7bf4b7c39392010e414b7e3958d3f24ca1c92a3ecef31a5251f496f4bd397a64f7a798c1c31e61376e6ed87229aeb0fa46ba518d830e463296bc25703924b5a7cccf9925c935366b18aff20b538fe71f879f19413cc60be8f309d1b2c3c7464e6ba78e026c735548d9de65232735c7270e1239aa85fcf4b217e50ea9fdd43928d24fea5ddcb1317753dae5888bbaa72b2c649ca4f7d96323df272ccb191cb14b6696c8f6a9b27364c7b54f67a5b23d9a789cf130e593f367e687269ea33d449134ca780b6329a6a2c527064618fc6a24faf9f5e35340618baf276240443968baf1fe2349c7d79271264240ac39083231d921cb45d78d271fe214747d7927122764ebc9458d049d932a04764902b0e42419448b872b28e22bcc57f8b1918954c8639493af21e24c843369106a0571c8c041872aa8e33ebc6938d4d1d921c8c3958249055a51c4390841b205606540c98e08a0573b3481591fa98974ec473b8a43145e22747a58723125a42fc6258f571e824bb473c8f5b1ec2364c7648bd917aa) (ReplayFast.packedGroup 6 0x1c8c7108c7117e64ff43968539038e412462a8457066249243928cb71ce209841318dff1fca3cb27b3cc4f1902316c3948233226635ac0228b991fca07a49fc53fd8a7218b431886290bd212f46ac8fe106620edc1ef4e218106388439151db80e6476a924ce072491412604187231c42063c04190490cbe160c3919463261a4d249fe504986de4ff293ac7090a72342c93a4bc1853a01cc5e09048a48739dc5218a2f152a490c7b392d91b3e513275cceb901361c8c8bf85df0bba409480b936ca04b45fc2e991b100b24094a2a90091c5a1c92812c5d32362176402c81c7210e45fc73786671a8e192c81287d70bbe43b48618c550e460cdc02c86b128aa439c2ac87250aca0234a128e0723921c8464590fb1d2641dc7789105180945fe2e991b10bb2071c73790870bbe177404d87231f861c8c35887230a7245fc996842721854cb639185390cce3ee49964eb98326174c8d8809b278e43ec70394550e493396672872a9d0b3a1407682df24e23ae2672cce50e463a5c046872099cb026c3954b998e520b540d98ee49a1334243968b95173237fc5cd8ce51af24cc47e98725250e3b6439393f10d664f1c3b58723085614d481b9251246a2fe4828855925393b6668493e70e59342638490890e4d370e6e18d089e3f3c7c76c8d1f21513c7e1d783ab1e3d403e8078fe0a7cf4f9c3954bbd977a4fc29f3c09b27ce499469f87249da31cb43788ed09db30ebc1d58eb2a5a74b4c7c350e1835e421a78eccc30e4624ac74b8f1ca9171ca40af948a990f01646c0812f0e52011411981af190e438476c8d4703d63a1a76cc0c7240d3e8e0c98fa2a91b2594a348f732872414c49587230e42245c74b933d29193996732872102663b627b5ca2f14862a5453f933b1b263dbc7ba8f7d19a63d1c7b5925f230240a49b290669c0b1c847029402a2630b448985281952a45cc94094911c5d349e7c38d26a5a7360496987269ac7093c9954cd99f0e349a789c2d11e253e1e7c38cd90726358c3934f8799b20e5c3958faf1f0e4aba66cc72b19b21c9c04d87230d623bec8ee91ab1c7e1c8277dcefb0d6246c42b18663066e35d49594cd98e563ebc0c291b119b21cb437784ab1742174c3728ec305363f047d887231f0e1cac7d78c3b19c2358a5d0ccd90e5a2e848d88efb0cc639547a987230d620cdc9f08bd297431c843958ba123564f1c61d87229ea73d4c7d74e558e5239547d7872b053646c477d8663030a373466c872d1df635cc8d8866309561bbc2b192051b9e1ac47ed913d066e446c9f086ff2615373e3918faf0e5609446e7809f277537367d48fc11d9a1c8c35985391b9a0cdc7474e558e421cac8d88efb0cc633643968e5501061caa72ac7230d6239546e6833727c230646294e8fa7c23a3a959cd030b4d336666c92b31ac63bec66e52b38e563ebc0c293ce97a71ac48d88bd3256614e48424bd3a362198c5e94cd98e563e1c8d88faf19b2049475b8723218a4aec77d91b10e563f7425592e09d6f1cac7d78185279d3e1e8d88f870e523adc7c38faf0e56093c7258d6326ce1c949a292949d6f1cb475b87091ac61c9a725c72b1f5e06149e787229f0f0e547c38faf1c963e9c7c39201281d3e9e3968fa71add503e77d91b10e4e503c393851d1df6392c35891b10ac6354c725934527a1354e3928d53268211542388c209c973e1c39580830e453e1e7c38faf02ce1cac14d91b10cb2158c725824924d60a04a0e8ecc9c973e1c725872d1adf3bec8d88d6f17c9392e3908e4b1f0e3bec8d891531c96524c39551538e4a454c9e1927c9f0f392c391809b0e55392e3908e4b1f0e4d146b687249c971c8c3938e4b249e1c8a725c72b0e5a12ac725524fa49e3eba9e8cfaf0e564f3c0c4824f27a2337a77dcefb1a82497272ad1b1072639526a0cefb1a823eba93ec72b049e49f49b94bd3a3622f645e94efb8e5a1cac7d78efb22da12ac61b92e6a2db3bec393872b234245b47d74efba3621cb4377872b1f5e1ca42e986e51df614742558d97240a4fd46da87231ac640f277dcd630e4d37e63958d811bf21c9c96987250e463e1c77d87209a9b3dac6a68bba9bf337e439551ef8e4e14e422c8f289bf336043938df928a64a526fcc72905ce030c6fc4ed98ece3b629b3c72726ce06148f74ff39fe6419a8bec72308ae45f2833d06718253e066c0872725a61c8c224851b2636088aa06d40d230145a60398ed8a65b1c8c29c9282a6e74dcc3964d818e5602346c05391866e4e449969168a1a7160c2bf8d469b0336048698d3f0e4136066c0808d0e554d5e19b86b126ae4c347c04d819b0248ec3924d818e4a1cac7fb90d30e461c846c090ab193a0e4c25584490e4a035c39580591fba1ac45db8e91189e524c39486e51f220d6480990ef17f6340c1738c2d0a723c6c2c19290985b1c8c35883371b1e30b46ed50ab8e5642ac7fb8724a1571cac0468c9d0e5a42ac39490b9232a2a543728a7f21a61c8c3908917176e3604579946b0e461124358872d221e4ba4876867b0d06365aa35ca431cee28bc495946b199e1c8c74b94271a7a3d6c7b0872d1d8a360422484ab1a222af435888af0a720cdc6b99303221e41d499e8d0f1c4a39d487691df2332326c99d8f30a17342ac3948c9d0e5a12ac39580591a2242e28cad0d320221c8a855cc9d0e4a))) (q (q (ReplayFast.packedGroup 6 0x4d348fe8f091d4e3f0c392835901860b9c8cb8c1aa34f4b4c39193490e4e14e419b87210892146c88791a7049e070c7f39423075a0e8ca2a90910e4a363c7ef926ea34f4b4c39193490e4e1c8422492bb0e520cdc29c910f234e0e8c6875289a5a61c8c9a487270a72474c94452bb8e564d2439392bb18fa4b4c39193c7267d4aee3958df903723e1c5c992bb0e4a394c9a68667231e49ea9a6d3490e4e4b4c9a694630e460cdc697855f1a19394e96986b10e45307e9a4872725a6307c391539d8e4a25ec9ce548b8e5206dca454c658212319266cccd901061c8296bcf6f25ad3dd67ba8e5299b3336473181c31ac639bc0c9819528e9358e0e18d63049e35e26b1c09f0386358c0f48b9903e6070c06780d11f96462c5c89104973333643948233008a2e62882d10505763f2c7d48df127714b5e7ba92d69ca7394c7a34b9199b2398c0c282371722070c737822300ae37fc6bc9237019e07cc8c5819d1f514b5e96b8f46a31f2e5c0dc82d5019e463a816d1790cc640b27f3cfe71f0e36043934f479e8e4e547be5135a26a349a700ce010e4d3e067c38f810e5938fe71f8722a5134d249444fa383823e8a8d3d349234d4cfe9a4933e97af198c2b18bd7065a0c845f88d2f27c61aac8454f4b8e4e4d244b28f4b1ee52fc65f886531bcd3c9639385371e4a3ef49d44f1d922e3c727a3cf4719a543ee87d8726a8cf24b439192d328cd3216496872325a6259464253499b023e1a7a3cf4726924bea6b1d3491ac548de9a49236a88f511c3964c5398a61cb2731d3491cc532d6378872ca05b40b43965395a6924e52687cd0f0e592ee69a48bb8a5774d2495d51a7a34e1cb2a3ad34928e93c96792872ca387470c3965453a8a61cb272dce5b0e5935ce6b9872ca4cf499c3964cf199e21cb2762cec50e594ea69d4872ca1e343c4396526fa69249ba8c7d349231d436686c872ca197432c3964d79a69235e26e9cdd30e59508625f872c9ac7358c39654819e965204a10943b1ee64b4c4b254478e56314ca234eb988b61202629c72b18a63ae41d58cb49d733ae480790f124c235648bf812518a6351c327809b0d621124a31853923fa443c19b91d3259e33bc28a92c51a06117c22e8d3a9d73026c391500fa372349a930c09b0e4643c428092609ab343c48878d59031e43c42c1809b0e46518c22486b10a720cdc8078eb923a64c0c6508fab24ad314e3958c5301361c8a629c70918a6193c27b850509fe315498d872b1fee47dc28387cf1a8e160c0ca90f11d723a44358833717b2495c6fe8fab20d6313c62c8ca297b32f645ee908498a71c2427b850509fe315498d872b1fee47dc358850718a608cc9578d470b060c8c98a9391066e2f648424c538e56026c3958ff71d721ac428284ff0dfe1c146508c530aa2156419b8cef1a5e195c6008d6498a713fc358850519421f3c39585071d223ae487892cf18a5315662a8faea3ef1ac404d91f698ab349c38491b90e554b3ea3192ce9fef1cac6a487231fee1c24395818f024a315405192ac9fef4d247fb87251b623fac63d91b10e123f5484353498e564d246ee92650e4a4d247ee85371b5137760418720a3df3e740af81e703c93f769f38726a6934d249f38726a6934f9c9328725096a349c39193491fba47bc6ee5349a4ca518c39187251b624d2273fd1731cfe4a0271ec7230a7238f25c9cb93172a06547af4df99bf23e1a5c8ccd917222e5c0298cfaa8cb4f1c9744e019d66028c7004e6b9cc6026c39394531cd61c9439481af1c0e522c71d4e6b9cd6398e731862f28ca1cb49f391310e423c4c91b872524e23f32731c57f28ca1cb47319131072a1c847728639246e49c40618fcb0e4a093c6bc93311d82443c29b8dbf279e3ea43808df12416197c99887250c723cbc1b48bf91f5a48346bf8c4f0a9a3122905d20b08463c446229478a417482c7d44ee5a8ca1cb4394823305aa01147728ff90e521cb416a804528ca08cc7728fcb019e36840f493f929163f926d0cda10e513fe67fc8d6b04c2098c0f881e91fca3254774546583861cb2946d0fb0e4d48960e09224a26344c40468726a263020c39183ab22621cb43848d27251a0164a3281330a722fcc71091d90fb619ac6ec807308b21c947e8910d22a241b435f8e8517f62f1a8ecd1310e5a47649b48728a3b32fcc898872d0e123b4439280830e460eac6938133008a4762946d28d22621cb4a298728978f1c8c29c8bc71796115c1988587216a3f846778e7d1cc94a3694682411a4e41249fc528d81061c8c32f853907564d74898872d251a45f48b58bcd209945ae04187230a720eac9ae928d22d64a340418723066e14e4a1a8e1ea51b020c3588722a8cb12f4a3251319a4e37e49f380830e4614e41d58bf320920a741689131049e01cc22c928d220a070c9958f29096a1b046a88725228244b2995c24f265611649388eab1a123efa9b4cbf30c724da28ecd1d908b236049684dd9896a0dbc6ec4e85821a00fc7424bf39c422fcc31686310c52020c3918d270a724ff468585d90bd249d43948fc3223e1ac49414d0ba7fa020c39185391c422fcc3178631038e349c39693e71bf2342ca328f2b1902316c39491331f9e3bdc9bb8724a7fb020c391853927fa303c80453fd9a4e020c3918e2117e64ff43968df924e241247b38d270106) (ReplayFast.packedGroup 6 0x3a869568f4b172e50cc6938ee71cb6511c7508d010ac6025c65a8bc914fe26948bc8af30106245c6678f731eae3b146b993ab115e371464c91af2192364c7b793ed23ce3bac8c08f7516162c346ce86a30d3e2f5a750c0830e4132d665a8ea1255a26946e991ff20ca020c65a5065922e444a6e9d39d217e374c4964ea181061c82727d2ad134a4e7448b8e4ea3ff32d48ff8f4b1cb6398475051ff925a020c9568f4b1cb6269448b88af267a51f48ff9065212e40b265ad2ad1e9626943918e61196a50ec224939d1a4614d48b14cb59cb639ac95d8d27255a3d2c3918e61125626948bc8721123204cc039943b273a32d46918ed11d0a32349028bc1223a3d04a3e4bc98e562f247f252678892499a5e4d447012e40443914fe59a4e0b6c02282331fca349c73594330466381c5e44fe580a6015c7f28f9319c63a4c7ce815f03de079272dd4331a4e39ac95d94471e961cac7038e5b0e5208cc6a38f930b0606bc5c98b951c12321c835804523b6025c90387210e4646b498684491cc214e48654c87a866349c643872a9cb73d2c72d93bb0892522c39153bba5761ca48ed87209cb7396c7a585390e46522e693805700a6522c3954e5b9a4e015c029872b1cb63984391948ba9164eea72dcd2725763d2c72d8729008a522c9834e059c0a1ca487894331e96349c95d8e6b08b246e470381851cc214e486594210e423e6c012940319de40248b48251244a02ec8e980b9219a39b2a10cf4b0a720cdca10910f1d72313a702d4331e96349c7028449237214e49d44eb99e961ac422484271d7233c2702cd271cd6381c7024e61a5764fc43948e6123b61c826e2cdc5255a51a47b98cc320a64bfc9c689a519ca026c8e58ef29cc33d2c3588e61177a38fc29c93f10e524ea47a58d27288e08cc02c850721a64e42730cf4b0a722ef404d93a8977b4aec7a5844927e21ca48ed87209d174bfc04689a4a7e34fc43908dd318a63d2a9f8c0831cd6349ca198f4b1c0e1ac49f8808904923a2c5de84592852398434292e8a7e34f1c73594331a4e3d2c3588e0721e2024474580891d2650a47c9866727e2398419b853928c64ba48e986770ab219fc6fe905ca6ab50cc6938f4b1cd6381c29a935518b62e6c0e086b128524a9c333833725d2474ca0d53559a4e39ac70394029e974ab439389a71e961cac04d93551e393d2e39594331cd6349c7a5872700b22e5476f4f4b9cd64aec6939433255a2e5ca238ee70e4e02f402c8f4b025e269c3948a7f21ae1c8c39593551d664f1c8dc8721115e322c8f39439291a3d448648af322ae1ac471f9303152a37d45f050d7a1ae1caa8abce6b1a4e511c39380bd22ae4f026e2cdc51cd54ab64b292bba88e4aea5cbd44714853c764578f1ca88f50cc693872b031e511c3938b9700b202949565447a88e1c84843872aa88f511c39591a11a4e51bc7f28d2728663e82a37d4331a4e39aca378723089214e46a48d27286608cca3787230a721cac0c781af1f01352602280bf240e396c7d0548ba916349aa37c72b2866349ca37872101361c9c6a490e10e515086a108f38a88f511c39451db9a4e476c7355087a866349c74590869f4739ac03c82eb1f455156a2a90f11e4a4dd69ba87209f4705d47d1826f0509515639593c70e56026ca2a4ee7957a50ce6938e6b28661c9c0978ee70e460cdc39580bd2112380479f8729251a322c9e38c5726da42d468750899a4e50cc39380591cd6349ca19872721121c843958c5b025e3b9c3918337017a3acc9e38c8b0d62423c78f935d258a1564a198ee70e460cdc2bf92449e7f15fc3958e6b1a4e50cc39380bd025e026c02c8f3f223e3acc3908c8b1b8539ae3958e6b1a7e02343904d3f9cd61c9404d8d3e972f2e5c5cd90fa9cd71c943958e6b278e5152735ce6b0e42020c39551699a4e1c84099829d22d12e566938b951736064c8884e6b8e4e1c9429b872b278e4ea2723ce471a4d50cea198e6b0e461cac8988721216a470c932904d0e594c1e6938fe5260e49c49034e6b9a4e39ac3954e47813e391a632cd27026202cc0348c64a88f4994a234ea1a4ca3a82680d2651a01314e9328c52a1e349948784be1a4ca2f82792d2651e493a169328e84996b499465a4f6ba4ca3daa7c0d2651f0140b6932902c9a1f499468751c3a4ca470a72dd2651cb535ce9328d729da349947685267a4ca499a678d26519e13b169328ec4a75349949d450cba4ca432a6e9d2651ba5348e9328d22a8434994a105179a4ca45e2a19d265286550e645794389dd73bac69c8728a4cb1cac93293e719b21c8a9f3c72527ce1c9c2158cd90d62519278ecf1d0e413a866298d231d42436472b83a3287d3b9e86b872aa28f2bcc8a38ee71a9a3d1a6c9cd93241e48a2677c723066e14e46774ced952a290c6768ff31b264b5a95dc72b25761ca49a4872725a637e4a2952d3a5a61c8c9a487270a724d5c2c0857d18fa1c842249009251131f663e93570b064b4c39183371f0e34bc9ab85831f0e3a2c737855926ae168463e934925a61c8c393853908b23ee471e4d2f9a5e199c7458e6e98fb4b4c3588722a6af4d24393935718fa4b4c39193c7267d4d5e0e19357049e3f9a9abd3490e4e14749a4872725a6518c39186b1038614e419b92bb0e524d5c0e191a71f0e199c737819517714d5e9ab8c1f261a)) (q (ReplayFast.packedGroup 4 0x29fc7b5933b1de64c9c81451db81061caa95dd2ad172e511c95d8ee71cb639dc87989a51c0a28bc48c8ccf1ee63d5c6658f610e42476c53f872b1d422a5457993751256520439193c726a952064bd94811d16479c956937521e62694a1d939ca3cf4cec92191e71fe63dbc54e9181228e3d0473f50f38e5643cc7a58c531cb543c639590f1176244dc87989a4a26f2e5c95d8ee7255a396c5798ea1152a43c439091db14fe2c2c58682930d4644dc73b8919199e3dcc7ab8e05145e332c7b08c9b1ede1a84148872312564ad4a13905325fe45cc7a0947ca1e3396c7a58b971dce4ab462989a51d422c2c58682930d4644dc8788e05145e39dc3958a9515e63984391892d190a519c85f8d271cd62c2c5868291052638cc77e8ea918a2349c7358ea9035e0b6c02282331dfa31947238c89227d31466288df718be012489a50bf999629fc7b08c9b217e3dbc97f9173281a3d2c72d8c531e4950369ce88af27f545ce72d94471dce2e5c53f8ea116162c3414986a3226e38145178a9523ce2a748b9940d228d42fe95690bf20a539867a58e5b18a643c47308f4b2842499a702d4331a4e1cac7028723012e4fb2750cea1288e1cac04d90110e453a8639594471d4240443914ea19d422bfc71dcd271cd6025c7038f93055a092471d8fa31d99) (ReplayFast.packedGroup 3 0x10f325761c8c730872aa1e743cc39591db172e4ab448b8ccf1ee6269497f911320a52e5e5cb8e3b15fd2e5e9568b971dce511c72d8ea11cee43cc4d28e05145e476c48b8ccf1ee63d5c6658f61257643c45798ced286639ac693872b244a025c7038f93176933b653f8ced28aa393a912ce6b255a2e5c72d94331a4e39dc87989a51c0a28bc8ed8917199e3dcc7ab8ccb1ec2381c39580971f26094491281c127e238eca14892d15fe22bc9fd8dc5267a490c119804505b647ba921cee7288e4ab48788af31c0a3a849218f6f1eea460487989a5152a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4900000a00000000000a000000004000020088000000020080040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4900000a00000000000a000000004000020088000000020080040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4900000a00000000000a000000004000020088000000020080040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 43, 53, 87, 91, 101, 122, 157, 159, 205, 207, 228, 231, 234] 0x4900000a00000000000a000000004000020088000000020080040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j9.mp hpred)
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

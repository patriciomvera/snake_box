import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x10de14266)) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1776e72a2)) (leaf 0xd159b244))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x13e84c)) (leaf 0xb4d622c2)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1298a2)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x122e3e272)) (leaf 0x1322540c815)) (.fork (leaf 0x12e23c44887) (leaf 0xdc5b124a))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x14685c)) (leaf 0x11e80c)) (.fork (leaf 0x1f23c4748e7) (leaf 0x12e82c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 26 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 56 7 (by decide))⟩,(inc h 9 4 (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(pinD h 37 0 (by decide))⟩,(prev h 1 3 (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(inc h 32 6 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 45 0 (by decide))⟩,(pinD h 5 0 (by decide))⟩,⟨(up h 116 [115, 120, 124] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x118e2a26c)) (leaf 0x3905a0ac15021012)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x158900)) (leaf 0xd65a5246))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x13f6774ec)) (leaf 0xbb56f238)) (.fork (leaf 0x1c234466851) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x12a64d498)) (leaf 0x1fa3b45e8ad)) (.fork (leaf 0x1d62b45582b) (leaf 0x12789e))) (.fork (.fork (.fork (leaf 0xde13c2580f) (leaf 0x14b8e6)) (leaf 0x120890)) (.fork (leaf 0x1fe3e47b877) (leaf 0x103e00260)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 29 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 63 1 (by decide))⟩,(inc h 10 7 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 40 7 (by decide))⟩,(inc h 3 2 (by decide))⟩,⟨(up h 104 [102, 112, 40] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 34 7 (by decide))⟩,(cycle h [86, 94, 118, 126] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 7] (by decide)),(pinD h 50 1 (by decide))⟩,(pinD h 7 1 (by decide))⟩,⟨(up h 123 [124, 127, 59] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x113e2026a)) (leaf 0x43)) (.fork (.fork (leaf 0xea19431825) (leaf 0x181efc2a8)) (leaf 0x123896))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13766727e)) (leaf 0xb8569236)) (.fork (leaf 0x19231442845) (leaf 0xed5d3254)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x126645488)) (leaf 0x820fc1e83b)) (.fork (leaf 0x1422744d895) (leaf 0xdedb624c))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x148860)) (leaf 0xc4581300)) (.fork (leaf 0x1e23bc74871) (leaf 0xff5f725e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 28 4 (by decide))⟩,(forced h 32 0 (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 59 7 (by decide))⟩,(pinD h 10 1 (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 38 5 (by decide))⟩,(inc h 2 3 (by decide))⟩,⟨(up h 98 [100, 66, 34] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 33 6 (by decide))⟩,(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 47 0 (by decide))⟩,(prev h 5 6 (by decide))⟩,⟨(up h 120 [119, 116, 56] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x11e635270)) (leaf 0x1322240c809)) (.fork (.fork (leaf 0x108175) (leaf 0x2bf)) (leaf 0xd95ab248))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x146685286)) (leaf 0x11d80a)) (.fork (leaf 0x1fa3846e85d) (leaf 0x12d82a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x13d84a)) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1f22e45b899) (leaf 0xe5dc4250))) (.fork (.fork (.fork (leaf 0xea1642a853) (leaf 0x14e8ec)) (leaf 0xcd593242)) (.fork (leaf 0x1fe3f47d87b) (leaf 0x1328b4)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 31 4 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(start h 7 (by decide))⟩,(inc h 11 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 42 7 (by decide))⟩,(pinD h 4 0 (by decide))⟩,⟨(up h 110 [112, 126, 46] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 36 0 (by decide))⟩,(prev h 0 4 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 53 1 (by decide))⟩,(inc h 8 3 (by decide))⟩,⟨(up h 125 [126, 127, 61] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x110e1a268)) (leaf 0x4e01c)) (.fork (.fork (leaf 0x10915d) (leaf 0x153876)) (leaf 0xd259d338))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x134e6227c)) (leaf 0xb6d662ca)) (.fork (leaf 0x1822fc5b83f) (leaf 0xeadce252)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x125643274)) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2644b893) (leaf 0xdd5b324a))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x14785e)) (leaf 0xc357f2fc)) (.fork (leaf 0x1f23a464869) (leaf 0xfcdf225c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 27 5 (by decide))⟩,(filled h 13 (by decide))⟩,⟨⟨(bitC h 45 0 4 (by decide)),(pinD h 58 0 (by decide))⟩,(prev h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 37 7 (by decide))⟩,(prev h 1 7 (by decide))⟩,⟨(up h 95 [96, 91, 31] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 33 4 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 46 0 (by decide))⟩,(prev h 5 4 (by decide))⟩,⟨(up h 116 [124, 100, 52] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x11b62f26e)) (leaf 0x10a20c02803)) (.fork (.fork (leaf 0x108a0f) (leaf 0x2b7)) (leaf 0xd85a9248))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x142e7e284)) (leaf 0xbc5712e0)) (.fork (leaf 0x1f23846c8c9) (leaf 0xf45e1258)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x12ce52278)) (leaf 0x119882)) (.fork (leaf 0x1722dc53897) (leaf 0xe3dc024e))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x165ec4298)) (leaf 0xcb58f240)) (.fork (leaf 0x4007c8f61e83a06c078) (leaf 0x106605262)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(inc h 30 5 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(start h 3 (by decide))⟩,(inc h 11 4 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 41 7 (by decide))⟩,(prev h 3 4 (by decide))⟩,⟨(up h 108 [112, 100, 124] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 35 5 (by decide))⟩,(pinD h 0 1 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 51 7 (by decide))⟩,(inc h 7 6 (by decide))⟩,⟨(low h 124 [123, 122, 128, 116, 108, 60] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x13683c)) (leaf 0x73)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x15687c)) (leaf 0xd55a3246))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x13ae6e280)) (leaf 0xb9d6c2d6)) (.fork (leaf 0x3b06e0cd1943104604c) (leaf 0x12b8a6)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x13b8c6)) (leaf 0x1ca38c32863)) (.fork (leaf 0x1c230450899) (leaf 0xe05b9370))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x14a864)) (leaf 0xc758730c)) (.fork (leaf 0x1fa3e47a8d5) (leaf 0x1308b0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(pinD h 29 0 (by decide))⟩,(forced h 56 0 (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 61 0 (by decide))⟩,(inc h 10 5 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 39 5 (by decide))⟩,(prev h 2 6 (by decide))⟩,⟨(low h 102 [101, 98, 110, 118, 70, 38] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 34 1 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 49 0 (by decide))⟩,(prev h 6 5 (by decide))⟩,⟨(up h 122 [124, 126, 106] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x11fe3846e)) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1021fc38841) (leaf 0x12581a))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x14585a)) (leaf 0xbfd7823a)) (.fork (leaf 0x1fe3846f85f) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x130e5a27a)) (leaf 0x11a804)) (.fork (leaf 0x1fa2f45d83d) (leaf 0xe75c738c))) (.fork (.fork (.fork (leaf 0xb215c24819) (leaf 0x1706d929e)) (leaf 0xcf597242)) (.fork (leaf 0x4007e8fa1e83b06e07c) (leaf 0x10ae0e264)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 31 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 44 0 (by decide))⟩,(inc h 4 4 (by decide))⟩,⟨(up h 111 [112, 127, 47] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 36 6 (by decide))⟩,(pinD h 1 0 (by decide))⟩,⟨(up h 94 [93, 126, 30] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 54 7 (by decide))⟩,(inc h 8 7 (by decide))⟩,⟨(low h 126 [125, 128, 122, 118, 110, 62] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x134838)) (leaf 0x2023f47c8f1)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1528f4)) (leaf 0xd1d9c336))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0x133e6027c)) (leaf 0xb5d642c6)) (.fork (leaf 0x1fa2f45689d) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x13a844)) (leaf 0x13225c0c817)) (.fork (leaf 0x15a2744680d) (leaf 0xdcdb224a))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x15069928c)) (leaf 0xc257d23c)) (.fork (leaf 0x1f23a4728c9) (leaf 0xfbdf025c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 27 0 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 57 1 (by decide))⟩,(prev h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(inc h 37 5 (by decide))⟩,(prev h 1 5 (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 33 0 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 45 6 (by decide))⟩,(inc h 5 2 (by decide))⟩,⟨(up h 116 [114, 124, 100] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1378be)) (leaf 0x3906a0cc19021022)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x2b3)) (leaf 0x124898))) (.fork (.fork (.fork (leaf 0x17a1041e83b) (leaf 0x1428d4)) (leaf 0xbbd702de)) (.fork (leaf 0x1f23846c8d7) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x13c8c8)) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1762dc59833) (leaf 0xe2dbe24e))) (.fork (.fork (.fork (leaf 0xe214426811) (leaf 0x14c868)) (leaf 0xca58d240)) (.fork (leaf 0x4007c8f61e83605c078) (leaf 0x1318b2)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 30 1 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(start h 1 (by decide))⟩,(pinD h 11 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 94] (by decide)),(pinD h 41 1 (by decide))⟩,(prev h 3 3 (by decide))⟩,⟨(up h 108 [107, 112, 124] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(pinD h 35 1 (by decide))⟩,(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 51 0 (by decide))⟩,(inc h 7 4 (by decide))⟩,⟨(low h 124 [123, 122, 128, 108, 92, 60] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x114e2226a)) (leaf 0x64048)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1558fa)) (leaf 0xd4da2246))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x13866927e)) (leaf 0xb8d6a2d2)) (.fork (leaf 0x19a31442845) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x126e4648a)) (leaf 0x1ae34c2b853)) (.fork (leaf 0x13a26c4a88d) (leaf 0xdfdb824c))) (.fork (.fork (.fork (leaf 0xda1342580d) (leaf 0x157ea8290)) (leaf 0xc6585308)) (.fork (leaf 0x1e23a468871) (leaf 0x1005f925e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 28 6 (by decide))⟩,(filled h 35 (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 60 1 (by decide))⟩,(inc h 10 4 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 38 7 (by decide))⟩,(prev h 2 4 (by decide))⟩,⟨(up h 98 [102, 66, 34] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 33 7 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 47 7 (by decide))⟩,(prev h 6 3 (by decide))⟩,⟨(up h 120 [116, 104, 56] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x11f637270)) (leaf 0xba1340e80d)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xd9dac248))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x14968b288)) (leaf 0xbed7623a)) (.fork (leaf 0x1fe3846f8db) (leaf 0xf85e925a)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x13065927a)) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1fa3045e8bb) (leaf 0xe6dc6250))) (.fork (.fork (.fork (leaf 0xea15429845) (leaf 0x14f86e)) (leaf 0xce595242)) (.fork (leaf 0x1fa3ec7a8ed) (leaf 0x109e0c264)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 31 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 43 6 (by decide))⟩,(inc h 4 2 (by decide))⟩,⟨(up h 111 [112, 109, 127] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(inc h 36 5 (by decide))⟩,(prev h 0 6 (by decide))⟩,⟨(up h 94 [93, 96, 126] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 54 0 (by decide))⟩,(inc h 8 5 (by decide))⟩,⟨(up h 126 [125, 122, 118] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x111e1c268)) (leaf 0x5d03a)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x17e6f52a6)) (leaf 0xd2d9e33a))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x13f84e)) (leaf 0x11b886)) (.fork (leaf 0x1fe2fc5b83f) (leaf 0x12a8a4)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x125e44486)) (leaf 0x1c628c31823)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12681c))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x153ea028e)) (leaf 0xc3d802fe)) (.fork (leaf 0x1fa3b4668ad) (leaf 0x12f8ae)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 27 7 (by decide))⟩,(filled h 28 (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 58 7 (by decide))⟩,(prev h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 38 0 (by decide))⟩,(pinD h 2 1 (by decide))⟩,⟨(up h 95 [91, 127, 31] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 33 5 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 46 6 (by decide))⟩,(prev h 5 5 (by decide))⟩,⟨(up h 118 [126, 102, 86] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x11c63126e)) (leaf 0x11e21c07807)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x2bb)) (leaf 0xd8daa248))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1438d6)) (leaf 0xbd5732e4)) (.fork (leaf 0x1f23846c859) (leaf 0xf55e3258)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x12d6534a4)) (leaf 0xb0d5a2b2)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x128820))) (.fork (.fork (.fork (leaf 0x1a616c29813) (leaf 0x14d8ea)) (leaf 0x121812)) (.fork (leaf 0x1fe3f47d8db) (leaf 0x106e06262)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 30 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(start h 5 (by decide))⟩,(inc h 11 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 42 1 (by decide))⟩,(prev h 3 6 (by decide))⟩,⟨(up h 108 [112, 124, 44] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 35 6 (by decide))⟩,(prev h 0 2 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 52 1 (by decide))⟩,(pinD h 8 0 (by decide))⟩,⟨(up h 125 [126, 127, 109] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x117e2826c)) (leaf 0x7f07e)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x15787e)) (leaf 0xd5da4246))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x13be704de)) (leaf 0x11c808)) (.fork (leaf 0x3b06e0d019a3286204c) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x12964b494)) (leaf 0x1d638c35863)) (.fork (leaf 0x1ce2dc53827) (leaf 0xe0dba372))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x15eeb6294)) (leaf 0xc8589310)) (.fork (leaf 0x1fa3e47a875) (leaf 0x102dfe260)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 29 5 (by decide))⟩,(filled h 62 (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 62 0 (by decide))⟩,(inc h 10 6 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 39 7 (by decide))⟩,(pinD h 3 0 (by decide))⟩,⟨(low h 102 [101, 104, 98, 110, 118, 38] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 34 5 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 49 7 (by decide))⟩,(prev h 6 7 (by decide))⟩,⟨(up h 122 [124, 126, 58] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x121e3c272)) (leaf 0x19e23c2780f)) (.fork (leaf 0x1021f438841) (leaf 0xdb5af24a))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x14ce9228a)) (leaf 0xc0d7a2f2)) (.fork (leaf 0x1d2394718c5) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x13165b27a)) (leaf 0xb4561234)) (.fork (leaf 0x1fa3045e8ad) (leaf 0xe7dc838e))) (.fork (.fork (.fork (leaf 0xba16c2984b) (leaf 0x173ee02a0)) (leaf 0x122894)) (.fork (leaf 0x4007f8f61dc3785f07e) (leaf 0x10ce12266)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 32 4 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 44 6 (by decide))⟩,(prev h 4 6 (by decide))⟩,⟨(up h 114 [113, 116, 98] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 36 7 (by decide))⟩,(inc h 1 2 (by decide))⟩,⟨(up h 94 [96, 86, 126] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 55 7 (by decide))⟩,(pinD h 9 1 (by decide))⟩,⟨(low h 127 [128, 123, 119, 111, 95, 63] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x10e615266)) (leaf 0x2023fc7e8f9)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x152874)) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x13e8cc)) (leaf 0xb55632c4)) (.fork (leaf 0x1fa2f45a89d) (leaf 0xe95cb252)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x12363f272)) (leaf 0x13a2540e815)) (.fork (leaf 0x15a2344280d) (leaf 0xdc5b1360))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1468dc)) (leaf 0x11e88c)) (.fork (leaf 0x1f23c4748e5) (leaf 0xfb5ef25c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 26 7 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 57 0 (by decide))⟩,(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(pinD h 37 1 (by decide))⟩,(prev h 1 4 (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 32 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(pinD h 45 1 (by decide))⟩,(pinD h 5 1 (by decide))⟩,⟨(up h 116 [114, 120, 124] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x13783e)) (leaf 0x790da1ac35061092)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x18ff182b0)) (leaf 0xd65a5348))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x142854)) (leaf 0xbbd70238)) (.fork (leaf 0x1aa34c49853) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x13c848)) (leaf 0x1a2334648c5)) (.fork (leaf 0x16e2d459893) (leaf 0xe25bd24e))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x1626bd296)) (leaf 0xc9d8c240)) (.fork (leaf 0x1f23dc5b877) (leaf 0x131832)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 30 0 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 63 7 (by decide))⟩,(prev h 10 7 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 41 0 (by decide))⟩,(inc h 3 3 (by decide))⟩,⟨(up h 105 [106, 73, 41] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 35 0 (by decide))⟩,(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 50 7 (by decide))⟩,(inc h 7 3 (by decide))⟩,⟨(up h 123 [124, 91, 59] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x11462126a)) (leaf 0xc3)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x15587a)) (leaf 0xd45a1246))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x137e6827e)) (leaf 0xb85692d0)) (.fork (leaf 0x1aa33462885) (leaf 0xeddd43a6)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x126e46274)) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1422744d88d) (leaf 0xdf5b724c))) (.fork (.fork (.fork (leaf 0xda1742684b) (leaf 0x1576a7290)) (leaf 0xc4d82302)) (.fork (leaf 0x1e23b474871) (leaf 0xffdf825e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 28 5 (by decide))⟩,(forced h 32 1 (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 60 0 (by decide))⟩,(inc h 10 3 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 38 6 (by decide))⟩,(prev h 2 3 (by decide))⟩,⟨(up h 98 [102, 106, 66] (by decide)),(prev h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 33 7 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 47 6 (by decide))⟩,(prev h 5 7 (by decide))⟩,⟨(up h 120 [118, 116, 56] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x11ee36270)) (leaf 0x11e22c0780b)) (.fork (.fork (leaf 0x10a175) (leaf 0x63e)) (leaf 0xd95ab354))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1448d8)) (leaf 0x11d88a)) (.fork (leaf 0x1fa3744e85d) (leaf 0xf7de825a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x13d8ca)) (leaf 0xb255d2b8)) (.fork (leaf 0x1f23045c8b5) (leaf 0xe65c5250))) (.fork (.fork (.fork (leaf 0xea1742a853) (leaf 0x16ced229c)) (leaf 0xcdd94242)) (.fork (leaf 0x1fa3ec5d87b) (leaf 0x10960b264)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 31 5 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(finish h)⟩,(prev h 11 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 43 1 (by decide))⟩,(pinD h 4 1 (by decide))⟩,⟨(up h 110 [126, 78, 46] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(pinD h 36 1 (by decide))⟩,(prev h 0 5 (by decide))⟩,⟨(up h 92 [90, 96, 124] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 53 7 (by decide))⟩,(inc h 8 4 (by decide))⟩,⟨(up h 125 [126, 93, 61] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x11161b268)) (leaf 0x5b036)) (.fork (.fork (leaf 0x10aa13) (leaf 0x1538f6)) (leaf 0xd2d9e244))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x134e624c2)) (leaf 0x11b806)) (.fork (leaf 0x1fe2fc5d83f) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x125e44274)) (leaf 0x1422741081d)) (.fork (leaf 0x16e25c49817) (leaf 0xdd5b3364))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0x1478de)) (leaf 0xc3d8023c)) (.fork (leaf 0x1de3ac718cb) (leaf 0x12f82e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 27 6 (by decide))⟩,(filled h 26 (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 58 1 (by decide))⟩,(inc h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 37 7 (by decide))⟩,(pinD h 2 0 (by decide))⟩,⟨(up h 95 [93, 127, 31] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 33 5 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 46 1 (by decide))⟩,(inc h 5 5 (by decide))⟩,⟨(up h 117 [119, 113, 101] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x11be3026e)) (leaf 0x11221404805)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x2b9)) (leaf 0xd85a9350))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x143856)) (leaf 0xbcd722e2)) (.fork (leaf 0x1f23846c899) (leaf 0xf4de2258)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x12d653278)) (leaf 0xb0559232)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0xe45c124e))) (.fork (.fork (.fork (leaf 0x1a615c29813) (leaf 0x14d86a)) (leaf 0xcbd90240)) (.fork (leaf 0x1fe3f47d8eb) (leaf 0x106605408)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 30 6 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(start h 4 (by decide))⟩,(prev h 11 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 42 0 (by decide))⟩,(prev h 3 5 (by decide))⟩,⟨(up h 108 [112, 124, 76] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 35 6 (by decide))⟩,(inc h 0 1 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 52 0 (by decide))⟩,(inc h 7 7 (by decide))⟩,⟨(up h 125 [126, 127, 117] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11762726c)) (leaf 0xf3)) (.fork (.fork (leaf 0x1d21c434829) (leaf 0x188f0a2ac)) (leaf 0xd55a3344))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x13b66f280)) (leaf 0xba56d2d8)) (.fork (leaf 0x3b06e0d019a3284604c) (leaf 0xf0dda256)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x128e4a276)) (leaf 0x1ce38c33863)) (.fork (leaf 0x16e29c51827) (leaf 0xe0dba24c))) (.fork (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x14a8e4)) (leaf 0xc7d8830e)) (.fork (leaf 0x1fa3e47a8b5) (leaf 0x1025fd260)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 29 4 (by decide))⟩,(forced h 56 1 (by decide))⟩,⟨⟨(up h 52 [56, 20, 116] (by decide)),(inc h 61 7 (by decide))⟩,(prev h 10 5 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 39 6 (by decide))⟩,(prev h 2 7 (by decide))⟩,⟨(low h 102 [101, 104, 110, 118, 70, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 34 4 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 49 1 (by decide))⟩,(prev h 6 6 (by decide))⟩,⟨(up h 122 [124, 126, 90] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x139842)) (leaf 0x15e23c1780f)) (.fork (leaf 0x2022043f871) (leaf 0x12589a))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1458da)) (leaf 0xc057923a)) (.fork (leaf 0x400708de1b836050060) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x130e5a4b2)) (leaf 0x11a884)) (.fork (leaf 0x1fa3045e8b5) (leaf 0xe7dc8250))) (.fork (.fork (.fork (leaf 0xb215424819) (leaf 0x1508f0)) (leaf 0x122814)) (.fork (leaf 0x1fe3dc778df) (leaf 0x133836)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(pinD h 32 0 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 44 1 (by decide))⟩,(inc h 4 5 (by decide))⟩,⟨(low h 112 [111, 110, 108, 128, 80, 48] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 36 6 (by decide))⟩,(pinD h 1 1 (by decide))⟩,⟨(up h 94 [96, 90, 126] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 12] (by decide)),(pinD h 55 1 (by decide))⟩,(pinD h 9 0 (by decide))⟩,⟨(up h 127 [123, 119, 111] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x110619268)) (leaf 0x42004)) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x17aeee2a4)) (leaf 0xd259d244))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x13466127c)) (leaf 0xb65652c8)) (.fork (leaf 0x1822fc5d83f) (leaf 0xea5cd252)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x13a8c4)) (leaf 0x14226410819)) (.fork (leaf 0x13a25442815) (leaf 0xdcdb2362))) (.fork (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x150e9a28c)) (leaf 0xc2d7e23c)) (.fork (leaf 0x1f23c4748c9) (leaf 0xfc5f125c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 27 4 (by decide))⟩,(filled h 1 (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 57 7 (by decide))⟩,(inc h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 37 6 (by decide))⟩,(prev h 1 6 (by decide))⟩,⟨(up h 95 [96, 93, 31] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 33 1 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 45 7 (by decide))⟩,(inc h 5 3 (by decide))⟩,⟨(up h 116 [120, 124, 100] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x11ae2e26e)) (leaf 0x790ea1cc390610a2)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x2b5)) (leaf 0xd7da8248))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x14267d284)) (leaf 0xbc571238)) (.fork (leaf 0x1f23846c8d5) (leaf 0x12c8a8)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x12c651278)) (leaf 0x119802)) (.fork (leaf 0x16e2cc51893) (leaf 0xe35bf24e))) (.fork (.fork (.fork (leaf 0x1a615429813) (leaf 0x14c8e8)) (leaf 0xcad8e240)) (.fork (leaf 0x4007c8f61e83a05c078) (leaf 0x105e04262)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 30 4 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(start h 2 (by decide))⟩,(inc h 11 3 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 41 6 (by decide))⟩,(inc h 3 4 (by decide))⟩,⟨(up h 108 [106, 112, 124] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 35 4 (by decide))⟩,(pinD h 0 0 (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 51 1 (by decide))⟩,(inc h 7 5 (by decide))⟩,⟨(low h 124 [123, 122, 128, 116, 92, 60] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x11562326a)) (leaf 0x6604c)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x1857032aa)) (leaf 0xd4da2342))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x140850)) (leaf 0xb956b2d4)) (.fork (leaf 0x3b06e0d019a3104604c) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x13b846)) (leaf 0x1b634c2d853)) (.fork (leaf 0x1822844e821) (leaf 0xe05b924c))) (.fork (.fork (.fork (leaf 0x19a1442680d) (leaf 0x15b6af55c)) (leaf 0xc6d8630a)) (.fork (leaf 0x1fa3e47a8e5) (leaf 0x130830)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 28 7 (by decide))⟩,(filled h 37 (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 60 7 (by decide))⟩,(prev h 10 4 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(pinD h 39 0 (by decide))⟩,(prev h 2 5 (by decide))⟩,⟨(low h 102 [104, 98, 110, 118, 70, 38] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 34 0 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 48 7 (by decide))⟩,(prev h 6 4 (by decide))⟩,⟨(up h 122 [124, 126, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x11fe38270)) (leaf 0x12223c0880f)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xd9dac356))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x149e8c288)) (leaf 0xbf57723a)) (.fork (leaf 0x1fe3846f8d7) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1306594b0)) (leaf 0xb355f2bc)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0xe75c7250))) (.fork (.fork (.fork (leaf 0xb215c29817) (leaf 0x14f8ee)) (leaf 0xced96242)) (.fork (leaf 0x1fa3d46e8bd) (leaf 0x10a60d264)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 31 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 43 7 (by decide))⟩,(inc h 4 3 (by decide))⟩,⟨(up h 111 [112, 107, 127] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(prev h 36 5 (by decide))⟩,(prev h 0 7 (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 54 1 (by decide))⟩,(inc h 8 6 (by decide))⟩,⟨(up h 126 [122, 110, 94] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1358ba)) (leaf 0x60040)) (.fork (.fork (leaf 0xea19431845) (leaf 0x154878)) (leaf 0x123816))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x13f8ce)) (leaf 0xb7d68236)) (.fork (leaf 0x19a32462885) (leaf 0xecdd2254)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x126645274)) (leaf 0x1021c420831)) (.fork (leaf 0x1422644b819) (leaf 0x12689c))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1546a128e)) (leaf 0xc458123c)) (.fork (leaf 0x1fa3b46686d) (leaf 0xfedf625e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(pinD h 28 1 (by decide))⟩,(filled h 31 (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 59 0 (by decide))⟩,(pinD h 10 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 38 1 (by decide))⟩,(inc h 2 2 (by decide))⟩,⟨(up h 98 [100, 102, 66] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 33 6 (by decide))⟩,(cycle h [24, 32, 56, 64] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 46 7 (by decide))⟩,(inc h 5 6 (by decide))⟩,⟨(up h 118 [126, 102, 54] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1388c0)) (leaf 0xb21240c809)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x2bd)) (leaf 0xd8daa352))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x145e84286)) (leaf 0xbdd742e6)) (.fork (leaf 0x1fa3846e8cd) (leaf 0xf5de4258)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x12de54278)) (leaf 0xb155b2b4)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1288a0))) (.fork (.fork (.fork (leaf 0xba1642a853) (leaf 0x1696cb29a)) (leaf 0x121892)) (.fork (leaf 0x1fe3f47d8bb) (leaf 0x107607262)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(pinD h 31 1 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(start h 6 (by decide))⟩,(prev h 11 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 42 6 (by decide))⟩,(prev h 3 7 (by decide))⟩,⟨(up h 110 [112, 102, 126] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 35 7 (by decide))⟩,(prev h 0 3 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 52 7 (by decide))⟩,(pinD h 8 1 (by decide))⟩,⟨(up h 125 [126, 127, 93] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x11862926c)) (leaf 0x2702e03c04005006)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x18c7112ae)) (leaf 0xd5da4346))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x13ee764ea)) (leaf 0x11c888)) (.fork (leaf 0x1c2344668c9) (leaf 0xf15db256)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x129e4c496)) (leaf 0x19a31446885)) (.fork (leaf 0x15a2ac5182b) (leaf 0x12781e))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x14b866)) (leaf 0x120810)) (.fork (leaf 0x1fe3e47b8b7) (leaf 0x1035ff260)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 29 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 62 7 (by decide))⟩,(prev h 10 6 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 40 6 (by decide))⟩,(pinD h 3 1 (by decide))⟩,⟨(up h 104 [102, 100, 112] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 34 6 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 50 0 (by decide))⟩,(pinD h 7 0 (by decide))⟩,⟨(up h 123 [124, 127, 91] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x12263d272)) (leaf 0x1a624c29813)) (.fork (leaf 0x1021e438841) (leaf 0xdbdb024a))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x14d69328a)) (leaf 0xc157b2f4)) (.fork (leaf 0x1d2394718a5) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x13165b4b4)) (leaf 0xb45612c0)) (.fork (leaf 0x1822f45683d) (leaf 0x129822))) (.fork (.fork (.fork (leaf 0xf61742d853) (leaf 0x151872)) (leaf 0xd0d9a244)) (.fork (leaf 0x4007f8fa1ec3785f07e) (leaf 0x10d613266)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(inc h 32 5 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 44 7 (by decide))⟩,(prev h 4 7 (by decide))⟩,⟨(up h 114 [113, 116, 82] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(prev h 36 7 (by decide))⟩,(prev h 1 2 (by decide))⟩,⟨(up h 94 [96, 86, 30] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 56 0 (by decide))⟩,(inc h 9 3 (by decide))⟩,⟨(low h 127 [128, 125, 123, 111, 95, 63] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x183605d81870419182e05c80bd041e18260c4820a8b8b08140f44557842a081c0c885570b8a170406581290261181e0f881370439181603182088c07017c10446018106046c03e458d8b1a12ba2ffc58d096117f62fe84e28b1b12ac2c684ac8bfb137c2c984e08b1f163c25e45fb8b1e12fa2fcc1db03ba02422fbc0cf042917be07d80f90ae5163e25c858f097517b62f680b3015602c412885ee8beb073c08f82168be3064c0cb45ef8bde17c22f9c1b50ae917c62f88067030608222f8c08302f603022f7c21d0406076c10581df017e04fc0f281e704ca085410e82030416077c0d681ab034e06942f781ff036a15d40b1816d0296006402545ef841607b42ba816302da052c00c804a8bdb05cc0b7820f0156082a2f5c1e303c2082c09a821c8bd306b40d581a90092006410a45e78a4614ca2c2c585092917962c284928bc7161424845838b060f522f0c58307a5177e2c183d08bbb160c1e745b38b660e5a2c4c5890711176e2c483868bb316241c245d78b120e0a2c0c58106d117562c083668ba716041b245d18b020d8a2d8c5b106b1173e2d883568b5b16b41a145cd8b5a0d022d4c5a9062d172e2d483148b7716ec17f45a38b460bc229ec53d05c516962d282d48b5f16bc162457d8afa0ad22bdc57b051d16862d0827e8b93168413e45c78a4a09aa2e2c2110191170e10880c68b8308640ee812e8b7f076c0ee80928b7b048c09385768b7300dc0494585891a161424745838796160c1e6453787c6023c1f245b18b5a0d1c2d885368b5b16a42d685b88b6316b42d8831e8b5316ec2d483008b5b16a42d683048b770bec17e80390412051c01d82068b730c6c196832f0ad20c522d4c5a90b460bca2d4c5a90a7a0b922d4c5a50b520b5a2d2c5af0b4a0b1a2d7c2c1058616ae2d58145041116ae0138143040d16ce2c485b3071516261bf8589070116ce2d985b10b5a0dec1b685b70b560cc418e831f061e0c0c02182fa8b5716042d985a50b5214f42d685a306f616dc1be83690b6a0d5c1a285ab058e0b5c2d782e505e60c122dbc36f06da091c19245b586de0db41a6824b069d16be2d285a90a7a168c1b7836d068a0d1c19c833b065a0c6c2d582c705ae0b94179830105f60bf402c8151041116ae19d833906de0db416082c300b6054c10445b38b0216cc1b5458186be16041b045b38b6616b42d8835b06ba0d341a785ab06060c7c29b83450672092419d45378a6e0cc22d5c34f069a0bec12182fc8b6316b42d883088b5b16b42d182f48b5b16b429e82e68b5b16a42d682d88b6716942d945a98b4a16a416445a58b4a15f415b45a58b4a15ec2d082a3054a0a7414f828f04fa09e4115827a8b6716cc2d485ad0b62168c29e834b0a6e0cc41a4833b06720b2416c82e705ea0c2418f8303060a0bec17e82f305ca0b5c16382c1058601740aa82088a6f16c42d2857d0b5216b429e85a30ad214dc2d3830705460c7415b833305920c6416c830305ce0bd22d8c5b10b460bda2d8c5b10a7a0ba22d8c5ad0b620b6a2d6c5a90b5a0b322d4c5a90afa0ae22d4c5a50b520aa22d2c57b0b4a0a422bdc28b0af60a322d3c5a7064916ce2d985a30a7a16c42d6857d0b520cd419b83250ad20c7429b830705ee0ba416d82cd05720a9c2d3c29d04620a7a29bc32505f6090417e4569864a0c3c12283108b6716cc2d685b10b4614f42be85a506420c8c18783110ad20ae416682db05d20bdc183830905f60bd417382d905920adc29b82910546011414e4537851614dc14645698b52169415382a9053e0a442b4828c8b6716cc2d1853d0b6216b42be85a90b4a1684185830d05f60bdc17482db05960b3416082b9054e0aa414e8293001a09e413e45ad8afa16b415d457d856215f415945b38b4616cc17c45a385da161c17745b38a7a16cc175453d85be15fc17045b38b6216cc16e45b18b6216b416782d105820aec158853d056516ce2d985b105a516ce2d985a3057d16ce2d985a7055d16ce2d985ab053516ce2d985af051116ce298852f04ed16c62d185ad0579168e2d385a30559169e2d585a7053116ae2d785ab050d16be297852d04e916b62d185a90555168e2d385a3052d169e2d585a7050916ae296852b04e516a62d185a50529168e2d385a30505169e295852904e116962d185a10501168e294852704dd1686293852504d9167e280821909fd165e2cb84428b3b165c220459b8b2e10fa2ccc43d0b2f084421d45958012097400545938012096c005459180120964005458f800a095c003458d800a0954003458b800a094c0034589801209340054587800a08fc0034585800208f40014583800208ec0014581800208e4001457f800208dc001457d800208cc001457b800208b400145798436084c11345778432084411245758426086c11145738422086411045718396002a2b7c1bf001515b60de800a8ad7001c0d180048ad305040014567822600222b2c1110011158e08780088ac30024086800a8abf0404002455d81fe00122adc0fd0009156607b80048aaf03d4002455581e600122a9c0f10009154607780048a9f001407680068a9b001407580068a97001407480068a93001407380068a8f0384000454580ca00022a1c0330009150601880048a7f00b4000453d8042000229dc01f000114e600e80008a6f00440004535801e) (q (ReplayFast.packedGroup 6 0x17a432585c500aa071c31382148a7b061429e454980de15222f7c0190bde01222bfc0e5002e15fa29ec20f0106143c2f385190412019c3278139043a167c312853d04160fec0ef826102ee00dc1e085e903d207943108601074e083c104806706da18cc1a785a90bb616242d9816f07e200dc301864b0a72151404185e90966193c09c821d0cba13c427d84d1085e0c94106840f015a16c429b80990a9a026c02a85fd012602541d886270ba601cc036806f00e2160c10a84630ac617641c685bd0c2a11141c983910bae17ac31b85a707460e841d483ad07560ecc1dc83b50bba17842ef83e707da0fa41f983f707ea190431c863b0c12173c31a85990b3a166c224844f089a11742e6845f08da11a423d85850c9206bc29a46498412019c01b86030106085c24186490bca04ac06a849708e2163232ec4c90372132a29ac06f040e16ac0cf818f0c8a036c06b8023025a087c09081250b011926104821700ce00dc3018023004a192c29c8545015a02642a68055043e024c31385630c91180600986010a6a013a313c5ef0c3914f62d1820e8b4b019c0c282088b4702ac0bb820c8c9b083c328824f0c9915ee2da821c8c1b057430645d78bfa174c2ec83910bad192610b80e3025a151c32445d188ba11a423d85e50936171c31484d30c6212642f1847508ee11cc238846701a2116c2b98459019a115a2ebc39b0bae0e642e88169062215ea306c15b0af118fe0c786448aef049409085768c7b0134117804e8ad317cc0dd4633853a006c14f45bd89ee16f427a45f3836e17ca2d8c33b00ae0ce2311c1df0c451726325809f0125163623a858c8b6f11ac234847908ea17942c6c5e3093612642e3863109a618a22ffc019022e01ea2ddc217035e068432245d7871e0e722e8c5d10bad15ee2bd85ba8b5315ec2d445fd8af617f22c7c10b021117ee08580408c5f04a404045a1825201da316c129005516b609480ca8b5316a42d645fd8b520cfa2ddc5bb06791896312851a8bd713e42f546298c5213ca2e3c5c7099d161623f85848c3711fc30d462b88fa186a2e6c46108dd165e2cb84548b4f169c22946378c6e173230ac3ef07f1160e1de85828bab0efc2c145b38b660eba2d6c5ad0ba916ee2dd83268b3f147428f46318c6213322ddc5bb062516a62dd85a88c4b144431245eb89fa17aa314c4d50c51171e24e85c68b0b122c2c2461b891216122f2c4870bc9178e24285e28b2f10e42cb45a7886e165a2cec4350b39166e219859a8b3310c42cc45cd882e17322e7c4150b9d18d620986348c1310443044637880618da31cc4010c7118ee1ff863a8c830ff432045838792160a2f0c3c70bc1177e1e285de8bbb0f0c2ee45db86ea176a2ecc3730bb1175e1b885d68bab0d542ea45d386a6174a2e8c3510ba116a62d485a68af715ec30d45e78a42179a2f5c5eb0b3e1852314c6290c5617f426b862c8b8f171c2d046318c6218ba2e3c5c70bf518c6318858e8b8f171c25b46318c6212d22e3c5c70bfd18c6318858c8b8f12842e34631893e18c22e6c5cd0b6d173e2e785c88c6b18d42d846098c1218ca2c1c5830ad117862f0863c8bbf177c31f45dd8bba18322ddc5bb0b46169429e46078c0e189a2d7c0b10b5d155e2d580288ac7158c2ab465b81ba085a32cc1fd0439195e0b5820a8cab066410b4653814208322bfc57f005d1946062820e8c9f0304107464d8186083a325c0610411192606f82168c8f02240b2820a8c8b065c10b4643815602d410681ef043915ee2bd82a08c1b18341ed4641880a101a304c609083518ce31984268c7f18341ee463d8c1a0f7a31dc405081118e6202840a8c6f101420646358c1210722e7c609083d173630484208b6318cc21445c98c6610aa318c631094d171e31884a88c5f18bc26245a18c5e131a316c62d09b918ae31584e88c5318a427745698c1a0f822dbc6330859189631285168c2b185428345eb8bd614322c4c589072916ce2d983a48b9705840af85788b0301b403885768afb06ac0b881e48b5f02ac059821d0416077c0ff45b5816e063410545a78b4e0ca22d9c5b30b1316242da85a90b76168c29e85a50b5e15f42bd82a1053a16041bb836d0b96011c18745b58b6a16b42c083770b6e0ca22dac58106f217541bb85b506a9169e2d385690b960caa2d3c5a70af60a842be85af0b4a14f42d185bb0ad20c4a2bdc57b0b42171c13482670b9209e4114827a8b0316042d885cd06760ce42e7834d04920d3a306c3d7010a0f62304c609041a05e420c46098c121062319c633041a183410784250166108a319c633043a10940c584228c1b109430684228c67109430584228c63128c2c584a48c5f18bc10b81af098518be317820909860414260462f898606cc260462d89b2164426d462b89ce1884272462989d6165427646258a261454312862783e60832312c5150c0e144a30ac50303ba14122f5c5090bd6142a2a4c01500f51536104854f0a9a152405386148c4705b4105461d806e1872310c1190392085230fc2170336098c0cc461d8032012230cc0b1015602cc10e820b03be186230dc57d0b5d1866100821c8c2f11140ca84468c2b08243078573006a0182304c0a502fe083a308c6110c11184e106860f0ae602340504611842e097c0ce46098336085a306c60d0c11183e02880550ae5) (ReplayFast.packedGroup 5 0x170c08385f70a9e159c01f816900e915ae3108549040e087410581df041a197410480370a1e14642f3859f0c4a06c42b5855503a2071c0ea8659042a17cc30e80f90b16183c30285ab046a17c410b4555881e0fec1f8820d0a6e0e9c1b68633069e16a42ed8589041216c42fe85d30bb20e4c1d183ad0b660f042ea86150c6e13c42a4820709a2082c01b85e9096606c419284fb0aaa022c04c8097011a152c30283b10b5608d41dc82170902178430b819307da169c32285bb07ee067c24b8639042a11942e780190c4e17fc2ce807d0ab601cc038844f0c1a11c41c685bd0b9a0e6431585d70bd60e7c1d483ab07660edc2ee85df07ce0fac1f983f50c8218ec30486350b32166c226844908be11742db455589f6103c1fd83f1041a14dc1d3836d0c660d3c2d485db0b1208242d885fd0ba617641c983a3075a16cc1e085d50c2a18dc2688549041600dc1928093012a15542b2807300da16f42e0838d0bd604c409985d7072218b42d0862f0b1e0ea41d083ab07760edc2f085df07da0fa41fb83f50c7218ec2e786350b3a166c2cb84510abe040c11a86050afe026c0288053043e0ec42f780e30aee0ecc2318563092e04b42ee85cd088a036408e80d307ce112c241858108e20fcc22f862b0c8211ac30485d10b3211222afc20b0362041c2af86050ca614ec2ab853f00fa183403a85930ac2172c03f456b841a0f043108549040e082c1d38209006e06c42b5854b0b0e071c0e082150af2059c32b454b841200dc04c808f0c0a195c2d58235042a18fe10b819f0c7d161e27d8587081e0fec1f8820d0a6e0db4319834f0b52176c2c482090b6217f42e985d907260e8c1d685b30baa185431b84f109a2082c01b85e909660c9404980950aaa1594039806d0b7a17041c685eb0266175c1c885fb0b1e0ea41d083ab07760edc2f085df07da0fa41fb83f50c7218ec2e786350b3a166c2cb84510a96040c11a85ef0c0a15fc23185630136014c2e684450762087c22583b301c6117c2ee849708d60f9c1f986410c121664224845d08d211ec2c28577025a036408e84830ba216022a5c5870416082401b81b1042e041c2a5855f0c0a194c29d8535042a18f40a5803e8beb020c31080ad015e17b4104803700ce17d40e981cd042e040c11a86050afe02640288053043e024c2f780e30ac604b42a3865a8b4b06c413081f88a7b061429e820f0412019c326453d841e14f40338185041114f629e81850b49195e1058019022e18f403e860d0cae052c0a685748b4b082401b85bf0c9602640bb820c8a7b083c041853d0b4a168c0c2864f0416082409c821d03be05dc10680370a9a))) (q (q (ReplayFast.packedGroup 4 0x14f629e820f00ce020c107813f0c9d17a630282350c9514f6107853d00ce0614104453d841e14f404186508a7b083c29e80b102ee083229ec1850a7a17a41048037041e17e403782070b7e07640eb8067043a16d40d880830c3207d432181ef03da07ac105820d03be152a30cc20f010601bc1038209006e019c10e85b5036209840bb820d015618642d7809903f606d4302854b0b5608d42ca8571042e1604308861f0caa04540d08215032a00642fb856700f917a61048037041e019c10e853d0bd2169432181ef03da07ac10581df03ca07a41d3820f0412019c1b68633069e16a42ed8589041a16c42fe85d30bb20e4c1d183ad0c4217b41f88537015a02bc20783fb041616cc01b85e90966087432e850f0a32179c2cf86250b6a14f42178325010618042a484d10bea13c41e085d50c2a18dc2b58591038615bc0e2856d09f60e3410a8465088e175c1c880190c3a17fc07c863d0b4e0ea41d0807d0aa201b430783ab0b7a18141dd83b70bd616ac11a85e10bbe16ec24083ed07d2125c1fb83f50c7218ec2e786350b3a166c227844b0b9a117c235861b0b5a170404980970762184c1d9855b0bba11c41f3847907e61794320849b0c12171c2cc86290892134c22e863108d2126423a85e28b5b082c0d88131026616b42d085fb0b1e) (ReplayFast.packedGroup 3 0xdc32845b982ee076c0ee85b90419188e01b86470c4605dc0c28261030205f429e820c8c4704f430546478276080c10e460b82fa083a328c6510126182c32386228b73029c2dc453d841e02a429e80670c0e17240d8855d0ae607742df857b013e18f410385e90c0a08542d5863e8b93083c03380a90b92192c04f8055013a025432880790092154c2ac45b9810e16e231ec0370c7a150c3134559809e15642a045f980d208240ab806b041d15ce13081f88bd317a410445598092156402746238c46082a2a0c5410ae515ee037857a8c8f023c323820c8afb077c2be457b807a0242305c60b0af514f629e81850411)) (q (ReplayFast.packedGroup 2 0x29c305817d0c9d182e305813f0c46182c2dc85a30416191c09c857d0439168e3058177041a028c2d1817d00ce19322dcc60b0b7204e410e45b98c4606ac30581db0152077431185b9041605c412785690bf2056401b814f0ca115a6305824f0c46082c0b881db015207640ee864702fa07dc2b4814900ce) (ReplayFast.packedGroup 1 0x30a082431181750c16019c107460b841e02a430580830c9d188e106862302fa083a311c08300ce))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200000200000000200021000000000000020001000000000120120002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200000200000000200021000000000000020001000000000120120002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2200000200000000200021000000000000020001000000000120120002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 41, 44, 53, 56, 96, 113, 168, 173, 189, 225, 249, 253] 0x2200000200000000200021000000000000020001000000000120120002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

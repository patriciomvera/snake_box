import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xeddd4254)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb255d2b8)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11fe38270)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xba1540e815)) (.fork (leaf 0xfe1dc2b837) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1328b4)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xd1d9c336)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13ae6e4da)) (leaf 0x1ee39c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x5)) (.fork (leaf 0x1e61cc31833) (leaf 0x14c868))) (.fork (.fork (leaf 0xca15424845) (leaf 0xfc5f13e0)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xc357f23c)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12f65727a)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2444688b) (leaf 0x2b9))) (.fork (.fork (leaf 0x104151) (leaf 0x13583a)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xdfdb824c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x145e84506)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 17 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 0 5 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 13 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3ec798db)) (.fork (leaf 0xfa1b42682d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xf55e3258)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xba56d236)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13b846)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x7a0ec1a833)) (.fork (leaf 0x18622c41803) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10d613424)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xd95ab248)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xd619431823) (leaf 0x140e7a284)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2402803004003004)) (.fork (leaf 0x1ea1d439835) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1025fd260)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xca58d240)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13f84e)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1da394668c5)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x117e2826c)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe65c5388)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x14be9051e)) (leaf 0x1e634c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 2 7 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 15 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 44 4 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23dc738d7)) (.fork (leaf 0xda1ac3282d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf15db256)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xb6565234)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x13a844)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xea1941a825)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1538f6))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x10ae0e264)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xd5da4246)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x13de74282)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x5d03a)) (.fork (leaf 0xf21d439865) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x103145) (leaf 0xff5f725e)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xc6d8623e)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x13365f27c)) (leaf 0x1d239452865)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be33c4f88f)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xb615429813) (leaf 0x114e22442)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe35bf24e)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x148e8a288)) (leaf 0x1f63dc798d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 1 6 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 6 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 37 4 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 43 5 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0xde19c2782f) (leaf 0x14b866))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf95eb25a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xbf57723a)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13c8c8)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xea1942a845)) (.fork (leaf 0x19226444809) (leaf 0x15787e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x110619268)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xdc5b1360)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x142e7e4fa)) (leaf 0x1e23b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x12222408809)) (.fork (leaf 0x1ea1d432835) (leaf 0x150870))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x131832)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xce595242)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13866927e)) (leaf 0x1d239c63867)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3cc6b8d3)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11be3026e)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xe9dcc252)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1468dc)) (leaf 0x1f23d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 4 3 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 8 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xe21b43584d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x12b826)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb4561234)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x121e3c272)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xba16c0e81b)) (.fork (leaf 0x1021e42c839) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x109e0c264)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x123896)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13be704de)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x4f01e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12f8ae)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xc4d82302)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x13165b27a)) (leaf 0x1e639471863)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023e440879)) (.fork (leaf 0x19a2b44680d) (leaf 0x63e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x113e2043e)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12781e)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1448d8)) (leaf 0x2023c4778d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(finish h)⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0xde1ac3382f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf75e725a)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xbd5732e4)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12964b276)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1722d41c835)) (.fork (leaf 0x13224444809) (leaf 0x15687c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10e615428)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xdb5af24a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x141e7c4f6)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x11620c05803)) (.fork (leaf 0xfa1d432835) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1035ff260)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x121812)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13766727e)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c668cb)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1378be)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xe7dc838e)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14ce92522)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12c8a8)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb8569236)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x125643484)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x20220438841) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10c611266)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x124898)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13f677282)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x7506a)) (.fork (leaf 0xea1cc32855) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1005f93f0)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xc8589310)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x13466127c)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x17a2ec568ab)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1368bc)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x128820)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x149e8c288)) (leaf 0x1f63cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 2 3 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023fc70881)) (.fork (leaf 0x1e61d439863) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xfb5ef25c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc157b2f4)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12d653278)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xb215c2a853)) (.fork (leaf 0x15623c45883) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x11161b268)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12689c)) (leaf 0x1762cc49833)) (.fork (.fork (leaf 0xd219431845) (leaf 0x144e82502)) (leaf 0x1da3946686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x7a0b40e80d)) (.fork (leaf 0xfe1dc39837) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x105e04406)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x122894)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x139e6c280)) (leaf 0x1ee3bc738a7)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc738e3)) (leaf 0x3282d04e09812a24842014)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11de34270)) (leaf 0x1ba36c6985b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12a824)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x150e9a28c)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 4 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 35 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [93, 73, 25] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xee5d53a8)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb355f2bc)) (leaf 0x110197)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1398c2)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xee15c1b817)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x10960b264)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd2d9e33a)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13b66f4dc)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xfcdf23e2)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xc3d802fe)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13065927a)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xde1ac33863)) (.fork (leaf 0x19a2b44688b) (leaf 0x2bd))) (.fork (.fork (leaf 0xae15429843) (leaf 0x11361f26a)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe05b9370)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x146685508)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 17 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 10 1 1 (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 39 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0xe21bc3582f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12d82a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xbc5712e0)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x128649276)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x18624c41803) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10de14426)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x12581a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe619431843) (leaf 0x14167b4f4)) (leaf 0x1e23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xf21d42a835) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x102dfe260)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xcb58f240)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x136e6627e)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de39c678c7)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x118e2a26c)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe75c738c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x14c691520)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 15 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 44 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xfa1b43584d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf25dd256)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11b806)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x124e42274)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x620bc1682b)) (.fork (leaf 0x2022043f841) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x133836)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd65a5348)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x13e675282)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x6a054)) (.fork (leaf 0xfa1d439865) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xce12423843) (leaf 0xffdf825e)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xc758730c)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x133e6027c)) (leaf 0x1ea394628a5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da394568a5)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xe615429843) (leaf 0x115623444)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe3dc037e)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x14968b288)) (leaf 0x1ee3cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 6 5 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 37 5 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [123, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023fc7e881)) (.fork (leaf 0x1021c434851) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12e8ac)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc05792f0)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12c651278)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xda1ac2684b)) (.fork (leaf 0x11e23445883) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc214426811) (leaf 0x110e1a268)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xdd5b324a)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x144681286)) (leaf 0x1fa3b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x15222414809)) (.fork (leaf 0xf21dc39837) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x105603262)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xcf597242)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x140850)) (leaf 0x1de39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c728e3)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x138840)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xeadce252)) (leaf 0x17a2ec5683d)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x14fe9828c)) (leaf 0x1fa3d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 4 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23dc798e7)) (.fork (leaf 0xfa1b435865) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xf05d9256)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xb5563234)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x122e3e272)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xda19416825)) (.fork (leaf 0x102a03) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10a60d264)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xd4da2246)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1418d2)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x5702e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xfedf625e)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x11f88e)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x13e8cc)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023fc4087f)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0xb615429843) (leaf 0x114621440)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe2dbe24e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xda19422825) (leaf 0x148689288)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 43 4 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x110a1f)) (.fork (leaf 0xde1ac2782f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xf85e925a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x11d80a)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12a64d276)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xba15426845)) (.fork (leaf 0x19224444809) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1348b8)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xdbdb035e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x14267d4f8)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x14620c11803)) (.fork (leaf 0xea1942a835) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x103e00260)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xcd593242)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x137e6827e)) (leaf 0x1ee3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba36c6a8d3)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11ae2e26e)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1298a2)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x14d693524)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023e47b8d9)) (.fork (leaf 0xfa1b43282d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf45e1258)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xb956b236)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x126645274)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1622b41882d)) (.fork (leaf 0x12622c41803) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10ce12422)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xd85a9248)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x142854)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea1d439865) (leaf 0x14e86c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1308b0)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x120890)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x134e6227c)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f63cc5d8b3)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11762726c)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xe5dc4250)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1458da)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 29 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2023f460881)) (.fork (leaf 0x1e61dc39863) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfbdf025c)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x11e88c)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13d84a)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xee1cc2b853)) (.fork (leaf 0x1962ac45883) (leaf 0x2b5))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x111e1c268)) (leaf 0x1ba35469855))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xdf5b724c)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xea19431845) (leaf 0x145683504)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xde13c1780f)) (.fork (leaf 0xee1cc33837) (leaf 0x1518f2))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd159b244)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x13a66d4d8)) (leaf 0x1de39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xb155b2b4)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11ee36270)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xecdd2254)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1478de)) (leaf 0x1ea3cc72875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 0 3 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xee5d5254)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb2d5e2ba)) (leaf 0x32c3585b09812e24843016)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x139842)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xea1541a815)) (.fork (leaf 0xee19c2b837) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x108e0a264)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd259d338)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13b66f280)) (leaf 0x1ee39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x85)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xca15426845) (leaf 0xfcdf225c)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xc357f2fc)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12fe5827a)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xea1cc32863)) (.fork (leaf 0x19a2444688b) (leaf 0x2bb))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1358ba)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xe05b924c)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x146685286)) (leaf 0x1fe3bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 0 6 (by decide))⟩,(low h 75 [76, 73, 67, 91, 107, 11] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 39 6 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1da1b42682d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x10210418821) (leaf 0xf5de4258)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xbbd702de)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13b8c6)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0xea1cc1a833)) (.fork (leaf 0x14624c41803) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x10de14266)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xd9dac248)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x14167b284)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x640a813024043084)) (.fork (leaf 0xf21d432855) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1025fd3f8)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xcad8e240)) (leaf 0x1ca29451825)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13666527e)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3946a8c5)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11862926c)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe6dc638a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x14c69128a)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [81, 114, 18] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 38 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 44 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da1b435865) (leaf 0x149862))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf1ddc256)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xb6d66234)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x13a8c4)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x7e0dc17827)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x10ae0e41a)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd5da4346)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13de744e6)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x6604c)) (.fork (leaf 0xf21d439835) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xae12423843) (leaf 0xff5f73ec)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc758723e)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x13365f4bc)) (leaf 0x1ea3b4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x17e2ec4f89b)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11562326a)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xe3dc024e)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0xea19422825) (leaf 0x148e8a512)) (leaf 0x1f63dc79873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 1 7 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 6 5 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 37 4 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1021c437831) (leaf 0x160eba296))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x12e82c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbfd782ee)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12be50278)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xbe15c27847)) (.fork (leaf 0x1922a444809) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x110619430)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xdcdb2362)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1438d6)) (leaf 0x1fa3b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1322240c809)) (.fork (leaf 0xf21dc39857) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xced96242)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1386694d0)) (leaf 0x1d239c53867)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63cc6d8d3)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x11c63126e)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xea5cd252)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x14f69728c)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 4 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xe21b43582d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x12b8a6)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb4d62234)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12263d272)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x7a0d416825)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x109e0c416)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xd45a1246)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x141852)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x5602c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xfe5f525e)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x11f80e)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x13e84c)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023f44087d)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11462126a)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe25bd24e)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x147e88288)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 32 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 43 3 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0xfe1bc3582f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf7de825a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xbdd742e6)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x129e4c276)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x20230440841)) (.fork (leaf 0x15224444809) (leaf 0x1568fc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x134838)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xdbdb024a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x14267d284)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x12620c09803)) (.fork (leaf 0xfa1d42a835) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1035ff3fc)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x121892)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1376674cc)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c678cb)) (leaf 0x16625449883)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11a62d26e)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x129822)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x14d69328a)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1da1b43584d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf3de0258)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xb8d6a236)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x125e44274)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xde1ac1782b)) (.fork (leaf 0x20220430841) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10ce12266)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xd7da8248)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13f6774ec)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x79072)) (.fork (leaf 0xea1cc32835) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x130830)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x120810)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1346614c0)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3cc5a8b3)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x116e2626c)) (leaf 0x1ae34c4b857))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1288a0)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x149e8c516)) (leaf 0x1f63cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 2 4 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2023fc60881)) (.fork (leaf 0x1e61d439833) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xca13422843) (leaf 0xfb5ef3dc)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x11e80c)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12de54278)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xbe16c2b853)) (.fork (leaf 0x19623c45883) (leaf 0x2b3))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11161b434)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdedb624c)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x145683286)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xba1340e80d)) (.fork (leaf 0xee1cc33857) (leaf 0x151872))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x106605262)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd0d9a244)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13a66d280)) (leaf 0x1ee3bc73867)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xb0d5a2b2)) (leaf 0x10f195)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11e635270)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12a8a4)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x14785e)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 35 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 9 1 1 (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x148860))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xeedd63aa)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x11a804)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x12163b272)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1021e43a839) (leaf 0x152874))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x10960b414)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x123816)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13be70280)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x87)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x12f82e)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xc4581300)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x130e5a27a)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023c440871)) (.fork (leaf 0x19a2b44888d) (leaf 0x2bf))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x113e2026a)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe0dba24c)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x144858)) (leaf 0x2023c4778e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 39 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0xde1ac3384f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12d8aa)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xbcd722e2)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x128e4a276)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xee1cc1b833)) (.fork (leaf 0x18628c41803) (leaf 0x185703604))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10e615266)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x12589a)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xe619431823) (leaf 0x141e7c284)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xfa1d432855) (leaf 0x14f86e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x102dfe3fa)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xcbd9031e)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x136e664ca)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c6b8c7)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13783e)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xe7dc8250)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x14ce9228a)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 7 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xfa1b43582d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x12c828)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xb7d68236)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x125643274)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xda1ac1682b)) (.fork (leaf 0x2022043c841) (leaf 0x154878))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1338b6)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x124818)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13ee76282)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x72064)) (.fork (leaf 0xfa1d439835) (leaf 0x168eca592))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xffdf83ee)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xc7d8830e)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x133e604be)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3945a8a5)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xe615429813) (leaf 0x13683c)) (leaf 0x1b235c69857))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xe45c124e)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x14968b514)) (leaf 0x1f63cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 2 2 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 6 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 43 6 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023fc78881)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xca12422843) (leaf 0xfadee25c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc0d7a2f2)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12ce52278)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233c2884f)) (.fork (leaf 0x13623445883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x110e1a432)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdd5b3364)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x101163) (leaf 0x144e82286)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19222424809)) (.fork (leaf 0xfe1dc39857) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd613425843) (leaf 0x105e04262)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x122814)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1408d0)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc728e3)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1388c0)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xeb5cf252)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x15069928c)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 4 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(bitC h 48 0 0 (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23dc798d7)) (.fork (leaf 0xda1ac3284d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf0dda256)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xb5d64234)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12363f272)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x15a29416825)) (.fork (leaf 0x104a07) (leaf 0x153876))) (.fork (.fork (leaf 0xda14426845) (leaf 0x10a60d418)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd55a3246)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13d673282)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x5b036)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x102145) (leaf 0xfedf63ea)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xc658523e)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x132e5e27c)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3345688d)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x114e2226a)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe2dbe37a)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x148689510)) (leaf 0x1ea3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 40 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 43 4 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de1bc3582f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xf8dea25a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x11d88a)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x13c848)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xda19426845)) (.fork (leaf 0x15226444809) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc214426849) (leaf 0x10fe18268)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xdc5b124a)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x142e7e284)) (leaf 0x1e23b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x18620c21803)) (.fork (leaf 0x1ea1d432855) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x103e003fe)) (leaf 0x1de344678cb))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xcdd94242)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x137e684ce)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc6a8d3)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11b62f26e)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe95cb252)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x14685c)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 8 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xda1942682d) (leaf 0x14a864))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf4de2258)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xb9d6c236)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x126e46274)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x720dc1a833)) (.fork (leaf 0x14622c41803) (leaf 0x15587a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10d613266)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xd8daa248)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1428d4)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x610a212422843084)) (.fork (leaf 0xea1cc2a835) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x101dfc260)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc9d8c240)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x134e624c2)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba354668c5)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11762744c)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xe65c5250)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x14be9028a)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023e478881)) (.fork (leaf 0x1e61cc31853) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfbdf03de)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xc2d7e23c)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13d8ca)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x20238440861)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x2b7))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x111e1c436)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xdf5b736c)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x145e84286)) (leaf 0x1da3345686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x7a0d40e815)) (.fork (leaf 0xee1cc2b837) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x107607262)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd1d9c244)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13ae6e280)) (leaf 0x1ee39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xb1d5c2b6)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11f637270)) (leaf 0x1be36c6985b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xed5d3254)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x152e9e28e)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 5 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 39 5 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 0 4 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 17 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x216c3f9880d1d1d3a562e28e938b863a2a748c67511ca19e2747c85b0fd623cc3f34e8d8e961d346e84e8b8d0a19fc6ea4e89902e216a743c853098e1a143344e858732113a73ec6e11cf93a0e389870d10cd3a061bb835f1cff0b9c1748dce9cfb1b946ea4e7b84ee373a73cc39d0766215c4058e729cef22a42e04e7588fe110a739c6130f2a1d6a738c6970d363742737c4431cdb0b8c1708dce9cd70e8c3a488569cd30b441668dce9ccf016c0534e2984f238a2732c2d705aa373a731c2a70556374a730ccb91991386670c8b0e9cbf38645864e5d9c322c2a72dce191611396670c8b069c2338445114e579c22288272ace11143d394e7088a1c9ca3384450d4dff9bfe2852727cdff142539366ff8a109c9737fc5074e499bfe2832701ce0313ed391e70189f49c8b380c4f94e439c0627c2720ce0313dd38fe70089a09c7b38044cf4e3b9c02267271cce01133538de706897e9c0f381c4b74e359c0e25b2704ce0912c137f6704895e9c2725447098dfd128538ce709893e9c63211c2814e2f908613e2716c2470c36215a715c8170c4e1e12714c36f06bd389e01e80a69c4b0b746e74e238a8e15244334e2190ae18443ca875c9c3f18443ca86329c3b376427a86a309dd386e5908629164538665818ddd1609385e0a7884c9bf3016c02a4df390a60a5c676829e9beb01c44274e0393d6376c4f64dff9412282c6fdc84d01e2213a6fbc9f9111e27ea702ca25144e382e08b884c9c23285c6f18a189c2b38544e489d69c2b38547088e011346383c4ca8e0b130a381c4ba8e051bee37ec6ff8e031bea37cc6638cc5120937ce6f989129beb37d44904e039c0624aa6ffcdff127137ee6fd89489bef37dc4ac4e059c0a259a708ce011c1e38347038e09136a26dc4d389a11322264c4c4898112de25847088dfd1bf225044a1893d126235ac4974e1192a238444a64e159372271a709ce13125a375c4974e139bf224c2708c533109138064cb8de11331383e7068e0b130538367068e0f1c0237f46fc895312aa25344a08943127a24c46b4892e9c1f38244b14e0d9c0e25c2705ce0b1c1238144b24e0b9c0e25ca704c95b1bbe2572703c9691bb225aa702cdf71c02255a6fbcdfb1bee251a6fdcdff1bf624da6ffce031bfe24a2701ce031c0a331466189029c0b37cc4884e039bea247a700cdf71bfa25126fbcdfb1bee24d26fdcdff1bf6249a6ffcdff1c02330c66089009c0337cc4874dff9bea24726fecdf71bf224ca6fbcdfb1bee24926fdcdfb1bfa330465f88fe9bfb37cc4864dfb9bea246a6fccdf7124637e46fd8cbd197623ea6fdcdf3121137e66fa89169bef37dc6fc8cbf197a23f26fccdf3121537de48c8df5908a24526f9c841120d37c600488cd001537be00488cb001537b600488c9001537ae00488c7001537a600488bf0015379e00488ab001537960028877000d378e0028875000d37860028873000d377e0028871000d3776000886f0005376e000886d00053766000886b0005375e000886900053756423884310c5374e422884110c13746421884710bd373e420884510b93736005883f0011372e005883d00113726005883b0011371e00588390011371600588370011370e005883500113706418800a9b7f20740054dbd8f92002a6ddc7c7001536e639c800a9b6f18c40034db58c5e001a6d9c62d000d36c631580069b5f180c0014dad8c02000a6d5c575000d36a62b980069b4f15c40034da58ade001a6d1c555000536862a980029b3f15440014d9d8a2e001a6cdc515000d366628980069b2f14440034d958a1e001a6c9c50d000d364628580069b1f14240034d8d8a0e001a6c5c4ed0005362627580029b0f13a40014d8589ca001a6c1c4e3000d360627080069aff137c0034d7d89ba001a6bdc4db000d35e626c80069aef135c0034d7589aa001a6b9c4d3000d35c625e80029adf12ec0014d6d8972000a6b5c4b7000535a625a80029acf001c25980049acb001c25880049ac7001c25780049ac3001c25680049abf001c25580049abb001c25480049ab7000c25380009ab3000c25280009aaf000c25180009aab000c25080009aa7000c24f80009aa3000c24e80009a9f002424d800a9a9b002424c800a9a97002424b800a9a93002424a800a9a8f12240044d45890e00226a1c4350011350621980089a7f0e540044d3d84de001269dc26d000934e613580049a6f09a40024d3584ce0012699c265000934c613180049a5f09840024d2d845e0002695c22d000134a611580009a4f08a40004d25844e0002691c2230011348611080089a3f03fc0024d1d81fa001268dc0fb0009346607c80049a2f03dc0024d1581ea0012689c0f30009344606680009a1f032c0004d0d81920002685c0c70001342606280009a0f030c0004d0581060012681c0810009340603f800499ff01f40024cfd80f6001267dc079000933e603b800499ef01d40024cf580e60012679c053000133c6028800499df013c0024ced809a0012675c04b000933a6024800499cf011c0024ce5804e0002671c025000133860028023000d337e0028021000d3376002801f000d336e002801d000d3366002801b000d335e0028019000d335600080170005334e00080150005334600080130005333e000801100053336000800f0005332e000800d0005) (ReplayFast.packedGroup 6 0xa5c69a82989fff37547fecde51ba53fee5748e0115cd3fe655d8a97153d3fde5ba868716ed3fd637788669fe701bc4274ff186ba22241b34fef8536214a7f6c5ed0bbd3fae429829f10f60a6a713c377011a389a7f4c4d110913f9e42c83ad1fcb10a47ed4fe390aa0b0c1b782fe9f4f3a2c7d38dd49fc3055c4264fdf8fee1fcc4334fdd85860d8a7edc403116a0fea7ecc857048611b41ec4fd78dc61b7c4334fd58fd21a6442a4fd3909e074c0e74fd1885a04242034e13898a1992700ce010bfa2122700c851043a213a707c851040e3c72779cef310b538360868f1c9c2b3abc7a24e3d90963abc10681329c7f157c2b1884b041a00b40994e0390a635ec6c186629bff375c25f4eaf81c23abc4254e118d461a7c6e84df786620cb44324fcd9f9a37dc7088dff1c8e281c7018e3f1c7a38547068e0f1c02279c4f489b91c2626944ec809712ed384e4bf89931c26269c4ed89890a5a2122709c9a1131e267c4d989c31392274a71ece3d135e26e44e04e3f937238fc4e189d51c2a27a26fbcfbd14613f365228a431f9a28cc6fb8a349f9b391c5018e4f1cae38267de8a2e9c8f391c7048e0713aa3f3471f89c49c13279470389c913a1381e7e689b913813f3e71d89aa9f9b38ec71e89b09c7738ec7e68fcf1c0e38247e58e129f9f38144be4fcd9f6e26327e5c849129613444a64fc995ea379c57b4fc7965e37945984fc5967a3f1459e827d167d3f16429863b167d3f064248bfb0e6e2ff27e1cfc31f82215c62f87b918b93f0e4298fc31f82215c62e87bb18bd3f0e4258c5d0846317a7e0cc5d1e86317a76cced919123dd46434ed990ae3b646448f7f190d3b6676c885a9c6f32a46f78caa9f7f32c46f88cb29c7f38f44d98e3f1f6e383c4c84e3d9c7a3efc7028e369f7f3edc4c74e0592ee019c4bc4fbd944a3ef45128e0510a215ec5134fbd9096289c08888589f77071c4274fb9955607bc5564fb7930e37d44c44fb596de2e0c5c28b7516ee2da445b8b609f67017402a4fb190aa0b1411c82fe9a2721340a78d1302a53ebe6ea8fad9bc2374a7d5c259050608c27d4c85b0d423dca7d3c60f0cd93e9638e871b10cd3e8e6ee82751f453e7e3448f9e9f4708ec1184fa198820fac6214f9f8d1a37526d8c8571b6e36c43ad4f9d9bf637d40e34f9b85763e6634388529f2f21547c888ef0da13e5642b875d11c61d7a7c9cf8f0b8a3b127c8c6c910a93e3e2e385cb1d153e3615e82b31ba53e2e42781cf038e01b46e981e103ba219268ac84f1a2a3e260368dd29f0f2f1c5e48f0b0dea21527c2c85b0fc623bc3f54e2585b238927c1c1d1109d3e066828cff03693dfe22e8f7d9eea215a7bdc44910b53de61908d33064d3dde2cb884a9c17382c2bd88509eeb1ff4230885a9ee305f40bf8dce9a7b214c14f8df310ae0f741ec8d3d1ee13dce3fc873d0fd93dc668c8dd29a6334c46e94f6f881210544324f6d910606e27b5c84b0212212c06c815b02713da60ea80d903753d9e0bf80549ecb07540be80d103753d8e42b8411073e0f627b0c3b1075e373a7afc40b082e21927aec8550c2a1c4435087f91ead3d6e42a86cf11c61b426c7c8490a72363c29a4f599cc60a627abc6cb10a93d5622c839d089d3d4e3ac88569ea307540e74d15838e073468a8f4f83ae374a7a6c5f507023d2e03280a69e9331043cc8c429e8f1bc437b8dd49e8b06d443f81b89e87104c42c4f418e421cb44334ed788fe3b5a735ce6b07f93cfe7358f129e7b2aac0f38aac9e77168c2cf88669e7316842d388669d671adc7594f3790a215dc2da85de9e6b18f46e84f33991e12146484ed9990e322476c880110a93cc623682f69d3b213474e842f1e5f224c0aa4f2d9d961f8a795ca6114ed3ca655581db15593c9e397870a9e4b234429f4f238da621526d1cd891b463742790c85907523c7e2148f129e3b07e44284f1b8f1223943c64f198aee3c5e2af85569e2b21641fd88c107fd3c4e1fd88589b1b36346ca853a9e2331c46f58c729e1f22940fc4f0d8abe3742785cbc7066a2f22784cc4118861e843d18dd49e0f1f9c46e87ec9d8f3b1c42c4f0597322eba781cc071bd2302277ccc931df13c0630a88569dff1cbc77ec2db06b93bee1ce84449da73b4c64e4ef99da6326a76ecedd10a93bde3c9879110cd3bd6409880d10cd3bce22688a308853bc635a8ed09ddf21440fd88a11d693bb622f861510a93bae42683e507be0552773c2491dcd3ba641388130bf620ca773c61910ad3b962b28dd49dc7117c770c18108913b7e1ce88569dbb0bec45882fc9db731041f48c429db3321c2378c889daf06042274ed590a6199447486629da7325c6f68c989da316dc2da8dd09d971acc7654ecf8bc223742f34ecd91760d7a765c6b11ba13b260ac884c9d8f1edc3df8857073a0ff2762c6810d06219a754cea910a53b0e407881510cd3ae642d81811d713b0655581df15593afe33988e90ce13af630a87f90eb13aee0fd88509d73116c2254eb79d1a38aa75ac1f710a13ace35a8dd09d6337b42454eaf81c615ac42b4ead873a0e8c715885a9d57111c42d4ea98c6a181c3324ea7909a03bc2148e169cf709fc73d4ea59bb616c42ae85569d471ffc3f24ea1909e03940e84e959d2a17fa74fc333065e374a74ec7c51d37054c4264e9990421fdc3de882e9d2f)) (q (ReplayFast.packedGroup 6 0x3ebe15e868b0d260acc7d74f199bb61d1c2da8f189c6f20b42824fc3891e0b027dbc48d049d391e72389cd1f6e3f0c4f04e519c8e394471b89ce9e233c4476c5105a20a3b62884cf11221144ee8829108a27330fc6275137987a313a89acc3f189944ce61e8c4ca2633074617512f983a30b2896cbeb1bf944ae5e28bdaa2532f0c5ed5127978a2f62892cbc317b1448e5cc8bb0a2432e6c5d7511f96e22e1a88ecb73170d446e5b88b88a2332dcc5c451179c862d7270ccad31c31445656a8e18a2272a9c55e511195522afa887ca7f15213f367e68a6e9c773f345364e479c8e38ec4d64e47935226fa730cca11cc1391664f8e609c9f32846524e57993e3292886d10d14ad38268868a549f9b44347e68a589ca7394c51e510da21a382472b8e4f1c8a391c502510d9ca62902885ce53147d39866518e609da732547694ed9990a3b62884cc831db1404e6409012a20f31fc8094f1198b63c42882cc591e213f2e62b8fca9f8331547e54e3398a638ca6fecbf91bf938d65fb8e349e072fd47818fc118013c0e7818c0ca2072f2c880cbb521ff2e8487ecb8f21f72de47fdcb631c373f145a74e43963e390a725cb1d1c95393658d8e4c9f8f2c5c72a4fc59cb23f147e38b151c362c927e3cfc716653f167e28b409c332b9470c4e5f95c6397a72ecae11cb93f2656e8e5a9cb343e472c8fc915b63fec5754fc99f922be287ccac521ef2abc87aca9921e72a0c878ca7521df297c720ca4b1c933ef451b4e5193be3eda7decfc31f7a394472489fd13ba39027decfbd14513f0e4e58e37935226ea71cc93d1c713efe49d8e389cc339847df8e37195d3efe7df8cb69cc339847e18e3719593f0e7df8cb49e233c446378fc318c93c467888c789f973f2c6368fc318c53f2e7888c769c6738cc6358fc318c138ce7888c749bfb37f47e08c049bfb3c0c6084e359c6a3f046014e359e06303a702ce051f822ffa702cf031815390e7218e051c362cb2702cfc71675390e7e28b489c97392c7218e1b1655390e7e38b389c973f145a34e4d9c9a392c70d8b289c973f1c59b4e4d9f8a2d1272ace551c9a386c5934e4d9f8e2cd272acfc51685386670c8e551ff62bca72acfc91601397e72f8e551ff62bc272acfc915fd397672e8e551ff62bba72acfc915f9396e72d8e551ff62bb272acfc915f5394e7298e551c8a28047264e539f7a28b27dbcfb71ca6392c72189fe9f6f3ef45154e399c723edc7028e351bfa38cc7e550ed87461d0c42b50eb98ce1f1463450e997e20de45f750e78e6e2122698cddd10a60a7c6f98d3104613a566f385e91d293f5622d847108da3f52737c85b08fe39ba7facddb022603a40674f87978e2f247c38ff4a1cb377432086250c09383e428810d1c1d402e1b9900aa1c70dcc42a87f9201543866ec84f309dd437e6ec805900a93eae6ee8faa9edb075406c8f6d1ed13c5e6ed8f16a1bb376403780549ecf37647b34f739ee6216a7a8c84f01ca3d426f4cde90dda1cea774cdd900b60b2402a4eff8e6e3bfa756c3971d5937c66f88ee8a1b7216c1728e749c3f379470f50d990b61fec3a287e49fb73f6c42c4e1d8a5216ac70e50d790a23c7444c81fca1ab212c09a888b026d36366c688489d9f3b3c42850d39bc20212868c44b10b5433e221885aa19b113442d50cb9bce17fa864c59b1095431e17b8854a18b37743024deb9bd61f2a861c75b10ad37b66f6881ea183379431950bf9bde124285ec5e310a142ee2ef8850a173378428c50b78d9a215285acddd046138c66fa8e30a1671b3c42a50b19bbe139a857cde90e7542b63368852a15719ac42950a987b2215a853cddb019d429617a8854a1470be442a50a185f6215284fc2ff10a9427617e8854a137376402a5099852e214a84bcdd7005142560aa884ca1270a54429509187ba215a847c3db10ad42366f18100a117054442650898276212a843c13510954216098884aa10704dc42550818272212a83fc40310b141f61fe8858a0f7100442c507987fe216283bcddb0aad41d60e5884ea0e7073442750718392213a837cde7044941b60e7884ea0d70a7c4295069853a214a833c29910a541962028858a0c71d7442b50618ebe215a82fc599109541763318852a0b7165442550598ec2215a82bc66510a541566f7882ea0a719a442950518fce216a827c7eb10b541366f88832a0971f8c42d50498bca2142823c75710ad41163f6885aa0871fa442d50418fca216a81fc44510b540f60ff8850a07714ec42450399bb213ba81bc535109140d629e8848a06714dc42450318bce2142817c539109140b62f08850a057177442850299be2124a7e7c8570f6e3dd47a94e07807a00ec42984c9109539167228e0713c626e44e489cd137a3f3c813c9a5011e269a703c9c91c0d4096099884aa0470df43888360a0432134072815b1d91407e1618e9f06013af675e8856a03b1cbc31b8678a0370e846e750198dda1bcc433501799de374a80ac40310b13f2e7e5894e9c0f381c4e84ed99db23232809ced919153816702897a9f6f3edc4c54cf190a600dc6788298a023215430a871f0d95403e3338852a01b06dc44881baa01721541bb837d10a61854369500996ea0ab45bb4fb39bb20b447d9500790b210443e28397080540165e386e71791400e336866b0f6e00ec425500190a6) (ReplayFast.packedGroup 6 0xe3c8738e8b24c246e2959c429080d4ac63dc8f439e86215a957c25b21694ab639a8e230e4e3cec85852ab88e6114422752a98a86150443352a7882241f2952c28525470e3c7f84d1d9a3a374a92fc8531d16497a91acb95175a2efc91a52a18e7a4142855d0ab21594a7e23e844ea49b01a4926524590a2086c922529d987644e4917929b9892312c76d8c31186949ee032927aa533296c0b88a5ca52f292487e529588ce42fa949cba725232eec5e84e479372391a947c0b920dd38e613d827524dd3efe7df8e071c714a365aa8b68a517296c2ce8a5c99d302ac67480a6a513215403083331db94a1e52d816314b94a165e3834517914a0e4258dd322da00cc8f95281984a30d293fc8551c5a2104126527d9cae391293dc0df036549e622d844e9bd33b146f44f47978e3d1c5e4527781be423a93acf231b2e3d5a939c607218949c60c781911b9d49be0c281871b9d49b65888ee7162549ae5f7915717e149a65888e2d1625499e7628deaa4cb18543b152638ab241da930d0e71d2213344245235a256452c8968be7225e38d491a525f9baa3e9c30790ab919e42aa92ec5670f2e411a92dc5691095496627a8dd0a4af276c4ec80b7017a374a92ad0771ba1494e6ea8e7d0c3a1b72928ce0b1095493e5df8bd4a49b015c84d524b97aa2f9a90ac859050a4852924cb1124062c4a923cdd91b9d491608a8eb4a48701148c34d7b9af635cc81952419d16375430e867aa47f0dcc1af523d8ac2374291dd05b1afa417a91cd08d1ba548de3db8e86a46b44cc60d922f246730a4918cc39189148be89d8fc11da6441c72b8ef91c8948b66bc8d83206548ae5448a9ea323464442c5229a01e237c829522788fe213a912c4f70da9488e7a98da920b1488630a921fa0ae35fc856521d88be40fa90dc4111fa1485690a8858a433140481c521790b204547895215822a10b47894f7d88e23df2909c85509ee46ea908c6510cb24162907c6910d1e219a906c857234646da905c8570832212c2b487bb20c14826867847f109d481e044808b1b9d48163e29078a40738b41228854a4031f142168670a3ff183487251fd90a6106401c9098a0e741d44499072a3f7065c0ca9154a3f3463c7f051f7832646b28fac15b1f5d3dd622c8f74a3e7212c843888d211147c642a8241065e427a78fc1091e3d47be42d847f1de547b606080bf10c947ae42d847f1dc53dfe3fc885b1efe06047bd51e9a056236485e51e7831a062c8aa51e5909e07540728f82a3c7464442651e18216373a8efcdf5206d477642b88671dee1ec483151db8bf217ec77b51d99b1e40bc6c191a2a3af086c10051d58b1e162c7ca51d39e4221328e8c5790aee37428e7c4c51bfd47360168f4aa397373c7b891c6a39303ac853517f811245fa7b3c2dd01123d9a8e3c0d30206429a8e2d067115e41a28e1c84f03ae01b483a51c190aa13d440591baa37f215c4058615218546f62bb8f16a377215430a8e98a3733754745861f0cf546de42b905920c218442b38dd49b6741846d98f52a36b1cfc3a08dd0a36718248624fa79f4e214a8d8c40f2321464e39f9192a35f084443251ad811a45928d5c47f090a412a8d4c16502d63a7a8d3c205011a05ec10051a59b9e3dc47fa51a38f2a1e5c6ea51a189fa43828cfd0ed072e0ea442b87fb20814676426918f1d4d466e21c8f74a333380410d90bca32f212c0af803721a93a6e441909c9f07213c83688851f053cbe4268f2f1d35465622f8f759eea41028adc2790116456a8c9c60b21c9464683e889b20c9406e1cf901a9e9708347a5518f8432087c432518d90aa45dc8b680611db9462e2fc85eb1d9d462611c90b4a30f00b40458107212d461612e90b49dc73b8c42d518390b611fc8679181832e06546e7517f841a0164053517d847a42d28bdce01043640aa8bcc5f90bd242f28bbc15b02be3a7a8bac207042e42f28b9c0e9214d45c6425841f01be45be8428895204945b60ad815f1ba545ae03290c6a2d3214c121841f2131459e32d86611ea5459610d8207020a08027b3c06f00b23d9a7bacf7508de215a8b1c84f01ca078c83a5161909600dc0af9082a2bf212c10680d32049457639e8e6b081e215a8adc02f0232425a8acc51b2071455e1c3871f10a94556144828b1b9d454e3a287471ba145463a2914f8c4643128a6d14d0e2a0e0c42a514d8e32214a716ce2d0c2e214a8a5cbd517ae3c2c5dd8b9d174d3a6642a87111ead37be38b8def0bee3a628a4c0af110202a28a3cc23186d45166118c329c0b305c5f98e04a2872f345ef50fba1f62ef28a0cba3177944fe5d18bb6a27b2dec5c84fbd9f8a2d926fccb5116c93f1e5a88b6a9f933f247e350f195622b1a87acab1159943be8778a9aa1f32a1454d4e59950a2a82720ce4114ed39467288a529cab28e45294e5b9ca2293287eca391499440e880910317c1440687f9101179d43fe87d90ff177143ee87d90fd174943ee7fd90fb17253fee70d8ffb16f9386e7e28e1b16cd3f167e28e5b1caa396458c4fc59f8a2d4a72dd0f71cb643e456f50f7a1e643dc56450f3a1e643d455950f3a1de43cc54e50efa1de43c454350ef9c8243bc53c4e419c9239045314e499ca239245274e659bb233447328df89ca339447de8a3a9fdb0454428810902363fb44254ed99bb2021c02d819100a9))) (q (q (ReplayFast.packedGroup 6 0x341699a8be31e053ce652d8f3914b941ce839884e99ff33fc68281b69a0333ec68081b69b5736ac6ea53c799be337492b52fb90ae307c6128c3b227244ec76992d31df2441c97d8fc0a497492c71a4f9b96ea3e6c5bb53c58c1643129e1cb7716ea0adc9e0cff710a54efe5ba88b716ed450e8a18e049e6b18fc79a53bd98423092868c85b207e22f486853bb90921cbc81b53b984fa18ec42953b79a76374a67ec1b319fa06e29daca9f15694ece0489154a4673b9c9194ec18066057c09e4f3d9e7a3b044324f4f83aa3d3a9d8c039041a02929d7c2cf275b117c22751cd86e6022c8e653ab90ae15947a953a98d561abc6e853a790ae1fec98053a5805e42629d1c85110563744768852920553d56163847f1ea94e8640b8f72a73f0eac8c2539d81a604f2994caab26522ab27f7c8531fde22b483353579d1a4d5a9cdc40f10a533b66768cef01494dae1f78dd30f424daa678d00119e14e668728dd099e333c46e9539797aa31245f38c391c6a4e567738c28a72717b42f893919096042c9b7538f8bde1ecc82a538d80ca3d729c5c7f926f54e2645690a0a70f14ac2948dd0a70b2154120937c9d3301940338e98a393044c8e45383a29a1c44850538190a214ac9bb537f9d5e411a716c32711660c92901d2031c5a214a9bec855213e2204851537b90aa0e0403290a0a6ef35546a8937710a14dce9b98856a6f3215c3fc873d26e54dbe425841926dd4dde2f691d121754dd62d687ff0fdd4dce86188d520b14dc66ef833f1ba54dbe01c90249eb3214c1398f58a6db03440ea8f44a6d7377c6ea4d3d90a6215c1218d3ca6d31fec3f753678172082405253658e8a4d729b1c0d326c308340d9535f90a60e048fe535d8c7a46ca9adc21303654aee42b8dd122a64aea683cd071fea213a9acc73d26af205c3f75355a17a380476453538bda17c4843535196c22dfc5c08ff7169a37e26dad0ad243e36d46ea534f8a3a48629a6c0a719f602a29a5c2c3011a0e3c95e4fb194b629740ba81791ba53a6e16282391d363ec268bc1b31a2e06da9a4c853047e41aa9a3c2c504ba4622774c06f1dd14d163dd87b720f209cc4294efb90b6116477d4fd990ae103c7ec53438c6e214a9a0c9c91c8d4cfe22d929ea67b39a491f52358a3e15e4852c4cf239d424e4299093116a41a2936c85524da4292984c85500ca4c24236926d9172431a94ec45f218d425642680e702b64252875cde31ba948be91790eb253948be42b90eb187644e497d922ea1d343ac874926d170a2e5c5bf92349ca74924524884d109628d49438e5314a2299299dd0eb245d44168759104a25b43a48964e05a4da43a47024e33a1d638ca781d0e91e05442e924910a9f9349a47e44fc5a49249a47df8fc516d539369348e4ca1e749247df90f31599392e9348e4aa22f49a488b4e09a492382299cd2491ca539467df92491ca14436924910c9c3749249348fbf1c353ef67df924924d23ef2877d2491f7e43ba87fcfbf24d2492487f4ffb9f7e49249348ffb1721396e7df92491cb543de9248fbf21ed4cde7df924921e62b1a720d2491f7e3902724d2491f7e3922723d2491f7e391a887ce3b221d43ee92492691f7e43ea89dd0eb22753c468758f10a21343ac8844fcba1d63f2a7e0d0eb1f8144c69369130a25f49b48974e35a1d238d26fed0e917da37f299ad26d18313b9e9368c1a9c5b38b47738854a66703b48534ceba04a33ac840533190aa090c1b782c3218d4cbe077906ca65b047408f8dcea6573ca455c53298b9a17246ea53279baa468c30f878aa64b1f147895323815a21e405553218c4a49ca859d0b711be42ca98fc6a70d523742950c7f925413dde69b8dd2a193212c86488d51eed422e845889b1d9145c64258039041a45c298ec85505863a7c76e531b96ea3ebc5bb53198b72482298bc859085a0464789531586ee00bc053531390a600bc8e25311955607b4556530f86720d04432530d90a60aac01a9068a61709d413d8dcea6132154032846d21493f761b98fdca1af214410290d69dc3216c23f8ee0a60f21541b98edca52721545cf8f0b25254c168d1873d1e354c0e757856903754c0639e91a320c14bfe8a992d11ba14bf64288115043640f297dcf4918914be63098dd4a5ef3efc9248a491c814bd683e88c520f14bce32192f18e521c2a977c06500ce3d5a976c0a910fe02b2975c4cb098237fa974c8590832042483d52e780be075c0dd52e581de3f8293dc46d24f540b6428902d2092147c76852e3a0122da45a58b54a5c3296c94385a110954a6e8758c3b253644e48848fc125bf3b4c8838ef925a54b7678d86271dee1f0c3c252db8c6a18e46e852d9811a081486b52d784f23f361bb8ecd9d9a0d82968c8570ff24b563058f529c77492471d92d5148e49ac9688fcca5ab38247e6526ba50e28ca936c859182643b460a524993f23abc4fd5269a4d22154924926d10a543a6874926b10a54b4e6538e60a5a3394c88652cf909600b420892cd81be4092965c08d247d4b2642a84f70dee3e42963c0410056425a962c7ad0f563752961c38b06d14b0694491f11ba54afe3978848a57b0dcc1b452bb8c123d4a95cc51d0a42374295bc02d212d36de2ae905a9ad735ac6b490369aeb40ec6ba9036a36f215c4298dd5236e18446db90aca56b00ac01f9096a4c3) (ReplayFast.packedGroup 6 0x4d0282fca8b153e417aa5cc72f0cf952de99a8b6c9df711641ce8efb114e433293bc857082249daa5ac47f058e3b8aa59cdcf00de0c82a58c39d05b649e2a57c8c31ef552b62d485ab1ba150361ce940ca95721543888f22a9530434a53c41920f13ad67688eb5109d52963c588e70f19528e75780df1ea5528608981191cfd527e1b683609c1b2144101885103123832a4ec85504864c22a0dc36b283543ae19f86f121d5526e5ba8f8d16ed52665c18fb516ea2ddca328b550d164ca4a4bce5d156a2b2aa4acb7527f74fec5bb54279a36374a72fcd0d1f7544066828c249f7f0c8445c8322a4d34a4c682503d82f640f2924ccf91ba53c0ea258f03249249a47df910117c93976a258e5c9c0b512c7024e19a89644445528e191572445c567911f1cbe3c1499a912516da4f345c19133172e509c99d4fc9a8963f22a49d44b1cbd4456a259114a923512c70c4e1ba896386a7ded44b1f793feea258ffaa91f21546e98e9f047e4272875d0eb1ba54e6e31b939b10b15236162948b84a642d2a44c38110a9521e6188e43187248bc89c8c25267630847a48c489d6b214410d8eb4a29300cc8a4548585961a9442a5483882241eaa40c0ef07cd33e61958cf9064151fe1b782c306d1475e10191d6a8fb216c3ff869920a151ee1429233885a3c52890cb5516de3ed488c8b9722422eac8928bbf279a2f5489993db24664cea751c85b0d423a8aa3cc85b10561ab482552d3974e2f0489593cd226644ec76992d31df2441c7e08c4918724e549ed8bd5229651de8028bb2a8eb11fc427522990a63a2c7d384c7245151ce6cb86c50d8636d2a38c46d036551be7be87fb036543b68768858a8db51842078f94a8d7216420c810d20f951a642892fd110e4912a33ca5b0b4a2972a32cb750d262dda82fcf291569411ea30840f208d36ae91d8dab20bd518e22b90bea8c3106c9588852a8bf1e1447a8786a4fb512c6188e59156a2b2c72e8b5516d22dfc5ca8ba717762f446828e43187244e487c90f11f9237e489e913f2286309c61a8c4b1f823c44769927d1df2404c7198c45188e3d246109144a6d7310462187a326d551763fc9358a8b73abc39e8ebca8b317ac2f98866a8af515470a50919bca375268ccd1921213c5e3a38f16a8ab07640e98864a0db37ec83654538b6216cc6e8545185be412aa27c84d04360454753544d9f06075468a544b95b2084c56b510da21a29245285449971a0b7c5c5536b98824dac6215255a2a64952a23c2cf247d511642b85690c2a510e823944191ea3d4aa1fcf7d0ff24282a1ec5450a963752a1dcf7d086e413a999c17d075a4ccaa1cc065041a06cca1bc89f036150d64258e07041a4222699cd2f1a664272a19c711229a4e0c69b90c69ccf373c9038e66a863095485a542f90a6103c11d9098a85b215c86188e120c150ae28d851f1ba150a60b0815d10c933d638393b906bd34066808cff19ea434a6f9c85306de090c6f95427975631245df8c3917aa4f6c9ca541785860e3ca0b4ebb946a39544258a6514ce4a1c52390fc9e1f2144046820710a23c3c75d542586f2214aa0bc271282d508e3038e112189475e0bd91d6a8433414a0fcbd117a640145d9913ea83b01940d9541b86ea2192a0cc851040a023478e541786de0d9aa0ac08d25ad4be642b87f923464c049bc856525f1504e0b3816f1d3d504655581eb1559427e42a909d1106427aa07c46b217d503642d845b21a1502e4028deca223444454b8aa2a813215c3fd8f52a2631c44350870a9c9b0234a0190ba9dcf360c6bc90349b6f4adc4258dd7212e37447038db6a3b321546fb886508ca428a8fac56910963abc2b391f52105476e42491db23b147e64268331065a45dc8fc52ad899a4ab2896d12d1dcd37f66fe8ee6a25f37f48974e5d9cba3932704ce0914d144368868a6a9dcf3b9c8984e439dce30aa881cf03179a2f92702ce0524d23efc92491029c97392c9348e4316bd501e7258b5aa66b392c5ac4f039e064cd271acbe91c6950162938848a807149442453d39abe4f4a980d30110ad4bfe97f8856a8030814046811523ad4fae35093ea9a0f2154236916aa6f73df49bd538b9efa4e2a685cd0b1a0d4c8631a9320a5434a8442d51ff8e7e47fa8e9ce0b23a53c7e78f8858a417103c90551e3a3c62162904c5ad10b616bc9045179a2f221428a8c6b122a145662d584f522b1462e8c58850a7ff216c3fc873d0fc94ff61cd825d22f946c642c8279236139ce7398856a007400c4294e6599963992957c283255d4d1e13b83ab268d4d3e357934ea7f71a2c7c6869321d54d9635a9364a6d70fc49b54fab873e0b1411e8faaa3930eb48e450b3a1662152845d08b109948a69148852a3d347a442853f98b5215742bb9076a7ef16ac27e84f122b147168e28852a3271a7c8c94e2f80ce38ba9fad2031082092a970d2e114b939568858e54a7e7205c82253f187560eb46e753ef8b5a41029f6c85b1ec240fa9f5c82b26e94fa62af884aa7cf3d8485a53e58ff2216a9f1c61510161b529f0c10d10954f7e30a8852a7bb216c34c881725414abe1d592aea7b72f9c71a53d3a7a6215a9ecc045212d4f5e21090bea7ab1a6442d53d3a346159c86153d18ac241da9e7c3a5074e373a9e6d12d225d4f2e7248e411e564a1c5234cf599ea33dc0db53c997a2)) (q (ReplayFast.packedGroup 6 0x57c67218c38abdf2dd43478b76a203568c87852d3a5a62e9c8a58c4118862eec9ed83f10f464e549b89101253557b65ba8b7728ca4f2a9a8cc391c6a4e52ae0ca351096213452492872b814efea9693bf26a157ae5b495d2abd3276c06089d8a057500c046902aabcf213c7948ab4abcb1cbc95c9130abc72f1c5e495e186760d0c432559796c23fdcacb553990b611eca9c55dfa7b643ac5ea4fd3909e08647e955dd959e524aaedcdd92af5576672192faabaf2994a945185a6164612a59ce2529655756229844eaba72dfca9655d19e9e573e6e9805f03613f361388fccab9b276c4ec92570de2572e6f1943cab93388c8d155c7a8aa41ca676cced1ba557160328300ab870abca2a55c1a1fa3caaadfc065203d56f60c5818d1b9d56ee10c906eab730b6c95155b7a66a3974a2455b5913e41c2ad9d583188556969ed8bd12b494fee5b691191e0a2d345d98b5528922da45e38bc921d21bdc5ba8b6d22323c145a6885317662d54a248b69250a4fec87455b197664c6c9b8959597064494a9393cd175644cc5df9594ab5f06d444581b6ab5b55ec42455ab9e562a2aad4cdf520e53de68398f791e9d569e6fe95a59a0a521aad1cf2b21f156861618ef99d3e3e22875cbc717924a148755013a0263be2a4acdf9292a44f2acfcb5716d143ae37b90eaab3b43e4a6b559b96fe54b45d35599837a06fc19055438ff2550a925cbbf249649f2acbcb6921d156569cb933aab272eec9e44f8986560c9c12b8f88ab232da454f949716a9563e5658e5cab1b2efc895914b279a562e9ed9133272a30e496fcc491f824b7aac4c2592169561e23984531ef5518e1079462a1ef43dc7e45585a2664e54918d2312675560e1f783f11ba5560630a87f924e955fe62087991885409e5d48bbb283e409c5e8557d8416421aabdd42b1ba23e4e2678dfea9ef0654a7b4f8f9f1e3e4aabcc02f212d49e67369278aaef08441c49462aaeb3744ab9c50122b155c64058f52aadf46846e8556da0122d2aa8fd51f10ad55ae1bd90beaad337e489e55678d163f12ab2c6e52165558e42983772131527e1c5949ea7df216c3ff93ee9df7216c1678efaa9f72aaca7d8aacaac3479468a555f82f6213aaaecb75241e2ddaaadc21b109d556630f868b0ce539d616d8e74aaaf463c7dd55558c2a3e42aa9c81110cd55463d090c0a29f182c8a7554f82924352aa6d4550375552e39a87271ded4bf6428817b25f955269428dd32a8f2f1c19f8bc8aa77062ca9d545d8d325172826c733209955167f48ec8a6e32f1c5e4928526e23d1aaa1c6151ead4c0642b8d5f1ac6159c980554190ae184ca6a50c58c161894862553f890a11fc7b9553d81a64ccaa7ccaab29f22ab2a9dc0d3214d54e616d8ef2a43b216c167921caa6f37846ea5535858638a2a92d5251ba954ce7de913caa632f1c19d8bc8aa5f1e743cf88669f8b19dc468867aa7971a2c6ea50279e162e72883d1071df144867be87f921513cce16d92a4a89351247999120a5a73ccc96954879e66521a93ecf33289249f2a7ad4f5204e4f2a781d44929ea409c7814e05a892409ca7a8e049c3351247998e18a5f73ccc97d522f9e6648ba94dcf33253543a6a248f3321d14bdea7a902725ed4cee799933aa27b512489e544ba9ea409ca258fc4a1e7409ca7a90f2a24751248914f05a8923c12728d0271ca13ef681394f51f7943be81394f521dd43fea2494f5204e512c87f4e5ba04e396a87bd02729ea43da99bd02729ea4cda720d02729ea3902724d0271c91391e8138e469e5753d4795510fa9ea443a71dd4f51c7629fc54950fba89253d4813944b21f53b4e7998ed29df33ccc77c552da8922e52a95d4f514f954a6a7a8a7aaa4f51245cb541ba83621941c58366aa4b187c8dc88d10ced3c96792903aa4831cc42669240aa471cc4a90c4cf0ce13a4e313878e9f273e4c7498ec4a19b216c86688a7207d547e06f845b21513fee429837723f9386ea7a9449204e386c89e94ff1ff54b7e799910925bd547693891acaa37060442755199efa545493655179bce2192a37d46f2a2b1fe40328854aa271584a045511a9ea409c72d8f2b24d63902a87c1e910c943d687a8e5caa1b216c3fd93eea8e3035ca385485a90a1a8484e550b9efa0f2c30a9058aa13410c47b9450a76f340c67793b6aa0f0e4c8145505909e03bc7c1550387960f3c86354ab8c2a52aaa80c0df28e153fe9df8b609e673ccc42754fd954a3fe2a09ce0103ea42f28d4d1a9282637da7bac45910b63df47ba88f9208553ee0f2884ea9f307b40f58dd2a9ef03548b954f594e253bc53954f390b210648c854f1909e2a5c551932aa9df060c42754ed811a0ddc1af54eb90b60b6c23f94aea9d300dc83354e7a1ce3fc2a57c85b295e433aa72cdfb1f0540367a7900ca2032f4488054e3890240a2a70c47f2961537e80d907ca9bb4e5461c54db8c82190c6e853a587024e92a6cc5bb2999535642b879520b1478608791e09edb3db4a6a54d7a1e23f2276cc06f05923b62a6acf4f1ba6018c0dd54d390ae1e549b954d18652221419554cf9556078c55654cd95023ca454493b4a997037ca6354c9873a116c93b54c7841a4b9aa4ec3812939531606d9082a9873abc86154c193b627642a7854d10cd52fea309078a97b21641ce91b0a977035c7fa5341a04e) (q (ReplayFast.packedGroup 6 0x5a963a59320ad47410c47c9040a09342ec4699048ad432ad4a49569f81b2374ab4ed0f926825702b4dd44b2ba546168c28dceac734cd4b1c569996da448e5d991229cc32eec5ab8e60ad2f468c861569586da0e2c1b15693acc24b5c1d783b1240d49f6a958bbf17aa49f2b48c46d2b7d582660f8bb3177e44acb04568f90ae3d2460f8c3121d256145d993db200a2f52b46ce071f255a2e66c8cd719b64a0ab44cb832a4d5a1e5ce913eac573fdc5a6512390a62d2c7fb8b551706549cacb55a79766214c5a595a7224658ac894567d90961044b3e5685983e214c5a591232cfe58848138bbf2256452cb1955a790a62d2c891967f2c42409c5df914b2b4d59f642582032cf94f7e9ef9056ad07212c106936ead030a04ac4567f96c23fdcab4524b96c23fdc88f8b6d1706549c89293cd249559f606f9080aa2f2f241a19516acf735747a35679aa4e59e2966c20d259959e6ae9958ca9bf4b5c13c80890116537ab3bc289073e41f2730cb692b3555ae234956a9da73b4c73056759fd24802b39cfe90ce559c6425966f10ae0e74208951ea8e70db49615351a25e2eec8999350ac834ee483e566f90b22134b378859109a213cb20947308561f14b2f524baa56492ab37c84b07e60fe41d883af0212481caa78f611ece213ab2fc84b0302597c084903d0c2a11fc16d94e12c8a3d9c779844f22aa1cf4229845723223fc4b31950b28c2439c1c58793294621247af94291be2379ca1a8fa51e0159b631a86392c8d59ae3148df5064959a60c093aeaacb202cab256038832580a879ca9721e5580e01c9602aacb13dcab25667a4ea36d4791547390b22134a39884f075e0ec490383f307f2212c084954f1ece3d82aa7c84b005a553c95b4f278a463c9a8dcce8b237213347485473ac8221644268637109604243888615109e0604b2f847f05b63d9cb2696451de63b5c8aa95431e461cf4a39907caccb2f4471a56638f5e1e4482c566184f253ca81ec851043640f2b2fc0d31fe949f69ed927cacbb21440868f0eacb7439c8985659a80e2db2b2bc03321a948963729224acab21440868e4aaca73bdc43387af20c54d768da935d1ba158ce8979632aca3518420c841120b23d4c6d48db4ac9f379c4335473a8c21064a85879728e554f6085953cac9b117c1638ed6ac975884a93960aac933c14a95960aac8f37448da85611ea559167be87f921a1590e81395a6ac83212c42c8ffb90a609e47fd4e458ab641da7d8cac11f6140fe7be87f9207d51ae13c809101263d84a354e93902e3a4a72bce571c8958269e6914b2c1158ce71a95849f6328d499c910d15022a345448aa51ff2577499a8b6d1c76444488b911f1e0a212c8748e1916d24a14aa38b551f6258cab1fc84f1e5228d499c910d15022a3454b8aa315722944a4994cd2a5243f44e48e46ac7b276ca1e89d8ac77391c87e563996da58de5c1952aac6b38047dd5633ab1e3cacaf3563188be01940db51ed93b647b44ec5351a6762f449a88c48a8cb574ca9694651bf24ca4a6b562fa7c637d419a8e2cac5b2d2c891562bac422efaa10d14128415636b10958cabcf2a045448e592bcd58a6425820d035e4dba758c4531d61589e5e08bd4ac4b3e94857562394b605dc52e51239f8e3fdcae9550f8a52586aae1d455056a570a7dccaab155a3ee4a874d459a8a41d2a11c63d1ab6508a725c8510312506288ad1151c955246a488e4aa22f445488b4e4fa922445a769ced31c9d395e7698e56aa4f549c8915621aa4e2eb2a95d52717553826704952aa21b4434a95549395a2524aa94ca672a51587e242884eac33586442755bf86e656faaf2c6372bc95136a26884e9d6b53bc75a53198b6e4c62aa1d54310a9561eac3885aa18b1cfc8625581ab0221528a7c697229d4e969d28852aa13542442d54b5a96a216aa85d2b12a1553860c094e0a95352a442c4f018832214ca3084111e023b52a3dd47b10b14f4e6b193d29d373a6c42a540182f650028cdd0ed2335587687683b4a9ef0e9ca7b5413a806504aa64d4c910ad523611a948ca46b18e491a4d0b9a1a342a9fec2c527f9583eb07884ea04f409c949505fa0be213a7e4cb5721e343c47e4561b8e224bc2b0cca9729e2417cadbcacf1596524cadb561788be50e2afec9db13b257f492b552faa5e310ab0ac7970ada5292b09c45b207d5846425810322bd3e76a52878f10363e728ebc10523ad4cde99b8fc8ab6756cc620558ba79a2f54ac553cf85d239fc9e794f6a7974f2cb02560f952e417aae1d5c31e9d581673e91a32c0a375272eced128b943ce8798e5ca07b2144101903cac1b11fcab0560ba24a2efc9e68bd52c134f6cac2cc3110ae307c7a49584a46344cc91856079e563962ad2cbd52b4943c68778f2921e1569e9ed95a6ac0b188430990c0a5234a4471a5517aa62545c7c35083a10221e48414e539ca654a275dcebb2a5154b65c0952cac070ddc15055cb93b62764ae59256ac03107422a837b042a42faaffc9db13b215342a78ef4a20344047e44fad9882310c78483f107de3eb2afecde5287942268f990892bf73abc7a955678c3e559a93ecdfd24f957e63ca861f0f1d53de08194f6abef051c7dd55f5a7a657b487455f39f923cf48784ffd95562ab499481e503c63ff296fcc39253644e46128c211e924b7aabec15d2af9) (ReplayFast.packedGroup 6 0x213c7948a97242a2a04885910d151a2a8c55c910f22262b04aee911510b6215c3fc96a329de4e845d98f49183e31ec7678e011492479452893712db65334b76958f169a501c62894489f6f5b3c9fa95b710b6215c3fc96a32dda214aadbd6cf2d4e216a9fac84f2b3234a49fa947b1ece5ac29fad6cf10b6237442b93dd1766480c9bc87910f321e4c3cb8f490ff2307c628882b17ba209c411884f1e522a5cacc8d2921da31ec21694011ece5a9c9518ac12d624a841769079268a587c3b795ff173a3d4c6188eaf0ad22a04887911327ea529cb57932b052628cc7b88d0d169a272499c91631c9e391c88695b6a7eb2a5c4278f2910ae15a4540910f22263abc61882ed173a2b0460f885b18a220ac5ee8827104634a463d8b4b27ea393c7db83b72c3a34340be89c91c8e442c8868a8d15462ae4aee933522c65124ac794cd2db626e47285163909e2f1c9b88f471f0e0c140ea9163211a388c2f585f90b42432aac6d3ff2a7e53bc839521590b616b43ff96a2adef40bc6c795c89a033d3c6808dd2ab332124acc91b1109e215c90196cf10b64de43cc873d2dee4e843fc9599242a53bc1c7842d1ece5abcac6953f2472010c7c48eaf1ea6518483d8113029a3894b594f899fea3e2291cc84f2d9e216c42b95992d5e3d9c39e87f9071e10b491c9064ab1b5b3cb53885aa473480c2169461051e3d4c1528eaf1a4a4692accc8532d9e216c90a96ed2d9e5a9c42d4f89871e010c0228e251b9e5acc7bc8f891a4a224cacc814500da48e290ac42d2d72213ca00884f242a52ec7b3958d04765ad2ac6c84f2d9e5bdcac690490426485421696bd20ca216cb5187ff1ece3df41c783c7079a573c429871110b6349c6d19248ad7b213c7b396bcadcf34d4b738d131b9e4b1cae85249902e3e12ae7c3cd078e214c3888f67071e46ac6d1c42d1e7e368cb5b8043027e052c11b8f4f211a573aa5dc17d2975349e6d196b728f6010c09f814b1a4a349c11b8f4f211a4922819d03511a640cab5ed6bd25455bf602f90d2ad37027c0d8558dad9e5a9c42d56fb9b9e3dc4a5d532b9ece5ad6b578dcea42b5b3cb7b884f152e31ec42d9203085a215c9bc87f927424ffc39e904f17661a843b68f17263e485442b93790ede30c45ee87911e921cf43fc8c1f15824124b5485f32d6a2a044dc8a492bfe2974794910f26823824889910b151a294455196db26565334aee958f222a501cb7d9009223a2724a8890f929ae2d5c7da952718a24ba4ac68a332d355bee91a8852adf3215c3db855f0e8e3af2b7bd6cf10b610b441593171e26044c71292a2adeb5ac46e780451d4d5bce0b48dd2ade34bac6ea56e98e3a5ba2b77c0bb1ba55bb691a96a51da1562e5aa8fb516de54ac88c8bbf2a4e44acac5535ba86e4d6ab75c2ed05e208f49038364a743216c34c93a0add3208c3fa90549c27214c31f8e12adcf480c692823b2dc1411e42b93730f265b42a20d441208d5b966e98e6300860a92b70c8530e225b82b71d20706ee0da2a41c109290555d66f688669ce339c4aba56b182325ac2b70c853054a18dc34390aa9b47480c21690652d6e51846928da2a15742ac42956df851a0a4497656dd9ec2101ab6dd2972db349acaeb4da39b46214ab6bcc511f815b3eb6788489b470a9431b868721595ab60c690deada7215c2b2879720c55b3eb6782852b71408e42990231da948b6916905c9a03017c6804e819a520ec474056cfad9e0ec46949207050a10b41c796d31c02213c0c0847f1ece47947b08119008a4b1c69a8d14ada75b4cb67839d1a520ec4903828505b60e3c95e92032d5a43b4b6585231b46213ab6ac8530e22148c31b870a9b470b6c1ce885710a61edc38890ed280211fc7b38f7f1ec24eacb338dd70e0e18f46d191e8ada75b3c1d88d29240e0a141bb96af1cfe0e3c1b456d190ae47743da885723ba201c7a94da39ea6368c7ab56cfad5a0b6c8f7884ead9b34dc7a7557188ee2192a6ccc1f10ae518420495e32892563ca6694d92ae156de94b8a8d29e25334adb56cb90ae214c3db96c91f9f157c7e78ee1109d5b2642988ed0d46384479a8e129d57060423f8eaaab931e443c995c8a94f0424a534d8b909e06048688e6f01d23fd40d28f82a17b42f46c593baad8f202cb2356c5909e11f40778fbaa65f213c23e932ead8717b4a5690baad830604427560dac1a213ab5fca89276b4ed4ac756bd9a4e5ada7e8c4191fa155de20a9576a52f395494b95289f1333847c44d1f90ae03747a28d1f211d34d66978d3505495aee3dd9064a7b307549ec52638ada498ab5cce0b1e255ade21693172d623c4ab5ac5870b0a3d4ab59cf511a2a3e2669b8f88ad63044c6e756ad850a5ab442983772d6234a421f83b1240e0e3c1b456b1ad5a214cb578285085a3c4c8328113051e213c0c0847f071e3d9c6e78d2504660a94021814b029a51329ecc0dd1e895abe022915aad5b5ab44274e99871e0da2b56d6ad050a5a9c901818129c2215c3fc87b71d325abc8768d29087e0ec421c8ebd240e3abc2b481b3071e3d9c1b48f61014604649ec56afa9c2215c3db87f92d5a1c4414296a7240610b4832829326f21e5cb2686372ccd5ab614295b8ad57025c837962582ca05ac6e94d858b463cec6c08d851fae5892740d2071d015aa62d685ed20915a9e35082df2545))))) (q (q (q (ReplayFast.packedGroup 6 0x3cde7b396b09d570bac3508eaa9a3334648544fa98302213ab76c74d20ed56de91d8ee4a2c7215c30994d2adc35b8442455899da24102b70d6e121da215cac4885b0ff2458cadb959906ee213cb768fa90d42587c82094ef1e6e095c12c932b1a1a4c3442d86a1246a508a986d30d1e9e5134ac68e011bea148c8c993bb099e3b4279bd58910b65b8487688570ff256dcb7686a1208216dc2da916306ee213ca0095991e6e4c34b7395b710ae458cac4885b0ff21a8482094ef0b6a16dc427838f085a3d3cac68df500da5b948f28e0123261cbca6d91d1274635ac82356e7ab320a9cb7356edab12215cadb91632dc243b49d08bb31e92216c3fc8c7b183e5664b7695892d4e216ab76d04127de4114a77961f2dda213c7948a972682442c8868a81151a2a8c55c8e3b2226500456095dd222a2f74a2d8c312d5e0ddc8048b4d288a3fec986933514664a5c96b89c918a259e420a92a3282e38945ce8d0d28913cde42b958910b61fe4adb96ed2081516e1d683ab265559e64dc9341221644345408a8d15462ae471d91132bba44545a68ffb21324cd45198099223a4a5c4ec94cd25ee563c87c8b5529ae3ed47e39678adc3215c8b195892dc2216cadb959906ee5abc4278f6728b65a0499591a501d2034479b8ddb0d424ffca9f85b72386398cb734f37909e3d9c1c78ff105b25adab73d0932326536c70391d1208d5a0616c9680a8b7215c39e87b728b63af416c8d34a8b7215c3db945aadc35664b57884f02fa3dc47129680add73c1489250239ec247baa22c40905523faaac4d1632b120ebc1d89444ab13458cacc838f05b60ddc1b4958901125adaa22c38f05b65b8ab6ac8570abe1d047a956cb99a23354b65504d90324132b65c3b12d6d516e42b958928b64692709c06920e5458e42495b722c6384cb6587012da95b2eadb852310a61c44397870aa847216c42b86151f524ffc9bc873d0ed6508c7684e1390ae214c3db87110c2a384c35086a3236a5b2a8b1c8572b6e56e4951885b05be1fe48b190ed2082214cb768848a2c74a8c16c82dd2d6d5ba62f996e89f6f481c1af531790ae15943cb8f94a08f464cabd56d190ae5b444019046ad97216c175885710a61854b6556c9ad92599aadbc8492b6e4c5c7db885b10562374413882322c656dc98b8fb710b620ac46e882710465114a3d83a1023238928b1c8532d5e27248b183a11c49458eacc8ffb14664ce48868e3b1c8e4a5c5479111050a214c1bb930d2d5e2d3469690ed10b60b7c6288bdd18f610b442b8c1f0ff24f747a492a117662034a7882c305ba587c7129415222e2e74b588d0d075a34446848ac1268a41e461895dd2a821054204933528924c04905963d0f221e648b189b925ed458e8b19618a8932a5c42794cd1fa6563ca2495472bc6087ca2656d3a6824a5aa22d0ed10b60b7c6288bdd18f60a142168857183e1fe49ee8f4925421edc30a9445176620344278a971d7a5504b69966326e62a04161961f1d5e58f43cc876f1e5250048878b9d1862444c56090231a1a34448b189c91c8e442c8868a8d15462ae4aee91152dd65334ac7940728922d2c80494a7223a28cc7829125279a56149ed8bd5177e54ac7da8b5729ae43e44dc92f6add7442cb6d8a4914a1408e69682dd2d620e3c14292071c4a4cac02290971c0e408a9adc21326b54c5eadb8285085a4c5c78981131c495a6e4ed854d13b156c694595b0ab6f3edc42d882b050a4a8a6dac8530c2a1fe49ef8db5098a454c9d54fb785b63edc1ce885707620ebc14295b70f6e214c1c796e2ab6f3edc1d883af240e0e7442b90ed2b6e1c1437e870710560a141c796e3257a214c30a96d32cce3df4770884ea44348844294fb7ab6e0a142168f1329424c5c41595992d02460c4274d359d5e4692963d46120c95b3e4059444a7eb0ddc8738366ab6f0b6c9524ee590ae468c83095411dc95666142959910913a8e42d85ad10563a8aa22c8570f6e5112accd5992b6e0f041de83a127ea0e3c4278f29152e34a487696cf18f6216c901842d28023d9c99592071582406cb5888531696375c0229187258e425c69a8a331e9e4ce48868e3b2226393c7db921515023d1454694ef15463e1455c88172bba2ecc99a969b26824a5ca66958f2dd6148cb7091e90c523804a1196e704263cdcaf256eb885a0e3c69a8b4b074234a490383c318420ee4620839718620f045ee96eb06ca2e7493f825118a23f0cac58853178e54c4875954906061a14072908d054a059c15f4fb78d421aa435382df23a20d94b54969b81465a6aadbd59921da480cb67885b10ae1fe49b993f5109e50043c987912b6e1a847d496a3102616d42db85230d424394a6d91d11e4e462c74155b7909e3ca454b96cf27ea5664adb92151502216c42b953f1a523edc99589c91c8e442c8868a8d15462ae4887911328022b04aee91150ff25a8ca778d0d1fa6342480490ed24064dcc7b9876f18622f749d08bb30f221e643c987971e923d9cb588c7b085a4a8c9a28fcd282e3d4ca018b9d2c3a213c7948a971c8e442c8868a8d15462ae488791132bba445440994ef183e17cc2c689b92bfe458c51992f7252e417c87c958f29ae501c5ab911d1f6a3c14a959125177e4f345ea93db18a25612b0ed61d0b02314483c8a33082a0a4c94b8b4d266a536410f9506ac3b) (ReplayFast.packedGroup 6 0x212c78f873d20b23d4c6d48f4929e62d2c6188c7b1056237460f8d7b176656e47fb8b6117ba314442c9287146a4ce45248a512bae213c7ab884d224633f46bd882b11ba215c60f8bb32b7234b442788591096464478092b10c2a3c7c39e8f531d5e3d240848f13085653cc5a58c31082e102c63d8ff716c22f746288a35267244349438a4914a2575c5478e3b07163cf44e48e472b822a2ca00943515820574b654f579fe20b7c9908f572cce18e492c934121fa3ca4a008fb0abc3212c16d8ff121ce21640848f2126425a4c42b86152bc259ac16d8ff10722212c42c810910ae022c0448f61264a597c427566ba47e3b3438f901124ea38bc95890792322481421e966b21863c6c7578da51b3e420c93092db029237648c38f60acd721243cb91a32b923a2c26690332cd619ca717c84910ae18547a990591daa468cae484cd098640cc92c8d871c5e13ec71b8e30ac9f593c42455e19096565c16d8ff110920e4487388570c2a216408496632bc2402c7669403011602247b091911e264ac4b38905905de1e4c79190b31f4a17e46c6964fa3465724266902eabc31bbcaf086f52c9d545ea8b8bc6ab2f21640848425081641e2a98d5dd2b1e5a62696d0ed105623748918cfd10ae307c6bd8bb32b721854425884d10b2042469684292b4e0eb483c92b120b21dbc3b4877120a20b7c7f890e71d7e3fa48c38dcf1ece213a696ccfd10ae43b48918c7b1056237460f8d7b176656e4425884d10b231444118c311a5a1f44a988ac1011a475c4274d2d90ae185487696631e9231ec7fb8b611766307c425884d17ba28d499c910d1c764a1c5248a512bae2a3c8889051109e2a5ca788849139257fc72395c120be524c88a911f1a5a501cb4c8b6d282a2e0c56095272b2e2d5c4dc90f0a4b3158492c56cbabc63862aabc42520f154c64e48849109e2d847fb8a3526724434425884d250e292452895d7151e391cae08a8b154a3fe471d91112bba445488f8c3110ae3d245d98615183e04245ee8a9720be563ca03969916da10645c192052a4e57e4acb8b572b3a4f4cb1e89b921e134b6ac79401158156e6425884d10b204245ee8c51146a4ce48868e3b250e292452895d7151e444421692432d4e56e495294a71e2641e463d82c31a5a38945a590ed0816105c5ce83ad1a2234348288c31109e53c4b0f8f492a3a445c56089c91c8e5704b0c8bc7179254c418283432aad35ee67e88572246212c4268859021220ac46e8827104635ec2169243294e5b2c9ee4d7b8d3233f442b91231096213442c81091056237441388231af61f643e98f210c4e438c34c932110ae1854b31884b109a04249588f5320b255044248da90c4e1a643988d7d264a517c75f8d9f099a133ca1590cb1ba1438e8c89205087e0ebc1d8945f1d263edc7f88da721c6439c73e8ebf099a21226bdd3dd10ad5b2e4248859085a3c4c87688570c2a41e495890591ea636a434c96cb1ec210fc1d78441240e4cf47db8ff12cc61c7c871901121ce3f5c73e80670bf2426c6fa8d7b2459432e8d08dd49afb36a475786990c2a10fc1d783b1088210e47db871f06e6438c78095811eae39f47eb95c900ce35f42fc90cb0b7a4d8287dd2db229d384e4278f711e9e384a7d3cf5320b236a47d3569996c2501cb4c55a790b20eac78f4fbd9b4a430a67ec8591096213408492cf082259dc988884eac834ee4b2083a11f6d4c467b396faa66f2a5c99b552faa5e3102941c73109fe1b72841d083109559f6876839d20a1448e426882b0ff21f3442b8c7b22461fe442b87ff1efa59f2891cac122e2212c426885902121fe442b84112cee562ca3d9287146a4ce45248a512bae1ffc62891232b1e579c9a095c0a2471ffc5a587f91842215c7be8b552246310462183ef07e23fdc5b08b4b146a4ce4886884b109a4a1c5248a512bae2a3c5408a89154a3fe4aee933516da2e0c5b495d32c4238ec8889117223e549c06f810917ba26e410692cf24ae4a0c9a09285262233f4ae091271ee24f3454a90f929ae27247de51239fee2d845a58a3526724434425884d250e292452895d7151e1ffc5408a89154a3fe4aee933516da2e0c5aa8b692ba6588471d9111222e447ca938c310ff230845ee9123200a449c9e691332676312461c939527b62f545e08ba92b4e59fab57cbb32b2d59f64258859021259f410184112cee4b3c046926f261a080402c81472d5d569e9a095c12b393ef65b08b692ba658847de913d17522f045a595a721f64014ad256fba0365beaac5c859072e10a483f4fc3969659fab79d109220e395a8e0c8550d4647028d9c62523654a6652d8a5d109a4a64b79527fa40e0dcc161835ea8f3216c40b9478abcb21440c390d69cc753bc86b5449864e439c33852cda59a212a967c84b041a4b3ab3cc15f00863cbaa62c84b1d3e45dca6254458c4e1cc433856afa036405294ac41d252951461679450a8b7104442c55759fbe55d2aceca81109e2a5c794959ca08f500c0468eceab330a14acc56cfad9e215a6b5c2852b314e8e42987b727bd5b9e8e896a8a657216c3fc932aab1b3b448d556b78c6e586ab70c11520f15666acc884f2dc23d9c1cf96b1118210b483c5681a46a3742accc84f2b325a047b396b6a8474f64680556b881a0844ab5530d81be4d82995d1532081492642d8e8d2491)) (q (ReplayFast.packedGroup 6 0x4ee431b94db2322214c20794f327d2215ab97c45f03025cb642a8065218e428468b8d371a013d8e42b846d10ae08f47b1572ba2aa511a90dc39d24355ca680d921aa81f105ca07572786260c5483857258d0a42c2b91d203218d40b610d8e01205a212278dc1d502b64232a80c0df08da50dca804f2b937227244248f2b25ee296c52e928b1e3657f2b90c109109534762d687fb209d33ae6758d1c9a77381c833534990aa08fc9a48d3b213d5c7e42a82431a0d3dde11c90c69a0704ac09380a6a64721541b9805b2e3a4c8c8508d031eed5c7642a837300b6431aa18c23528614abe11c92aeae3710647f7571990aa117c16790c6ae2f213c0c08fd2a10b0604a2a81b89c2f480c84e4ce79fc2339c70b52cd9096083406f92cd112a4212b8ac0632e270ccc85057118072214ab87d207262a373ab86c8570ad21fec6d9538190a220ac2d693812d855c2e2d687fb20a154c63fc9530ae13216408983b11fb55c1e42c840f073a46429f3d3e71b9d5c164159416ae0715a43fd9060a77b31ec72193a1277a4a6ab80cc4918724e549ed96ff9e162f52ae8c855058a08e484e4d13821241e26d1cf7d08be413a7a1c7bb1e85349e42c946120f9573e7be87fb21995af637486eb10cd5ad6314862706495ace1838bc6addb15dcb764f898e7a215a91cd60f2b1d36d642a88530e22215c3fc87b7295656046da55079bea39dc83954d997a634129b4c5ad26d158769e98dd49f9b480c93655c383aa075cae182b10572374ab2bd6571ba55076106941ca81315a4a0450e59d1a374475990e4ab4b37dc9c1522d82b603947f050cba4423752a2fc05b264535f675785692101438e3fd93598d5a4d6283dd2b120f536364268109085a59e2718ce0123d138de3cc9378a90710b4a4152e988524ba27b1c85701be3d8a6cfc63722613aae3508eab10b54a561c29294a453214c31b9228a47b215c8768f611ea6375c91e50a380c20dfc05a80a4a71321549c490a2adb7442c4268a4914a25b6a78dc169109959ae10994ef03e242eaa41d5992906212a7d8c84b0822037c8b681092105509638f942499f30e3c12f8cf8a4b33abc1098e070b164092b07d34122162944aeb960ead970eb41d59206aafb55f44254f3d8832518475e8852ad1f3124b79cfc12de536a642c8109082259daa98c85b10561a84820564b983e592a891c84f01ca075483a907129de466267eccfd10ae1cf489193412b81448e89187db18f61a6442c882b1af633f4628884f050a2d847fb8279169628d499c910d1c76212c426928714922944aeb8a8f22222a2c5528ff9222e447c144828b2a3a2b04aee8857183e2f747a4960f2b1e5a64618965f9ece54f48aa5123909e20ac46e912319fa35ecb2f9531173a414442c82851fee09e45a58b6105120a2c42b8615183e212c4268bdd18a228d499c910d1c764a1c5248a512bae2a3c888951d1582393c88f8f051b5220ac6bd88dd224633f4b2f9531173a21641428ff716c209e45a58289109a0a2c425951d15824a1c51a933914922944aeb910d151e53c4aee933516da2e0ca958a97256238ec8888e4f223e3c1463d8c1f02122f7462889c91c8e570482f958f16aa2da4ae98ba7178244ac9e6968f085240541d68f6722a936a682c95e1268257045458aa51ff2577499a8b6d152e417cac78b551b5154c68288c7b10b20a147fb827916962d84144828b183e215c5ee8c51146a4ce48868e3b109621349438a4914a2575c54791111392391cae08a8b154a3fe488b911f2a62272472395c120a2215c30a8c1f109e3cf442c828516c23fdc13c8b4b146a4ce48868e3b109621349438a4914a2575c547911115162a947fc9117223e0a24145951d1582577499a8b6d1706549c75782c32c3e0424958874f2106310c8bb8a9720be563c5aa96cb186210a49ee9015075a0f8c8aa806f06495b2e42c828518f631449ee96ae9e7b3cf482c5531a85a57847a493dd109e2a5ca8e905f158254c279ed5e110b20a145b08ff704f22d2c51a9339221a38ec425884d250e292452895d7151e44444e48e472b822a2c5528ff9222e447c144828b2a3a2b04aee933516da2e0ca938c51152e417cac78b551b513d5e7b3933322a936a663d8f4927ba5abaaf0c76f186134b6425815f00664222b2fc859105635ec67e88570c2a448cb2f92b107ea3d4c42c8eaf109a0a241458d2cacbf2164426884b02120a2414588572cbe0b6c1d884411ec2481c427806f21bd597e80a87c50856213cb2f88589a5b213c7b391a4ab731c7c1b99666a60b216421483a920293ef642b8d5f0f2e3ef49824d7b99fa307c42b91231056216446e8827104621344258d7b176656e469687d90fa61f6caf0841706f608548c88439217d34b641588dd224633f442b8c1f1af62eccadc8ff716c22f746288a352672443471d884b109a4a1c5248a512bae2a3c8888c7b1a5a3c7ca798c3116963d246d482c3259627245608e471c9e570488f8a9729e2417ca984da999fa215c426884b1a5a3c7c8c892b10c2a448c39e90590f26598c7a4885902123c4c21594f3169630c420b840b18f620ac60f8d7b17662f746288827146a4ce48868e3b250e292452895d7151e44445ce8da90e3e3e947668de7011a4d04af18ac12b82393cb0c4da9973a33f44268d2d23224ac442b86152246) (ReplayFast.packedGroup 6 0x292423f848318f61cf4424958d246a212c51a928723ae4ce47048ac114a22a3462895d7222253c472795dd223e4cd47828b6d224a2e0ca958bbf2c66574c5b48b552b1e2a5ca66563590923ecc6ed938727720d5c1a8884d04f2214cb60885501d220ac6c58eb31da2500403296351096466e8e3919b26c558d6b1a91e89b170c9c426811301d2214c91a884b238e034c8bb83f5210556364158eb32b195b0641586a10e223c9c4244f798c4a4d927d9c27910a60d6c9dc9155109201bc415872f0a4644c47d988549f7f3a7ca68508180de3eca675d08f19d64202695cfdf2085586e34a961a9a1f2efcae99632a2d72164789889720c945be8b7884aa17b156ca16531990ae1cf43fd920c9adf02346b7562dac5a214aa71d4e31bed362642c839f236135be42c870706b21c0ca028851109e35bc42d8d89263242ec42685ed0116022485e8707263221346b7885906b21c0c1a78cd50c6e214c8b580890116216c876901b2082215c7be95151a1d45aeb9b885727fe215411c916b10b63df4b5150bda40e3dc4b7d885728263df4a8a88592d62084c42d93b926b606dc68481d303b24644789842b0c6e214cb5193ff1ede4e2c1968854a8275a8c42d53199ade216c42885b70b6a536a7bbcf7710a935c639e93f2ac67307cb194d899ade216c42885771b1216dca6d4d89a80a36244288d710112022c6ef8d6f10b6213c42c870706b21c0c1a7931921da406c82088571efa1fe43fd951510aa50fc6878d1126da3a7a98cc84d11b215dc42d884f0c6e5cdca6d96a310a6215c81c88f70ff24dec6fa88552356448c74f4d7190a2213446c85771c1635c46b7885b109e21646c4870706b21c0c1a993b9280a4c6442c941307420e7c9035413a1da214446c8d6f10b6213c6c487070e060d4ca028857282621446b7885b0aee16dca6d5413a826410482587f9090a215485e90391bea397c9038d2b102e3efa85ec8510aee536a98cd1e32d721f14214842b084a190431b973729b63b4442988572072504c9ff841522ba37d442a904b28f212141938321065a18a4a2a90711bf61e2c8d184fd1091397e6888e5e9adf4ee44288d6f109a15dc42788591b121c1c1ac870306a65014045808910923d84b9b94db26322124428884d11b2213c6ef84cd217a175c9a790391bea11fc0c08f78a6334c6481c84fd2d8247ba6b7c859011602247b08d6f1b16213c0c08f811bbe214442c8d890e0e1c041ac86fb0e060d4c1a793b9280a40fc427885106b219043218ed123dd40fe8f490bb109a084c2f991912e5e5184424903f0bf647bc7ae96691eb621242668ddf1aba213ca2e873d1ef21fbc6fa8dbf1dce40d47118d812b9237aa6b7c8572e6e21326f5c7c11bd53d76b0f873d0fdd362e7c0885110b21c1c9dc94050bda42ec2d485ab1e6a214c426970723225cd442b94610ad248ea7c0c84f10b2538437d8d8910b23e046c5884f06b21c0c42b847f2cd23bcc7ae8f5b10a6366c42a87f91b2635bc6d692749adf214438387010e064ee4a0290351ade3b4442b8859280a438442691911ba2157cb994d8b875e0ec49034f81909e21649dc863710a63e044269707011602247b096c09f0321647c083af0762481a7c0c84f06b247bab60c85923225184b2692f910a95ce6b588f209a1b200c4038866a43b3b9442a572fae5e21526c4c84d10b23624383921d29de34341ac8703069e5ce4045884f2d823dc47c0885500ce08e48638f7d2d453e0631b8852a35f3dc44274d89a43a5b0442d521d9a1a2164b9c8855243a022442c8d0d2e6e215cb9c88550e0e362438191af0e7a46528d7c63710a6216468693b923221054204973910aa36240338359069e431c9c482392d623c4c215915d240e213c383870301d246ac7e98df69b1321640468d0d1b122144b9c8855243a16d4a6d4d0d811a214468690ed0e0e1c0c42c808b0112406c7b0950d10ad34366868643235e377490351af9a1a2164876808d10a21c1c38191af1efa56241d79206a35f343442c808d10a2019c38383590e060d3c8d78859075e481a8d7c85b1da2022c04491ae9a1f022c8d7d207203634a442b93ff218d5626ac4885a9a1b43b4046885100ce1c1c1ac8703069e33446668cd51a1a216480d8f610856109442b885b0c82190c768884f20824ffc7be943f10aa0cc41968dcf1ee234240da81b303a646ba686c08d06b20d3ca0287030e0e3432b19cbb322964a4cb194d0d9a1a34246888d0f199a33446ed90ed00ce4ee4a6d88591e2a36247b08857208247a442d8f7d287e38049ff90c7036a3e0469b94279fc2339ca13539bad46216a6b5d3b91a4d4fa68768f6110b6514c8205739ae6a212cb9b97390e0e4ee4a028eaf27d23624046808b1ad647a470091912736362c42b87f927d202340458d89280a361c38190e11bb23abc38383590df64ee446a856523d2213c7009229234a1cf4b518ee52d82377cb98960c9b17362c42d4d6b90960424b41863710a55ce69dc91910c6e214c321864110ae1c1c3808703280a5ce404688511da25ccc6c390e10e7a21244288d6b10ae1fe4a30946d0fde3b943b2876b099a3b9c339573986b247bc4275737a7724e6c8c85735a77218dca798852ad8721448e896c2ae6702344288ed110ae1fe4a3092ff22a63c64a36876d0fdd5cc6119948aa7d3))) (q (q (ReplayFast.packedGroup 6 0x39f434c90b6ab7335946b1963d10913f5622d8fd510b54eae1d88441075e10fc90393ab2b7245529d5d3ab265a18dc80855b9ab72437a808d3ab07620ebc903839d10ae1fe4220843f288e3edc808806720164374427500ba7560ec41d79207288e0e7442b86150ff210fc7db915724ea0d74873837721da373c80592a51f4e212c8f0802d256e3fa4aa7905921864ac471e554f8ed61d9475f4fa790ae18547d3500ba7560ec41d79207288e0e7442b86150ff210fc7db915724ea0ddc7d390ed073a215c3fc861507524eac1d883af240e511c21f8fb722ae49d47de96a51b9e0d74873901120160ddcaa796630882212c70791e1005a3b4495b87ef1fd238bc411882710921b8c73e8fd71c4635ec2fc85d3205d38be42b87f90fde208c41396a50c2a21346bd8e2f0426174c2e792b122de593ca614fa78f6e3e9c76a554faa9e375c7b083b1075e481c220843f21ba213aaa7cdd700b23d82aa1ce8b1d214eae1d883af240e110421f93ab1bae3d8402c9542a7570ec41d79207073a4c7cb7c884b2756373c8aa91e1005a4adcaa7839d263e5be451a9339221a38ec1d883af240e4eac8aa89c91c8e3aec54791110d321a8477e8391288e2e74766837b1096373c8f092b7005a10fc95283a910ae1a9c354844118a24b5c5a5969517ba2ecc30a87f9183e10e4876809d014226e44ec94f515162a947fc91172cb6102c9588f3d247a42247578e151502579c68d884d210a3ee4a498145152a4cd41008ac10ab6492aaa7d54f0d4e1aa41ce88570c2a1fe421c844121da4ac479e923d1d5e4d82aa7c20d2cb5426e6cd8d932065550e86e884ea4974dc4925565ba10e41e40a4884ca75710fc22083b1075e481c02c90dd109d4cb699683b1075e481c1ce88570872110421f90ed2756212c707965b22ae0dccaa18067213656e6037884ea757215c30a87f92d9e1edc9d58f532b72016475781b3040a596c428532d87620ebc9038441087e4cb41d883af1b9e375c903839d10ae18543fc8439088210fc87686a90d424c7cb5386a71d9a5a5477e96f922ae0dec87383911096478495b8fe91d22553c32b8f53247a38fc70a840b28aa213aaa7d6f910963c0483c954f10994cb699683b1075e373c1bb9157240e0e7442b861527460dcc8ab839d10ae18543fc92751f4e0e7442b915706e618543fc927507620ebc876884b1dfe21329d1d3a320ae212c95891e120f2553c426532dacb6214499682051e39596e1af965b0a4621227d3c8570f6e131c97c4effa3c2373c90392b71fd20ddc8ab88570c2a490c4248eff243e195c748565b86be0da4415965a9c13382452d910d267228d4519889d14b9487e90f8fa6ab730ddcadc55b7ab6e212ab64d6c910a9594eb2988569b0b167c6c2566dacda215a709ccd31c255bd6b7a884cad275a4c42c51859c4a4612b23d64710ad537ea6f8858aa1f1a6ca87533f83024cfa9a4d34910a53906720960ea473390491c5483a90621629f4c85b059e433a8d5c63727720d72840c17f21015c56b8a8854ae075c0c42b4f3d88223cf2974d2e910b15bb62da96ecacf359e4426522da45a21328d9c73f23655b86b708858ad535aa442856b78d2a5adaa53d4a710b13f461398fd09ef3106442c5663acc6215a92ed25d10ad580e13c9602aacb559442a5677acee2162b30d66110b152aea558854ad83216c82788f120813c1e783885aa52b085494a56e98f7a5ba2a5dc3a1297540ce8198848a4870a1c9215049a0922142b52c6a72d4955ce34d9572ac6b018c9c453f3a7e6216a796cd551ab6216c40b8f2c9d6b336c66b9298a2ff338466e9298a48b491442c515f8072457ab08c84b2c2245fc6e74fb390aa08fc197909ea48b21341ad8289051649c4145828906ae491414582891ee23eca922c85b23063d9c7b0527190a249c49224fb385160a244268fb319a23ad441596352d8216b487156c19f6609e442996350d5a21349dc835b06ae0d34b608f7910964d6442a80e91e9608348e380332e5e43b440b8f069d6b5bec42b53599efa1feca8a93629ef31ab46ed884d1ef24e1c4158855022603a4a00806526b23ad491a8848a6b347a49ac8e0111ee50fc8d583151f7558d6b1a87fb0b5a3ecc6ed884d04f2214c7bc938727720d5c1a8828b2d82215408980e910560d349f496a3246a2122b51c84b238e43b41fc83b12a1a413c37f84852d4638048bd88491ada477c6c556a390aa2134673922d1f063a7c0d381a921414fa62d68ddb19a220ac75993e92c9a5a8ab1acbb31f66376c426828504f2214c7bc938727720d6c144828b2d822e7c42a80e919a220ac7fb8b4b16c22a04b7d910f2c6a37d444288491392391c88596db221a2a3ca789111222e447c782919b1392391cb6d8849109a03a45a58853149248d442595c1238e475ca9e95e72c7e0ec4560958f266a314463d959d16aa3ed4b42519b9ba23acc768903900ce50048cd884b1c6220ac13c885327723ecc6ed8eb3270e3b446e8903900ce3c9c1ad835706a22134b608855022603a41a6944d19ce0fe4212842b19d23fd4104821103565692a26cddb270e21540748dd11d663b4481c806723ca513474f8d33065558d613c88531ef258d4540910f1f663344426828905165bec5d9828504f2214c7bc93b906b65b0442a8f0b173e376c7fb8b4b16c2) (ReplayFast.packedGroup 6 0x382454794f11bb638ec88891172bba3edc99a8b6d223226e4a888a8b20be2a7cac7949916aa2da4b2592030d7e4e7c5ce8c3127f5592e9bc91dd0ee657bcae9964aa9cf4b5c6c49206a7d70b7c2b485ed0ff616b427b85c10b8a36642e58d9d27d6214c3db86152dd21d8ca7385690f6e3af442794e110b1539e7c288271d8a1e4477b8fa5215642bc9dc94e6a5e738047c152cd90b61cf4a8654419e865102a2dd329109e377ca678dd29aff3df4236845b10aa1a849cd5545ab3251a285cc4f72171348e05f8d232a8a40ca75dc09b012e431a8e2c84d1fc221f4764501783023d12a9bd28b2a6e4a6296cc18925b14d369a690172389509ea1380e71ba5344e82c937328c2344c425568390960424b4153a190aa0dcc98e4d6da8c21f1483f5709ae12216aaafce8d28f140461639040a8bb216c353932aae13454c3fd96c09f77455476654ed84f253b269dd3b91e414cb63db94089c2b500c1b98ecca7e71044ac54e27884a10ac43254a98d0a3a4290bc15b01b604f290ed3b90c6e5b864298419007240026a9c76918614f86429871127bd3bbe16795ceac3742dc03380a69cbf37d483a5273a5b649ca725c6431c961ab43948e5f10b21c2c415884d10a20454046961b1ddd397e37e8e5ea67745fc98d5701974e2f0489593cd22665c0499d561b8436213a72fce5f2c36214c876873d10ae46c44264e5f9c96586c42986431cbe216413c914d102e1ab46eb93e10f8a21346a996e1022a487490b94a9081e51846ff91af1096215c70384c1011a389c9f992031ec210fc21c8e152e394fce9f995152659354e9f0884d0f8a586c42986431cbe216413c8d531aa245346aa88511a763eec42484cf2af6213cb84884f2c36214c7038e4b0c86216413c8d5528ba3784707884b09824be48d1946120224de27ddce5f1f76133c4244d3b9cbe215c7dd84cf10914f869f084cf10914f8642693e110a2392cb0d88530c86397c42c8279229a189c3948fbb0ce234ec20c884b109e5664b8453e1909a190c72f88591c96586c4298279229a189c3948115243a37fc338867d1a76381c156947b28c2106483488571096190cb0d8e4b10a609e49f0955f022a2132aafd2032abe389a72fc8591cbe1ca4313961b10a2214c6b693a102423aec32188170d5a21349009217235e506275dd3e110b14e8613c88589cbf586c429864310b215e44258419109a04246b686270e52480413c9078ae13215c356873d102e21446eb87290c4e586c429914d0c864804b848f071efa215403282c31ece3ddc9c596b11b9e0cb41988313062a41e47ed8e5f081210548c7570990aa0194b8497191cfe117c11c90a1061a5b8aa2ec6270e52480442b88531c0e09e4a2e93a129de3aec7078679109635fc70a94610b1e5aec833902d087a3e367a88f8c9c2b189c39488170d5a3cfc97c555b90aa0b0cb8a4fbbac36214c72586431bfe381c42c8279229a375ca17884d2622213aadad5b51f7534ee42986710cfa37fc1568d3aa35f53bc8d7521d899e2122996c205014d389ea0c82050af237fc2608e2700ce0194a8a932d24395026a048856a7c3214c8ae81151099473e40b93f311b6412aa32d5d328ca1a2c5ba4e4b9aa6355495c88489cc73c2c5e84f3f9e7e2122b0dd61b10a2190c42c8e630e12392c42484cf239e4f84aad4e4bac36214442c81212ab7214404688511dde556c4264f3fa50613fc6cd90349cc71ab43948e630c8635546a9870b25722122731c8592c36375c7318289109a21440469271109d398e426961b10a2023437e86430c4e1ca440b86ad022a398c42484cf24023cfc725904aa35f1104825561b8c8620ac295961b235e385442b88491aaa35446a992352af6212c703945b259a213270ace150c8620ac295961b10aa1ab4979873d102e4da40328d551aa221648d7914d0c4e1ca46eb8d53041a5144a7795e7109e3abc0698e692e5a2154a77927b00ca35546a88d532e321f3c9018f530cbe56b2b96d3f31efa5cb48638ce906b6481c4248d292af6133c8b586550f8a19f2a28c52b25e60834321961b10aa01948a686270e52375c8ca904b28a250cc9c18d17209606044274d179a2e33fc6e98ce906b602244248f61109a133c900916a9c2b212c91a8848a47b08f4b7d51af90aa20ac356852b25e6453432186270e52205c6eb8d551aa247446b6884d109621640849201235e216440b86ad06b602241ac8f3f1e2a3c4c42b8f6120964fcca778f7d26b2545491e8dcea35f46bc42a90ed1c2a43b442a936900ca3d2c1068033264643b49b4820d29de213cb969045087e5cba991d195209651447b084411a2e4c8a70ac857073a385482551afa02a104442b873d26d23d2c106812f2bce46bc144916aabcf01940d9946f08be411270ad4ef0b5a49eab96c20d10aa3df49ac8e692e5948f669490c6acb7212c8e8905aa16313348584ff990061e4ca16560d90b210a41d4907e9f533ea4b0654f5890652ca75dc859294e566442554c390b20eb47894ecf842607cc7674df18f8637c26cfc72f1b3d35ee29196949c5f216c1d495389c1f09e4a5350959fd242526f8c7351be14b96426842925c93e9e1c89028a4f7083493d557188e655c2805c84b01b6056c84153ef90b64c7c9f7503989e213f481c5613ac26216a808d20321314cb642a8d5d1ac6)) (q (ReplayFast.packedGroup 6 0x584a7c1ce771f05522e11b948a9fa309cc426842d1fa25ae44254da59b4a5292976c6870566214ab9bd4db0e5219c2928d16b24a23c4a960c4592581360e3cc942cae2721540309712a01f2384807502f9b1e40bc6c18dd49be715a4b2d53818d6a1adc42891d1270135be901824310ae468c39e90c2a8cb2da4ae9946516ed516e1399232a9f753eca2d56e7adce21429c4c85306ee214c9c48857109a45c49c4885702fe35bc80d884d10a237cc42a872f1056148c350973710a64e2442b840f02fa05fc73d8d6f1b9e08ec835901b10a2148c415884d1be62154acc872f29de47a42fc85fb0d42060437d871325da1fc49078e830f8219ec3148e251f454bb641594ef27355cdeb9b870a9adf21344288df310aa5664397882b0a4653bc8f485f90bf61a84429938910ae103c0be817f1cf6060401790671ade456c97687f127354bb67f487130df6483c7484d6f90a64e2442b840f02fa05fc73d8df310aa21344289599005e4264901900120ce2e745a68ac11e5229247048e3b0a4620ac54b91131c9e4d046c895dd266a2d845b691191e0a5b6c08c872f29de47a42fc85fb0d4230840c08c7b0e1635bc320909718a23fa4976905f25da400410692172699417e51990fd1e56417c52490fd1e5626e45608e091c762144291882b152e444c7278d912bba4cd4426959916c22db488c8f050e5e47a42fc85fb0d4231ec8e8939b0ffe1fc454087f5299a483cac78b7716aa2e0c5b4952b2ba62e9c5e0912b25362eccace90050a0237e45ea9033227a44bc2a79141283e3ce471a8b7713921cbc5b08ac110a24ef4802934f0a02440c363903321fe153cae588670c3a19cc6dd90c0a0bf417cb3596a92b1e4c549a6959d16aa019c9778de31bf23f1c7da8f972a5a54ac5d38bc122564a6c5d98e7d0db2152c8194f03872e405294dc7f50fe2483c5bb95d3174e2eec5eb912f0ffe26e44e490fd1e5656746fc913d227e507c71a939525363094881928525322a5c3ff87f1150256749078df916ee54b489e914b227e409c8978e35272a4a6c61291031e062f1cae68bc89be7214c9c48857081e05f40bf8e7b04864e94429836f02fa05fc73d8857081e37cc236824320363f640ce80dd203d4e26429817d02fe39ec0c0885129de1cf49c48dcf2a62215411c9641271205f4734885302fe373c1b78851105653bc39e818124e25c3c42885231056214c0c0884d02fe05f49c48dcf047249bc1b78e6929de49c474d833525fa1cf48f48e011bba39ec44f86b70df21c0c37f91d12cd642ec032949d26b63df42358da32c3e3d3440688510be617e42fd8f190abe1db43bf877920c251843d88feb28b2483ca5c8531215d3d367a68e072af53d367a69099212602941a98409276e03948388df5061e46241f983f71a46538ab87d041232a54547bb5641a6be212a9c4c84d02fe05f442885231056214c667938905be1a8435b86b510aa59048e8966b00ca5c3a9c4c73d02fa05fc44f818129de4afc4298851105641043fc885506de0b0c7d98f7d2ab6412cb0f884d023239ec2919389007e33946718dd322de3d348918df50ff221541618853109a148c7f4803f19ca40dc6e98e0101ca41c49c5830b28fd4e26429915b1099590642a81191096106401891972c823a7c8b7c84b0832056c86a568f987244d4b4754cdadb62a5ca665641ac8245bc0cd8199271159060ce819f271136465248e092db62a3ca78526fa9de21444159271259a0b7c42a81a303420e0486352718d424ffa6dec6711b7a19e297ec19d033e49b2a07c385281d514e873872f06c55276a4e88549d0b11ec742515fa2be212aa0cd5bd075e3bcaa57d61f102e52ba9f5c85927d650641bb8852a8331edc39e87fb0ad218543b193eb06fa1a9c1bb837328323e4476a84c5098e514c8d18d9d109a170410985ed25fa213a9f5c6a127d617b4428808d1d9a0a2c144884d24e2213a9f5c84d27d649bc4278851023e086c8d3541990a618543db84f70d76468c2638ed4a4df4fac3508851022a0234766828924de50629f5d3eb10a61edc39e87fb0ad218543b187952d9e1a8435382df0d5247446c88dab2346042479e8da92c823a1a9f5c73d1e921a645d986a117ba1a9c16f86a90ad21fec13c835f06ce21244e4838f1c8e2d84885910d1c764fac4288ac10b5a17b48e894031be241248c588230fb631446c88c7b152e213452496db151e4444a7895dd222a022404590ab183e5b3c5a6933516da4464a8896cb18624fec3d88f872c321fec2b4873d1ce65b3c7fd85890b26480c9e993792da23754ae4868d2161586651990fd1e562a2c82f9619153e563c5ce949916aa1afca938b692be94feeb6795b72c9750249018ffaaa234644a798f432b6d42ae80d91b0a7d71a84a0a4d919b221cf42b485ed0ff616b427b85c10b8a172c9dc827910a64fac3db86152dd2204c3b18ec50f223e948554d918e7a3d2462886a70d52474434c8bb30d422f7416f85690bda1fec2d684f70b8236644ed85c50b9636446ae8a971ac63d1ca8886a70d52474435082df0ad217b43fd85ad09ee17046cc8d91109e3fc487390331092133c98f884d1bb6500482487d129ce4faaa88cc1f2d9e214c5a692a51fe250541bb8b6121ce21244e48ac1209240cc6f88e4710461f6c267884d14925b6c63d931f24aa) (q (ReplayFast.packedGroup 6 0x213c83b885527565c5ca708f671dae115c229905322aa389c8b5884aabeb2124291940325ae214ca1596a510aa3f749d79446a0ef0b6ca2391fb2bc94ebe145885506e60b6c8f3845f00ca428418583092d5a3d849d754999092148ca0192d710a65264a018ddb1fe621242da94030a46146c28f8e8d109a0b6c6bd884f20ee3abc6ad92d710a63bf491f8ecd072221541be837b21615266a1596a510aa3f74a2396a510aa0dcc16d8ff323ce117c03283b1275e0c2485050b1a7560b6ca708ed720a6114c42594290212437ea1a8f0121053fce16d915523ce3fcc86f538590aa0cbc9c24d539862354c3b8867a99d742a4675541fa282507ab68c5d319f93b7e7be87f91dbe113ab0cd1fd109542a669c90a89e833b147a0867aa7f7215c9e885610eda4182a88ce01043647a2743c85505863eca709c6a121b5372e6e58ef6aaab202caaa547fa40618547fd4e2190b210a4a5356058a4620ac6cf525f871e3f72803cbb32525448e208810920294c8679494d69cc72e7c42a91411cc536be42b87fb0e7a4c646ea88e127a5517e903945ea29f1cfc8a78daf264144f689e8670a7174a1c42653bfa77e574ab33d2232ccd3bae31b86b5236537e67b0845f1dad3c0e2148f029f6b33546668cd110b63d847da552daba654b4a7f8df8a7af0e2410a93d6ae3f21541c0971ea91352247bb5053a46a5be46e855e585124554903805b21b93cc66b69058a767205cb855269976637f49349486a10321348408cd127663cc442453b390a24eccaf24f319e62414c9dc828504f2214c7458eeb2716448c4268e91099a46e46ea88e50c1e430480382792772497c35c86c11e0e11ec8f394b09e634204668828b10aa39a482993b9050a09e44298e8b22463a4442484cd23723754472805d06e6215476e83352182480c79854d580b64c1a803c84b0212401a798c85500ba3cc2840d155109e414ca5d884ca0a74ee4142827910a63a2c426938b1d220a24145905321024ee4142827910a63a2c74891232716414ca6a86272c0a19ea840d3f12d62420413c88531ada38846ea84cd109142068dc88489dd71dec3c0867aac0b3fa4b0284cd1091581616e827910a650b47be8857109a3a2c6ea96051bca388442a87b7109604246b68eeb22da213cb8a834b21015356829885727720a1413c88531d164e2c891884d1d223fa416e8849099a46e46ea88e51bca3884a6a87b7109604246b683e307c23baca3f916ca9ab184486086f1066a2152829d3b9050a09e44298e8b1d22414c2668848a0a7375442b827910a6414c745828b109a10a413c885327720a149c588570c22535495894d31096042483f93f11bca3a447f48eeb22da057c1f0828b1c2551fe0358324a0a74ee4142827910a63a2c8918e910eaa1d4c82990ad1ae60df46ea861f21821b0442a806528fe21541d491e7275951fe42d8335058650fa9c5c7770eea19ea81bc85902125832891c7710ed219ea85ec797217948be60f8c25245d42fe235820f06e242fa919c1092465338e42b87f92cc559d613c84069d93213476496751fc133961068f68a9c73a3442d53fd85124ff28dfc8570ac246fa8c4c84b1aaa35443db84c52cb541c60ed884ea76f2f1c3778bc8a75b0b1c9d6504d8f8617ec414904cad1f4e54b4754b9a5b22142735c1091cd6104439e8856a8b3214c01c841906ee09e48004feba9e257726a0cf5f10ca41fc6a09082a9db1a8416f808d29da0d7c429837d098a1edc76a4f4da406558a9adc3cb07aa558a941c6e525054bf67f482a31d7d3a6e35b9038a4b710a49f8825d07cd58d674f96351ba547168e2884ca82f43b4b0f843d1e0d550642b954129aa21543089416a97f52fc42c5513aa26215a963c857258e45ac92d9442a6d31cf49b4511d86e63eda88cd119223a53fc5b6526fa68243f2acad335223e2db47829594a007215c30887952699403e80790029a6f45547f84d2f9a5e34dc195570f94a2575ab20c85326160ddc7db534da69a215aa98c181109d407e42a8df726f9573639e9478ac3711b49ec53a590a609fc9d24f2390aa3c8ca12961aa47b215491e8d069f2f1fec39e9426a71b019c9c65443a886215a96ac8570e7e4b528a4cdf71d3e082c05c91489f6b216c8c08e74a62b2a8c55c566b8f4e1ea443355eb96c23fdcaf54dbb90ae4704b2355198ff25462a84c2df058e5422a9bd4672a6d43fe8e89254a69f3d84b264fbf85863efa87bca811e5243dab24c85316964cd4b24503b8bf240ea9ded3bd10b1343e5cf8bb310a62d2c7fb8b5517062da4a958d0eac93307c5b08ff716da447cb2455159efa545486353bd885a09cca5355c9a1da1f141ef878e9b97372c2a095c8adef5bdc42452f9a3424be29d6c47b27593ce69018f52a84f587c23f904ea38b03940ad91c4a2e703a48b981231fc133de73a885aad8b0e2ca6855b1a2fe56c2a54c4cd29514cbe42780ef19ce4cbcb628cf7284d44f66bc867aab3b216421382851e254a6e327965aa38f03a48e34e458ada3912a66ca33025a28d29a6d05911ae418a9a2c42d2689485e8769478a1eb43bc79490f4ac932e0cb244ea183aa3a82ad0c38f2b4150eeb0f943aa0bf1f1483f4e8588b23a128b4c853070200e48b44e8388b20b1c23f844ea82f505c42954a590aa0b0c8f851cf9d1a473ab09c6990d3a) (ReplayFast.packedGroup 6 0x4d069a09529149249ba7a1ca492c7537e67be87fb1ef542de3cb91a31cfa13dc85b50fd90ae1844a694d919d3e42829bbd4d72532568a683c3731a0d4beeaeb926b1c8d4b7e72192df25f53efe1c78cdb04ae3efa94bc7230e1e1c2a9b4d5a324d643e281ec105207937262369438ab43057c0ad95a0a4cb1edc9325521a2da0cdc19e9428adff2e9cb7f50b790aa202c85b4d519aa2536ca904dc590961edc6e255398e7a43b4a9c4dc38e7a38bc42c55d9a1ea53c2b7fcc1f173e2154b1b9569224e398c9e68bc12dfe34149ed95d89b8b13146f950ad8c2a1c4485654cf8e521abc36e4cfb952a568a8f8cd2707be52fa98ec85505864c748f88cfb1ba55a864278a971e522a7cb5050fba1f6374298dcb4d10a658dca95931b16d245fca678b552b564ed26e3c8271b8e37146e18dc91dea4da2aded5bd28193aae350885b08b63aaa723ce472a522924b1d53af81123d829c5ce552b564e2c5194feba21e3faa6c4ce5921ea4444a788d88a58f4b1c42c52f98d524be2728d0531ca154ae5c2952aac432e14b105527970a549a88ccb832c41501ea039118a4c3501c5b75335a66a4462ac7cab72b1d38267048a8c9a4738245474e3b9c1238ea886d10d151943d68868a8e9cb3443471d52f7a5ee396287cd2f721f1395697b8a8aa6834d0472a510ba682442a723ce471ca945ce8b9884cac831edcb2055e58586579292dccd324b558d6b1a8854a65f4cbc4264e419c8243d2a20d44110ad34866908d229f7b358c7de4eada1da3ab2a2fccd328bd473e8e7885aaabf557c42d52739ab649caa0cd41910b543ce72090f2aa1f18dca875555aaaa2152891d12310b142f63a090bc9e073c0c42c5233a46621626b8cd7110b539d673a885aa01f403c4294e9b8a3a3a6aae6d5cd10b53a86750884e9a3b347442d55158ff25452742c2c71d09516ea2d8858a71f20249c7540da81a216a996d32d10ad51766ac945ca81f0844a074e0f9c1e21627fccff910ad49c6938885aae175c2c42d533f87324cfa792cf25109141b642d847f032e0b8c7bd52fd8f8a4bf2722c7411c89471e0be91c6a35f43b48d74ecfa8063b3a8d9c63523655b6e4e48e472db62724723910b221a41b45609260a0db213442c9401109d59062b491a30c2a202c3b152f18c6e4bc2930d2612c8137ce42585ed1be5522616694889fd744447f55641a9225904aee4d89abba52427f5cfeb2921590654794f0a3af475c88693412215475e8eb9640aa372b04561882b282a2162829ce4722155c7e42a8e692e3d475e427885928022132b20cac12c82393aa35c84f152e3ca498a5641952e213c71d8f292225498671d8a8f22213c767048a811c762a348884e0d9efa116c783565588f25152b90d5992e41509e39e94269a8321246a0931f2caa383478e87dd0d4223bc35486a705be2164930884d02125a4c42993ab20fa479cb20884ea16350a48415261899e216420c88971e7a105ca30841110a64b6c426885710a61854911966320b23abc42c926110a621649d591e72c82213a930c793275637c46bd8ff1264a439c1c5839124c2363c2fc884f1f4a42c2b20d1c72c8135064278ddb2caa383478e87dd0d4223bc35486a705be2134b20c85929c2215c0848df11ece5a4ca3f91552c8234dc429966320fa349c76b838b0722105ca8594a308a61e4c8588d411bce3e9279cd5d32a5a4c6c8bf90f0acab2164b2a8f1c9c1b3c743ee87e10fb623bc35486a7109e383498f884910b259748e8923510a63ce4824884d10b251ac8eb4e0d909e3834b7c94e110b1383678e8e0d10a6213c78e87dd0d4223bc79c9053282a2162829c6a90d4e47443f087db20a53836428808d1c1a216279cc58d0b222164a708f391ff5414e82488489e3b212c78e86a120a62164a0a88532df2538442750539e3a212c3f087db0d421aa435382df1092216442891d120a621646ed827925ae55dc7f88089011640aca8d920707160e447b0884d1c02213c6c4919108fe215c2048f1928aa41b2829c85320a653844274f1d9e3a214c9d788590d425052aeac4732ba94ebe35088591e3a214c13c8b4d18a24c7c6eb93af16c228cc99c910d1c76212c3ee87e10fb62f7434c8bb30d521a9c16f88511582474496b8ff126820224a01902b07160e4494b8f6126ee38044268a49109e2a5c6c891b11502464487e8f291bf2060488991172bba55dc8f28a891e8610247958b9d28aa541498b9371263649f278ed31f10961aa435392db098a3c7498f885929da514278ec85123a255ec42454ed823a212c4278f6729c2455442b861529d9514698f86a925b6514404a8205031235ec78e54519096131435486a7109a51448e892d8a8a337fc2678848a75f1a849d78858a8eb3abca214fc39f86214aafac9db0a9e276275bc7c508523ada756c3971d5a369e6d38e92a9333b1443387c10cf549f699a91191e0a44945b68b8324f93fce3e29123109936864298ebf232235cca308ed4ac830ebc21f93ab2c81511e99296b1109934c611d8d30a6c701949b153af85b64a926bdc8591092148ca0192d710a635eca1596a510aa3f749d794469af735ec424852328064b5c42982db0a36147c7468ddb0aee36844258ff3247e21549d58f3d23c535ee424852328064b5c42982db1af6213428d94991bf657d46ad8ddb28ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x212cb67839d2c263d54b675613ac2655cc4245613909615a42f691892d9e46d4b2096132ac954965d98849099e54945248849298a47dc16d966f075e0ec4af2911cacdf3d54b6794c502120b6c23f8e75089e3504179966f1fea3cba8fbd1f729ee49e28fbcb9d2216396452892872bae43d488891f71582042416d8bdd0c2a202cb678a3524de56aca7e95dd222a560487683af07624eac9e98e6318fa3d1c6289648ab030b6c30a880b1cea48246a08d7b0e7a41dc6718dc7241a13dc8d095812166374438e8d9d20321584798552590965384b674f318bd21702906d3d323463a2c9068f311ad654927fcc849229e189c30a880b099e55ccba391b52c8e158485e91bf2cc61ecc7fc8e7d234613dc27f8f910c92194c7e287c325523e942e290b8aaa7213cb8c880b2326554c8e08dc52e324fa44274dc590963714b6791b5073a59047099212a7d311fc7f4884905b65314b0290cf1ece3d82aa9cfe91eaa5b3c425847f10925314b02955327d142c61eb90b0aeaf4d04aeb8a351ca21edc87e97572c7945960469164a53f0ebc1d883f92239554e7da83af2aa55c6642a82cf1fd2213c7aa847f1bf25c64a62929f2c9a2152b8cc85510965cfc9f490ed2e314ebe1429323275e3a627fac3731e2640541448125024604a47fa8e66a53f0ebc1d89552a96304a47335037a56258328dbc859236e40dc425884f08fa52c4b67503790b20ea42148fe9206e45ac084840b082e0a24427847d01de0b6c922929f1e5e048c8e4920722aa5a540378d45233946de42a885907524eb2b8cc85506e6212c3db85691ea60194b8c52219016185491187110d2a488491291b6aceb0424b3a54c58516461a679c9c91c8d5cb64258a3325165cb2a3ec85b102e51f28b0c8592e4251ea7f1ceff2d3146fe42b8741237d49a65aa8bd516d24f6cae99268a66321642088855048646c41df83c526623f8c8b08cf3298a00c480d575f90b61cf476593b2aebb0dcc90382851d315d6ea968ba69d6f294497d508b9fd237ec8454da7a2463fcc7468da71d6d5d663e2842d0cf55d5e6af8d6324195d562d6885aaea7216c3ff85ad0d32205c9ee8f0710ae43b48d84eff952e3bfc42757519caa49acad5566981a63fd2b50d0532bb25d3c9438a331caa5a82acad5d91b125774aca564bac76592c51a531b983e2d34a5b8a97109e214c5cf8f05224a4f34ac293db17aa2efc98d92d91ace59a454f564bac7628cc2c1964aab93572483c545b90b620aca2d93bd10ae212c96685771d65438e2d6882b21c55d3ead596a0aaa7481c7748f60a4370a1490d4f39ae9a3ce26e0cdc12aa55d3654f93a2ae974ac420896c7229e215a991c28526455d26ae99620ad8f215c30a96c6ae474d347be9722a5c75964971574196aa5d0296cc84f169a52dc96c93a316a95d1e2678e709dff56ac77f5745ab56581aba1cdf7260d3ce65cf8b5516d25d04b8093bf1e724a2c8785741a4c24b628d6c2c323595cfe42b87b710aa0dcc2b487fb00ca510cb8cd2032e315cf642c8fb707424642b9dd4e710b1537e42c840f29bd48a656093a29db321641ce8e83254d46b696591ad1db2063c8aa4d8790b64c7c90a5733a7fa5ac2870d1551e293a0e8fd8e829b5b2154ad58e551d6a45fc4ec846d263937ae42c93f125d14e5e89993969b031aa490a570190aa2e7cb80520b90b2573c9059190a78f1ec4b814de59466391c42595ab2cd2395475a917f1bca4f1c6e94dbf90aa0b1cad58eb522fe117c74f937d047e58d2b34d5ab1f6654da7f2c85907523f92953c859073a4a9a7aec2df0e1620ac16d885aa07f43b4a794f818ace50b2b19ce7b29e5347642d873d1a3956968098c511c65513690194089c63216c68e90430d6e454ab42c08b256958fe42a824308b2431aae0cc7d1af631ea8cdd61f1ea234526c5c63522a15c6eb8d8852a3c3212c6e791e1259d56f6ade885aa67743e4a6b8b4d10a655a499d8e1aa2f70b6c1b34ced90a600e420c96e119da419ab51d05314922942b07cf851a821fba82bc84f152e3ca488052e3ac6e4b8ca9556bf9e525afa9cbd3972de53bfe54f93a39e52525ab47cbbf224e2f549e693db2d1d507ea0f8d049c7f04644265361a25e5a3a925d0ed28f1524e8028bb317754a76032929ca10b3a6cb73500b909610448054d1ba78e4a62991c859085a45aa67fc4592199431610680df08223b060848ec0a583212c42a841120164b02683cd0710a94d96a01835e9a2f33348c08ff4a0ef41dc42b94e1109d41de83b8d17076210fc9b2874b0c4a37746ac8d4124e6398c4294d17909e345c862964d10a9345e4279365109a1d2c6ee93b90c6a46444299461081e060483b92d11d5e3fd4a195077a0ee21527e3cb571f8d41de9b2884f2c9a0ec46ee920720ed3cc67f98f30a6cb18946ad8d551d66464c8ff936510a621541b780652e31398e13c83771f6d547e208951ea18b3504862541fa83e398a9c1d5992486212aa40c429290145463049150a867481c96b53c1823621328cbc84b021210648cb5675883259d2a4dd49b278133a6429827922d156b6b4494512a4d49ee044933cae5b58ecad155e7aa6e568a96cd6372a565146a7f8b68a4f30e7423f9278a9db11fc16d8326a4fb064c7aa550590ae15a440487b528853cae42c91551e4154a642d81812819) (ReplayFast.packedGroup 6 0x3c1442d873d250e1fec63d8d1d152e57643b795dd285a52dc2b385692bfa28d491c90ef21e22d54a3296fe9c2f21540328e17265948be60f910b1cb243d48888e4f223e2e7c7828bb3224a4f3493795ab29fa5774a5b9637177e2f549ed9395245e341480395d316d23bfc5aa570990b61accb8453a79c6226e48858fe9109e21245248a512db213345b092872e32216c3fd85ad18f62164a6293a7104e208c9338fe92e322164a628e3110922344267885b0ff616b49598df910a61cf48d9970b0ede50b42b385611ba250ac6ec903927e2420478f52678e7a5c2caec8817101a499c39e8f4910b21feca3f8d030ad24e7442994b12d9d340e40b910b14922944b6c95d91862208c628885917ba396487a9111250e28d4937974f222a340c4dc910b14a25b64aec8e5921ea44449438a3524de5d3c88a8817152e30c4628885917ba2d84b3094df2a36307c77f89c9280e5964b088ff719c65a24aff8fc92d5d340e4298b4b19fa4cd42ea8ac11dfe5a6460f8da92621499e42a91ad13922b046c495dd1c9a3bfc9378e5b146a276cadc969b2bfe17b42b4852f0a62468c3e087b1206241842bf926719d1393642c8855173e31445ee94072cb23c1497a960b1b524c4297ad6372c565d02a58cda926214e7642c8f3d2cc200e4a6f916327a65b3c6ea94591ff637841068d2922da4e74a19561186ee106401c8ffb1a5258429d3d719259938c67f4884f1092234426784cd2e32216c3fd85ad105649142918e31290a1a8435a86b71d6621546ed856106e64e9cb8c885b10565214350885506e63fa48c3884f0b5a21642148ea71e5e38048ba95a729624bd29d3c859274e17b4a88806523a23c647268d02a74f216c2d687fb109220ac92294850e061f54350885510b2442c5248a512db2576454b8e9713923c2c3568e5921ea44445b0928718f628d4937974f222a4e9c3e290211ace35948dc9632a0431c0c4158859085626e48858a4914a25b649438a3524de56ac54f92450b5a212435088552b2e314440989c91e162e7c3568bb30df20b7c8c3852316c24084381882b10b210ac3e287fb0faa1a8442a881300721064abe901f1ef235cc6d7942d21aa1e443b5816325523d04bac85f91d2940864298b4b1ae64cd4a5b8f05224a40844298e010436051c8ba917924523b14687900f23e5408681091491b5e535468753a798a22e7c5d9928718f6216c4dc8f151c1e52fc9d38b4b2b724cd4a5b8e411e0a449468754d5ab7239028a4c8551b524a549038dcf22925352807ce07201d58ce6748f78a90b216c3fd85ad2825340e681908aa03f21541c082df252a090c80f8df7290a0efc02d9632ab17540cac5529f9fb65b2c96b52b3883209e496b96cb256537e642c8429072e448ab8cd7190302213ab05cc1f17663c2cb055633ac6621627fed3211f855b66b6c9340a0073c4ca5f8f1521da400a856d0ad10a542468489298a0bb3f0c89f4d738e2e4e3a6bccd791ae64172a32cb4b2c5a5194a6b8b611ffa10c4b3c57199fd25c644298df9253e21648ad8e811096212426684cf109e15a442c8279297a0ddc16d8ecd08fe0d9ca01808907220e2c7b091911cea482422794610812105439e92d125f2114c8e8886524aa37ecb8b4e8190a6216413c96611d023fea94fd29f099a212294fcdf92e323fa442484cf253e21641ce90ed232652b4291884f101611fc73b884f08fe21641d890ed10a6464ca568523101600e48b295f71ba2158473c92f30bda47449fc9263206237ec6ea8e0109ee3e0a979c85310b2106401c83af06ee456cb084e77909617b42b491632b5237448e893f924c637ec6ea940109ee40c473b92f2a53f5c646fc8849253e212c2b485ed109e214c8c984cf295a2164405847f2b5246d46e891d11bb6384c08c81152aa639ba709c84f1c264dd473a5585983e30c487493cd16ea2ddcac282bd2bbd43260848853083200e41bb82792dc2426490193d3219157de42c81090832202c6ec8e1d1cf637d4a5395f721aa4d4c2b495a8abef050cafb537590b220ac9ba94bd04f2349c9fd55a989ea387473b95a8a53f214c42c827929e537e66fc84cd109137e642c884f10aa37e4167929f109615a4b8c885307023fa413c915b1c5202247b095cf297a4644a209203253937e64248855058e213c23f8df92e324a7c425856910b2214c1c0964d1fca16b44158065087249b46b78e9b280241dcb734fe5a96a2152ab3d17f2bf94c8693795a326413ce6519934110962d344298e551e714a7e42a971910a6216494f8849109e2154b8c885310b23fa48b282c708fe3d546fc956704f2216442990770e7a20ac2d68855058e148c0848fe5083200e41c0919126be5b84902843924065c4c9e9916d26a64d546fd9327210a4352ab3d4b510a94a7e1679661253e383aae4d5c923213de608488531ef200e47fd827928b2480cb8d93d32ace43266ea8de122da43526bbcd771ae64322aa9c82b2d5159d621483a92ce95c66b8c8858a36f1d9ca165719ae3213344245719909e5c648db8fe92aa63ccca929719109e584c8db9719109e554c7998fe9298a3fe4aa981092e32213c4248f55059e453c30a880b099e55ccba396471bb64f3c1d795e522394f3eaf28d269ff33fe41ce93cf295e3fcc42486270c2a133cab991b50f1e42dc6a090daac27)) (q (ReplayFast.packedGroup 6 0x4d1ca7e95dd266a4c6ab99c8551ece5cca6e3c1092782212c42d81152aa6212286cd719276643626bbc39723614366b8c90ff21b22f7442c81092782212c2f68d77137228cc9a08569022a2b0408c811318a2216c63d910b176638949528b611b8e5c6442c90ff21b2044c08c8e2502124f0442585ed1aee15a442d87fb0b5a2124267884f0e7a5c2c3b787832366216413c92d72d96482a8d9c85323665904a16925510aa3764b994dc798623d2439e92cd1b8e5c2c4278a972bb23624411880d109257742678a4924de411c3db8ff72c82416c88f8855173e0dcc7858f05139244949a58b4b1b5a5922823c9b910b24a944248b6117ba4d042f68ac118a231ec42d8853169a5cec96b9335296e307ca0190471392462c298955d13b65a248748e5516d22a7c9c34dada96e36b4b1b8a9f177e4e8c934534bae7619749965387a7462d5286cc85910b61fec2d6882b1fda410486c8747270d5c761e183bf2e394ece42d873d276543feb8c885b1c62212c42c90ff071e5664142885526960b0c95e92a528064e04a4250ffae3238c442588591372442c519934121ea3fa4427884910b631ec5b084cd099e29249378c5121fe0b7c9f58855173e0dcc78589c92a362f74753873d2cee50543db8ff72632385c9968de12b720cbca0086092ea24a6456094fd247242f4aee965925ea5b6c32e911b2d12582c3598df2a82b5c6442d884f1c62212c42c8849099a28cc5b084cf21fe546c9f5885500ca0dcc16f885304f23fc4a0a975f061a376cae8927ea82b5c6442d8fe9109e38c44258a3316c2212426684cf21fe26e49a08a4924de216462893eb10aa0dcca8d8bdd1d4e59dc42994151582442c87a89c905be3794a7e95dd2db62d3499a970917665612b84c85b27d6215478582df0b5a31ecb848bb3263559de42a806506e60b7ca8196772e7a0a2c9884ea7a7d62154032837305be17b442485ad1d4e10a4ac5821f1e5e4a7c42995b10e8a1f5c3a3942b2331546e42d88490a4650049c050ff90922164524926f268215a442d87fb0b5a442ca4292cd21fe216c4118827290a2f7462889b924de21649a085690ff616b463d910b1e921cf49ee92a1152e57645d9880d2a361dbc2149265253e214aa8dcc312c82214c5a696db29be546c60f91632bba4ca499a94b7139244ac5ce95ad22fe4b8494595fd2aba5d44b44959121d143fe39e970b2bb2205c5d990ff10aa019416183732a0659dcb9e828b262143feac287b723664c6487f942cab0b21541618f0b06e62f746288c7b10b6214c5a696db2a36577499a931b08524a7aad8c85500ca385c99691a9240611ac93655ada2164d04aec95dd296e307c6188bb3152e49bc77f8b552b5a2da4b0590e92c425574a96969b21e144aea5b8c1f18622ecc782912b2b623bfa895d4b72e822d545df8b6922565612b20c73d0ad21fec2d696a52c82499487fd3f70eda43faa42c85b10565212718cfe9109e2124b8c885b0ff616b463d89b922164a1c718924310b20a142168e6b18a251ec99193bd297e214c5a594c32646216c1428e6b085a16b44158ea3242e3e5c42a95a11e5d530e5ee92a31c4a0b6416189c91a22530ca8e8855173a551456093dd146a550498097571b122a5cb1e8e492d423bfc99a974116aa3c14b04962d149243c2718d2871fd2213c424971910b61fec63d89b9221639645b084cd099e23445248a512db243d47188bdd274e0b7c9598c311e921cf442c8c512a2621545cf83731e1646b44e48ac11ce6307c72687d121fa21541b988590e7a1fec01c8e0f08324b5c3e295f92e9e36bca078065265a385c10693b1240645dc75d81af0279503e6f090d51d0e45b287ec85316963fdc85e8a350f6e385c87e93011e52503c8bb8331065a58f47978e9d1c4e396cba882191c32422c7158bb29c9b39cc718884f10b23fa4b8c8849099a133c46893a72566544c42a91ad158227247858b9f298a31445ee89b92216292452896d916c24a1c42d85ad18f65c245d995d91b125774b248e4d04f23bfc70a926f1cb628d44ed853123d142f65cf910b1cb243d48888b4b1c9e2d844298ff7223e3c1460f885b0e7a3d2461887fb18f649bcad594fd2bba5924a5b8bb32c6e5d7cb808561217a574ca168b690f2a2d54b1e9238ae9f1cf470787c52bf2216420c80392cc251647fd944f240634247de8dd51bc245b4106813c9ce7213c42c8fe9298a36a4988551390b2212442d8df10e7a442c72c8a4914a25b6487a9111250e1fec2d693eb263e4f74a3f8a351bb6158493795ab29fa544c42c94c51b524c42a89d3d32186544c7398f471baa1e443c9944f0f664aa4ba78cfd0bd23e946f49652ae9f3fdc60f92872b562ecc62888591e9230c45ee8b6118f6347454b974f0ed62a7c88a911f212a5924b4c8b9d235a48a284ac8591c1e19643259758a89f21644298ffb2cc234a4a1952b3ae32216c9d382df1c622f748858fe9109e21245248a512db2133c2668b61250e1fec2d68c7b0e7a37c442c8c511bf24acc2148ea7289e27244298b4b212a3cbc7008ac11fee057caa490ef10b2216c35386a92d8e597c8f850ef90aa0dcc8bb90ef1046385c51a922f0db65d7c35986b10ac250b43c887930ee6468c92a92a90bb63c92877c9b9221639645248a512db243d48888b4b1c9e214c7fb911f173e) (ReplayFast.packedGroup 6 0x59e46e98ef9270a0e4c1c6846308ce42c2862c859208e2124429884b10ae3f6c084900b218a215403293a09b1b2154425810920160dcc16192891b1a3efab45c8551096104408482c708b24e141b9968b231a21e486a4fdb8a4620ac6cf5635a2de58d2781d5031e05467e2148fed2702467c7ed56399696214c5b08ff72c715a464ed89d924ae02f4b484f9ba7063894952559d858656741c782852d964af2836c5cf19f9360e39794a8aa73215c0778ccf24b654e46c15047909e411ca5a8854a08f213c823885b10b241b47cd885910ae213c42d91932be653bca568dd724120b841718e6d1ec2345c0d790d0abe7216c16d8f9b10ae2164af9811921fe375cade88490e5e464c291884f23de43b4405885b08fe15a42f681811dc206a4ad490731ba2477ca7291bca0db4b5c16d808b01123d848f75209a9de216c23f885924123dec7b0806f035241caa72ce0129c957ce42c884f10b657cc42c885b109e11fc1d78f61230241b403781a920e557ce8f782e11cda460468b81af21a13e6e823885910b60e748d84eb996d2574c6e38d671f514b4e5b08b5516d22e745d993352e823c1496995d31b8e3574aa48fad2d1d411e42788532b7a411c427885b08fe21641ce8eb8a08f5b3ca5a8854ac872eccaf5914b2c85579eaf394d6a9d7216c8fd94eaab7b216471795bca5831934329934cad17212c084968b258156f6ade904710a935ce4128d72a7874f0c7cd95f2ab7b212c42c95bd0212216c16d9361109d56f6ade885710163d2460f8c31146a4ce442c884b021231f442d8ac110a62d2c30a94ed17ba3ccc16d8b611fee213c23f8fb521fe433c9dc8ff118a2565c1c889c91c8e3bcc87683af27a63edc93f837b173a54c45d99595178e578c1859072a19f3ed442d847f1e660b6c42b88530c2a202c8678fb51ece4552867cff121ce3a4477990ed075e4f4c7db927f1d16455c27b909b2aa954c6a98885aa9db56f442b88530c2a202c424885910960424388884f29da1cbc31b90cf1eba49144274f5d9eba43b4b3193d327c6400a7aec8530e2218dc291872f1eba216c23f8ef2a7c713dc41288290e22148c38293e32032366c6c9903aa19f214c38894ed0c6e2124291872f1eba56f442b884f0c2a202c42c884b0212216c7da9245219e43b41d793d3240e400c85687c507e64fa48c3802d029243529f4c859075e18dc23f871110ae18544058f61230201bc77493e925925ad2856c85921da215c8c988530e221cbc29186370e161a8c9228d730c2a202ca5f8d13215a4f7cb2386811ad2476a867c85723261c4439785230c6e1c2c35192451eba216c23f86151016216408490cd219e464469393251e024974a219647237215846eb8d511ad213dc8c08629216a426c1799554a007214c80187c5237153b642d884f08fe214c38895bd10ae185440588591096042421694ed277218f431f94bf2d8e36ec27a86a31c3a0b1cb1754ed90b6213c42987112b7a212c16d838f10b210b442b88530c2a202c0849383050a4c8c9d790031ec20dcc964806f29d9400e42b88530c2a202ca5f900324ba432aadec8591096104442d839d1b52464414595bca6c358a477051199fee57ac5d996892232452c5df93db22524d82a43ce4713723952ba8d3cd2ea2521c6e395d2aea330c45d993cd290e574c6ae8fad21d65a3ab6cd10b14a25b6472d97512e994716161838f1b1a471477c53f5a7ea363a823d4b5109d424694594672121452e5d9914aa9670e3c92194b2a3674a5c8bc8866a8a30f4c841514ba29651445df4de5976644a48928bbf1e162e74ba05451a2325144b10569184825a42af1d5e303ba4dc2b47d40726963c14b474d53a1d656526d6d54b2ded55fe5b08b5516d22ecc99a94b726963c145df8c1f176644a49e6957f21d14e5e524926f1dfd55fe60f88571b8e3574abf9396a4631964748548798622ecc5d3914b17764f6c9ca9487246234146208c4317a21e8c1f89370a6a32ecc5d3914b26a14b4e5d98bbf22524f345ce92d310a9558e13a9562a72f43ac9cb534b96c2596497a571380da0ccc71655638072107c11d9562ab430dcc16195a102be056ca1d97131f7d512616d82df24295ad6b5a9448a0230b4c80853bf96ae2da49df5533ac5654ca7dfcfbf1ba55cee6b28d672b9541c655690711555359e6708cdf293535766ae8d5f2bd935966b28d672bd9371e66b8cd929354366b8c885b0b5a43fc86c82df10b2044c9e08109022a212c2f693eb1b8e5cec42490490fae4d2c70b905b10a94d2e87f885902125c6442d90d92e76212c9f588551b8e0dcc032811305be214c13c8ff11f6e08e4186909ca0b70c3482d4e1790aa0dcc03293071c2d416e7ee80891a6d5ceeb8c885b21b243fc42c810910964fac42a8dc706e62f744dc910b1cb228cc9a090f522222e7c9e085ed0ad20454560811305be16b463d8bb31e164a945b08849139223448248a490fae3144937973b0f6e3fdc82d934b1696393c88f8f05224a213c7a48dad1e9204249e0884b0bda15a43db905b1fee045462885ad20921f5c5b093eb10aa3c2c5cf8a3326822b043fd910b2e66307ca16932d2b2a193c3228d529b5b30c454b95d92b2a57746d68c1eae77314442a837313924a945b08f0b17ba26e48858a33268243d44258853169a5b6ca19973b1bca))) (q (q (ReplayFast.packedGroup 6 0x38ec42789c920a6294497d8d232222393c88f8f05224a3084a7895dd2c722efc54b885922f2215c1b98df118a230c46f793810e5e18dc7ba89b9252e5294a97941329c2215aa09cc7b28264d443f995eb29322d5430f95cb2db144e65ee93db272a30e489c8f5518f656e4a628a329d3321541b982c31ece52ec9849155047a44727aac85506e60b0c1ce84591eaa3a0c0ca917b24fe45f411e830726f93eae6c488551092411c8628859085a3eac39e8e989f5721646c488551f56215a74cd25f05860dcc14292a51d32554c4159381011602249288f612a193eae7d582c328f6044cbae525f8a46497a6c4d0c510a6212482388590ffe5664b7492351b1230842b4873d27d649943c8879321b2590442990c510b2213ca7096ceac835c2cb20954f098e1a149564d8990b2213c42990c52d9e3624a708c7a9b1321248238853218a2164acc960517ba36245ce8b611fee2b045a58a491392414c52892fb109e5b3c6288de52d3258ec7d65699946653166d4841102123d9ca5d820d01be4c448aa802d298a3c546a9c14902793eb67d68eb51dfd3eb6b6793391f5a519c9378efe9f5b30c45d98fad1aa5379671d8b4b1a4653c488895dd222e37926c4d0c5208e212442c884f10a65814b6782c306e6362451984111b525cf414593109b133c2c5d98853218a2164acc8ff716c22b048238849109e58144e490531492294497d8d89223e2d2caec95dd296e5a24892837305862f7454b96cf18a258ecb4c90c510b2213c42994e12d9d5a6663d96991dfe3d9ca5d846d1d6a45fc8aa8fb7047a56fab4ccb61169652dc42996cf18622d54b4c96431882310c7e183ef07e21e8c3d095fd2a6e26e487856e7ad4a5b3cb7394e11b01431686288591d2e215416192a5139228d45d98ac1109e3144ba88f491b1a391c99c8b4b1862307c5ee8f0b173e2d844298ff72b2a5b4463d564997ba21547858b9f05864a94ad594fd2bba592463d96d19ece59341d783b1240e5caa74bce9710a6411cb688853208e5d446c6873d0ff63a5c411882710b2212c084884919fa17a42e78e311b5a16fca164d8d90b2212c4278da91b195d4642c884b109e215c6d48d8c9bcb2d845a58b5516d2214c7fb911f1e0a2eccb1c8de5177e5d426c6c84b02124b3c9884e9798623a5c7a48d8d183e43145ee938310aa3c2c5d98b9f15822d2c51a93391cb2394c87a91111c9e214c76c8ff716c2447c7829125279a44cc4e4884b250e5764aee9639177e2f549ed93951872312496f8eff16aa57ac9498d05184a30d46228fcb1e223b4c8098c511c654b7e524963a9a2f0ec468b4ed9a18a21649c1885505864a926c6d0c510b24e0c42a82c306e627247858b9f1d2e2b045a58a352672396472990f52222393c5ee884b02124a1c4298c31109e2ecc8058d8d1db24a245b08c7b2936447caec8c511e0a57748929639177e2f549ed8dfd25be341494995eb16aa3bfc4dc8e4913b62764af480bf017a4c741df846308ce389c89153839d2e3d245608b4b146a4ce472c8e5321ea444472790c517ba212c9438c312bb2577499a9383183e53dca7d95c118a229247f154fba08e214ca7b8e970c2a1cf49c18ce3183e2b045a58a35267239642d688491ca643d48888e4f2bb2577499a87fb2c1e204c40690c51e922f7442c884b02124a1c61891791f4a4e3c76288670e4e3144a418c7b2d323bfc524926ea9071854823873d10b24eac87f954f1d2235ac9a654f7a18a51249528858a707216442990c5270653dca418c511fee2b045a58a352672396472990f52222393caec95dd266a2d84a5b968918f62f74425928718622ecc52494fb1dfe2d546f295eb22964f6c6fe92df1a0a409c7e18bd117762e9c5ce89c92d21520e94295471f615a4642c884b0212402c54b884f250e28d456089b92d2243c29c1c859109e0a149c19483073e4c42a7dca3524dd3a5e5608b4b146a4ce472c8e5321ea444472790c517ba216442581091862213c5d988571842402c74b8855173e3c2c161837325122724a4d8d8d16c2447c7829125279a3b6463d8c51152e5764aee9639177e2f549ed9395187244e4adccb4b10a630c45608bb325be5bcc6828c4925263104621936b2bd60fbc3d095b916aa53eca4393b49db3215442581091db1497ea01925e9fc749bc7f14e97958228d499c8e5310a6431442b8e9729ee5764aee8c5118f621644258109201630845a58e5921ea44447278bdd250e30c452492d310ae21644258109109e4b3c7b19310a5a74b4c9378efea9ef512442c884b08220424427904708fe35049d594f72c024a9c8918da923f610acb3892072556113cb4a942928a13a5e42c884f10ae0a149c19483073e4c42862c859109604244298849208e16b4415852322f243146b98e971be21cbc31b8ded218a214c4258e97275d37b6a548ef5a08e1fec87f8e910d0219fc3418ec51f1e476c6d78ef5213637b29d7c859085a411c3fd85ad0e7a20ac42485231fb62154808884f284e35cc08495a1275e4b3468e86ff102647147978e010432087c7f4917523be5bdc716942d065a0cc47af8d7ca75f0dcc92193af10b13a5e82390c50ff616b439e882b10b22124429852322f23f6c42a9011109e509c6b9968b1a3a3a5c40997130e5e18dc76290d91d215c4e42584110212402c42a842d2e26) (ReplayFast.packedGroup 6 0x20ac42c92d70116022485596cf169a2b044e490530bda16b442494031492294497d90f510ae5a4ca7895dd266a56645b094b727d61cf4b85880d2c3e31ec3fd91631e92307c13c837717ba208c4138c511862213c5d982c300ca0d9c1c8838b2062361c86290471056216413c96db20164b5c045808921565b3c5a68ac11392414c2d688492806292452892fb21ea215cb4994f12bba4cd4acc8b6127d61cf4b85880d18f63d242b48bdd1046209c628884f0aee15e4a268a3325fe26e4ad65031a062462c700955d2d1243a45b48b552a6e0ddc13c82c306ce0e2c1c8873d0ad21fec084959729e64d7cb70944f28fe0bcc0748d11273a4f5c6ef8f8aaa6f28ccb1d8eff14b6297475a917f2a6e05b40b98e9f047e45ec180557f973a55fc9db88570e7a5b3c2b485ad0aee15e497f964b1dfd4ede8c5955d2b2a4edc7c38ef7278d45ee235846510c94bfe52e94670afa4be497f5693a01621648238d871056431496b808b011242ac42b87fb0e7a458c2b4940304f20ddc4118827109217b442785ad08fe5a4c8bd82db1ec2439c8c8920b28c21e443c990ff030236ac27b92a92a0e436481a50ff85b6382c2ec90ff27ea593a6c3c849208e402c62890c52db630c42d68ac110b22eccb5485770af2361c42a8b9f1e165b0c5b093450e7a3d249c78c1f259a2b048059047109235ec6c388552d524d142d6884f2d8643144e490532d464bec87a94f12bba2a5c2f69199271e307c7a4873d16c23c2c5cf8a4918a25b6c6188859176609e4b9f8b4d266a3c14892944d146658ec6df8a9f27464b645aa8bbf1d722f54949912f1c6a44cc9ca8c3918923f047888e57202638cc6228c35184a34145ee8d872016411c4248855268a1fec2d6884f284e43146bd88590e7a4e3cb9f85ed233241dc8088569210a4e247d952cd98f64b3468e8eb317ba4b5c4e4940320a65a8c8bc92fb22ce43d4a7896f32bba5a3a7d9c85507023ecc94e8f511a2a377c6b7544d8b0651349af538f9b0e527486256f3983e414c87a94f12bba29245a694b7266a3c1489293cd22665bcc6248c39272a4f6c5ea8bbf2c6e35946b395372c963bfa8b3c73d0ad21fec9969167285a1944323938f2a961dac3b2867aa68b43146c3949d10ad5b0e8628d8710aa0e04805904710925aa42bc8e0b0b5a2164b6188570ff61cf40329011268a4a947e8940928b610e47e656c3a016411c42c8849218a09cc21696a91c163c526c3d00b208e2124b5485790aee17b4862884f0b5a21643ff8d87263e11fc6bd907704f25b0cb83915909ea215c2b481812a0d402e86296db1862411c56088591766212c51a928702124ce48058f491fb621545cf8f0b2c0620acb828bdd18a25a4ca6f8c7b1392307c72390f52c5228d4524963aac5356aca7e95dd1dfe5a3ab01d603208e16b480587fb0e7a3f6c42a9011218a212c42c9459109600e40849629232e58d2b01d0c510b2580c5ee925f146a4ce472990f520163f6c42a8f0b173e3d2442592872db630c45608bb325ae4e5c425810926614e5e60f94f12bba3144b498c7b272e5a3ab01d25f1092411c2d6852322f2212439786372952402c6b98523208e37c47ed885910960424b018ef4a4bf402c82387fb0b5a213ca138fdb10aa1cf4862884b0072216420c81091092497cad09353233247127edd04710b24314425841902123f6caff882b22be513aaffcfdb218a216442595ff25ae022cb089660abff57fc82385ad20161fec39e960f109e509c7ed9171218a212c01c885908320424424927127121cbc87f827906ee481483391fd2ab2480c86486931d2219ccb9a876b0762430cafb856129b557fe86293bd10953f6e8238859218a21247ed95ff28064b5aaffd0c510b2411c424884b1fb609e48b8900b2bfe4ef496b96610116436490890e71fe23894684939319f9484641188270c2a1cf43fd921120da5bda908d211269a192c74855ff90b2411c424884b1fb645c4805873d0c2a338c3fd8bdd183e3d2451a933902124a1cb6d8c31109e16b45608e5322f2583c87a8a9729e2203440995dd1f4a27249c788672bfe520c823884910b243147ed827928924a8aa41cb611fee3b14393911f290631ec6288a492c763bfcb2c911916ae26e48785171a2e24312805d0c522e2215ab01c859218a212c42a82432c061a1c16182790212402c424872f0c6e3a44b308e0f2b2e3fa41d0842b22b64522862c853218a3eac3db90470ad21fec42492351b122154427885905860dcc69185230a3638541458f67247a45546ed92ba9a47362442a8fab0586411c39e8853218a385c1978849066a387cae5884f1392414c72c8333253215a43fd8df118a22d2c56088591766292452892fb1a46444472796491b12215442790c5208e3eac161873d06e6019442c95031d3220ac9c0924523c60e74a865649a85a1e443c996490b5a20ac6f793810c6e46cab24d6491372396a70fc61f0cfe387a7d5cd891092213c42c88571f56148c74c4faba08e215c6c4884f10b23eac4158e989f57362442a8f0b17662e7c4298fab1fee2d845608b4b149238ec42789c920a6294497d8d232222393c88f8f05224a215c1b982c3251230846288c3110b22a5ca7895dd2c722efc5ea912f2272362442a8f0b17662e7c4298fab1fee2d845608b4b218a411c2d688491492)) (q (ReplayFast.packedGroup 6 0x1cc4b1f93b90c4e33fc3fd88552312042442797191af647ec70b92011d22448c6b6905f0cfe4c048178e0122e6579268ecd1d10463fcc6c7942b0bb643642b093d1236e385a6c7d0c510921cc4313881721b22124a548df10e7a1fec7488dbd0d023e3c7c091db1b1e426c2fc95749aaf4c9486c8e169fe743143138ff321b2385a67fccff264646229b2c52326c933fe42d884f23125c64084963f109243143138e17264a47ec67b50fb8a9a517a70bc7311d7d4626b1f8849218a212c2f685692312385c40595732b321cc48da862724ca43ec9fc90d90ece3afa70bd63f109617b42b491890f6e212442790c510aa0dcc70b8cff0ff61cf40328d5710aa213c70b8cff218a438c7aa4d57aebe4ecc6ab8d5b0aee3a9416f965b21b2540c8c893b9050a51143b3877d0ec6193c9d44e1790aa58fc42585ed0ad246248628e1710aa0dccb1f884b0ad21edc4278eef059e510c901929c9c2f216cbaf93b30e7a438c6ed82df20b6385ab1fc8532cc24314429963f2ea64fdc2d6884f29de33da9fbd0c52c7e202c42488530e62212c2f685692e32366413c93f7109e52f442585690bda55cc40592d523a236ccadb4d99909213dc27f85c11b3240ca6d9c1810e7a33dab1fc8532cc2214c13c8849218a212c2f6856927ee58fc42d85ad0ff646c49d995cd0e7a1acc35882df2d8241846d991d11fe2209c41187910f2636ac87392a909fe4364819563f90aa214c1bb82cf109e3bbc13c884b27ee15a4b1f944324064a72b1fc855059e0ddc032963ea7ef51848c853a98e6219e2710c2791c415c76b8e901aa07f20144049498a6bf2d54af58ba6aa871ca431b9542ae475c8c830516f9092148c42984190072042486286270e524ee432194db22de4d7c8b4971b240a40fc9d493f70a02202490195590ce63b9cb0e516f9092148c42984190212189c39493b929b65c6c902903f0a0219cc9dd86910d1e3a12b0ac74110a6212c20c80390212189cb8d92052c2a19cc8b78faeacd30654b34528ba5164cea834d203241e41a2b83c853083200e408490d9218a189c39490e310b64ee4b839205207e3fbc9af86730d1e55643489203109254142918e85277640bc280961529b537066e092dc9f3b2124291884f0c4e1ca43da87b123b63a147ce93ba9b7321246dc8f9f09fe40ca742c8490bf2476c6e0878e99ff216c1678cfea91f0e04a474f8190ae468c7c08e8aa34f19cc4758676a0ff518483f50c590b24314427821b022a469a823c84b02ba082c8444fa7843e3e9a862c859218a10a48238e850ff64fac4298e8310564a7c96b8d7704f2044c08c96cb011246149634e83a08e2164741884927d6214c86284292d52467c705929ea30b480c8c2519f8b5a148c8cf53eb9d0a3a0c2b490470e7a1fec862884f27d6411cace882b1d063a142b487fb109e4314241885927fa562cb9995391e6d562e42c9047109e43147428e832b3a20ac9fe8373058601942b4873d0ff6120cac5932d2a72480c93681a3035e47247ab911ca7d72154b6793eb24ca1dbcb8582db267d4ff62b4873d0ff65b3c9f5926527fa4fcaacece83208e21242f68e850ad256748c487b70e7a1fec42c90c50852213c2d696a91c1615dcb73885500ca40441b98e17065e3c0c996942d2576480c3b7851b24da3474a88843b265d4fce3b7970aab3b3a1474187b70ad2411c39e87fb10b24314214884f02122124ace882710464fccb67932d285a215490186090ee601941618373213a3c641969177066250ac9728f2f1c02086410f8fe92dee3d7ca2996cb2029567608485ad2b3a35ecb069511025a4b92acec73d1a3a1dbc6fc97029d073a0c42a82c32b3a2164823882b109643144278f1f075a0eacb2f911c9e3f212c42c90c5109e597c78f559d90923a0c42a83730586216442581091d0a43142148e0f2b3a214c959930510b24314425884f2cbe3c7a982c3a92d963474a2987810ef63afa959c85902124acc8624e839d06216442590c50852411c9828e0f10a633f442c9047218a3a1442484291c1e214c411882b28fe042439e87fb0bd2174486c93ef075a3e6cb52954b21864d348df8d1328c24ee48aa92592bb54fbe0848429202a4c8ca30934d2a971dc43b4954b1d7d4c1642588591d0a51fc7418109208e1cf43fd884f218a120c21485ad2c1e1dbc3c0877b21864d342b094611092405498283ad07560f8c93893ef2966375c26794f521ce3afca274e83909637e48624e85a18a216442b8397109e03bc24184291d0a044c08c8e251d06419492d93109d0b10a478a828905164c4292dd25b078e4e7a741c8590232215c427828926214ff69fe837305860e5c7418e85032a3eda862d047158221645d98c31218a5b6c8058c511b0e20ac4118bdd25ae0ddc13c89c92806022c04490532156292442b8c1f14a21fec39e8f4925f643d4b498855173e3c2cb8282c316c20d9c873957f1b0e411c41588592d262154b68884eaaff31ec86c94f12bba55fc5a69595266a2ddcaf7931b23b658ec9b98a3324064d7aabfc8570e7a4cb432886471d215a4e42c90c51b0e411c41589c920a6402c42492d72806292452892fb21ea022c04490ab10ae3d2439e8c1f17ba208c4138c512db630c45608bb32b325b3c9f58b61169a5a4c63d970b29e22034aee957f218a5b6c8058d87208e) (q (ReplayFast.packedGroup 6 0x3964888563fa21e444289dcc7b2275442663d9108a20f31ec88355d798fa44eaa2ecc7d22114bde63e9106a4e720ac42d505b9172416ab9cd73910b149ee668927aa883103ca204fa789023e9a991d32310b1547ea8f8856a4970e74925529da53a21526accd5924e556d6ada884ea07b40f44284e559caa4bda85fc417217d35566aa945ca5c74b8c9a54e55a68239527ccc2bd1f315c76b8e88589ca33944aeb53dd9e0a449ab8ed0c52e3a4f74862963f2e3a5b3c87690d92b32212ca3f880b050a10b4b90923b297e3d4c2b088492ae64884acc93bd109548867998f3524414f7642d85ad27b948eeb8e90c52c7e5b3c86c959910964ef442956cf873a216c2d693dca1b35c7486290d910b616b49ee50d9a18a2124b8e95732c7e213c1d783b121b2189cb678109247658fc876971d10165b3ca3f93d3218a43644248731109e148c92290672cc6550c9f196b6a0cf1a54a3f81090c4e202c4298377007210647079067240a480433986fb23ea1a4c9129696a47748ec876880b28fe4f4c31388490e624ee413c8dbd0ce23a4442987c30d0a1a047458e7d09ee13fcaaa90330e3a372c960523ba476385c902974b1bae3d9c7b0523ba40e4b5c42956cfac7e0ebc1d892072e3a212cb67885325ae212c2b485ed218a58fc31390d910921cc4b8e9573101643b434a91930a46474491d90c510925c74ab9963f2326474434a96cf10a609e41bb85690bda43641d783b1240e1cc440590ed109e51846cc91d11092148c31385a9295a5cdca6d92eb1e7e37fc7a693729b33366493182e9032e016486e526390a6189c1d790ed1ec25ac46eb802f240a3744833867324c64f2a91dcf95247656dc79f8d990b525cda9e5c69327953d367038f4cae3b4314b8e932d050a4eccb1f83af07622154167971d2eba4cb29d9c85b2766438c16f92a2ae3b21541b9963f109e43141ce83bb073e3bec9d990e305be5c74145973ca65b43644e490531cb24cb494390c5109238845248a512bae43d48888ff71b5e307c3138b611e9221541b98b9f2c7e385cbaf8c510f8a28d4a53963b169656aca7e9117223e3c149658e21265a43144248daf0c4e385c3e2963f021252fc42a837321da0ebc1d882cf26ca44746b9901d1b724d34901929ca597216c63d93b321c60b7c5ee92cb06be2b04b6595dd18623bfcb1c8b552bd65c02710cdaf265a0424862862710921cc442a885300721064710971b240a436433986932e9e214c996841910aa042486286271c4243644248731240a19c47fd82392c7e0ec41678e632e0e58548b7574f90b61fec40b90e32e9d36be99690c510aa58fc42790d91b7b212439893b904f2214ca54862721da385c7488dbd0f861a0433f8daf04f2214c9dc8e910d022124a54828905160dcc87683b123f63d849038e651bea40cc81f90fb109140fe81f8f810a8a517a6d7c85b0b5a1fec40b8daf2d8213fc84d882320663e3c6e5940b25514cb642a83732c7e213c862932d2db60e741cf83a11df64ecc90390e305be0d7ab6dd32d109658fc86296db21b25d7ab6dd0d92db62d3460f932d139228cc723884b218a21245b08f4910aa0dcc5cf963f21da414c4278ee910b631ec9d987fb21c6314416f8bdd25960d7c56096cb14922a5caec8c312bba4cd4782970d139228cc723963f265a4314774885b21c621541b993b305be0d7cb658c31109621249b285ad2596292456090532bb257747a48bdd18f62e7cb6d8b4d266a3c1454b808921da1fecb60882300ca15a4398884f28c24d246d88f390cde36e47494f3990aa214c3138673240a044cb58905b2ba136c66288c1f16c243b47488db12b9626e479c570dae1a4c04b1e89b91e715d7e42492350f6e15a431390ed1c2e5d7c42486270f6e15a442a837321da0ebc1d882cf26ca44746b9901d1b720194b91575f90b65d7cb8187672dd93ba6429932d109615a42f690c50c4e212442a83732c7e43b41d783b107520b3c731920726ca0da48268ee92a0a190c67a87030df619047f691a720c23df4402880926fa1f0442487310ece3cfc9fc8e23215e37429bed06324060c349be50618f822124398885500ca510c830905524061e4cb7b87671e7e42742fc8dc11c465af2a82cee9218a212442a82cf2c7e4cb41b9936510961cc48768fed1d2142be2809034ad7b5af48574f3f8c4e212439887651e7e468a7f6c8551fda5414901929c9fdb15a442a8db900ca5c8a6dcc8490e621e5c6dc91da9dd3212442a8373265a0b3c9b2963f075e0ec490388531cc60ea442590c50c4e1cc4876884f28c21ec43da8ee90c8633d432094ad1fda54449028673230200bc7f7868f1d0a3e740c991e8a30319041d483af10921cc48768f61230237647ce94db23a239146dc4ee9a18a2124313873110aa4804a5f81192d624604774532d90aa58fc145932d20360b44b8e532dac7e213c86290d9109609e442987b710921cc42b493b90bda43b4748932d10aa0ec48fd95e4a65b216c9d9932d22a21acc94d563f9092213cb1f91891aae4c8c30a90c52ae6202c08487310c4e59a434c88170e7a3fcc941920d295235acb365669a18a189c084885b2cd25c6470b932505160a2473f91829aaf46249919189021258fc42490c50c4e355c862862719fe1cf440b87fb0b5a4624b1f88492772454468e90c51092) (ReplayFast.packedGroup 6 0x31046218fa126d60fb403083331db6434c05988649db701841a380b521a5564e5d98f0b2b255b3e42c9401109d36d642988550d425be479a8db4a927589ca4996ceaae7391c91553699cb6559ab96c9c9146658ecb96956793922124ad1956726d139865ce8e60ac432d84b2c96209da75d0478293cd226644ec76991072c0e55cca6e55e7a20e30c4ac754f99ace3594a7c95e6a4774f6cacd923a9c873c145dd924f279a4f24b328d63a1b2358c7218c311db63e429e1d59b27864efa91dcbbb279237f46b14e439c8648ea6b1d5f1226e44ec72b91072c0e5b5c67d9280a47744ecb03923aa94f389ca5355b5a7b6563ea6e96069cc3493c88993771cc133ee7a48c20a7475d149d18cfb2b1d53e66b38dc729f140265d98f0b2c4240248925295a282440494a544ba49e4404802944a9d43213c0728ea12b6a53bca13567ba6ee2e74b3d5573a7b6493c88993772ae5396654b884f1e523962b10cb612c424494b15d62b25195d0e5b0959f2e855d6e1798b9e9f8f3f1cbad5127a24e51dca93567bacf6358ca4a53bf96c24efab3dcb9d10aa4f24b3d949596c25252705cedb18624a02ab9cfc72eb62eeaba1d7492c5654b2ae9d5d32c564e2ab45d59b2c565d6aa25cb9f2b3553a67859126ab873d3cae194e8a66f31147e550f3a1e64cdc5ab944aa4f7332c93d570fa2165c3c4264eb7909a414c75b510998964422a2ecc4b28b95b5e62596d69f97312c7e54e5598924422935cc4928b9581e62496d6a253309c61a5147984a451a930cb5724c1575e62895d6a277314489d510598a24412b44d6892251549ea9391289e0b3c148945125ad124492b10d5272249449ea939126aa5b54b4b10538baa5a2ea2ae9d5d317513686876907ca77344f49dc8da0aeb35d6442b5249a492216a94fd29f10b14336866885aa94b529442d50a58c7e42929b4d3691099558eab188529a2f335468b4e519ca2292472d938b2c0e213289ad11522693faeaee8feb2269581eb03926b1ca94a2e5b0928aad03362cb4056e590b61ac43a28f06a5174a2ca994e519ca221328cbd1971ba533e6138838f19f25b927efcbb31e16493abacc6150ff2344a94acf0b2cc93c6e0728f1a99d3216c40b873d0ff21a6478350e1a9764382948cbb31e164a427c8cf4910ad34366868f90a2033c2cb134f1b81b23c6ab66d5af21425b348635623950221947dc962322013beeacc8a34a387335c4278cdf2386224cab05285a50a4a627d3c42b1f4d52962db86b32095346e540884f152e3ca468d94d6ae4b1334b9250cd873a4332924ced1249141c68389496ae2b2154161846d2e2a52946e951699776371cacd5233a4660a1442c5215988a44fc90a537795024a14aa3907126ed4bd65b095dd296e4bd48389496a3cf216442d940d23ce4a9a9dfd3bf174d5d568a9960eaa672d84a998e1aa4973d249ca5215a2064a02a4ad3c929b24a14a4a913eace72e74b1c509d90aa0184199909ca6130904984520fa41e59ca71cc37710a202347668851011a38e486b571d861a4282aabc8590812555a74cd4dd16aa4f6c5b4959b2c4d388e7118dd4ae1f5c3c9a04d1bab46346c9b450a58a424292862cbbb2bda566a7bacf75218a3a6434a971d10b620ac90a571dae3a215c42c94e1109d3dd674c971d10ae43147ba885924960e74baa4f759eea212c42a8e992e3a215c86287290c4e2164084841122d221248268efb10561ab42d68f27202a33a494a842508565d6438786831fbe5a2c42c4fdfa7363f7c0328de705865d0a77dd71d10ae215442c8efb109d45a69dc863722d13dd642c8f75109217b4ab985ad1d3220ac705971d28f6215a7bad0c52ae6205c74c88490a4616b4356882b10aa5c7442b83730c4e392c4278f7522f249f48e78501299e0b0c76e4f75a18a5c7474c95731eea212429186ad10564bc43878def0c6e392c313872b10aa0dcc6f888170b5a215ca4c8dcd0fe64a5c9ab82cf0a023b74a6752978d5a37bc94b8ec31a553dd635688551056215c2d68f7510a6090c1c088592496103c13c8d3d00c249b2b87d26b2e1d35765dd8d5d2b353946723926b1ca155ceb8e885710aa216477d884e9d335c7442b90c510b2212474c957319ee212c6fc841129d616b440b86990ffe59f48b091b12322448c42993b90f8a189ca918e172506369c92054eb90b233dc42581092e3a215c427885b29d64a9a67bc849218a3a64ab988592e3a215c3138cf70d3a36dc2d688170ffe59f48d8922110a63a34b52947d294239c26dbccf705b6216a738d23505ce0ba442c87310bda55cc73891d11bb639fc8aa92071e2a3b1c97e8db699ef431442c8e99109255cc427971d10ae33dc2d688170d321ffcb3e92211d1a5384a3e4cf7a18a216474c95990c4e17b44249573109e5c7442b885b073a52f4866885319ee3ed4a7581971fe2464418d9461079242d49f38fb7288e481cb5894251c2e3fa47549096a77b08f41804ea99c0e3aa48e88db69d335c7442c884f1d32215a910d2352362214a76ec065066a3b7291dd1071cad5c8689b93951db630c286ccc2521b1382e08a8e0b209144d65b0911f2c564cd29afc85316964d7a881cbd1220545168a28c469c87390c89a5395a72a44d286cd39518755b3e5e08bd6a2532efc8945113977e2f5a72cce592225443e8879112a223))))) (q (q (q (ReplayFast.packedGroup 6 0x38fc06c8d011ba63df4820568985b6216c42782c310aa389406988492c0a38fa66fccdf109d44c69d597352261337ea008cdf0302216cb4495cd10ae5b3c06f8dc910aa337c0c0885b105653bcb5b950f0a56557ab44d3891091573666f818129de573266fd24519bd4036b67820d10ae532406f84112df63b0402c900c99bf337cb4481091c963c84776913d1e965b3c85f837300ca337cb449597041a33a48c982cf2c62117c7718f7b2caa00b404580b11a7e4af27a5d6cf041a0dcc167972f1e960224045934e9e9700cc1b98f4aa27b037c06c8eaf0c4e337cb44872902122154674947f232644f47be88071ef6022c8c39243256a3fa44248dd30a46516497e901d1e2652fc34091db29fd3bb666f96892d9e0834776961710aa464ca3796cf041a337cb448eed1a2e0424b6b86270e52215434a932319be5a2442a947f0d2a51bcb67820d1dda345c08496d70c4e1ca487683af240e52ac372921b0212461c4248e3f0c6e1c4497e965120f1486e7bd8849243638fc31b8711295259448d18e7d240a3694a165323ae6a4c8c9928d272cc219c49f088532d0e3fa46b48cd3236a461c9234e4b8c4e216cae686ad1c9616d42db8ed126ba47fc7fd513d90aa51fc34a80df01a6036475786270e520834084944328c252fc6939205085a43b41d790c3240e1e5ca558e7d1bbe44f46e9863728b1464e8c9882b1c963972a37d6cf0212337cb4496d70c4e1ca41068f7d28de06cca0e8f7b00ce21546eb918724861a54a3f8803100e3fa44248523209a38fc31b871125fa4074a548f5b1e2652fc34091db1d8a39f487690630bf2156c9dd850126b93bb642d946f1dd95b5e6e492a72dad5a26106810910ae532406f841122da04f48c8802d2d11465e106810910a6465c06c936ea32f214ca2c919699bf5b3c106810919ae337466f92e72996340475780d310ae3df4b6e8eed08be115c229885528fe510ca309343051649348aa5343a40a349c42b947f1dda189c6f0872921da0ebc861920723464d0c02f820d04f20ddc01c80b1016a02cca535343a68644f2a55d4ab2e223c8a787d38d1c7d486e7be8eed1efa148c395842d24860a14084921b08be215434a947f2b323c3c71f96831a2e52fc38891bb1cfe41e48b590ed1ec2542c04496ad234637d46bc8e0320693bb642d882b1ae13c3e216828502123abca5f9442adbb3df42169243050a5b3c106810925ce532c75780d3249a373cb6e8f0f28c210646b894431dda214ab6ecdcf1e1e5b746b8524d811249341688e7f2daf33a442a4d719ae2216a7bdd6cf041a216c7bd93ed1ec25b5a7bdc85b00b20ba404496ad036e07047bd4e3f90a600e4a2c947b041a1064a008109027a45b497381812712216aa64c85729925a2471f828b073e0e8490392b70822037c106802d027a41e40a4884ca9935164b2e94c910b6215c854882b1afe16dc2da8f3508da215475587111e4e2122854c8570822037c8549276ad13215c7b3901aa107212ca149082a91f523c42a51139fbe444a892c8531fee2d845a58bb3296e4494b448f0b2ce5365eb7c9235263d46ee7be845f2376365ca554e6d9cda21326a3c85508ca06dc6a390a0a617214c1bb8dcf261600bc8004e6d9cda21626c8c3731b215426b77885b10aa3e24a8490a0a6134c2442a4d718d5a35c2a3ad475214d5bbe42a845f058e4282a69c8570e7a534a736d401109d4106822904129de489eb0f91c299a7333c669885b1ec2335473f92271de53c3e7878cd510b6333c6698f611cda47bc4274f0f905621440868f0f109d428e1bf90a32dde0292841cf5f2105501642694050a46435a9b4c9c926d15b26b6488589f2b30c4af08dc31f294dfe2298475089e4eac7bd4f2b90ae1edc38886151dca5b543819274ad935b24426560dac1a3caca30937f23915b26a00884ea1bf437c42556d590a6215c3db94432daa1594b6454ffa1da418aa8cc85b26b235c2ac6c85b0e7a3acc1b9958d208a47fca8c552bac6e54aca7f962a9fd753c47f54da3909e50044264f8988da3e246d155f58f264aa27c9c2c3254933e612f8cf8accf0df41b9966710a9341e42a823d1a0d4ae66e892b91f255a1e42a87112ccd5366a6c95932d0d4e7e144939eaccf215c42986152ccd48ee5b0923aa56b0a2c08c92b4a4772d2c88f923aad375a6cafa94c12cd61e94b1e507196962d845d98b9d2c723c149e691332276395c883960729ba4f6c83891689ec7215c4258f6323c14dde5d993c929b24ddc82e529d90aa0dcc94e54c9a99234e4a8f56cfad9e3dd442856d7a38e39fa866c45b21994cdea6e93369c17581c70596d6aadb567cab654cfa5c653fcb1b527da25e49f2ab6d7492ada54b299bd26b25024cda8bcd26b266f4cdc8bc527da266599493e55a59fbe45a293ed4dd2bae49f28e7d5f1239d441688295a4a39f581c9409105188a5696ad28e56a4fb581c8bcd2f71cad45a69468bb322d151eeb6788511eea2132a4ad59f1f8e55b4acd53c3a7862eea7c8cedb27b548de91b8852a4774a344298ff72dd658e4927923aad9f5b3c4264e238ede416294ac855173e566c94a52a9a552388a8b4cedb1abe444e5d98b9d10aa493c889916921d5434e7a496069db72e74ba0928d1abb2e7442a924f222635747a353a3ac764e8a675c8570822037c6759276a6d7) (ReplayFast.packedGroup 6 0x2144acc85b50fbe16dc427847f0302470c42b90771be23b448e8957b099e462c7038e911dee4de48ea9203205a3e34849529d85b63d9c42a929d269e480c6eb93989f6b216c427847f1f6a4f0c7b6885304f2216cb678ef3075e0ec4b718391071643b4822884b1c5e52f45408a3326724434a7888490e5e2ecc6189577280a060481191eb2b0e47e408c915b10aa2e74aab8fe9231e2194a2a8f512e2e08248398a972a9205046fa91d720de151481a4fb590b63db4429957704f24f0c4278181204611fc7d38fb5199e022c08c96e328e6555c18f95c6a3af5b3c42d94b92b322d845a68f292d922b045408853268248aca4b928d2bba475c99a962110ae3d2460f82792b464bd4a5f924f262e431493e4f6da786216ca5c904510963db4a5a93c310b6433442754b590ae212491a94b510aa1a8c30a8e11236a3f3aa5ad4b5109d3db642d8f6d0302213a7b6d0451096216ca5c8f6d2b3218dc9e1940d10ae1edc427847f23de3b847bf884921da46ec6c18ee49edb2154a5a884ea7870b6c42d55a388564ce4b678a81221a444442d96c91582577489a96eb1e52214cabb8b4d16c2456c9a089c9029248ac5248a5b292e4bd4b1d928d249e568c9e1927c9b6b0ddc1b98db499df3b4442d5405909e50142918848a80b21440bd9405109159769d582db1dad522e16c948aaeab1fe4baa5045a08a59744275045a08a2132a2cc8531ff6516420c803904723fbc7b88dcf19de034c7b65249ad4a49226e4c0df1b91408e7b39022a56f043c04592b6a08b4114922884ea08b41147b3884ea08b411442d968907625984822885b2d120ec40c581092a765cbc66f964510a61c44a6481431e255a26822968910b633b495f8f6123de213aa64d4c92e5e337ca3f90452e6a04248f391911a4e5b54a218f011d5e50d295fc37710a60d2444494c92e5e337c822885b2d1200b4921918710924afc8d594a92a523df4770884eaa5354a41bb885306da0dec1a4914d28fe083408490ed073a3cac812946108160fcc6729059208e487c0a287992ae2378481495212852213c0ec8eb0a04b214c1068f2b21aa40940a494bf294554a68f7884e99db5324b978cdf28fe411442d9689041a0424424946319da380442791ef1f4e54a40c0847f21da0ebc7b0958723ca3dfc8e19207005a490c95a8dd325864afca2c921d285252a4672813d21aa3b1ca514cedad12411442d8ced2b0e518c4248523041a0424397884f23de3e9c23f8ee1075e3d84903802d230e4b0c7f4942923be41cc0e981a51ebd3396a3084191e5642227afcf5f0279518e20b946299db411442d8181109d532682294b5109d337e42a9045296a213a8fcc08b25695cbe822810923ce215a822d6cf10564114427972f10aa1a848fc8f7d19be5324b67882b109e5cbc42a86a123f23df466f8ced01b233949c68e3f109133b6415884f2e5e215435091f91efa337ca9f91c3248a0834424960510a638fc1bb81ad19d9532642b94c9201a35fca658fb11bba558c2db8ed123a2429442451f9ae5e2154350884f208a5004415968923f21cf4a3f87f91e8a5b3c7b39245041a037c20894e12df6406c76092712916508a7a2cf451d5e0364a51884919be430cb029458a187148c42a87f90e7a430c3c98f3d0d4220ac427953f2d9e083468091c31bbe057c8d1965724ea160c3da870d1be2462c8ee4f45ad9e08347a2889f10923c3c0d94f459e8a405ca779270a3f35cbc42a884f1ece411442b96fb2ac658144244cdfa9de06049cd5423a9de508ab97d68900ca0dccb978cdf08ca47e266fccdf0066057c427820d00ca42fc7d39245214645dca808425251e389aa80c10920f1337eb978cdf2d12213cb67904510920834032950110ae1cf485f837329a23da46a38e9f213e480ca1d85b50b6e439484183732d9e01941068f691d3e427c90196cd1efa49147b380d32946373ca308d292321420e7b690831a665b12841cfa72d9e083408481bb1c7e074c91a9082a8775cbcb4483732d9e337c4278065041a53447b48e9f213e5b348228f672a02215c39e90bf1f4e49144158f892876489c6e982351a5e373c1c580d32b2e55328fcc331214145de0af820d08163d7c947d18f28aa4a3a851ccdb19b2428aa68ccdf2d1220ac42796cf208a2124397972f041a0194a8088570e7a42fc1b98fa7248a500408494ef1ee24e2431b94d1109e5b3c44f94ef0a460834032950110ae20ac084917706620cb474f80d901ca06c47be91f9084a389c8c7906f1d4237d469051f981ca03641968331021247e49168d4d2a22420aa68d09f214250fca8492031a523494232943b29a20c941c581c3038a50a47648d270ed64162b97c84f2d9e21247d3924528025cbcb0290bf06e601944298ffb27121064ae182f32b5d5cbeb029458acaf08340848f6b2cad4116415968901164ad442492bf0a464114b67820d109e060423f91c32e5e44c4a2c969f1c7d4116424904501b2212404592b52d12213ca008e6b2712067c0ce96051b222152735c0df10ae0364145884901164ad46eb820d1cd63bc4a2c9605239a2152822c84f1c7e58148e68854ae5f21541b9972e9de3213c41596cf1ba6340491391c31efa509c7789044ad135b3c10682df06ae0d6416d82c310b621544158e6b109e5004b4492b51092148c6cf94592712)) (q (ReplayFast.packedGroup 6 0x510aa40c18108fa0ea49d6885505b63b7ca7088571ece350490180ef0852214ca40825d2d6241fc69d94751b86455490396671d99510e077842908fa0ea41f3944304ba34d2a40c85708fa0ea4a40879910ae370c3fc937920b2212c08490369ab31d143128d58a8f321247da884f28022144a3c85b50b6e536c93886a1285e215c8228ed122a618949e25045909e411442594051f6a50049228851105636d4a3c85b50b6e536c39792710d425814793914d0e1a1c4cacc8579099e37fc8c58e0710ae37c47b98e911dee20348349378a85f213ca0088511f6a51e42da85b729b620ac93886a11e4e4534b028853248a5014822884b081e50bc427940110a23ed4a3c85b50b6e536c41592710d423c9c8a6960510a649146eb802f2132480c872542fa6223774a178ed123a25a32938d47929de5b3c4278f6710aa0dcc161927108da341cb7d93d923f25c52938c85505860dcc427940110a23ed4a3c85b50b6e536ca779405208a212c42b92711bc2556c84e91c3244e3df490184830e7a4394a698fbd0af25bc2938c85710aa0b0cb67806506e61cbc427940110a23ed4a3c85b50b6e536ca778fa71ece4914a029045109649c48508f7d183e215c42a8f0b2d9e0dcc5cf884f280221447da94790b6a36d48228a3326722a04886946b22222b04aee911510563ca454b884b1e9235c45d9919b2c3e120cac68c31246a214c5a68e87266a4d0494c96eb2456525cba08fdf225e44cc89d8e57220e581ca6e92911f8e415c524926ea337215c7be8fb52d9e213ca008851105636d46b88f49208a215460f8b9f14664ce4540910d28d62b04aee8f29152e466c75a8dc72da648aca4b89c9149258ec82b92612c6e3f7c67c519b90aa0dcc397884f280221447da94790b6a53bca0290451096466c7599235099e214c7438f4f274a55828cdcfb50e7a3df4938885506e61cbca3c94ef1b6a213ca008851280a41144258f0723363ed4427885508d61194161806506e651e4a778fa71ece49146ee8eeb23fe373c429909f1a163a1ca47832d23523f4c7a780d123b242347b78d4320d5466e7689235099e214c7438f4f274a466a850d0a1218e0cc4197832d240643942bc9235099e37fc4298e071eee373c9b68dd326ce3dbc7ac8fef1f323a4267ccb9f17662154785904514664ce4b678a81221a51ac42794011582577488891151e522a5c75a96d32456525ca0396eb225e26e466d8cd924ae371c1618db51492272467c53a5a0e638048ef527190aa0b0c1b9884f280221447da94790b6a16dca778db51bae47e48a98ed11d6649c47be846508d63c1c77591ff10a6427c9d28e87065a10248c7919aa4e3215403291ff218d51e67da96cf109e5004428882b1b6a3d9c92294790d4249c49cd88571efa52ec69890ed109e215c7da940110a22124b0291b110a534c67c288492c0a465442993d9244e103c6988ccf23f24dcaa3cc84f1f6a51e442a82c32d9e01941b9940110a220ac822884b280a54447d38f672ad64c249838d7f1a0e4a24198832d23525becb5891f91ba63d3c06e80e51fc206c41048e26a8f3215c39e8db52d9e213ca00885128f22ecc42a8f0b173e3ed4415904510965014a888a3326722a04886946b22222b04aee91151e522a5ca4d8ce122fe4794b69922b292e501cb758f2915822a048228a3310965b4c915949702fa215c7a48851183e51e45d988551e160b0c0328373173e50147b3884913924e24a848ff714920cd44dc93211c3e4984ae594cf21e63f7cacd912f25222eec9ca913b1cae441cb0394dd21b230c4881913f1c3654cc5a592af2de9526e42b8f492d9e213ca008851208a212c60f8db528f22ecc42a8f0b058601941b98b9f280a3ed4519933915024434a3591111582577488a8f29152e21244e48e47149248aca4b94072dd65424199832f1d3e26e4a4d929924ae377c87b90f324c25d24acd9113252244bc9ca8cf92276120caf38e56a6e74c2c6e94d3190a6103c1bb94bb1ece3894988901b1a6146564289605271133e65d996cf150243ccacd929117764e546b1913b2206395c89f91071c3654ccb038b4b085a537467c8c30aa13215c42a82c310a220ac84f90a12a1250fc901919526e61c0c35a86b70eda474478c90bb2572163c2c58f529b6b3ed4427940110a220ac7b39405208a212ca70847f0302215c6da95111ea21cf4b77904510965b3c427940110a256647da9405248a3d9c4158db520ee538442b87f90d420604a8882db1f4e583c40b88492c0a214c1bb95771392549c1d783b108723d84b58920723f2456c017955728e63ea47f4945720025104a3692030ed61d9484992ed234d549e5d9884f08fe5b3c0c091c3109654447a8949b14664ce4540910d28d62b04aee88512b322d845a694b71e522a5c723922b292e4a34ba49111226a549c524963b10a655dc42b8f49183e59348c895d5173a45a4a3084092b3644bc98b91ed17764dc4b3293952502474c8e88c3123425374848960720ae4414ab49214addf21541b98065269e5bbc8fc8e9ea5032d345b08ac11466391c9159497251a566c5dd8c1f10ae212c85d89b9251644fc88190d92c0e44146229281228e3e54702858514b936d642794e11f6a5004428882b280a411442587e10b6e1f7c2da94db1b6a21243978f27253a5814386871310a6) (ReplayFast.packedGroup 6 0x4240169087029241e2770c84b021208340c08ee123de4dfc7be90ed285243549589088a7db3ed416d93ed1fe20a2ca36884ea7db4fb4145946d109d4fb668b82db2d9e4fb4779839d10ae1edc7a48c1f075e0ec490390ed139221248738e2f18623ed4799906f17ba5b2456094b91d9a49fc8ab8855173a4c5c30a8e631daa3d1c703945d1766189c18f8e7d2d5a387c7b096b11baa425c27f8fe920663afc2a085431b2a1f0c3e08d0ca8bb3fdc5b08b4b1502414c886963f1c9e447cb7593cd226653c4aee9639249e4f6ca6e960724d54fb623f884eab6b44ccada558fab1e575a68bcd1710a554aeba4952b251a2e7cacc8b60ab6b56d4aeb4cd199a20b3c22f818b27d95c7ea3d885500ca214ca38971ea5ef4bdca2e9108a4d74bdc9358e54abaf4bdcaeb913aacaf595c4254d1bad9e346a7c4c45f1f12216aa13c47f284e216a756c39d1d5a216a95bc28b256d4e7e16c939ea897512c7ef541ba8363cb2ab6d56d2e855256a4a93bea8db0b6ca369022a4a73a2442b93d50c4e4a0c398964d1bc6494c42b91b124e60e7c1d09432a4a7494c42796cf10ae03940ea8ce1099a09e439893d51d123364b0d885729760ddc6708cdd1f6256642668d6104f2103c39893d51d12378ca7791af2cfa410c68c904b047640cc9039311287a5b7c989561ba7b2586c7ea8e0d2c3e5ce4a0d90752ac250ac8ef5253909e494c8ca8e5f29de3f528cac8572d9e213ca5d93d9232a539a72fc0e52d9e075413c88572c36587c72f5043a46a5ba4744862727aa4a0c6f8873120864924aea850124a6361639886271ac213342638d851d7e5c943e092a8acfb3a24acc862727aa21249418df10e623df47ea8e0d2cfa46c476b941b1d5e214ca15923529c64866280921924a61b746ba86c50d8617e49dc87c11fad587e42a961f10ae103c8c8504b90ae103cb6780dd27aa412c8218fd52242347c11d8f711bae538c2808848ac3f4f54b0f80e52d9e075466e8cd9282e3df49f2885701ba103c9ec839f1ee205fcb5886272b923c548ad9583029242326c2cd850e4a3cea97bd1071cad3c76524884d2d9e3c72704ca49109a5b3c5408e08a20f441ca3692f69a2f51b468b506fa8da345a6cbcd9710b53ed6a368fb4a66f51b499b5195a32a216abaad75510b54926924885aa2f351b48bc545da8da5172aebd46d2bad49aea36926aad035a0442d4d8b9b16216a671cce310b5505ea0b885aac0b581442d5515aa2a216a8d7d1af10b538bea368e2e9d9f3b3c42d4df19be2216aa0cd46d28314d669ac885aadd35ba442d56f9adf2216ab53d6a710b55a96b52885aab0f51b4ac35121a242216aa1fd43f10b5495692a885a9e2f3c5c42d53eda8da4fb29bcd37910b54c7e98f885a9dc351b477051efa8da47ba8aed15d10b53bcea368ef29d973b2c42d5625901a216aa0dc74b10b557563f8885aaacf1acc42d563d8fea216a9a7c5b710b5520639e885a9daf208c42d4ebd904e216a7a9c8dd10b53abe3a6885aae7316d442d4d1790b60b6c4268fb504f20ddc1af808b10b6408c42751a5a21651ac426910d2d9e2a029cdc85b0b6e1aa49cd55619c0255844264d3b90b2593642794011099500ea01809510a151b6a368858a75745f411e83070601398e42987b71cc551b6a36884e9cc7131c76a546d909a51b4731884b2756593469d91a51ece57ea8d2d46d2756214c13c9190abf71fe439e86150f6e464414582892df657ec8d2546d909a51b4b268e631096345ca3093ab1a761fe4b9c873d1d5e0f447a98ebd2406214c13c818108fe0b6ca198ed71fe242d40d2831920e551b6b6781812c9a398c4258d1727565ce469d873d28da398c51993392d9e2a0488691112d922b044e48e4729e25774428964d1096566489a948110923ca45b0934f173a5ce45ee8d3b1e9230c43ca87972c7a2a5c915949726965964ab381811a2e4eacb9c82790812105423f82db286657547d397312386506cb1282190412074c83780b92ac1559e4298b4b1fee4a344dc91272b363924ab3949329ae4f6cb3f8dfd228244cc9bb91cf29c2307aa36d46d2c9a34ec39e950b2cb951b6429827908121054a3682db25ae50ccaea8fa72e62506c10c820903a64b9cb559302a6ef4f2480293769a2f0654731884b2c9a34ec39e884d1a2e03a475780d71d7a214c204841504f24eacb9c847f05b657547d38fd32835398e9d58e63238e2132731c84d1cc6350442993ab2cc13506426973905b63fc41c8838b2d9221444248df11a765934a3f93ab0ff2350439e810923224a9c20b81811dae575467196cf041a04248b595972322349c71394552a16528c6f3879303763e949774e639ece45529d5d64d2e720ebc1d8843f2756398c429534fae720b3c9d68f67269d4eb66668ccf2759593642a82cf2e723d9cb26934f075e0ec49d6c28b22395ce6a3c884ca32f465c4254ceb909608346754d3ba9c2215aa40d48110993af642b87b71d795206a40947905b63d9c9cf96b11a7610a494f4d3b9a763d9cb58973910a60ea40c093ad10aa538442b86151ece11f416d8edf085241fcb068d411ab25b24428828b2cbe45547ab94431096376c757923710923af4962923528561f7cab75481a8f20ea40c093ad10aa480c214847d29c20b6c7b388571dbe520496b82792cea022c42596bb1c6e))) (q (q (ReplayFast.packedGroup 6 0x39647948a81221a2a5c98a8ac12bba4454a3f95d7021210b41428b9d041a3b5c75e8e0f2466565ca5f975922d641e45a58ce31a5a1e649f88417266a545c4e48f1b2dd63bec89796bf2e824c32ae5d479109e4d8c42a94cf2bae0a14921903d2202572c7a996a7254a414416c8f71244d572e9b18855299e4404aeb82852d4e4102ad2d7412b49533e9198856a6c74d8c42c5495a92633a45cf9494a6c751e47c94d5da22644ba6e4cdc9109d336e5248eb6a73f213c077848304ba4e7c1e383e699d7213c42b96cf1096382c675524ba8f22f72711ce23225d4a56ab4959b973e566c94a924aaae72724ab94cd799ae336cb2b4d5fa6be564a7eccfd910ad4cf66678cd505124cf2948cfdf277e4a42956d2ad0ce5444e8898d5f1ab951e6a3c884ca8e3481c81594ef28e151e6a3c8858a3f347e49884d119a224d8a948d2912b264362930d2612e86533cacc8b9e9acb2b0454093bf2b36535c6b38d652b9626e487c55bb841205ac05c95ba9fb3035c1d08fd8ad175a2c93094cf29253ffeba49126a4e74fb49394da1a7da3682706d3ed1c193ab69f68e0ca7374fb49cd4e89a7da3a22b52d3ed2d49390e9f68e42abf74fb4afd885a9b2f4fb46cb5041a7da4102baad3ed2ea954669f69518a4774fb491d5071a7da41c2769d3ed1da5358e9f68d62ad034fb4b405759a7da5d6442d56e5a7da5b92674d3ed19d152969f694a49b174fb46c54ce3a7da338aa8ad3ed2a294be69f692f910b53b3e9f68ece9aab4fb46aa4df1a7da37c29acd3ed26b1506e9f6941aab134fb4ac44f07a7da3c1ab74d3ed2dd14cae9f6932aadf34fb4b7c56a7a7da5a9aa1fd3ed287d49569f692549e2f4fb478b5379a7da4de2902d3ed263d54b69f692a0a7ff4fb49ff515da7da45727b9d3ed1ee53b2e9f68eca99df4fb46775625a7da5892ab3d3ed2acd4d3e9f6934ea7ab4fb49ea5101a7da5202aebd3ed27c941469f69050a09f4fb48274ed7a7da3b5a75ed3ed1d793d4e9f68f52ae734fb4b9c552baa56461a893d1271f69434e7e1941ea8972d844298b4b1fee4a34a255657909645b4b2b4efb909a3bec723524ba83e436686c924b21a6575aa49d49322022152a7cca812e9253e4a9653a394923adc4258a3527454da64278f29152e535c4dc9368a7db4fb442c53a3909a292494393a29f0b2924b87575baeb62e729f6d3ed10995756b5f934aa4e749cc96b563da72250ca6d0cda110a6016402f806519d2215c9ea8e8910b243b41d0839f1182406c78391e12d62375cb1e95d52d4a45548fc8cef1f0a3af49028ead10b25664313885319d24f5474488491ffe272482996cf150244348888de31d122154acc862727aa212494195ed2c9a2b0442b8b6119ba3364ad98c21200a2e74a088853169658147278a4917ba447c75b94f12bba58e49ee93cd1d160e5c61891332276395c54b91072456581ca4b8e989d17308442488552b32214cb028bdd1bc63a2431393d5250657b45b0964d1582272482996cf150244348888b4b1c9e447c8028b9d14923adca7895dd2c724f749e68e8b246a5ba442b967d1be20374a08917f1cfa214cb528e890c4e4f5442492831be21cc475794e32856486273ecf072baa361473e8dd5109e2a5c30781d501ca48acaa890c1211a525c847879b251a5334a60959b2c4e26e49ed8e1b2842358a7ffd2831b0a3ffa6d0c05900be33a442b8859081e189c6d083a1073e406c73d96b110921cc4929907922b65a1497e93729b4333a48d888569c1b3a249ea8ce910ae383442c884d29763d9c8aa8da09c17017ca1b57219842215c86c97211c16575a986cbb32a92493a9cdd3e5273550de06f820d286e4c326aecbb31fbe3572b42c27b2d093c16782947727b933ae425810919d5574e5d98fc32ba62eeca6c55a5a49e44be60f93db225e30c442b8c1f1e92563a9a5cbb316c24d2cad28f05259d332e523970ea8975d24a254fb5973e215478593dcad7f213c54b96bea8db48aca364d0790aa0b34683546da92e39b45605391909608340699390a7db4fb4145946d109d4fb69f6884b2b2e3ed49f6884b19960b6c7f8906f16965b2456096cf150228d499c910d2c7e393c4e48e4729e2577499a94630212345c7fb8bdd2ae235246a78d4b02ba47b47dc8e2f1e6651b46188b61152a52dc9159497251a5d247b08ff716965b245608a81146a4ce48868e4729e257745b094b71096518c7dc922b292e4a34ba491ed2c7e393c99a837322ae21545ce90df1372449cacd80df1c92524c42b8c1f2c464f6c8978f491f864e54b954f6186be02247b089b91de6392418e8309062e588c5d991252b4a2f1c7e193db271644b45dd93c92be244dc8949143227e2e74668911d1ec645f47a49336aae34fb44258fb519960b6c7f8946307220e2cab888652832561a99bcc1f266d44a6894917925ee33ec8a28fcaae57508499b55bb83a656eaa31c37b28c5461e5b08b4b224a5694967d3cd2b69563e899958e999741bc5a596c915825b3c54093ed146a4ce4886963f1c9e272472394f12bba4cd442581091a2e3fdc7da8bdd19963334921808b259e461c0168b612e56215c60f94b710aa2e747a486152c6e0b6c7178efd293e3b34618839106f63b8454a922b210e102c7dc9497251a449cacd93cd292644cc9ed94dd2c0e49aa843c84b041a) (ReplayFast.packedGroup 6 0x3e249a58e8926f65744b1e96e520a2559c8e855d5a496533cacc8b4d10a630c40468ac11392414c8868cdb29e257747f58b9f2baa5664a4a946910b2214c13c8b4d13924d6466d808d158221541b9941b269e5afc9468ddd292a5664925946928f6533c794808d15822724829910d26b2336c7f58b9f29e25774a0d96bf25c63ed454b973929de212442c88551fb24e442bc884d1d96341ca8c912f14663594a494ddda40e377411c91d12c315756a4e8857183e3d24aea4f89ab325afaa0dd4691d124d6442c885528363e24a4492071fb24e4488094a523a1522642a806529114d66acc9495299e2724829910d011a2b045cf884d149251ac75b95dd1fd65afc9718fb51a0e4d6466a884f292a5664a67924b011a2b044e49053221a4ec45248eb71fd62e7ca3595dd2d7e4b8c7da884d1a0e307c9e688571c0221640778429268e214c5a58ff7251a3f9c75a8ce7021228ccb1d90571f86566a7f3c84f1fce21549ac82cd10b20a24b65884d085203bc683885700ca0dcc84f884f10aa4d64166885905125b2ca188f4f276221340778e012e4d427e84f943f24063494241910107ce1e646894cd5a92a492ca67947910aa0b3466a8b9f25c60dcc42c912f1abe524c9af823920b6427a7f3d495299e56649ac884d1a0e023456089c920a644345248eb71fd62e7ca3595dd2d7e4b8c7da8d5ea68f21549ac934710b14d664dc9359109e2134903885901125ac40458f711fce52549258f292b32533c427947b28d2376c424884d1a0e215c0468ac11392414c8868a491d6e3fac5cf946b2bba5afc9718fb52cb22a5c42a806506e62164a74912f2202535c7ef94932d3a5cb4744935f041a3da40698419294a09e401c94c7027a5a046785359909e52549258f292b32533ca3492071bb6022c7b88849109a341c42b808d15822724829910d14923adc7f58b9f28d65774b5f92e31f6a596454b808910b221547a989b91fce53a4897910129ae3f7ca49969d2e5a3a249ac935e9fcf213cacc8f29292a533c925885901122134b589207011a2b044e49053221a292475b8feb173e51acaee96bf25c63ed46838c1f279a215c54b8fe69a0f213c04580891a0e21629d8c84f0116022442c884d276226e442795991e525254a67924b0116216442680891d7a5bec60f808d15822724829910d14923adc7f58b9f29e25774b5f92e31f6a4f3454b96b1240e3f9c427949524963ca4acc94cf28d2023456089c920a6443442c947114923adc7f58b9f29e25774b5f92e31f6a596454b8ebd240e376c045884d01125bec7b88f5310922154a74912f2202535c7ef94932d3a5cb4744935926bd4ec642b8d079a0e5bea7f3d53d1fce5cb44298b4b29ae3fdc9468fc32b354d669ac93b120a2559cb404ebda8d251c44268f531d7a3b5cae894cf2b32341c0468ac11392414c8868a491d6e53c4aee8feb173e21545d98f0b2dd65afc6af55d1a8f2341c42a82cd10b20a2466a8849280601941b9905b2ba2427ca1f8e892202214c9018d2920a2598c8c886db0dae51847928e1f20b2488cafa5471a99e566404689c920a64434888884915822e7c42a947110ae51acaee91351d9e481c8158bb31e165bac6af96bf14923ada6afd4952496533c60f93cd10ae21645cf885525c63f7c9ed912f21b24d1c6af4ecf909e51eca349599292a533c925885500ca3b3c7b289c920a64434888946b011a2b04aee913528e2307c42b884906e62e7c8158bb31e165bac9e6971f1d0e213452492571d6e26e4b5f8e5b25c6346c948571fab32213c92594cf183e2e7c829910d222251ac89a88551e162eccb7593cd10ae2164b1c8fdf27b644bc86c953d2b2639849af5471a8f651a4767885500ca341ca38502ba8d240aca34947b24965254a678f292b322724829910d222251ac0468ac12bba44d454b9739269e53bc767808b173e292475b96bf25c63ed4b8f94cf28f65254acc9469011a2b044e49053221a51acaee8a491d6e5afcb2c884d222244d4b9c934f0116022442a88591b924a1c60f8ffd04f237aca7490572c7628d4b4093b09ffb51a4a4a924b299e566442789c920a64434888946b011a2b04aee9135173e3adcb5f92e31f6a4f3454b9739269e214c5a58ff72d024a3451a8ffd2b355c7e4258a332d0226e45a6971f2e5a4a3460f94d71aca4f34b4593db21b2507cab4973b25153986acc884f1466391cb5f8ac128022132769d599292a51ec9258b9d10aa2a5cb5f8ed325c62d347828ff7279a3984ada5243a8d20b7cac48dd7246a4e447125459ab32414c88694f12bba39b4560537ba8f221541618ff1061a4dea8e6d3472d624a7a9d8c84f28f609e40328373041a4ec48e694589f2710a4b5890e1a1c2213aa34c84d109e21440bd946910b13ca6794884eab3351ec5405495a99e2d82a74d24b10ae55b4acf94e9225e52547ef54cf909a21644279479299e212ca0088512b323e4c42a54cf90b251e4427924b299e490c9b188552d9e40f47078ce9176644047b395992b96465ca008a35267239647948a81221a2a5c98a8ac12bba4454a3f95d7021210b41428b9d041a5ca4b5392a5297e5d647b982d91a5a1e643b7963d13923c6c5a58efb2a924cd4b5f96eb2b49383e427924b26c62154a6796cf207a490c6748bb322023e9c7b395992b96465ca008a352672)) (q (ReplayFast.packedGroup 6 0x48d43a892549c17213ca3d884b1c163ec2786d46920a6575c73692351e1a499292ac76d24a94456a349053109e56647948e6d299e492c54b910f2802469456095dd222a33a45d982d9073e3d9ca5d9155236236a48c888532da60f2c7fb923b173a0dccae251f9909e39b4aeb905328d24c446eb8f9323f254fc9029426a3f3213c736905328d24c4442491f92976481c7b396b123c24554a00939b1aaa51a4829947b109e39b46eb94ef19de470cb528dd310a64f64017935a9aab3554baa5205ae7248127c9c84f28f251a4acc8e6d20a6533c92594bb240e47e47b391e122aa50045608f9324e63b3493f8e091e3a30c44298b4b1f0a50945ce8ce91fee185472794f12d7e398c5d995dd21d648eabaad1d128d2414caeb8e6d299e37c4880939b1bae3554baa932b20923744b1282df0bd617cc78b855f0ef21db43bf926510a60ddcabc931328a6483aaebce6d2bae414aa36d5991e5251b2b75cac12dd65772736c84d1cda215c42c90e11c1a56645199339221a2b04a7895dc9c1b38347c98c309c1b5664a4a924b299e38349cf8ff71cda2b04a738b4b21c228cc99c910d2222393c88f92571842563ca3c884f10ae216469b94bb1ece455493f558f973a5b4c9a54d37909e5664a4a9479273e3fdc7368ac129ce2d2c8708a33267244348888e4f223e3d9c42c8857297645541cf948b05b23e4c69b8a491862272475b94592c76563c1b9806508da4eaaac7d24b299e566492b8c2129ce383489293cd2b1e4f6c7368ac117662e7483896392e8a4a1492750e1909e216408488570822037c1068f6721c236a498892b7005a354a8b6c84f02ba45b4a14806d261e5bf2b75d59926724434a7856fd816a5bf292bd053292a492c79488571a762b047068c4118860fc43d19371273e0fbc92b94e716963fdc42c8bb3184221347048f1d2dd6213c42b8c4118860fbc1f88fa12ad63e9c7a7884f1f4e0b0c42b846d00ca0dccab595bb23f237dc9de4f4f9ba63d3c6f0806d26d55bae7278b9d223e5baca7893cd2bba4d7ca4b959913722724728535fa0a6533c9259495173a3834620885718860fc43d1937129ce2d2c5d9935f17764f247c89720a9cf213ca3c885710b22134a5d94e6a73f213ca3c885910ae214c42694bb29cd383669d8859109a215c7068c311f27213ca5d8f6722aa10a41cb8f93273e4192706c84f2b3251a4a4a94792496414ca678e0d1d12189c42b94bb2e1e39a45ce8ac127aa30847568a332672443488894372dd221246f8928313925164a48940725c63c149e694e726be524c9ed958f1882310c78487a30f3e3612a1bd479109e214c42b94bb29cd3ab6427905328d2042442b84111d5a213ca34905328f6215c20894bb286e01646d0915523213836427947b20a651a442b884b082204247068ceb1b4250dab87d59915825afc524970eada7566456096bf14665b4a734c8591cd2213c42b94bb109939a642b846d00ca0dcc734884f28f20dcc7b38fba9cd30224045920722aa39a480d917d047a0c441805053a0a651e442788591ece4d6442a83731d9a4554a5d884ca0a751e4acc94cf10b24d6442a89c920a64434a358f89158257745cf95352c7221345248eb72d7e4d7ca4994cf2b323ca4a3c924b109e21647b3935910aa4cf4b588a97221e2724829910d28d63e2456095dd226a2e7ca9a96391f6a0dcc766915505864eb47b88fdd2e3e44bcb8e831d063e4ccc0d290729f13368c42c571da8f24d6442a806506e60b0cb8e8fdca6b35664a34885500ca0dcc42c808d158227249ac8f892d963c2c4268a491a0e10a474488572202472c4258a330aee15e4b5c963b1d963c1ca1f951520ae3ad48bf8e9eaa2b533cacc9469292a492c42a837326b221647c496cb1e16213421491cb10965ae4683885722023a242bb85791d963c1ca8a93c1202a307c0468ac11392414c8868cdb1fd62e7ca7895dd2baa4b8c7da93cd2b3e4efc149828f169a2dd494a51cb909e21647c4884d01de5b2c04580892a7a472c8aa95a6a77f5254a67924b2b3e4efcb4593db21a64362b5cc3552d713c2e4e48cdb011a2b04aea94952496533ca3c959926b227245cf808d1582414c8868feb10aa3c2c5d996eb109a341c60f93cd10ae21647c4842929e257749e092e31fbe4f6c86c9593253e4d7aaead5992d7d3e26a67924b2b3252547c495d5293a2e7c0468ac11392414c8868cdb1fd621547858bb32dd653c4aee912f2d7e4b8c7ef55d5ab32533c9258b9f011a2b044e49053221a3fac42a8f891e162eccb7594f12bba58e47ef884d1a0e44ba7c4d4952b3251a4a678f892baa023456089c920a644349ac94f12bba3fac42a8e89109a292468388572202362ca5291d1109628d49d192872c76596482b94e89f135664a4a924b299e51a44248df1011a2b044e49053221a4d6466d94f12bba3fac42a8b9f1dae3d4c2ec884d1f12341c97188571f6a44bc7ef95d124965664a4a94cf28d221640468ac11392336c7c48b9f20a64434a7895dd25c621346838feb1f6a44bca49935f04f221547ef8e892baa215c8808f531092376c9c896812ace4dec82855d1aba2481aaead599299e492ca3c9469109237c4618808d15822724829910d26b2336ca7895dd1fd621649e08b9f10a62d3413c95d51dae3d4c2ec915d109a341c42b8c1f1e92) (q (ReplayFast.packedGroup 6 0x51e49f88c3113923adca4a96bf1ff64d2c694975b173a34446e75495a99e5664794946920a639b4427949528f6492c5198fa719d23d9ca3c93f127225a94524940115824694aee8b4d296e2a5c887913523f23984b1d928d29f2449c6ae5479a8f25a944298ccd199e50ca9c8d4792d4a214c7d3884b27223fec6949432ad4b56647948e6d109e414ca3494cf249633a47b38f49152e443ca008ac1234a577489a8fa723f2307cb528ff719de375c9f88c31246a28d48928e6d28d2414caeb94cf246a212cb528ff719de375c9a7973925b618547d390ed06ee5a0c9c8959f1092528c7129453099e48c2892d125225e4d049155235a0a651a4b528ff719de48d44244ff7ab323ca442794cf2496414c736946919d23d9c7a48a97221e500456091a52bba44d47d391f9183e3fdc73690530c2a47e47d390ed19c63e14a3c94691cda414ca67861523f24de43c996e90f6e5be4b5292d71092500c91a8d971ba24fb49f294810eca1d9c9508e8f263e46f471c884c9ba33744a9692f90ed61a1426384cd25593e16a3490531cda18548fc937910923e146cb876f2a593fde4258a351fee00e4016912527e244bc618934124553fde4248f29292a213c82995d72496533c736959928d2212c08486151fee33a47a48a97221e500456091a52bba44d47d390ed23f2307c6f892871dae2924729946d2cb2567c9398b4b224a4a349e69749230e444c61893db0852597c8f88d632eb2488cae987932d364da2943c84f299e3ca473690532b3251a4a4a884b250e28d46748bb31e922a5c887940115824694aee91351f4e47e460f93ff2d9627246188e4714924e8cb1d96591da6415ca74522ba92a5664a67924b169652dc5d98a972d7e48aca259070ab3f3ca4a3490531cda213cacc9495299e492ca008ac1234a5774729884b146a2a5c524946d2cb24a1c7fb8ce9221e44d47d391f92d962724b1d90572b3e5d0c7ff8d5ca7ff213c79494691cda575ca3c9053299e492cacc93ff05be3e9c876904f146a212c30a8f4919d22a5c887940115824694aee913523f2307c66b946107ea106482c923f2bc255cc8384cd79e5251a48298e6d2bae213c92594952b32533c7d390ed209e33a44258109250e083451a8bb3152e443ca008ac1234a577489a91f919ae38f47b5942d2a921dbc4e48e472d7e5964b10912f261a55b47a190569f4f533cacc8f29109e39b48299469292a51ec92594791f4e214c13c919124f653cc519884b169a500456091a52bba52dc54b910f226a47e44e48ce91cc24024524928d2c763f7a8c8c84f2b3251a4794949520a651eca67924b1cda3e9c429827923225184a798a3310962a5c887940115824694aee913510922d348fc8c1f173a272467491011cc22ecc98b8a49251a35949718edb2c76390c5dd8f0527b637f4b3d90d89fbf53e47ef912f085247327d3c849109e39b4a6795d72496414ca34959919d23e9ca958f1d1c1229245d996a50c2a47e48808ce304f250045608df124863b5c7a9927329e64644a01884b14662724a308409082a5be46cb923529e2391cb1d94592a2e3c1c6e891352d7e588471192f9249e519c82b9260a487213c73694cf20a65664a3494952a5633a478e8a4917663d2413c9401158247e460f91a52bba44d44e48eb72d7e59649218d97109628d494392e92c76415c61894e91da5490e42790531cda575ca3491012a565a949218f6704f24104ac48dd7246a212c9c884191b9e5cc4b2b552b909e54ac42591c702123d9c8aa8d272b325254aeb8e6d2496533c427947b28f2414c8b58425085254ac83d91011096471c9ea8f6722aa3e9c16f8109041a3fdc5a594011582442c88691111c9e447c30a91f91a5a4164a5187991e3641f47f889c9082e0e2ca2c9455224a44bc9869639173a1af4a1c927f291a437c232916ca2d7213ca95884b238e3d9c8aa916aa0f751a4aeb924b1cda213c82994cf292a5664a95884b238e042451a8ff716965004560910b221a4444727911f23f233a48808bb31e0e46947b395dd22aa52dc892907b225e551c3cc87971e364dc4927974919e64a32aa3d0531cda575c42791f92a56212c0849101238e3d9c8aa86151a4e4162679ccf32d7d41ee8298e6d2bae440430a91f908521dbc83d9058aa5739b482994692bae18548fc88491b2e3e1488093790ede3c1a7c2c84f20a639b4acc949528d2533c9258f4919d230c47fb8b4b28022b04885910d2222393c88f91f9183e3e14a7896bf2bba5964a9551f9909e39b482994691ece47e4aa394bb11820e7c1d0901b2616481c8aa8dd71a762134b5288492d623e4c677939b2ea952ee4278e6d20a651a4aeb954723f23d9c42694bb22aa4404a45884926223e4c6eb939b1ace5a9467791d1209d359e42791f91ece2134a5d91552916214c207930aaa8f51ec42791f92a8e359c4258a351b922e748f0884f109647e47b383972a7a597ca4551e1986247846d194bb27225664736905328d2533c9258ac119d22ecc99c910d22222a5cb758ccb292251b491d51e1909e47e47b3915523c20e7ca45553d909e212ca9e91e0a3f3213442794791ece47e416c94bb22aa3fc4736884f20a647e47b382d9073e52ec8aa8fa323f2097461883072d66349488a4fa39f4642d442983d5079e57ec70551d1a8d239b488091d11e1a) (ReplayFast.packedGroup 1 0x42c884d1e5239b4427905328d2566492594cf28f647e460f940115823e9c54b91a5221e577489a8ce91e923d9cb528b4d1492)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000008000004040001000000004000000088000000020000060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000008000004040001000000004000000088000000020000060000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000008000004040001000000004000000088000000020000060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 53, 87, 91, 122, 156, 174, 182, 207, 231, 234] 0x48000008000004040001000000004000000088000000020000060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)

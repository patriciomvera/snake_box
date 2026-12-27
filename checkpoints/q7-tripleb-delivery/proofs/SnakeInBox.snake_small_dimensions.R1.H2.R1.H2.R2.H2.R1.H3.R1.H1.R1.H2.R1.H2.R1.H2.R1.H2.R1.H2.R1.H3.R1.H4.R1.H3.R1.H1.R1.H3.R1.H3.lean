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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xee1cc2b837) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbdd742e6)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023f478881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf85e925a)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdbdb024a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x20238440861)) (.fork (leaf 0x1822c4578ad) (leaf 0x185703604))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x110e1a268)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19a2b44688b) (leaf 0x140850))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x121892)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x19222424809)) (.fork (leaf 0x1762b45582b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1318b2)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x129822)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1be36c678cb)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x138840)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce31c53867)) (.fork (leaf 0x18624c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11f80e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x72064)) (.fork (leaf 0x1622a453889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfedf63ea)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722644b889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xe25bd24e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da394568a5)) (.fork (leaf 0x1762d4598a3) (leaf 0x2bf))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x115623444)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da3345686d)) (.fork (leaf 0x1a224447889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd45a1246)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152874))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844f891) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xf05d9256)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xb4d62234)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x124e42274)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11e80c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfbdf025c)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e634c59873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144858))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdedb624c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c456831) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11361f26a)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15e27c4788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd0d9a244)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xea1941a825)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x108e0a264)) (leaf 0x1be35c69857)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12a8a4)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xb0d5a2b2)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1398c2)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x11e23445883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x120810)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1025fd260)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1288a0)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x118e2a26c)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de33c5786f)) (.fork (leaf 0x12e25449883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd7da8248)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x154878))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10de14426)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x110a1f)) (.fork (leaf 0x1c629c51883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf45e1258)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xb8d6a236)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x128649276)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 34 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c53867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbfd782ee)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x2023c470881)) (.fork (leaf 0x1ca2b452825) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12e8ac)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e2644b893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdcdb2362)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c440871)) (.fork (leaf 0x1822c4568a9) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x111e1c268)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c54869)) (.fork (leaf 0x15e2444788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xced96242)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xea1541a815)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x106605262)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xea5cd252)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f63cc6d8d3)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x11ee36270)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19224444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc758723e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a452889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1005f93f0)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b22644a889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe3dc024e)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c5b8a7)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x11762726c)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de39c678af)) (.fork (leaf 0x16228448889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd5da4346)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xba15426845)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x153876))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10ce12422)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1c22844f821) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf25dd256)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xb6d66234)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x126645274)) (leaf 0x1ea394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x12622c41803) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc357f2fc)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5702e)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12f82e)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148689510))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe05b924c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b7))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114621440)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da394668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd259d338)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2b45288d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x109e0c416)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148860))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xee5d53a8)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xb2d5e2ba)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x122e3e272)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c72869)) (.fork (leaf 0x19626c45883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x18620c21803)) (.fork (leaf 0x15e2b45588b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1035ff260)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe6dc638a)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1da394668c5)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f63d479873)) (.fork (leaf 0x1a626c49883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd9dac248)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1348b8)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12d82a)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xbbd702de)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x12a64d276)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 62, 94] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d239c638a7)) (.fork (leaf 0xee19c2b837) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11d88a)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf95eb25a)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f63cc718d3)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdc5b124a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1568fc))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x11161b268)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23a473869)) (.fork (leaf 0x19a2b44680d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xcdd94242)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762bc5588b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xea19431845) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23dc738b7)) (.fork (leaf 0x14227c4d88f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe95cb252)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x11de34270)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13224444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc658523e)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x79072)) (.fork (leaf 0x1d22a453889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xff5f73ec)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe2dbe37a)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17e2dc578a7)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1368bc)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23bc678af)) (.fork (leaf 0x16224446889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd55a3246)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10c611266)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14227c48821) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xf15db256)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x18a19422843) (leaf 0xb5d64234)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x125643484)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 50, 98] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce38c63867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x4f01e)) (.fork (leaf 0x16e2bc538a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfc5f13e0)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdf5b736c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622b448831) (leaf 0x2b3))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x113e2043e)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd1d9c244)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x151872))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x10960b414)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xed5d3254)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x121e3c272)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 13 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 17 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d239c728c9)) (.fork (leaf 0x15623c45883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc9d8c240)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe619431823) (leaf 0x102dfe260)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe65c5250)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63cc5d8b3)) (leaf 0x16e2cc51833)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1378be)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1a625449883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd8daa248)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10e615428)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023f47d8bd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf55e3258)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xb9d6c236)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x12964b276)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 34 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de39c718a7)) (.fork (leaf 0x1021f42e83d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc0d7a2f2)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x160eba296))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfb5ef25c)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e638c69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdd5b3364)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b454831) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13583a)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d239454869)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x122814)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1508f0))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x107607262)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xeb5cf252)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3cc728e3)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11fe38270)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19226444809) (leaf 0x13f84e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x640a813024043084)) (.fork (leaf 0x1722c454889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1308b0)) (leaf 0x1ea3746a895)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b22844c889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xe45c124e)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x17a2ec568ab)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x117e2826c)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de39c5786f)) (.fork (leaf 0x1a22c448889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe615429813) (leaf 0x124818)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xea1942a845)) (.fork (leaf 0x1de2bc5388f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10d613424)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1101a1) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12c8a8)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xb7d68236)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x13b846)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de39c53867)) (.fork (leaf 0x18622c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc4581300)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x6604c)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xfe5f525e)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13225c4a889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe0dba24c)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2d459893) (leaf 0x2bb))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x114e22442)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1da3945686d)) (.fork (leaf 0x14224447889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xae15429843) (leaf 0x123816)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1da2f45688d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xda19422825) (leaf 0x10a60d418)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1c22844f899) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x12b826)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x11a804)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13a844)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15a2444688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xcbd9031e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1322240c809)) (.fork (leaf 0x1762b4558a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x103e003fe)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe7dc8250)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c678c7)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x11be3026e)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16a2644a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12589a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x110619268)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf75e725a)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xbcd722e2)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x13c8c8)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11d80a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf8dea25a)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x144e82502))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdbdb035e)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xda1ac32863)) (.fork (leaf 0x1622bc56891) (leaf 0x15687c))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x110e1a432)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19a2b44888d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xcd593242)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xba1340e80d)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd219431825) (leaf 0x105603262)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227c4d897) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1298a2)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ba36c6a8d3)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x1388c0)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x18628c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11f88e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7506a)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xff5f725e)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b22644b889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe2dbe24e)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1762d459893) (leaf 0x63e))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13683c)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14224446889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd4da2246)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x133836)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1c22844f891) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf0dda256)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xb5563234)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x125643274)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1021fc3783f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x87)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xfbdf03de)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdf5b724c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c456891) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x113e2026a)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd159b244)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2c45688d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10960b264)) (leaf 0x1ae34c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xecdd2254)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xb155b2b4)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12163b272)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 9 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13623445883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x120890)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x11620c05803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1025fd3f8)) (leaf 0x1ea35462895)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b627c4d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe5dc4250)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13783e)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13625449883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd85a9248)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x10e615266)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1662ac51883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf4de2258)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb956b236)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x128e4a276)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 34 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x104a07) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc05792f0)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023c460881)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xfadee25c)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f63cc59873)) (.fork (leaf 0x16e2644b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdd5b324a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15787e))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x111e1c436)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d239464869)) (.fork (leaf 0x15e27c4888f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcf597242)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xee15c1b817)) (.fork (leaf 0x17a2b45588d) (leaf 0x150870))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x106e06262)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1be27c4d897) (leaf 0x14785e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xeadce252)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c728e3)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11f637270)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15226444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc758730c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a452889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x130830)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722844c889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe3dc037e)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1622bc568ab)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11762744c)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a228448889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd65a5348)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xda19426845)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10d613266)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12c828)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x11b806)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x126e46274)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de39c638a7)) (.fork (leaf 0x14622c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x5d03a)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14c868))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12f8ae)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e27c4b817) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xe05b9370)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x114e2226a)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1da3946686d)) (.fork (leaf 0x12223c46889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd2d9e33a)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x720dc1a833)) (.fork (leaf 0x1da2f4568a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x10a60d264)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1822844f899) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xeedd63aa)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x12363f272)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xcb58f240)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x12222408809)) (.fork (leaf 0x15e2b45582b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1035ff3fc)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17627c4d81b) (leaf 0x14685c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe75c738c)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3946a8c5)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x11b62f26e)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12581a)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xba16c2a853)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x10fe18268)) (leaf 0x1ba36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12d8aa)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x18e15c23843) (leaf 0xbc5712e0)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x13c848)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 23 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 99] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c63867)) (.fork (leaf 0x1021e434839) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbf57723a)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12e82c)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f63cc71873)) (.fork (leaf 0x10f195) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdc5b1360)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc56831) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x11161b434)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d239c64869)) (.fork (leaf 0x13e2444788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xce595242)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xba1540e815)) (.fork (leaf 0x1762bc5582b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x105e04406)) (leaf 0x1b235c69857)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4b88f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe9dcc252)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x11e635270)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15224444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc6d8623e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a452889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xce19431843) (leaf 0xffdf83ee)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722644a889) (leaf 0x1458da))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xe35bf24e)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1de39c578a7)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x116e2626c)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a224446889) (leaf 0x142854))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd5da4246)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10ce12266)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822844f821) (leaf 0x149862))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf1ddc256)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xb6565234)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x125e44274)) (leaf 0x1ea3b4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce38c53867)) (.fork (leaf 0x20220438861) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x5602c)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xfcdf225c)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xdfdb824c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c456831) (leaf 0x2b5))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11462126a)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x141852))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd1d9c336)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xde1ac1782b)) (.fork (leaf 0x1da2c45688d) (leaf 0x1518f2))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x109e0c264)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xeddd4254)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb255d2b8)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x12263d272)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 28 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 17 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239c728a9)) (.fork (leaf 0x15626c45883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xca58d240)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc568ab) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x102dfe3fa)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe65c5388)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ba354668c5)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x11a62d26e)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f63d4798b3)) (.fork (leaf 0x16626c49883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd95ab248)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x134838)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14a864))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf5de4258)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xba56d236)) (leaf 0x1f62f45d8b3)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x129e4c276)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 34 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de39c71867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc157b2f4)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x85)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfb5ef3dc)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x146685508))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12689c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c456891) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1358ba)) (leaf 0x1f636c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x122894)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622b45288d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1328b4)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12a824)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc738e3)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x139842)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1922a444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xc8589310)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22c454889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x101dfc260)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x128820)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x17e2ec578ab)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x11862926c)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x340580a012223846010) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x124898)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xba16c2684b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x10de14266)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15629c51883) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf3de0258)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xb8569236)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13b8c6)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee39c63867)) (.fork (leaf 0x14624c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc4d82302)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x6a054)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xfedf625e)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422644b889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12781e)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x11562326a)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16224447889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x123896)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x10ae0e264)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4c821) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12b8a6)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xb4561234)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x13a8c4)) (leaf 0x1e639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23a473869)) (.fork (leaf 0x19a2444688b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x121812)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x15222414809)) (.fork (leaf 0x1762b45588b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x131832)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1a233c668cb)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x11c63126e)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1aa2644a893) (leaf 0x144681286))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xdb5af24a)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622bc568a9) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x110619430)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf7de825a)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xbd5732e4)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x12be50278)) (leaf 0x1de3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24c27bbc30105d63dd613d827d1d8d3dce3af8ecc9ee308447634f6f8a2e1f8c27a4f6d923215ec4d385749ed710041e54f698dea1be47644f6784f209dc7634f6586621f7c4904f63923e1cf474b87409ec3099c1318ec69ebf084c7904f5d84da09ac7634f5b849609447654f599b26368a775ceeb17b53d5e7758bd89eab3bac5eb4f539dd62f527a8ceeb17a53c267848af69e9f3c2457a4f4d9e122bca7a5cf0915e13d267848aee9ddf3bbc5744f479dde2b9a7a2ceef15c93d0e7778ae29e833bbc5704ef39de62b3279fcef315953cf67798ac89e773bcc5634f399de62b1279bcef914ed3cd677c8a749e673be45394f319df229c2797cf0514a93bfe77f8a449e5b3bfc5214f019e0228da77acf0114693c2e5138f0b1dea2862795cf0b14293ca6486802e9e4f07c433689209e4b233433e88229e47082c1cb4f2185f60baa78fc9190af6265c2bc4f1d897223bc30d4f1b805a025a78cc2731d8d3c5e28885789e2b15fc28085669e27138427189309e23248433188350fe13c3e33188350d293bc65f6867f17dd3bae5e78ed517a13bb608989189df7013c0244ef7923a08d46e1823c9de72b047698ac29ddf2b7428e8ade9dfb2be457d8f0381de245c29d89189e132bac76d8aec9e1b3c3454f8aac9e1b3c347848ef914f23c1c5358f0314b63bfc5258efd1dde3bcc77b8efb1dda3bac6d08d9f13b53bae77589e89ddb3bb44fb4efb9df6280277bcef7141d3bce7798a1e9ddf3bbc5174efd9dfa28f2784cef91e0e3c1477f8f0115162a3453e8a7714ce29a452f8a57148a28dc7848ef51de2285c50c8a13140e38b45024f09944e3c245114f0d951e2a72785cf0b14063b3c5024f0b9de2281a784c4c912293be65368ed914dd3c1e7828f0314b13c167828f071df23bd47788a291456288c50b8a191426281c7158a049e0f3c0451c4f059dfe291a781cf031e023bf451d4f039dfe2922780ca311dae28ca77fca3f1da2290277eceef1df228b2777cef31dde2872779cef71de6283277bcefb1dee27fa77dcefb1dfa367c6ce89d89dfb3bac4f34efb9dda27d277cceef1dea286a777cef31dde282a779cef71de627f277bcef71df236746cd89d69df33bac4f24ef79dda27ca77aceef1de22822777cef31dde27ea779cef31dea366c6cc89d49deb3bac4f14ef39dda27c2778ceef13f23bc47798d971b2a2742779ceeb13bd3bc677689ec9ddf3bbc7788d991b2e274a778ceeb13c13bbe4f78eed922227aa775c90d13b93ba6004898f00153b9e004898d00153b96004898b00153b8e004898900153b86004898100153b7e004896700153b760028941000d3b6e002893f000d3b66002893d000d3b5e002893b000d3b56000893900053b4e000893700053b46000893500053b3e000893300053b36489890f12593b2e488890d12553b26487891312513b1e4868911124d3b16005890b00113b0e005890900113b06005890700113afe005890500113af6005890300113aee005890100113ae600588ff00113ade00588fd00113ad647b800a9d6723d40054eb191e6002a757c8df00153ab646e800a9d57236c0054ea98f9e002a753c7cd00153a963e5800a9d471f240054ea18f8e002a74fc693000d3a7634880069d371a3c0034e998d1a001a74bc68b000d3a5634480069d271a1c0034e918d0a001a747c683000d3a3634080069d1719440014e898c9e000a743c64d00053a16324800a9d07191c0054e818c8a002a73fc531000d39f629780069cf714b40034e798a56001a73bc529000d39d629380069ce714940034e718a46001a737c521000d39b628f80069cd713cc0014e6989e2000a733c4ef0005399625780069cc712b40034e618956001a72fc4a9000d397625380069cb712940034e598946001a72bc4a1000d395624f80069ca712740034e5188f2000a727c4770005393623a80029c9711cc0014e4988e2000a723c46d000d391623580069c8711a40034e4188ce001a71fc465000d38f623180069c7711840034e3988be001a71bc45d000d38d622d80069c6710e40014e31886e000a717c435000538b621980029c5710c40014e29800e10bc0024e27800e10b40024e25800e10ac0024e23800e10a40024e21800e109c0024e1f800e10940024e1d8006108c0004e1b800610840004e198006107c0004e17800610740004e158006106c0004e13800610640004e118012105c0054e0f88260022706c4110011382e20680089c13101c0044e0787720022702c3b70011380e10380049c0308140024dff840600126fec201000937ee0ff80049bf307540004df783a600026fac1d1000137ce0e680089be3072c0044def839200226f6c0e3000937ae07080049bd3037c0024de781ba00126f2c0db0009378e06c80049bc3035c0024ddf817600026eec0b90001376e05b80009bb302d40004dd780e200126eac06f0009374e03680049ba301ac0024dcf80d200126e6c0670009372e03280049b93018c0024dc7808e00026e2c0430009370e02080049b8300fc0024dbf807a00126dec03b000936ee0028023000d36e60028021000d36de002801f000d36d6002801d000d36ce002801b000d36c60028019000d36be0008017000536b60008015000536ae0008013000536a600080110005369e000800f00053696000800d0005) (ReplayFast.packedGroup 6 0x44a44908d3710ba34e2894cd37216634e2801d0031ac6435c6b050039242400c6b190e31ac1400e80189249e5f360c7738d84a24f362c7748d8c9e6f3cd45448f37223a3c1c5334f359e6a449c8928f2ea24f44745325125949a016c5274efd922e2be477e891b0a822bea891c51b0c6a175a890cb77031e2de288fc9251fca3edc449511d94ba413452f4fb98a3618d47dc511b80a2012288ccba3035e2e9288bc925113622743888fe4a22b3b34889ced91d9544460fb821d03ad443e2888576a21b198435e510b923a1adc35e84431d1a3b32884c7a90f4e24c2883c5e10bbe3e02882ced5041e441287ec6eb21f944160f081d6a207438c49090bf0cba0f8c48f5101908e20b287fcd1b06f2347287ec6ef1d9943ee4908e9d1d2a1fba87cc915091a133c73085d4a1ef24642ba90ed1c8e3b3287ac91f21de27143a150f392421fc44dd87f2a1e3245472c8e63099d43be39d891ea1db24648588e6f0ae943ae12c82571d9543a648c863f0a2a42c2873cc911926415c3ba891ea1cb249444989c511353c661378f189e47248c1d68f22a1c70f84870d0d71241437e1e78924a1bb158c48b50db86022472781cf030a82246a86cc8e71261435e45783e51249435609881331d8d380e48e823d1dee24841b683671c0637a476550d3873a0e9449750d187d205ec0b050cf82660122866c177026202fc0b250cb80ea01e476350c986820cfc76350c78f8a2452862c91f0cce1e7437f88ab2185395648a84d11caa1332861c73d123d43061ee832b07a942fe3f68920a17b05e476550bb835606dc30850b99a3620e468e50b78ee21ddc76650b582be25140b150b38746248a858c571123142be491839512ea0e3a856c7ad0f7224c27fec4011ff93d967b2838ea1573d9483150a98b26163c4984fb78e263eda853c5ad0b56429634f8ec8a14741e428d88cf1f06208a801cd611ac6400c459891ea143246c31b85af0c29427e32c865b124242761f8828aa137254c08c50998be224c284bc673203a425641d884112614036806891ca1273f8444950358f7a40d2848cb311689423e5bb817d16f1423629a8f96a1171eec3cb5089891a1752836c51920d9421e4ca84d6a10b195c3a15083923614dc30c50818e8a247a83fc86d20c941f633e88691f9140c61929030a0f7248c19b83af20c541e631f84930b6e3fb283bd06512413f9e4618fe6a0eb066c48d507387ce058a838c37b125d41be46785130b9e175c2498e7f20db233c7c1906b904e26f4415501b875624ba7f9c9171fe6406c2eb50698a7a419e27e84f4a06b190c81a506592460e344c18390a04b248c1d69024a0c70e3449150619ca6396c269505f9a963b8c6a6505d91d623ea82dc96103353eb67d68922a0b30cac1e9505799220b1c64950559a36347442388491d99414e12f83cea0a3225c4da889ca09f0bb44bd82e89fbb3f74491504d89362452825cc6518f1412666c8ee119b540f66b6903ca08f1eec822c27105d1410e19b83caa0830cac1e6503f8ce63b327fccff91aed40f67fc8d74a01f403c48f503b906620c449850398a6a145c7d05037908624c281ac8e911f540ce46388bf126140c61ee83d2a05f0f4c4af83caa05b247474c8e9d0d6540ae48d819d12ba3efa814c91d1d1a3a3c359502183e64082813c5df0bb14096191838ca04723ac463863d11f540863358920a03f245c2b18e750ac1407641289cf10513f3672f8fcca03739ec73b855e9f9b3f347664ff39fe6245a80cc5031d99405e1f19015826a0f3a7e6c91d1f9a3a6c359501386562482808c3e3079d40268048922a01f0a3c4b682909f9b397c7e6500d9d9a3e0434b86550d71402e29b862d0b0215e2804c919076a3e3a803c5810b0a24c2802cd1b06ee3472801cd6107e6358a800c87107193ffe36e89970db53ff609a83d49ff7247435a89bf0d653fe66b88ee51ae53fde28d88229feb18fc7f64ff39cda39bc2af4ff18b7616e47644fef9f06224a7f6c8cf0a36173a7f0c70f1fc13fae30989b50c313fa648e86e510a61ada7f3c8cb12613f962db85b31d913f8e4be82ea9ca339447644fe18e1a3b227efc11d12313f7642c886112420cac1c74fdb9cc239dc7664fd98ae226ac2b94fd78dc61b944984fd58cc21aca7d7cfaf12393f4e48b85611356157a7e8c91d1cc63e047668e970d653f3e46088c912613eb64308fad130e0e3a7e0c925026a3f027e6ce971d993f2e74f8ecc9f931b544df86d29f5b21644308fad12413f1e12d82f09f8b199c45587ec9f87067448d4fc187be0f427dfc19912353ef631d86129f7721644904fb98b5e233c2e74fb78e223b227dac5af12493ece77284089f63031c28489209f5f1a5c32b86b49f5b0c8c1c94fab9d9a3e0433886da9f5324841b3836d1bd20dcc7654fa7923203541d78eec9ee308647b84fa5922e110c2c185689f4723442e74fa19da6169c27d84f49f3f22c444a4f9d8356013404d4f9b8a323b227ccc91b035604ec0cf4f979232145c2b84f95825e068a7c9c2c505823b2a7c8c5351edd3e3e08b89189f1b238c454885f11f13e2e77488e910ce231c47d4f898dae26f436d4f87924a226c4e488969f0b01640d5809a9f071f843f18ec89f031b9c3708ecc9eff23344924f7d923a110c37386b89ef70c941ea4f738eb63dca7bcc79f0f32)) (q (ReplayFast.packedGroup 6 0x3bf457e512995423cbe53f8a909e63284c798512794223cc27accf59224e3cbc6c45127a24e36427accf5922523cbc6c35129a24e363a82fd05f1a9244a469f505fa0be354a899d1331a8e44a469e5133a0be3542795cf2b1a8a44a469d4f2ba0be353a77acef52256335a77ad04919c93cb6796912b19a93cb68248ce2a24b44948958cd0a24b412466f4f3b9e7644947788bf8a24b44bc6034f3ba25a30527a1cf431e763bc45fb4f3ba25e30127a1d12d18253d167a28f431de22fd27a1d12f18053d168968c109e9b3d347a28ef117e53d168978c009e9b44b46074eeb9dd63d348b38bbe9e9b44c45e64f579eae3d348b38bbc9e9b44c45e54f559eaa3d348b38bba9e9b44c45e44f539ea63d348b38bb89e9b44c45e34f4b9e963d3479e8ad71e893d2e77e8b00a23b44747a58f431e762b5288ecefd15fd3cc6798911d224a3cb477a8f2b2265499e19887d9124149966a0886b1a85498e65e8303197549863e289149d0b245448c863309a23a142b9525f9da603a406780bca2c3324464990e722c144063399100a4bb3b5435186790ca545c617e891f115645c292dced108fe11ea887c9190afe443a92cced1009a012292bc91b0c764562863d0c70ef20bba888ced52221495648d88ef22b1494e77381b9081d416649283dd20b1419e7699066a4a33b440308048a19f3b44867524f9dc21dac3e8524d9da2013c1308048a0bb3b4c07380d101793ba6774905ca06b3ba481a508da11a2462823c7c5208d408e77490229e2b3c5448b4f95923606ac7ca4f0f9dba3c3a7b7ced31edd3e467698f90a28345044914dcb9b96375415b524b923641d44aa819ea4930bfc77383a5081d491e3218ee910de1f0c47d5061a0c2245281cc7e32071402e80589189fd73fac48d52459db201ca921c575123149062bd8918a47f0f44492523d8796249291dc3d3124948e676f864aa46f15dc48c52358af22462919c569122d48c6145891ea45f3b543294ee39dc621ca916c7ef124148ae77288e0a4533b7434a52279dce103a912c6151235488e308891aa4431d0c48f521f8e7e247a7c5c7b91f15487676a81d6a4371d0448f52199dae11ba90bcee10fa1485635e891ca4271aec48e521186ce2482907ced301794836144891ea4170a3448f5209851e247a903c293123d48167708320a4070a4448f52019db614ca8ffced1009147f611a891ca3f73b3c01251f9823224628fbc233123947d61b28920a3e70da449051f186d624828f7cedb01c947b608a8918a3d73b5c02251e9872a248a8f3c38f124547961c88922a3c73b4c27a51e19dbe073a8efc23d1239477611d891ca3b708dc48e51d9872e248a8ebc7f1124147563f98920a3a7159448b51d18abe245a8e7c567122d4736359891ca397158448b51c98fea24828e3c6b51239471677388f8a3871ae448e51c1912e24928dfc89b124946f677488faa377224c49251b98c2e246a8dbc7eb124146d644e8924a367226449251b1912a24928d7c3cd124946b60cf891aa357068448d51a989a624528d3ced108f5469626b8914a347133448a51a189aa24528cfc4cf1229467630c891aa337134448a51998c26246a8cbc60f123546567748414a26f248442c90d7217d3bfe016891d088a245a79ecf3d1dfe2ae45478a9f15462a4c89b919394f601fc53e4eff953e3bfa8c8c91b0c2226bc30a518f843a088c763518d924a233c2d790e4a3170c1c3ce82eca3132cac2c38b2c9f8b3f1449051878f761a6436d5185865e3b1a8c1cecf0d36115421d4f17923215fc78b518192323db487685831d9945fe3b58773126145f61ca8922a26744cc5124eff9dfe2a9a801d0031acd45ee8018d64a24b4494528511da23a29828bcc573123145de35b891ca2eb020409c911aa2e705844a88164a2e3247c1808307123a199c3a2516f9882094c621511b9da2099c88d516d96ee17945bc516b99221d84649516996ee17ac5bc5167976a44e45d95165970a2ddc4b28b78a2c731043748c42a2c31db4498515fa09a01842e7515d85d2253c179515b8c76183a8acc4b90c1d455e3108610a2ab247411e89430471454e180807d1e35454622c8914a29f248c19d914d875e45028a5cfb704d20bba886cf81221a3b328a4c11b1231451e45488a51261451612d82eea2870bbc4b782e8a2830e544b8838ca27f24840f683f106cd44f63ae875912613e8e24c8fa2a277110435a51398c82245277cc14f029a3b1a783c31f122a3c1624c84cca05f40bc4924f0d9232146c8584f359f6242d279bc91d1c7a39143594ef39d9e10ea7d8cfb1122d3bbe28985df0ba53c2638086fd1d913c2e16182bf125d44d689a8f0b1e123bbc79f8adb1de63cdc79a8f0d1e0a3c1c77c8abd157e2a3c89c8a7b155e021c526513994aa29a489c8a7d1562297c2618914a27329dc5328a7515122a6454f8aa89e6b3cd45428a8f152d3cde5478f3715322aac7868abe9e173bf45825135960e2c5a780cefd16053cfe79f8f011dfe2aac89a8f3715353c0655d8eff153e2a9a77fd135151e2a5a89bcf33150144d67998f35150d3cce7999135226e3bfc78091331e1544de8928a52a26b44745315133922a288422c8a22a2632f0476f8bc2a25f2fec76e8bfca25b30248968c09042e302a896c91d0d3a302a895c91519961f146665129922e) (q (ReplayFast.packedGroup 6 0x26dc8e1539b92460ebc9bf539988ae41f29cbc5e10ba94e562f084910ba94e4e48a87bf122a126422b91a2a72301f417e82ee9cf342fc73c91c8a71f10fc779538d9cfe39cc2eb538b8cce4e268e38e4124294e1e492813b270b0f8c8d7537da6fa248a9c1c495234d4e061d48398a6ff248c0769062a6fb03b41da9062a6f7246c0d481bb23594de628d849911ae173a870c3f521c14dde28e8822a63b2484983931ca6eb248448b850710ba47529b9d36d23f54dc69a282b4a6df1884841536d80ee01ec763536b8c424cdc30d536990d647929b3cf2703de247a9b2c86b076a1b4a9b1c65f24b938f649091d5260e38f48e8ce4323a14d860a5814925b14d7e28985d6a6bb41348d1535b8c4214dc30d50d787ba435a9acc91f03d60b04903535790d60eb4369535581ea03dc78c53538cca46da9a8c925080240ba969cf810bda4b4a9a7c0af015a24ba871c8ab124a438c09a90dea69b465c4d69224a697050409f92d89bb3433c86a8ec71bb205729a4c5450a863b229a3d2fb1232151c8f3509fa13e247a9a2d04d23454d0e48c88650b0a490a9a0c62f0c7a40ea99fce5523363914983533d8382069299dc55d0ab243ca87bc6d30dae3a3c87b5339a0f6246299bc53f0a7a3b2299ad21d222207ec369533388823bca998c329064e3b1a997c0d1241d433e1398077219d4cb68ed896b23b94cae48f8481117a4c8a77bcef710ba245a994ce571cc246a2993c921117a199c91653258a7a419a991c91f0cce4b1a990c86b076a4c7a813c513204d4c7e7668f810ce61b7298ec9212392475433185051d994c6e8ea8e99217d4c663ea87d71d914c5e32c922ea21b443448e531581da245c3108f0323394c4e1d092faa62312342f0930f8bb226a42ea52fd8faa4bf2986c11f024a3e4a985c1ab00fa04bc0d253099d8e435492f5307906a20dc76653058912496a981d26706460cdc49088ad23614c0689c81c12449426e48c909b1f1d435e86b91b0a5ff084c03d92e0a5fb197492e52fba3ce255c8ec5185865a461297cc1bf038e24ba97bc62f0c3e3faa97ac1df24394bce0fc921ca06340c449252f1924a0f8c2d890dea5df24941f1814121bd405e80b8924a5db2494200923d25d7052c0a48ec6a5d3078c90e52e78c5e187491252e580b248c2867c061009a433a86bd0d707e62482971c7d31eca0e8449052e180524b7e07891faa5bb12c48d352db86261eac48f52d9844a089c76352d79dfe4b343ce809700b2247a96ac7db0fba3b22969cfd70bce3e02968c7db259f19dc91752cda59a1e84187891ea59b1e9448e4f279e4e19a448e52cb993e328482b8c8518ce31c2964c1e303ca4b1e48f879d21854b1648d85370c4246e2961c91b0a8a13048cb4f8d8742248c1918f229dcf1e8c77386291f194b0604f894701314afe052805501354af667d8d0ca24b33b46609124a577325c65552b998da321a77ecc6d190149ae6238c5ca4e744b46184f51983a30c2897cc1d186d44c6898912e9e9b2df45c94f5396fa2e6293bcb5316cd49fe5a98b6c9e733ce45a25281961a2c927a4cf49163d49f65868b1ea25744ac93e928119dd44ae8958cfca4fb49f4892927f198549f693d927d195949ee93c927b193149e693a9279190549d693a927718dd49d68b3927518bd459e778916718913bc68968ef1186544b68968f531e9a3d445f2512da25a307a7a9d2711ea649cc5d55271a4de49c45ca526fa4da49bc5bf526da4d249b45b45269a4d249ac5aa52699e7249a45a34f399e823ce45994f419e923d045904efb9da236ac7ae8efa9e933d2477e8b0ea2af03b448d80f322ae245a801ced100ea013c0a28048a22b096437686f104ae4452797c91b0a8a18ec25a860ea0db386470a906ca0d33b4c3ee85b920d144a647884eca23b102c0594f3d9e7a2a8c88e9129156d3d2679e8f491e5e2a9282fd05f20054a169429002a513417c94452b7a50a4a2295acd191a514ace68b8d28a563346469352af9a2e349a956ccf51a114aae67a8d06a55332dc77a52a7991e3292952cc8d19494a8e6478ca2a5433234651529f98ca31ea94ecc3d18a54a6e61f8c52a53330f462a5297987e315294acf3b18513bae5cf8eeaa5272e84775529196ea2e22947cb7317113cfe5ba8b8a9e672d345af5135a26a2cf279ecf3d1e662a0a79eca7f15293d666bd8f589e8f35e47ac4f4f9af635fa780cd791afd4a369468b26a26b4a3489a8b289e973d2c588528da51a3c047a78f471e7a3cfc56c528d9e962c52945cf4b16253d666be8f589ff335bc7fc50039abe400a944cd5d200545ee6ad917aa50f35648bd505f9a6a417a942cd3320bd44ce6989132a50734bc8994f2b9a5a3caa895d28119d53bd66648ef49e5b331c7965049998a41248958cd2a09341246705281a4fe4a0465f912b199d4a068248cdca4ff32a493ecc9524f731fc93ccc6b24ef316c93acc4522cf30bc778d12d18353cee5f58f3a9e872fa47a14f4597ce3d12897cbe31e9944b67a8912d225e2f847788bf0a25f44bc5ff512da25a3032775cbb11dd53d5e5d78f569eab2eb47aa513197523d4a7a8d2731ea244c45d39167176d44c68988bc4a4e72e44938cb7b24df2d94936cb5124d72d0c934cb2f1e732c747a0cefd16153d2655a911c9dfb44a477e8f491e822b4c5598f389dfb) (ReplayFast.packedGroup 6 0x50dc87892209fb33f6448c53e38cf23b227ffc9190afe14448bc4e719ce245e29a1c923123601f49ee934301da24647ff80f525b24f8c92c904d1fd940063e18f130f6642a490c4e939d26208a9a1c91b00fa4f740d59074a7b70fdc1eb83d49fff248c48d807d27ba245ca2993e322ba0bac7ff926106020bf448a891d123e4b6c9ed88a7114606ac925907512323c0c22b934320024f9c24690f9233e232ca0d53db923601f41758301123a4b6c17e891f22ba2454930892328a64f7448b8fff0356492c48c845720024f6c9f3541b89ba136c49853dba86e4f6a9eec91b025e248c48d93dd044a089c9fd53dd9246514c48d89171ffe2d8c9f193dd123601f417582fd123e22c45a78b412836449c8ae8a9f14f63cf4945928d11562484583928116762d2c5ad8b6f122a4984180892328a6247496d891728a244d4799813b1aaa446467c93ed22c64fbc6338c17060a0c7418b93e11a16513461692651a56339c6538c59171e500463e93e7281a12349478fed1dd6246458d929501da4dfc1d5927d253a40ac59b8b85209606f45a48b9b125e2d5c7ab8b6b1e862e046128b9718723d546278f4518c6308461a8c4b18c24edc68d837b1a394f8649194531236245c9f08fff044a089c9fd53e1a7c64f7448b892312364f8407b8fad044a4fea7d6c0ed123203dc03e915d05d6498418082fd122a247448f845725b640049f393fb21e250dc9798f2724414f8648b892312364f84112822727f54f86491807d22ba0bac9cd906324c20c0417e891910d6245448e891f08ae4f847d692db114e400437286e3221a123487c919f09b63f9a7ffc07d22ba3ffc1755453843e4bee18d915ca7bb248c48d93dd044a089c9fd5089889a2452a05c6731e1d4eee48e8f8127763b3278fc9190afe143c78f53e7923a3e049f353b798ee32249db5321923a3e04766866324294f769f1891b00fa4574175926106360c0417e8915123a247c96d89171ffe51449ee892326fe4c84467940b21114f7648c886927b951464919451123a248c9cd937f25f641bc43588611d9e114c22093fb238e3c9c99a54519232115c800544f8fa64702a26c8cf1ad5400648c850f20014fe646793d89fff0bf448f830124c2248c7ff944b27f14f969f29214a897247437393f4a89312642ed544787fe0f5278ac9170afe140478a8991246551161cd892ea787246c0e093c2a887084c48e54419cae39848cf543f8afe3b32a1ec581248550ee68a92b5276250e66918d25200a342c68754379cb6394c8cf5435965604ac596543396ee17bc5bc5431a3122c6c93e542f98e250b66428c9aa8573e048839088a853124c2e74f3d951e3cf2798ceff012d449e8938eff1e61509e6108c34a84b2cac2c68b2ca847124c7644dcb8136025c6e58dc11d95508604d8dc1012d507e48f8055058a403aa0ecc9105a2324aa0dcad11f622b3aa0cccff1a1d505e2f98ecca82b3c047a3501b92323c3428d901aa8272d3c5ab54119232143c2eb8e7b2469501e1ef83d4a7bb49849ee8915091a115ca03919ea81f39842f48fd7249e24c2a06cb770be62de29eec91f1f023b349ee86dca16f324485b8c92a817399472e921aa813175473885cea80f396c9ed5405a102397c86154038cae48baa00d3e3123601f449194011246246c17e891f026e04e496c915d24c2234448a93e909323dcc33e8756a8030bac112822727f54ffe7939388a7fb050c0a28ec6a7f704dc09c8ec6a7f34bec48c53f7889a1b5a9fac91d088621849ce53f39ce239fc80e53f197ba40845ef53ef99764b6c65e53ed97ba3c9c5ef53eb8cce1fda9d2c1b1035224ba9e0c4f723c54fa646884991f4639c42ea53e3923601f449293e327d2249448d807d27820c6c9d253c1923624949e0891d029e05349f18e1f1c423e0449192d9277e45729f4d23d27d20c6c174821f12454fa61fd83f7123601f49f4830105d6084c491501b9c7248d29f4ce1f1c42246c03e891d1f024efc17782f9060a4b6c48b844322ee21849f489231236492c07681a9203647a29f4c919089e146c434858322f14efe9308f89089a24529dbd2a725964aa465992ab1e5a4eda9e6c5dd27994f8e48d807d27c60c04175821312454f8e492891b00fa24749f1923d235e0ff420088d903564e1c1ef90e12496247c49089190cce146c43485d70b9e395c98388250ce63b349df8916a7cf3b34886866127cb264490953e3924a04ec48d53e1a4c21b5c9efc45712294f763308e9121014f6e878921aa00324642bf924122f23c0c80053d98bbe4d7a759c507122d3a067408eb312614f5e5588aaf014a02ac76553d5a3c63b229e9cecd1ee64f463388756a79f3c0c48b53cd8bc624c29e5cc89193d4f2664f8cb2a78f248c10f937ca78b2f749b38bdea78703b47df4fff923a4b6c16c8ffea78301f418082eb042a083c77c53bf924246bc2818859226e272c8db53bd85fa0baa9ddc663238538fe8e58e3f239d4ee642c8f7ca76f4abc67993b11a064ed66898d22a76703b448c53b1a56e4a0c7fc92871e0240f47a353af8886245a9d6ce3b1c8a467a9d5ceff1ff54ea62f08ecca74f071449753a585d2088410d8ef8a7470bbc4b982eaa74314d429c8ec8a73f2d5c5b5510ba5f6248a7ffc91d0dce387c7108fff089e1b5c43891d9122e2184885539da2ee)))) (q (q (ReplayFast.packedGroup 6 0x3b22aa7c497234d45a65bb8b7922d217d4498554d924222b4a46554b81ee369410c80292a7d552601491fca88b0e7ca225165970e45945b18b6aaa8f097c20090c0aa8b46ac4a68fbeaa8707dc12e92e8aa830ce4979553f9d8e432c8fd553d9da63dc2a19d433281a3b328c1c53923053ef67de891aa0e3346c68e90ff20e153f67c194fcaa770b3c7d95539874224726e2cdc31b8a0252a86c37d1d96211ca865537861624baa9ad0211a0554ce3118855238954c602c90c4a6ef4ddc907552f92d24822a96c4c1097e3b22a95c91f03d65492997c0e9265d54a6966879d2411546e48d84c12a35549e7d891b69e4f21ac1d688cd10594d9e9b38f271239549648f9207128e482a6ffcdff04aa3b2aa91c91f061a0164904551b9c2e384ca8d891aaa4318dc2e75517aa2e2482a8fc82d134e209aa8ec92111561f4ca8b52c3a586246aa8dc621266e488aa8cc5a51162227aa8bd22d13424722a8ac5af119e227aa89ced7059a3b2aa88c0bf02ee42d2842c91f0f3a4212a87c0c302b9543676b8eccaa17247449081ed1c05542633d922eaa0f1f6ca82c69f262d53ae48e802b061a53aaa81c1b702b94ede4908ec925aa4edaa7dd4fb1235540689c85d6a58718d496154ff8fa653f6466889ea9f718d49624e5189823eda719ce331d163942a7ccc2d189631348b18c191ea153de17e826927454e2690a93891d363b32a7ac4b3270553ce46791baa87b2464319943ca7030e6c9c054f1924a051c7b554efa66a4792a76c25b00fa0c6c7d654eb923a07b41d091fca9d324548cd89992341539e0ae8de702c1539622b919aa9c709740fc92f4a9c318ec9ad54df90ba21648f2820b1239410649283dd208144fe49083a1227d536e49288cf1fdd537649294dd0682536c86454dd924a0f8c91f923b027e3d72a6dcf5d25dd536654f8f3ca88f0f7ca2354d79ec24ef2a6ac4b50a7e114c999520d923221a47cb93e31f9147de48e91f712e24772a69c91f29a64832a4fc91f00b2527c1f894d392f248c2a68c91f04be44961f192309f7b12e47de53b19db63b32a1dd2d5262d49967939473245d5226a4492652875522649092651a2a4ad4a4493b0a55349949d85285a4ca4a12931d26325514fc69f8926322493cae9328f2aa2574f149f89263224e4fb48958d10a093498c824528ba78a4a2a898d3ed226144b69e293ed224e44b461b4f45a7da3d12937d3c5224e49bc5cc4f43a7da3d0a94ad3ed25293d2e9e28f4aa51b4f149465275a24e4fb49e2927519013bc69e293ed224e3bc2939d127278a4fb4939526da78a449c9365279a24e4fb49e29278a2cf449c9e293ed22ce31727a4d127278a3d22938d3c5224e49c2a67d127278a49bc5c94f39a78a449c79c4f41a78a449c7a04f3da78a449c79e5269a78a449c9348b6c9e67519c79952b7a4ca4ada82fd26520bd4a269329288a26749948995283a4ca4a0a956d3f125594aae9f892aa9e5b498c7964ef5a4c632e477a54cda7e233c2810d3f119e53c9e7939021123d532e069920ea993039c0758ec6a2b7456c48d54c786025082a62cf03122d530e48f8ec9296a195c86154c181ea03dc76354bf86360ba2a5ececd260e19cc41454bb90d6418aa5cc679280552de90f89b7243552d638187051d9152ce1d780d11dd952c6467944f9156513a7efce011d9548ce48b9233134243728f6d1ed12ae3f7aa57c91f04b63e4c80751159882445462154ad92460ed40789062a9570c04a54c029012d529e48e80292659529622b88690da5528e5bb818d16f1528610782151d8d527e48f805907e24832a4ec9250b5e23448dd514585fa4512a4dc91b0356492a80ac92508024052a4cc8cf0a36175aa4bc91f05fa403aa17c91f18d2415ca175495a60e1f4c83554939f62141c0b25491923616bc48d90a10c6e26b4307548f923218ec920548d8fa64c1c8ea548b923603b40e091aaa91342e469154878cca3b32a42d127278a3d048488f3923122c6aa41c24d049e24baa40c7b50f2d51fe04c8945013951f6223843d1de551ee029817902c951e648d9199237212d47f85477a2de30d460b8c209f8f0bf47e354699656164448b5439a4ca3454a1c92b525124a0c7fc9287207a51a2a3ad261218e0bcc03b92d8a85318dc2d69428a8e71a5c34d8ec8a8e316ac2da891b28df01f40d5924aa8db084ca35c3011fc73f8c17653ef924222ac89ac65d217d519e9e28b0728ce44d29f8c92319ce499c67453c5959e3ec456853eda7da247c9e293f11239498e93193ef123951a66c08f58a8cf3d2c94654658966124c8d35463896e1144999546180fa4ef2a2fc035004e47ea818c92507fa40c2a2ec84d10963b32a2dc309062224baa2cc31705e93e6e48a848d21f2173c2298f9aa8af507c9ac8ecaa8ab413424c82b69fcf19bc9174e939d2620aa7d6c2fd05e94ede32c90bea80312cc25b8ec8a7ff24743ce93fe9c5713ec8e54e2d9c5a38ac8d1544da35238dc8d15397891a4e5a9f0c027006647ea88cc31b24c23e049df931ea8a319f4417533590b642ca9a1c91710b2141c7e950b3a16624829eec91b12464f749a1933528a203d486792d8a8a3246c03e81ab20e94cd648d807d2786246448b945322ba0bac930830105fa245448e891f08ae4b6c0d590cf20ea03d478180f71d8e21a499a90f71e4e) (q (ReplayFast.packedGroup 6 0x33e485c8d22ad03142c8f18e750af959fe3dd90f6a14f1a84853567d81aa0dc2b3dc2fb04b60bd2b3cc8cf0a323a4ab3bcf8921124c7ab3ac92511621bdc8e05673843e0ed48324f9f924a1bfc7cf5671924a23bc38491baacdf2484062837523e159b68b58c7ca8272e148b2916d282554067e1905b2a0159ae48e8f81221a110c9ce566987be0ff4138813b07a9599e1f8815caccb4384456815ca4cf499c491558b9232113cac55663aca60e8487956559236522c4a693c2acb359644e59654acc32cac2ca8b2ca1db246422b863b21d9597e62086f11885597629b8916a39f594c1d091b6aaeb38fcaba91cea7274e4c31f8914acb70f6c91356598e521c9c8db56578d4a115436956558e521c9c85f5653874e4cd448e56519046272c412536f8b32246c31a94fb133e4dbaa0ad28d1a1649fc5c08b971eaa308461a8c4b18c231c46428c9b2afe576468992b524ee3d348988f5124d63bf495d8d011a1e3494941905f1ff2505481e917b1e56593e68f8d21217233e495e550d9a363474424950cac9b187c3128930ac97113c2c19242ac9358fc79a56479dba3b32a70c8ef0b4a5382b22c08b011e47f2b21c4512be558c670a8e190a6a13f428a9630ac8323bca8a563f82f605d4497563d8b4e16a47645537862a54dab1dc51923c558e613a91baac6f24640e080ed1f4d4a365d281b717454ab6956928d2c6a2c8a946d28d167158d65958b2d1636256458c563398b209d462b550d9a36543468e5631a5aa4f52b17c265277958b649085070cce58ae8db9629939642fa9a9c921117a17842ef930726a63b32b13d0e111564822b12c4df09ca3b32735ce4f1cd63b22b11c1310676532ab10c15d2c3f256c0ad52d7923a470c96b9214ac3b44e431b902aac37114c7645619893251326fec2f5060a0be44974dfb9bf637f490156178d424e3ab0ac921245a26e48ea5613896212d47644dc98f22557c175557baaf6375c6e49244ac2303b40d2560f9df2561c907560d98ea348c6448d13193e565ca9a55f584b60c6cafa560b963249f282dc91b20b63f0a90dd21b296e5826181891cabeb0824afa560791aa46f2b02c91908ae57ca99ec12f2679580e89c81c10ba95806abf95ff993632748b58c7d1df957f648d81ab219641d2afdc9170afe140c8e755f985fe24baafbc91b035601f483a55f585f60bcaaf9c9190c7e3c32af8c07d28d9521e49088ab260e5234a8e8503290d57a637f95e8abdf04840948f92abdb2ddc0c48b78abd7247c9018949240d57a645595dcabcf18dc8cb4f3f924a0f7c91f5291a5223cfc5bb8b7916de25945b155e5a19248f2af1c921115a42faaf0c79d0dfe1e5aaefc1ab02760692846c91910d24232aeec925236226cc8da55db91de41d282ec0c320b93d1613794bea0434c447c48f8125a6144c2eb881110163f22715c9171d9e47ec7648eff1c55503e2f8940ea68324549a0933ea0031134800537188024dc2931d26320413bd677a9020a5573bd49554f559eaa3d12956d28d1675408681092acabb340846824f3ba092325c6584f439e864fb479d8c2aabaf3d0c61354cd9e863092824d04929993cb665a8f2cab230204ac855d5897a2452ae9c4bb122950ee70d943aaba3249409e94f2ab9f246c0d593fb2359550e8c78ec7230a550aa58c341065e52c4490548da91a2482ae6c1ab00fa03b499e55198dfe5462972c91f07e24b92a91d0e12a45518e29c9462a9731a5ca5c55cb8636082417854b381d252caa27d44f12495726a588924a77f0c6c9df53638faa4d8a99cc5371e064ce29bac3a126e9427e32b909eab8f4dbc48d5347a68e248a973d2e712354b4638692d0ab8b168c24092dca5ef4bdc48d52e184324b82ae1c32703f24ba2989c92304264c4aae0c86b072d3e1617e8f849df7369477d54e384220ce4a7154f58e1653d2adfc6ed21d61bc49d855078e22541a8c1c441230554361bf950cab7b0cb412e81e322215516aa2891aa65f0cec99754b7a96e247a8f6d1ed123156ee0a2808104e649429ced39d12394d369a6891aab73168427d853d23c556de2d1848908fa4b72996d32d12394bf637e92fc9f1b3e3449155b580b6243c2425469a8d22cb2940d28b250156ce46691b4ab632484455931aab5f22c48d955ad91a246caad5c33906763b1aad4c5a52361569e49290c9235d54664779518ab4b432490e55a391562492ad0d2d52381567e333891cab3b249437b88cd289d566e4918f712b330e848f3559799663cb2858c4572161565601c91faab2706b40d3892eab23020c763558f8dee2492ac6c4ff23c5562e2c19236ab1306ac0b0558786660cd47635585810247fa6e6d263255537266e48dcd02c1560e35186a52aed560664d957fa99a32bc824557d965604b45964dd79ba2375c0b0557b9b9e374c0b0543f8b0650faabcc6370c3555de2d685ab1d9155d673e8eccaae736e46db93d6aae318dc48a556f99124f269e48f2caadb458c48e556b9882458c115891caad331044bb8c42a5774aec9f85567923614dc31a91b8a14b1a84852523f924a46bc4bf923eaacb1eecab1c4570dad558648a87bb2345557e10b869d123955765b1916d16d62e02aadc08125b142f60bb90bcaab30994aabc3e307a955564908503217d554e48d807d293548d648c857f0a1e48d2aa8c7070e16) (ReplayFast.packedGroup 6 0x9c497d57998b3a5192bbbd7771a39480628988370a0a177c9005797a1222d62bcac63b21615e4e8489276af23581448a578f9922324ca0e93b0af1b144c424906aaf1745ec81e526b9ea25a6c9355789984630d29d8c77727615e1e642963398965c6c638573191565cc29e4cc89279258cabc2d72d1dba50cab85cb5916c655745b5970aaf073214ac05781972e3d52bbfd09116b22daabbec1f724395dee1fb83d921bd49c69389130aef34abca9a93b5a76a4aa2bbbc37d06fe3b2abbac67f05693c7e48c86351e3d5dce33388ab2809474e2bf850323a55dc613b9540ac97592c48c558d8a325632bb7d6131d92114c779576d88a63952888d1111d8d5dae138830100fa0bd2bb4c02923f55d9e0da83152cb5585e2249616aecb3b24bb1c4952b895d869828ec8a4e749cc778926b22df45bc60b575fac263952baec305244d5d6e182892eaeb33d44935575784e24f72746ce911d1a4202baac91d060247f2b50c3172d415af649282652d7937be7df8def20e95d4e8a891faaea3246c2d79566ae9f19cc36a574d922a1efc24c91a8aba304ecae8508d9232115c846574b8186483aba4c5b30a2a478a8c0cf1712323b342259180ae8f19cc37686d49ed709c47b55745a03243caba1c54d21e55d064239228ae6f26a4b9b573f9df248f2967c65d259d5cf63e187b32075522e48d812f29155ceea0e8ecb2e7332441668c92a37b1f048de57379c46389cb955735a80a3e02a89cc9119265074a8990b6ae673884712972aae63199c86156d792421994b6b572f8cba19e4917572d96ee5bc45bc572ba60e20b483586732e53144c766572784e240bab92ce371c86490ab91c51320d54e16492826527095c8676c8eccae3f096c7af4e719cf639c2b8ecf1905d152fe13a86ff297d49ee3d98930a40b481476653c5a4e649aa893cc910592324a9f6c83f108a24c29f8c91908ae43a2b3bcf812ced412636c89950db9464e3768ecca82b06f47e151119ece4442b27cd0b1a1e593a943d28720795a0e1389452abdf57bcb415633abde58cca0a56edac665bb48c99048a51b58cc8c996ed251a4fc49f69127278a49ec6554eebac6657bc7755489abde5222a1cd5ef28715216b76919329094aa6af792a8a25758ccb769193251a44aa935d63324d544b6b769193251a44b2937d1932dda49ba94fd633253d412eb19904aa4eb58cc8c996ed251a49d2939d1932dda49ca936d1932dda49b293cd6332dda464c94692789e93464c7a45271a3265bb493854cfa3265bb4a674f39a3265bb479c4f41a3263d0279ed1931e794246b769090a4d35bb48c992689e675bb47995467adda519c5a68b609ff357bc7fc503dabde40f2b8dd63318c15c66b768b4aae2f5bb45a45715ac66318aafcd5f9125e0c5c179558580ba012cac252058ce64c7c4ca86d8a10f421c8d44dc1924a0f5c1fb923aa2cf249491d8963235d4ea62ef93a89de35bb4b1991931de249acb7991669b87370c6e09204ae27423c5b15711832e18dc8cb570fa1c25c24a69570d9dbe24bab85cb83169e49dab32d6652e1322ac02c891ea1ef115c72a90f6ae0f06144975705888e4e3a7a9cf531ea956a649288ad2b515c0e0619666ae0343841ad866723915bfe48a87bb29c95bf624996d8adf70d6c1af9230adf33954b3f56f78cce5ab2b7ac9250dfe56bab79d569185957be6b488d91ad545965b89164a61b4c34af78f0aa1af0f7449290e121ae273c8d956f1831a062476556ef82763cfab76cb3f2dd22d02b75c92507ba09948d756e9827a16c448d56e780fa0c0417556e5924a09c420096b6adc724941329040ad632494b588f3eadc349848ae56b7924a5adc91e56d58c7651e274ece9d122937166e296d4adbf1004b5c56dda30a479a74ec4571d395b6ea9a8d12adb31a8c3528ec8aa930c34aa456d7924220d48e456d5861a5b527a6cf4d2261400e03082612005477e0f691deadab00ac11f56d39dfa4aeab68c921106a545ab67c6730db15b3615d894b05795b2e5bb817f16f1547e7488e9f2a3d3a76930831b10d219cca8f8e9d0da95a7e186969ead933ec491656c795622abc27484e712615b16b2991e4ad87248c1959312ad83030c92f54d9a326536274cce8d1d32547a829c40120a55afea668c38ad7b0f74195904112c648ea80bc40104be405ab5dcec700c20ad2b5cc32b04e2501ab5bc98521bd5ad62d085a31d915ace1958f3ead6304ec2d8891aad5f3d6c0c19482ad5b247c3ce9080a8c71a84a3156ab89321d5ab54d34f23355a9e076933cad4b016c02c921ead4703a40788f74ad430be417653798c7e4de2b4fc91f03da527aafcc2f72bf14ec6166877127613ea64908ecb03d63ea2875cc4121d6310ab4ecf5517022e5ab4dcc412b7e310ab4cc25d1d8d5a5e2f392009eaf55fc67f4dd1a46237449035049a51a41249e293ed224e49ec6584f55a51a3d52775d28d25222dc47758b85252a2e6c94e8f57209653349508c391b9a313c9578c632c1a4aa2898d28d22615a569468f56a5274a349495693a51a3baa778d28d1de149ce9469272a2cf4a348b35691923e22c4861568f923e3b2c7c981e724055a3687091b4a7634ec476555398d3254e4491568b83ea4872b44c30d123d5a1e8c283a107315a163ca808505d55a0e68595d91a26522495a8cff2552))) (q (ReplayFast.packedGroup 6 0x5012c45c0c52169622601c92feb10b087cc40988531120cac2d7988511de087c1da937d20c63c0c8ac8914b113606c490588786360bd2c42c21f2f35478604391e12fef047c0928eca9c8f164c8548e431c8e44f4bfb58838b4a1884c3d58818dfe09d497d53bf8dce4efac3fc7e1297161f68d989cf236161ee911899d237161e649287d32319597e616929d25323104621965f18721bb4a66943330ef2e04b4a56f18bde591cb7854a1a9423b1ac3ac82d135220a2bf3c8d72fcd6016a669804a3df06048f758739c421414c094e2d922a18dc716587189321752c37c51922bd61b617c831705dd60d634c8599306961ae9fd9610adeb249447796f4b0d3313cb8a586798ce3bf2c32cf4d22da533ac31d1631831590eb218918ab3f567c8e358618cce1afa7f6c7d31fd93a4e2e78e930bad617e10d977cb0bb247434c86c12429406e61691632eb14f266169163253a30e46279715254237349e44fed919e246428d8fed2932406c749ce571d2543a648c8635122a12e422b90e92dfa5be2893cc93059e449ac2dce1f216d616624b8756b0af16bc8e04e9390563a4c9c68eccadbb51b4109807700f65b72c2ac225065a479ac29d3fb2bf961469ef9560abbb4b54aee584fa8663b5cb96575d87da5d72963c657258d6136477908ab0970be4a2c5849922a18ecc2454f9a556321495794f8b0931a6448a84b90f76559422b97eab08f557c8f353c9ae324f22c22c5990b824c3ac21c4932345610609a9558a7331efc9cc583fa2da3d4ac1ed695252560ee22b8e54b07343c4a1b94b6b06f50149c490809ce339c42eb58358f7618dc9889832a11712e484558339f024c7c2268f88b063326c796582f84be4e1ac16c84f10624722c15c5130a323e04bd48ec8adf3246448a863b0f765be2c14d2612bc1609e3dd94a4b04b575c61c5823993a3cb2786cf0d12313a8675091a2a7ab4d249ea560791da1ef4b03582193361762a82d3192a0a3b22bbcd2ab2ef1607e76f8930b03b4c1c98c882ab03722acbfd581987c6097c7fe5817a0965c64bec5815a1c222ac91f4f0da6923b2422a86351e19604e2cc93a90b8960464559640a97b438445591ae9e8f146c7494f019e023d1ab9bd7372979603e8a88ed12a7d5de67969778adfb2454b7e9560af474eb4bd1501184be4042b92d7251d996036610980baaba5e02c04cab12c4a2aba716c91509321efc716976eb00f3cf493e58059872600e62797189eb309c47ac580184ca4042bffc3e300b20582bfecab1269e2abaa7cd2a9193653e46914f5987fa48f27fccd011a1e3494941905f1ff23d64bc58f2b1a3e34848028cf725795fee3e99640ae172d3c5ab927f2e155fe66458c9eafef442490b5483a25e458cbd854cf969e49b47a69713299d5abeb57818129055c1e5bb8b7922425c1abfacd1b10723472bf9c31b20894a7e2259242ae23574cb749710ac1f36bc6d5960e9e87246c09d95f6ac6338742d99630a0bb0ca409b905caa9736a46d3954aa5274a4c7a15693ad263d0a94ad29325293d3eb4992949ff33fe47a74f019ff23c02b8ad715253d5fc6b8a8c76ae335c5463a52ada55a5c62b4acb9d2d295c5e59b9716af7f1a64bdf55e7abce246aaf2d5e512495fbe0db809aae635cc448f5159a2b2246abbdd77b12495cbe3ea972ea3a7474c48b5773aee6247a967c6f5259d5526aa4891ca02f405c4925701a66a5c02829d05312495b7e09a96deacd30c94b345659acb22482a70c4b929c159ceb398922abd357a449252659c363874932543b9c2e50eaae6c12f2b995e663809798ab1b1f5cac6536fa6de246aa6ac69b29a952cea5989189cd716ac3eb85192649570e12e95c29c6338c473557ed9f6258eabf5ce551f015fa63ce9480afcf1464a9057e5828201340ae57d195622abcbe893d6a747099417e93a2a7db4fb468e552189325482a24c8d70a325122bf1c3df235d44c631b944ca99f533c8985777aeee346abf0c83f1a395f7e2cc861aa327464cb864f5597023d4ab86cf73260e5c34766560da55e313c95497152c193c861328f20a4df49bc7aa558787be561c8d757dd9c5e3b22bedc3dd247d5f669508c891b9a327cacb97799a16248467b90b92ef14ed695793b4afaf424493f517ba50645eab86c6750cca48a2a16d42d1e59449e893970d22c15c6e626971aa07b45b45c057ad95622abcbd693d6a2f7417c7958ff922f63d3c81e8f58abcf584caf357d589265712909c6610dc2484abe9d31127b23b32777c9991ddd444e68d8d1d20aa0dfc1be9112afa33b74b1257cf9f6242fabe6c8350ce620b2b5bc925028e5adaa5ece291c46389ca5e51598c6e4562be5d5d91a255f2618d82092ed556362cd958caf8f3104621965f23255f1633c94a4a9f3344c7969534aad35c6cab494f8af8730d4bd85571aae25f06ae9807d232d5c2eb85908f17015efe3dd94012bc15ef66488c932f770b24167892eaddf5bbc4925727924a0ff4b9357b99636043c58c57b797365a529d8c2d127615ed659a9716a943528497956bb9e325aeabd9c3d907a95e662409798af63312cb8d57af80a63d6aa35c20928d55eb676d9624af5724944678fe521c95ea6245925aaf4f20cc41889150c76115c8cd8e552f4b3c4c98357a3889a1b52bd0d27d21215e7e09f81411d8d5e760df91e0af37) (q (ReplayFast.packedGroup 6 0x572cc59926723195abea6a8ec8b167572cc5f98b2a703622cabd575d873e06d4bae5899a19e6232ae5d5cb2ce603a40788f672b9662641ef96e9065616bc8d750b59f0658ea704c3511c1242d2bd7c50130256266c4c8914a17703140c4815a9beb1f8c8f1589984e262fcbcd84b93132572c6fa90bb06565ebc076807d2c224e040de81c506365ababd7d5cb317e5e6c6fa9158ad5f4f6c6fe4df39be63bb28aac91d22aa5abc85a9173018a5ebabefc6372fbd57a671f9018b197248433296d0ab97572c48a58899fe246c2ae5d5cb24ce2484c4498cb317e0c04af498b0b1434d7492655cb9242632cc4495cab0bf09bcc2f55cb86022494c5f98b109724f1ca4858b1924a57c4c58949104ea574cae55503826a2d8ac0dc6ff30355df682592a0b14b43249a85889b196622419f834131496226c659889063609c418082f52efa01dcc4758a5863609c49d858219b5636bcc1056af84960944b5758c98c6e63228dec8d3237960861a0988eb1632494a4898b1096a577273fce7f30424e32c65c915317e632cc5295030f0a6282a81d8bf097224743ce87bb0f2d626609d9898b1972484c5f979b25f6249413a88ab3196499c8d8891d2a062452c65d2fb04de09ccc4751c58c4a4712c64c5ad26995d169b682eaa2775094b308ecca2232484281883721e54e9e0de93a6b14b248448e866731495abec5196aea71750fc2be58bfb17e4e2c8888925136a44ecb39832f01e23c6289dc2752b922482b0fc1b72c3d4e2ec5f821f076a52b483180e91e3162fe888892511de087c97d5389923a199c455959f2712110496a9554a22309c4888832b12420d0419f821f317e216448e831b276162fe8888341067e0cac4909267317e1e2c3bf87870f22267c10f831b276224749c5866727ca2484735891d0cce44ec48a86372e8a1b1c8d1538ba7162472888d8bf043e0ed483196a3295a23bcc4491111242617cbcf97e2a2232454c5f821f076a418cb5180e9295a63143c5877f0f2223bcc44831b30be4444976936d27623eb448e86370cce40bcbcf965911b23cfcc0a904d313a60dac63cfb126116316b2991d8ac5b22f4b1658c38602630693082f2b17f09c4a2958bda74a069280cc921260e4754b6b9018b15b0344a598df39be647e2c44c21f31113e7e49285a511de3e7ab16c92110b258b2c44d889124a16bcc568df724ce4634477892531024becae4827312426234b3958bb924a1694458987cb173466c72a97a4aaf742f4abd8ecaad8304c4b6058b7a34226748cf58b59d8e4354b6058b3924a46343f187e1278e584ca4858ad876a6244c5658b189625242aeec92511565772c56c915311224942d798ad231a1f8c3f093c72bcd62be490885909fa1f747e258adb11224941da88ef295a418c0748f1925f556b649285af2b5962ae0b8816b216962a60768398a333048c76551c58f524712ad7c9250b4a56ba8e7d57f2f0e326aa81d4d530fe3fc280fc441203d587eb0f9502a38b239445391c4a2772474350913a9bd337a40ad560f81820324b075629ac52473a9d8d36d06020bd2b54cf0320c9429e25c90a69beb3c0cb39582baca64762853c5990c6e4c52bb2cf692ec9560e2cc863723396236078988ca7cb4f9448e54bd8c42540ac51c18b030e3b2a96fcb07286154166959282b0bb39ac7645889b1122452794ceff1e5159660a09258a7ff2484281883723ad6276c4e8920b10b5ba409d919cb113622410f979ab13b140cc4e91b6aaf7014cabd58898c6e6224c42832b1bee0d049b6821f26ce499cc528921123a21643ce84b91cd61eecc50879127fe471c90a84411dfe5d14b2c985d2a0a3b4496f90c8ae8b248442c8493091a54149838e8f2e89628648e879d09721a643cb5889b10a0d046fb936d043e0c04c448f7506360bd2c4ece731cfe1742c42c4b9310a4d9cc4e878b3142248473598a3313a12e4c4282710f1662844908783043e4d9c1da97c9313252f4ac1589db10a09c49a88637205e236410f84b926ce0ed4c4e96b12dde628447388ed0f221e1c3bf91d92d86594c48e90a7242a14642eb932925a56276c42821f124239acc4e87bb04e2087c18d830105ea01dcbe49767310a24847358637205e0fec1fb84b926ce0ed4c1587910efe418c8ec988f1e0608a4116839d1daa37d40ef824922a200dcb2c8f052d52413424982bb1d9251f49d89081244252f402d96e923320252c15c92109724d9c1da9899297a560ac4ec91d10b24f1c853c4b9214e1e143c398993139429e48e879d04e24d4431b902f11b212e49b390a70f2262748e39215295a5ba409f814108823b1c76a8ec9305650a2853d34d214e1e5a8ccc1b72339560e31b84b9269a16b473592fd2b0655dc99b947d08a64664bb791d91caa156498391ceb147247442c98a2b14f0fec49751eb815247aac52c921123a216473598a3923a270c3808f09214a44eac50cf3f2dde6262bd2c83110665e92b2cd15123455ab609f8141231d627648e879d26ce627491f8f3f21c22484b569323306e140cb2c589f836e025ac4ec28704fe46bac4dc6212d6a488ac4cd6e90c6e4d32bb3c3a52ecd50c694097b528625c5a782c6371e09625e42e91d8b12b3cd4b1d588b82ee622ac49c50d278162467819062b11f0ed4a56988d20c55f86bf08d1ab11b03a47634f799ef2) (ReplayFast.packedGroup 6 0x660ecc18922a237247c0f382c12bd54bb677f8096b307660c48c82e7044a089c9fe8227044a0b8c9768227044a435488d52ed924a4bb486790c8a7fb246c9fe93c2a237089c11299831232446c6d596ff316a2482b7fc213123a5bfc48a911b1da654b4cc18919042623bcbba8ec92b9a632448b5775923a535448b56ff8cf2541a88dc213123a0b9caaf92d9122a018447787bb0972578488d891eb307660c48a863b0972248c10f87bb2dfe5dd4477955f04262474af0891f33020b7c16d82e305ce400c96c81ab0f7623bc25c95e1123e4afc6fd94e1122d37ee02c9421219a3b2c7c98dfb27325b32cc1d7753302248c109891d043e089c11282df05c60b9caaf99832b9e1004491821f2eea089c112998127fa084c48e82df05c60b9caaf9371043e089c11282df2abe0d04b5d89150cfe609a9b8c3d526e2530403095bb0572016c14190c52dbe24829b8d3fd1f7e245489c84570f76529433f86792d764dc47699400ab9f245422b87bb294a19fc33c95cf22724d149fe93c310d2115c3dd94a50cf2573c89c967f11b2488c25984b70f1a1e547188feea4473954b3b8fff122d59fe3dd967f1f2e500472a5345ad760ad476994012689660e9cc8914aeeb248c11399810426247410f82df05c6557c49294f10802432403089150f764e64bba94a4b303248c113822505c6660449292ed219e4322cc0d9813306248c109891d044e089416d82e305ce246c47787d30fc61f8486a92232f7e2452911c921123e0fc49ac8917123614dc91191831fe246440db805932c5660e4918213123a0b6c171955f33061c4498b987f0cf249949728920b307660448d88ef33063fc48c89257135a245a92bc91b11de660c7f892571229660e4919981042624748c18916b303246c25c8914a28f451c8d9597f9fae42b47c4511f924a233c88f577999125ec4bbc597d89f25852cbdc9210fa622b498e5979924a3f94a6d597792460cb4989587db0fa2492cabd957123d5de667b9778a447246c3108599244565d6c46907aa9eb53d498c58e7b1ce2492796d5ff1e5965ce45a88b9126165c680c891eb1136224492596f80f64322bbccc7d259650bcbbc596db0fa2492cb5d55f325d65a648f81ed213954e6aaf95392215626e48d93373135659e0ec968ab2cb2494bcf9384adab5b5448d5963a8424e02cb0d2d92c5d5f7637392189ccf399cbee595f8f7e2452c83d367246161061ff9840a1232a3c54f8915212252145958b2d284a641cbe8548d8a065232caec5a5115a46facadceff23b5656648f81ed25c9655e0ef9230b2ab4d9ca8b5953a6ce4f92ca8c91f05fa013c918586b835661aaca7c9150f7e44e40e090f928123eaa8f9c1e323e5653648f83e304ca48c2ca5d3672405652602b9947858a4822ad6d5ad124965169b694ab1d8d4b7e96f8916b287248428388ad2635546e48d88ef0b4a546cc4d55adab5a2734a4e5941a5aa2492c9fc5a5115a4702c9ec92301d20d048a0593b92460e84195910aab4b56947635857924a233cc2b56078c6e219cb034ef790b23bdaafac8ef2be964e648f830d00565a3a74dc507115a47528efc91d0742477ab5bc92504e25ada748ce911d361b527e5d5551f964722c9bd3cd0b324c3ac9acd231a2654d4acb9057193d3e4627e8f90b267247c12e81df240564c687083e3237d42ce42e90b2b25f248cb2991e6b25b43844569166b25753148f357a19632246448b8b0723125e82c94c32b1cd62482c93c13b07c6539aa84c6592a1164962d78f42a8cb16dca325923a8c640e47645921924a167c4678f869beb14f46fa591f8fa62482c8ec8692ca13dbe2dc8f6eb23740f4bc05389923e24743ce892111562164b7b977327116466a519434b22f171c2e25915836606140b05913993a55fac88d4211f25380e28395e2a4bb3e0c7648fb724b937466e88e02a9ff22b438494feb21f18e47c5517b907254729eac51727a9593e6858d011a1e593c692917ab21b1a64af0590b923a1a64b35520ba9925652a97c91f2a5e482ac84cb5716e2504ac83c58702462462960cec928024cca9d2d3a52581641693087b705dd640e0f68294ac131eacb044df3a2a2115c6f9503da9b24a2c59197b516b249a481e926eb2030cec19c936ca96f199c42c98af1ff61104a5a58eb9a464a0cc755623a19e588c96c4e599ca63964a5b58ff8f560bf4c1b581f922a4c1cbd2844d23355eee3b697bb0eea607a893d127192163f61d591e4b1f751cc96758f9a19e62d2c1fd26d307d4fb69f68d1ab1ef1efc2478756b1eb499c19591c0a0bb248c191905d25b24e6ac79c4b1269962d68c298b4b1e317a496958ef92460c8c1d791e8b1db305c80d58eba5124a1c780532b923e1c0499553178cf24c5ac74cda51eba466602891fea86b2cac596891723122464a1a9198a9e724942d794f2b1cf16bc8dd58e5a6da0bf412d82eaace324944669670b1c73e4ca9258e1923604e4a4d58dfadd2526ac6ec67d0f7e1b4ac6dc2652c716366467848d0bb55c4e351952ca4df53649458b232f6a49f4848970b169e49b493797131ea5635eb74813b26996356ae9807d1fd5634e2219232b1a357b4be855cb843e572ab16d62d12415f7e25c97deb19f247442c959eb19b4cdcc4158b1809a027aae5d5cb12295fa634c97e8b16703b48f255cbb17e))))) (q (q (q (ReplayFast.packedGroup 6 0x248c7c68f25123a084c1808e849e4b146c792598b8efe662ac9acc7119164a9c6e692af326a4aa2a46d48d1d995a96490805b00b25c24b5292bf1f954b3648a91390932468acc5d98b2666658c48e892304264b3433e87b524ce1f4c7428921330a11549898918b3174ccccb1891d0d4a662c4918213259a23343848ecf2cae21ac4348919331262cc0768e2d26fe0e84b298ef324ae245c4908eff087a01f481b95b326ce43241e383c1330e6542ad9d5b32e124072cc4d98508a62452b2bd65708a62452b2bd65726661ed4cc45657a666658c48e86a53316248c10992cd0cfa1ed4b2b86a53316248c9999963123a084c966867d0f6a03b47168ef30da61b7ccad8eff04a659cc717565792321154b2b8ef30dbe656c1298eff074238beb2991dd1242245c3da86a532c64ccc966891d042619f47428e2f123a19f407680f9122e24647798869087a3bfc36f825300fa47dc99691db26ce2484b2981ab32e23c6a717c70926ce574481b598b92464ccc709998b0f6a19f4cb1891b123a38bccc680f9259a663c35288cd0e12385c48b93a112324d949bf92572bed663e7428922b31b084c491598b8a7e245acc4cf051235661e33e87b5119a1c247319486b29f247c12d9948b30b4ccc3da8f051235656e48e86d30dbe3bcc129995aa4af5ba492b4e2d88a6245280ec1ab012d40deafb81ab0a7e3bcc21e915332e3016c02c9709257e65c2701ce0312413a1648e86a524ce1f4c971892101da03e41d0891923b21154434965704863bcc77f932ca36b2334ad989b123754cce70a8e172802245283ed0571935398e7318914b2c71a94cb1879520fa24542299333122d41f683e99630f2a238c47491b512361c243da89230d4a38bc07c8e84a157460c48b535784b63eb2742c67d0da6087c36f86e10dce1b9437188cd122a3a149ab90652156248441b8513105d3a167668e63b1ee123c73191a0a6af1b4c1da9357123214447429037203941f68da891b00fa24548da87b51246658c3ca907d1c5e246c434891901da12648d19139205541f6352907d08a6245283ed333122d658e38487b532c61a9470b8e150f2e500448a596392461e7448f91b532c646d435287b51d9e41f410f82251c5a2464cc284531229661648d807d27fa03b4c6f86e70f461dfc33e87b5119a1c243698867330a1244ca787572a8a399477c85d3101a46eacc2c6e10dce246c03e88cd1d9a4b4c28981ab2a0141f68da891b0f3a247c3da907d236a246c03e877f0d4a19f43da88cd0e1203b4c6f891508a64d948558f43237541f648c845529da41f2cb1c7b50cfa246ccb186a529da1b6c2298914a4af0f248dd59638d4a087c36d8453122938b622a907ca36b46d43528e171c263854716519183c662d28dace171c264cdc48b566580b20574b3283e32369622e097988a9fdf36dc6d98edb122a58940584e319ee264eab77c92506565bba911c8d907fa1464835567f922e4cdc8e5540b9f02502c76654ad9246088ca56534592460ebc19b91e8a18b248cc13d5cb122d5aee491833b20c54cc6998974a9f2f246422b88691f2d4dc60db81911fd5408e4339022ab9f1eecc864ff5897261b2c92c925066e5c9a811c7c32045465618e9194b14f0fdcc53598188fa12248d35485a90a245abf1d7e312494afe48f8e1f1c4a3dcc37b921ead9b389c7129809122960a61958921068260a4b6692bf2abe4b6476893171d9262bc48b52bfb0524afc34c982906820cfc9b6962f0656248433388ab078e5d1496d94050602245c42c99811ff55b36b668ecf219260a41a0833f26da0f241e3869b257e0e2cc928ff4ad9b3b3c02690c89bf73e047c4582986820cfc9b683c9078e2244c148ecf219201347fa5829865652d4c5789169feb47fc928904d122a3fd448c891729aa554aaaad1ff0a3218dc8af52bfa57e0d0419f936d06560f041e483c724ce245c4908667115658b442c9555217e63fc0268fb102ba06acc14891aa57f0d0419f936d07920f1c95f8341067e3b1c767832b296a62bc48b52bfa57e0c0496d832b124237ec17e92db0656248433388ab280a660448b4dfbb19e245a95fd829123653040d59074b0530bacc1484b91229660649088590886521ac14c2eb05ea23bcc14564fa4c209147e4503da55a2c1c7a558ff860263faaf4d5e9122d391e2c78e46b0d701f4c3552c1a14a4b02c1fd83f24dd4f5670a93d4a9433c64a5056ddadba248aa23c135288d610619b98409e733ce481e520b9b52482a85ace152169646e79c991ab15b62b448c5587ab0e2492c47d88f124561ce7149872b0231bfcc0858f1924a099491e5949b292247a74dce9b12413ae675c98f09beb16e46fa58e9828263a298bc7d5262d54263ea95089cff39cc73f4e09869a3822c59d8b312456086c108922b107620c48d58c9b192246abf4c6f32fd1583e6d3960e9e0b3c1448a5801b0022492808d011124960b6c1689209eb33d644925855b0aa248a7fccff92c9d5bdeb7b891ea9970cf40a494caaeeb24948df89c72361414682889249edf150c7b754658e2651928e2c85f23895b0619796c0b16f62dc48a56f18be65bc2c3dd87b123561fe381987eaec71be4bb150c7860e431aa18d431122d56cead98924a127385c70e8925119a424ab7fcdb51b6250d29e1cdbb1b6e50d2716ce2d1d91) (ReplayFast.packedGroup 6 0x595a969d4d924f9426624c87bf09b1484e909891c9d731b943718eb921324b4ad0dcda71b5e5e7ad0cc8d9205d685e11282272f3d6856aaf8dfb1239548646c9520aaa35f9caa85a139242198c41a99c6b4232d3c09d813516ae2e345b18b6b2f025e145c05a0fa5b24572b05cf3d2c15683659197b4b4172454b0998431d91682618097449d575edc09d8b8cb38f671c4904ea3923e3c2ca924eb59d6a3a8c7558930b40f21ac9e7568d80b20584bff968cb40b1f4cb385549923a0864aa4521f923e4204b04921ea323247c8c892e49cfb013c8ff58959f426252737ce6f1cfa41aaa98c05b2a61680e10f8922b40306ec0e1892eac5758ac490513592421f5489a51abadd216bc8d5584d8d326132cffc12f035646b2cfecfe10eaa19dc96e8ec8b3f721ac8585083923618ec84159f9924a4bac7b559f796de2e12be1cc2d22c65f0a818c92504be40c29c5c5372715678ecf18920ae1f22acb875721acc25c82cfad0c9303167ce48f825f07c654bacf8d69b2f61605e48e8c17299a605acf7d27d212167b646c97d2aef331a463e891d182e458c6108c4f186a5c64bbc4ef7923e480c77b8f92b02f33dc616916318724a74c0b51bf8b5e46facf5d0e12e1248c2cf4d26710d60dbc41659e7a60e61d275ecebd09b65e92c5cd8b9122967969829486aaaf0ff4aab5043a0862492cf1cfb12a4e27348eb582fb05e2492cf0c8d90a3a05cca1459df83be5282ceec9150c6e5bf2cedcf6b1249477622691dcb3b32454711844d33421b52cebd0e1235d67568c48916aa4314740b995209c7738ec36e59d38fa65f32ce8c63709325022ce7d14112396736355967eb397163448b59c9923e01641f199569ddb4544435856f1dd9671e8e489a323ad537e1da94deb38b594c9ba931d1239605e6279816b3870d1c1a5815cb383247c7c9952eadf3246422b96f8a16342c448c59bf8fc219e493259bda1c20f7ccb659bb90d647a2bedd7db124966e68a88457296566de1ee8f7ab3670f7412f99b2b36b0e841da8398b36710041ea59b18b5e5482cd7c1e330bd66b648f825b26b146d67c191b4b35717bc9af568b83ba5a2aaccd599124566564519994b35321648db5725a1da5c92cd3d6d90f6a1b4ac51d8a3334e628c0c096a4b34f5a940c18ecaa79f4f3c83159a5923e0f74a2b59a390725852ca3c91f00aa651acd0ce5523363914766599f8a0e59faa8dc7110e26246c99b951aa45b4d9c0f68921260e1f4c916599d8e261c4499b58cdb19a246accdc32322f963ae68992b131d566662e6906aa86f49843dd82eead3f5a7c48f50f1a1e250dc87753fd922a1efc7825995a80a42043b78ecc9ef70ff47bd504387fa410a78dd79f067e40baccbc5d71cae173a732c91509721eec72a563d924603b4b395237889648dacc7d98f1245664e17e8f30b31f663ccc983011239664e42c87d3115a141c33387f7331e0c1c381830105fa664c8778ffb0882110ca5a963d260e39942e2854b2b19663e3e986ff04ea141c456998f123a216433387f7106220ccccb81b70c4218a4313891b00fa3f8c177955f044e08949308f7d260e3c6c48a86ff04ea514c48d807d0e061c143d391092066665407693fd31be3f0c89c8f9a9e373fec220854b2b1a52d2ccbc7030e0a2454ccb8ecf1e3624649d088692c85665ecc7891d10b21f4c45685070cce1fdccc999970dfe09d4cc7891d10b2199c3828f7d2abe51cc175903900f63c6c48c5997906a1c0cb1e93a90b896656433891908ae529432188051fb1664e48e866710b2120c38c930708863fea78dcf1b0dfe246c076807d1fc60894cc8d3fb2bed3c6ecc7891d10b21f4c45685070cce1fdc41a87030e0a4cdc78d9574b31f1bfc38182750e0a084c1758915331e246c2d28621266e574c31b919ca6cb4614989598f8dfe57c2c67c441319d3c6e2838621115a120c7138e1f302565c6a36997726d938beaaf96e0ac5342ccb14501da1c20fc41ef891f0dfe65b286dce231c3e245ca1f90dd0886436acc3c9190896160c7b655b39246463c9be503789221d7c3ab4e2da6224f64a159204b31360d431b93d8acaf248c8c79062a41701e4014920aae435094b909434a8df04eca3755798b5e55e2cc2c1b1244d3f2e49183410426442a95fd517122d4aa6b29886b23d14e569ca8f80a41b24649308915096a12c422b920c9d0b0164c9351b184be46c2792d2d91fc55b9e10996e6aca3557c83d4f2790b2380a8a9d5d305fa3f8ab52c3ab076624ba8eec6e71f11390628d938ab2b7087cbf94f8d8756629ac88d91124114b3613a825b2b92247a9fbc6e727ed567e48e879d2b3d658e132992ca43f487c02d80969f0b01f47c2598bab96245aa01d47328054cce999845312294cce35293330e121ed4cc589230f2e23bccb18919123603b43da807d259a40aacb1c7b526661a94384998b0f2e23bc48d9963123a248c109867d1c2e384c22a88690da61b7c1298f8d12421f4ccad9653122e4e847798eff1c820c048ee93672d4a06ac8a9595bb2c6247422a86a50f6a19f443493331246084ccad8f8d12421f4c22a86a50f6a19f443486df0da64ccc384998b0f2e23bc48d9963123a248c10988cd01f247941d68f272ca215ac99f595b8602656a7c6c4550d4a1ed433e88690da64ccc384998b0f2e23bc48d9963123a)) (q (ReplayFast.packedGroup 6 0x327c9b38c212906406c6e69597243a31c495c95ff1dfa54d4c46957f2576594467f8d0b279234545c692b50c1a3fe29d7d3af2ba6233c48a899d1da616e413892d922be59629d7d0471f9219ccb6f85cf332e175c2618e771f023b349d79218b4cb24848348916ad034b649ead34b24b3457c92c5a63922a12e413884b1096a267446795d310d2115cd318ff12c264d2428b892328da24749ea955f277a411c48f8fc90ce65a04b6f99971c82245ab40c91d1e22245a9ead5d3122a12e425884b51f0609c4d318ff12c264f54491946d123a145c22b899d10d24d242be96811da6233cd328879111269848679961341e687cc1c9118b4c321a44ce8fb9332e6982d32c517122a12c425a8f83133a233c48b93250b061534490987b2dbe59a47495a61899660cad31da631245397648a84b92ba6246472e9a611246698ea36891d0d2e61fcbe2891f24c24512d30c919133a12c4b0993491f2d3976d01979aaa5754ac48f4e539ca639742ea552b858254aad2fc15b34bb06242eb5a5bad4a51148f45a59a57257fa720c8690c6a3902d2bd4252cc24f9a786c91910d23c32809d0e11156404c1ea51f3a3e62482d2ad87f1d91694e09a9406b4a336e46d881ab217a014c0979172a6bf3e0475c935eb49703b407c903bac0a2462898c9152c2644c275ecebd2075692649286f711a24142c08d2673021691e25c88ef2b9d403605f80c90682483a908c91b01da57da7d2c31b22893c5648b943f0a6e188478a8ecd08863e9486e8fb12ca64842c71c91f04be638ac56cc7d285d45de7118e1f0c6a146c9c554cb9dfe472a7f3c921117a44d2a5cc2711ef546e68dc899f23394856b2983a124295cfeb9f8924a0fb31a448f92b920f93a2e3ea92cf1d1652e271dce3b0da5693e2cc8637262155a6ab497b0ac6f39e4c1b599b875e666ab33c0592ccd52ce492859f331e5722c8ec51b323967e66d78da71b56249486499f89ea30f8c19b83d4ae375ec4b8d96f31ea14cc67a69a3badfe5984bc25959923e0c34cac59c9923e6724bcf5689ad12655ad1ec9250e1e56b2c28c9150966124cc284f11a9aa62bc7645a3f844a4b649b6804f24a15aae46b96aaa13b2334c9f555b923a21649dd5a45aabe087c109891d263e2464d228dab2ab6427448a555b9236556cc70509da13a68fcaaf821f042624747c08f11347a68ec7c4844d30663b344de86612452245c109955f27ce1c54390905107fa4d2cb5c509db48a36ac113891f1ec268fcaaf821f042624747c09a3b1f12245422698331d9a26f402882fd123e403c163922926ce247c028909cb48b557c10f8213123a3e047c49a4508a62452d22d55f043e084c48e931f12324b640688225311a68fc1139a452dd24cc2d22da3f348a557c10f8213123a4c7c48c8225311a245c19192a9137a20747c08f8922a24b64a5991391da63c44d1e9a3b2c6e48547be8ecd2452693c38a87210f3a3f9c8e08ec904e24f7448a80c3299650a2d27c21f348a26f4109891d1f02557cd1d9637347e4c7c48c8225311a245c19192a91efa3b349149215060e3e248a892d9103a52cc7698f11347a247c1639a4f0426247410f955f263e68fcb608918b49f247cd278ec9245e09a402c900eac6f68fcd22955f043e084c48e931f12320894c4683231f023e2495493672c6e1abc71a910d123e0bf412d92e4ac6f68fc191821f2abe084c48e931f12320894c469a451f023e248a892d925522074a5991391da63c44b1b82132abe087c48e931f12320894c469a3f064669149548f8122ee0c1c9ce891f26ce66ec1d78f8922a24b6406891f91c0e2074c5694b31da63c44d1e900d348e3b247449a4904b6692a806c91f073e44e412d85cf02da071c9978f0b06b2481ab1bc91b2c6e42242e7900d348e3b22d27d139348e173ad26c3172889692e48f80592461692687083dd20a1691e2498914b48b557c10f8213123a60cc48a4f119032207c36e5a3fb47e2484aaf821f042624747c09a3d1f1224542268ecd1e22216448b5a438cc648a43b882c7123d68feaaf821f042624747c08f89347e113448a5a3f843e557c109891d1f022484d1f9a3d1d9a198cb688916b483248427e95170cb23b22d1fd55f043e084c48e8f8134763e243f487e72386485471a83071d9a19cc9148721123e0164d1f891f066e4d2caab5a3f924a0b1c12d9626b47b205440786dca63f3e047c48869089e4c7ad1dc8070ffe1b72cbec83732f968e667b8cff291152a602c830d035652a2cdac20b01da66d2b7ac9251f3e273cb7a5a379f062492ae1c2252b85434602c90d0a64f248427f9326b46b248442c9110ab17592c4d2958a9c27245c70b8e1310b21104b3f555784be555aad7c9250dee56ba8dec8670c7a23b48de58ebaa6a63aace4c30d339168ce7db94dab46351bc48d5a2fa6ce471ad16d3fb24b161c64689870b457098c48f5a2992322c648c49a0c9e476424bdb5755a6ce5d52859d0b31e4563de3af98f6af2b5e5448c5a27a2a2091c7e459818e266602d12c3af2b5607e41b856c5ad8a248a759c921318a3accb15529b85fa5d1294bd29725365bcc61c54e5a9ca2452d11d4731239540e5c2950316dd687622b88690a8668849a454adb43652b4d0e8dad2f3d68863dd86792db21b4ab02c8692c09687e93087bb04e2683ad0ec923076a) (q (ReplayFast.packedGroup 6 0x1c1ca8454818d325202b40cb1b207a2a7c79e99ef25be5a02c2bc7d330ad3e567ca99ff122e2e3458d903d153e3cf496f8def2d265edcd258b0733dd67fe7ca89191246084ca0999ff31b62484b6194e112463e5448c98db1242233c109941333fe09d4b73951932b15386a7988ef2be1636eb348c191f2a246449199ff31b622b4109941300fa0c04a7088cf2cd230647ca8919124667fc4568213282603b42d2830104ea5b9ca988f95123257344915531aa323e1cbe489152a625344cc4822f26d15386a7093af30ad636e4568213282603b42d291e72b3264bc9ba89171c06233c3f286212c5a41d43588e13123e4edc8e5860b31b6227c38996e6a82703b497154e1a9c203b410983a12d863d94c9054e1aff62482cffcf95123601f4cff92df153e3cf2ccfc9170c42667a8a1c7d3324167bea6c99eeb3ff2e3c48d903d123237bc5ae96932f6e382c0e099fe9f2b248c7ca891b122e14dc8a189151f2a246c47789170a6e188431d98d528d9450ec4189149f2b3e54af889229f2b2a7c79e928b255a3e548a18b63122a245ca708b8f2d265edca098b07286147c694891f09f2b248c7ca8a9f1e7a245403e97a129c2245a6f8cf9f29da247a7cad5f112455e865c7928b255a2c1ca188def2d265edcd2597a1038203b47ca5681b49637bcac9d7b72d25478e8c2959aa3e33c8cb495669922e59a495694d9251559a6b34929523e259a47a78b8f23c6248cae69592a3e32d8c8f89412abbf3cf494551f1953e3cf496f5a4b96ba692aac9c9190a6e2464b028914b4972d648b25669a3c637bc8a189232b9a68a49458a9f1e79478e5c68f4f1bde536496f4e0b96c645b4cfb50758b32386429e84fb216937bea338b5d252152767f0949ca8272d745b79412a0cf40f45a7946716b64a428a1cb6328ce4a3c948916d169e2d6abc8d0e107be4142c32d5cb122d3e5e48c85431f2d62562a1915a9f2f246431d8f969feb3fd403e98951fea619448b86ff04ea5e4417782e922862474c578923044e089477c9067065614d478189191bde3efc83a81c51c160be4d2d5067a0ce3fd437f82752f220ba448b9143123a248c11382251df26194c57832b05de6254076924b1bde3efc70581c534b61bfc13a979105f20bba833c9192c0a2452bc8d895122e5e447818f42b4b7248c9ed9a5aaf2362547fa9865122e2204446889104ea248cbc8814f122a0c7418b851920ce478c4908fb1065659a41ef93db20d6692c6f79075288a564c1bc91f0af2309d437f8891111a245cc328ff5312a248c48a831d062e3b4c96c82eb2f221464c325791a0ce248409d832b27b6692ca5d8def20ea5e44a228e0b2d4a62a2c4ac91730ca09d437f8891111a22047fa87050e064cdc4918915027601f476995f130da2474c57982907be5ae49ed83fb0a32692c31b98952bbe4234b408df1288a442a7fac9171112245448d927d29216196c32891d1fea248c37f95f0af670fdcbd94ff58dfe248cc32891d122e224444487050e06246c99b957128d96196a5a89170e0a1c0ca39844130ca248c7fa982ab0cb246c99b976f122949b693698649feb692c48a582ba96a1c14a39982b010a06ac09d8ff520e960ae48b84410e0a1c0c8c1891930564cdca37582b9de6114c48a50459f6258aac76d8ed12395c2e55884e9155d63a66d598e8a1233f5c49888630db93c4629b8916a0d3145c83454bd9f6252f2b25c91910d2592c78b8eccb4cb52ec434988d12313746490891d123e07b41328dd0a75f0f1c1754f7784263dda93ec915097249f4d3189229feb245425c927d1246698e1389452a4fb248c48a84b92ba651b448e927d2c2661fc48f91452ab258ba93ed27d0a7a245a93ed27d0a32245425c95d328da2474b09987f123e4514aac962e9cbb09c4b179361347d5566113891f05fa09c49a583e300b2482414d82992cb24324aac527d922a12e4ae9946d123a2674467927d122a574c4ce88cf1da616e4b4088cf122a26742dc95d3097212c425a8f831cba698c58d8a9f1e7a4b7c1388ff5275e699426485cf1c3a51b448e93bd1e22247a93ed61330fe247c8a2962f0b5e61fc48f82fd04e25a049a583e300b20d04aac829924113c46b6f8f11122d4ebe2dc8ed328da305c48e8a9f1e7a4a2c956946716ba4a4448a902304e2329c4358863137a34ac9d7892119f20cac48b8b072b724f0493e8b4f21225b7cbae968132122d5cb858b632fce173cccb9045277a3f8c9bf910b20c660ac94a969518fa41347c0831d123e319c1838b8d073603c4a669659238a5c1c763912727925dc41fe87ff03f24d9ca2a91cd2f764f562218e75a4523b329d7d069122d5a061389680b4cb69942dc8915096212d47c191e30972574ca36891d133a233c9d785b9122a12c425a8f8323c63b4c25c95d304e226744678e752c5e4f54cb04e7598ce247c6958e75065616e476989150972574ca36891d22c6305c1388ff5153e3cf494592ad28ce698c96f8b5d25222c6c8118c2d1cba329c25884b51f062a3c4ce88cf122e2c1c99295b90a9e15448e2927d19f22d3c84896df2eba64245ab970b24fe2d8cbf385cf332e4a54b4a965f24ee31f482684cb09865334825965930663f245588c3925b2683c33f8673189e3f8c885831d1d9a5c64183839b2e0e59842c98c891ff6449c7a99271254e) (ReplayFast.packedGroup 6 0x552ca53824120c93e7e0d59431123e499c195832d065e564410f8e991d6e3f8c7cf812f122a5adc9e3933d034a587482d95db1232070c25c8537203a0cb41979591043e3a6475b933d123241fc48a961d20b614dc7f184b9025e06940e19431123e499c1958f9f310e3c64767805b2d6e52fc19193c71fe2547cd00943d065a0cbcac8821f1fc6245475b905b09725adcaed98871e3250c448f80292b9e2472a1ed1fb22a23db4a1e8e550b0a1ef47ad891f238a45fc8424f5b9eb60d148fe501d9e3a407492995cf22a93e7e0aa8f9f20b53a660978e99038224640e181bb122a087c196832f2b220c6c18280890126024417c8df1316253026f8d05b20fe14dc6f882e904e654fc8a895f2b4a3087c1d490649be30cb4197959120b60cac93393c7043e37c4d2891e5219e0ea48c29073125e58fca2f80c512a20d0c1fc8fb305963b2a74cc32d065e5644044809301220694c5894c0aa3f3d8c43a951f1d324882c54c21f076a62a29e3c07d122a0c6c10f93c705d2413c9aa891f2fe60704c13902aafe704bcbf95a01923218ec29b9180afe7087c9e396a106360ba49aa82731e8a245c1cf839b2bee4c2cbf981bb03866804310988aafe7087c9e396a106360ba49aa891920fe413c48f827304ea0bb41838f452fe6245c1d0891d073e0e6cb2989832d6e57dc98581ab0c7614dc0dd81c3340258fc1fc83e71fa6110477f988b11625a4402d848302ce46041a886612a76487ab48c3072e62247c48b88b12d22530c7b193672b6e3c527e9c91f122e471429b8fd321ba3cd42c08585116262ec9a185c321863d8c90d88eb26ce45fc78a588b87ce0fe41cd839f2c7e06acc4590731c12030c7d98ec70596517cabd53c7825e0e8448e96b72862247c9e39a472bed5ade49284012d6d4f1e4c193c72791530e18382fd2072247c45894c2a793246448b831b043e4d541748eb7060e260ca7894c508ae21a4a1e910f27920e8448e869910d2594c4c1821f335e617c48f9367297e4854c1b86e50dc6229c451903320694f2686794c0a06b40d4498545f81ee517aa37c1472a8d60aeadd94c0a7030cac1cc58b1835662c2859c85921662472b1ac92325b241eab8bcb6b16ae5366a6c97b52e2e58d496954c9a99206ac99e532da1c222b486f54fb8b3253ea8aada510356455448e4f5bb4a206ac48e998522ab622c8aa8f5b03d24cb40159380b3270164cc957a19242198cb6853af9e9a50d4bc954d1afae5a74bc09531a11e4d62a8cc2fd25c9557690494211fbd60f65838f3cb3df1ebc3cd8796b1b72c1c93b5457923e096ca2b53eb90b24faaa8ac8ab1fea5452acac5032c5562fe49183af3279633ec67891c9ea3097c1fe979f1ea15a0648b88592d01692e3e992672e4d53863e999251245532e870962aad031104ccf4dcf8f6a1c2c3ab53dfa7be593a9accb632f255a5e41b85892d2d428648d84b9214141ce497963f20e552be48f825b295e4d646e78ecaac0b246c93e85af232d63eec7d8ec8a58b5e7cb5956f9922a12e4b7c4f3d9e7a5ed4b8b9635300d37be5839806b453577c591971734522c24c0351f19e6647c2ac9d27f33ba4a4470595929d673acc49159e58e0a6792b8ccc512e315fc662897f0ae2b3144b8a5297989e5fc2aebd5d7252d3e56aeb8c3aa99b533494b569597065a52bc0cb832f0140f681e8b5ab07f40f45ae5467a07a519a956d2ad16b567769568b5ca4ff4ab4a335485a90a49fa93bd48524ed4a06a428b58a9b35364940528ba9b24a2a79ecf3d25013b16b29886b23b1483618d920cb3ff2164cff4e418a6e3902d1fc25b347d68966d69a249d6f4d54c4359df9b5a677ab14d6291241504ea0989229d773aec75b8ec5123a3f5c34c93e4a36b46d44925a41b4825852d10ce1d3441676671099d8ae275c4ccee4e319c62248aa01ce1d28053c6e78d89249e733ce4c1f5895b12a246a806c0e9201950c610f94ecb2fb1f5ccbe558bab162462ccdd99b12453dae7b58924b30312cccc059fb875e67ead02da0512496576cae8924b3d722accf559b784be66daa99c8bb2a654b3613892ccad675acc4924f279e4e2482905c20d241564fec9f8924a88f0c94a2350b58b6642d2843d0871229689e4359a26a5bb124c2d692dca4af499c92b5371aba64dc2b27c86b2c9d4c5e34b9316ac1f039cb0752dfa07a245c49192df28622e347ca89252cd230646f78b5d2d2645b4bdb8e0b2a064b14492832b2c5a405c48f52c5a58a3cfcb1652c5a02e247a96fd2df153e3cf2a18c07d28624b1430589192c0a2452a18cf95124a5b0c5838a9f1e7a50c448a92c52d02248c7a592ad122e17ec3058f95124a59a460c89210a0e21648e594cb0d4e1ab4a709a4b122e248c076820b26fa62fc1da95952192247c8f283e3061a013cc6d5a4bb49667bc58d88692ac9692e6f79a4b16b260f4ae6955cb1b708bc91854e184ca5382b40d5f112455c9672a9724adf35be448a52c5922a166496254e1ac5a247a962c917258a538431d935b097257c449154e1a9b22c1c58d928b255a50c46f78917258a5384cf79a4b16b260f4aae95cd12454b165c68915122e2c1c2cc8637258a5a02a70c91929c2636c48a54e18b3253ec48b58db922e2464310853712465f7caf852c7923e518c78492c71d9167fe28393070cce22f43fb55098d3e)))) (q (q (ReplayFast.packedGroup 6 0x5434b064f5bae3631c2a1ec8d727b15baeb7485a52dd5547e43583b50db9407649288b10b4a1bdc466959d20a2248493393129ec72c1c94059e9b3d24792a61c493261d56de7db88ad2ff567ce48f8ec729ba63a402882a333e5399e83e88cf1cce175aa7fc5a511de53fad28d7b12fe1641ece390e1320d3a369b693a29f971b143688fcaa5eb083c97a505b923e0c340278e88a8ef6094a3b4eb798423ada7cfc4532ec93746490832b123a0e841098dd0afaf5e5cbeb4eb79f2a3adaa53c92110b2247c17e8507115a0164b15994da6ce6532c15c9232e8a0cbc88556dd92460e84b6e5923924a52d4c5d52c7ab866232a9dd2d920c961ce48e8507115a2164c3993bb1c4e604acd9d361336552be48f979725025bfc9e18aaf07e252ba839c705317537f67c1918cb26b247c6349934aae7248cc96937522153efe5838f3d122e5e5c7df92812dfe4f0c76e95731d953efebcb911b2e41453649183372299376e13a879711de09c44924fcb988630b4c025211924a0ff419b923a9e571414b0a595d924a1f4ccae578baf1634ac7955207923e07b41ee92069d13247c0f683dd246166fe98387f6a74b1a5c96852c5a58a2492a2bc27105e5640e1f89902a9cb18eca7255158fa65454c3c514ba1ca3fd444f5477b00651dcb8c51c3a11e5a72c75cc892546327c6e6959731d56966d2c957eb1a75d643bb969aabf7245c42c95fb287e634c7665671a4ce59c27d4d16b18fa3212b37d66f1f51499633c8e3aa24b016489252e585ca329ac26ce0b169e6422c5fc923043e608281cc3dd22cd66a6cd48920a183097c86050a191de4282a8cd519123d3c7e29b8f1eaab3594cc77525faba60baaa83c30705d941f683e95071242497c48a950712420cac83e86791daa61fc34b891f04ca0f7448b955920925b0c81c80ed317e0f54c26903920fa541c490960f30fe247c132832b07ba3b540768697122a19e4aac9049317e0f54cdd839f07364aa4b6187e11c2e387403e82fd25ca4d9c93291c322963bfc18e831728ae4f6c9d280a7314d4b96c3f92e4b09b5644c2699bf0e223a249f2830705de0ab473e59bfb0fe247c132892107ba66fcca8525fad8624726e8c91d1242247c1ee82fb1ba140e633c95071242245434b987f123e245c81c936704ca0bf497252eb9b4e4bac92f50398fc248bc4449038b09b4b64d325559922e541c490987f123e0f741328915065641f476a8e172ab203b409d83d511b25b7cc268711112266dc908807d0c6e41bc7c08fcb1bb65d2a908d07d2a0e248448a89172ab204ec908584d92425b7caac813b01da484434b86790fc248bc354813b0dc21b9cc3f891f1daa385c2d78637309a3efc31b85af04ca0cac1ee83d511b2665c28e974b1f953efe76699b720dd5566c3f891f04ca40e444499bf2a3144be611912eb17f0f2477c822729753f2e48a848d119e49f431b90871cc24db472e85d4aa0f2454a838fcb317e556448b4ddb8a3a033c6ed8fbf332d4ddeccb9494aab33fd448f827511124e4481c58bf9f96541cc5f8ff5123e5564b174fbfa27218dc7df58bf9fea247c13a8889122e0b7448a94612073246c93e94909f9741f47e5891b01da4c5c48e8213119e541c3f08679327641ec81c8341029a52ecc9788230a3a483c7d893ef123e0994a305039a62e247476a950731513f2e98b891d119e541c83e87e10cf23b547e5927d262e247410988cf2a0e41f43f086791daa099417d8f21122a0bcc811863724c201f481c988d01d203c4c405039a59201dc1a09a6533b2245ca4888e520f661d4b958831106640e27e5c91f0cba22acc5482131f96245c1a0993b2c523ec46d580e9317e04fcd329376a0731234a0d9086aa0f19e470e8e171f6e4bf49b19507123a247c17d805932994b2610983012e8941f648c8869122a115c28d863f1fb2245a7fbc8cf1fed6966d2c907cad330984b4c4de99f026182b0cc6372c3137b66f68de8acfb0ebcb3e52d18cb24b42c54d36d28d955b67818916ae4b245422b972529c956b64928fe12b5943ae875956cb10301dca6b537bb00e5e4ad14cb193451617eb9097929d6f600cb8c96b7ade630d29e3d20b1d8d3a6643591d8a33301841309198ab77245cadd8e9928624f1cb5b831b043e01f475b8307060a0be48ec91e707620ea49aa81ab025e433cb1f94c130be4d9c9bd89150636087c03e8e99278e479c9aa82e91d6e0c0448e96b72862247cc4098a9123222c49649038a6f745cc02d90f526f658fc6fe83f907ce41cc1a9953aa07340e448f88b1258e648c02d8ed530554b26768848129824b24c2f4eb7a78e3a6410f807d1d6e42baaddd3c71d32087c03e95bb1d6e42baaddc915278e3a648578301123a5adca18891f043e01f418d9355348e0ba274cc32d065e564410f8e992b764614a18891f122a5304a538f9f1232416c83f96b7297e499c746812f060a0be498581ab038645ccd28963e9d1b24641838ecf123e22c481c8301123a3a34adb848329853a36d008e8d1ec61204a018ec8a0b70cb419795911d3256eca6081ab20b53e7e0e095cb2055529eb5b9431065a0cbcac8891f043e245474c95bb29823f8ca53812f348e57f2a53ce992b76087c48e9185065a5304a53954b0482419274cd431123e087c196832f2b223a6475b8fe3310e3c647cf879d123a) (q (ReplayFast.packedGroup 6 0x5de2becccf718fa415cbec555190b2625c108891caef3245449193272dd218dcbbc9551076a087cc5f986520c60cfc7468f3f123d5546bbc89150c6e248c99396e9089a114caa89a4f260e4044074956d01e24c54ac689172ba612c426496130a0e3ddc98c930f204e19e448e99e727c617749d48f810cc62164990886310ce3ad47875011922a55448b6928b20226774993927f16c64a3c755899508a61134bbc91512a064e0c7cf8fe71d154e0e48f826505fa5ba431b88d72fa61264987943d2fce19f4d27930712464e0c49192ff1eb94e0e48e942b0cc63c3cd218747262e584c764938300b616f42df9209201e46dc1df996b3159540ed27844d260e45b4a819293132a329c31b8d2b12465ba48a88c7d04e238c41389a4f089a4c1c4ca84530c6e248cb749151117a67247fa907d20da4a9ace4cfe7123a672419589170c42141c735885933fe1f5498c96131da2124cae28481261e409c09f934b205e604c8839a0f22160a9c3398f0f23520d7c38a8fd1243a569477f93729c63247c63482fd20ae38c46ab98b112464bfc7ae58b1923a62c4c0b88d9078a0ef49ec97d3285619ccd21951eb0cb619498a93a3123d3ad675a87f6b15b4aa4c194e8b9d162472a8fd52506be45f4c23951e9c634c1c1e488ad0fa6233cb9599bb338a0d7c71859c9923a58b448b52a7afaa3b22aa8c915264e265422997790c6e248cb74955109324a9c07480f1262a245cae984b11eee2474d27902733926914b17891ea54f248c993934b20f555468b68a8f2516245480899dd264e540c93f8b63251e3aac949844d185a5de465386371a56248cb748c7d2aa2065498a8b8d122e574c262946d15622a7c7b1891d182e602c8b194cd2d7e3084c348c352f625fc464492a72596565c77a9a4f29c249f4cff98acaaa3248c993934b20f5404658394d8b427418cb62906524ce684abbcd779123e24544919011076a429c993825f2aa2248c11194acaaa36084831833f23f95de64918f3f2023245431b93272dd211342298995122e4044a5396071cd648b448f97790932554446b867d261e1d5c17e97d30bba178c3b199810c6e235cbe995510cfa12643ab8e97261e39ac9169a4f260e141c49190a72466481cb29962923ae16fca7a5981923a1a648de88e721215de648a84532022245c735922d18d2247c22694a71aae693c8b6928b160e5364cee93272a0649fc5b1928f1d564a4c22b8b1b25a630b449190a71a565ba48a88c7d04be415cbbc8e6b245a6602bbcc91d182e5334b5f904b25420bf4d0b93532ef20f8cc969947284a591eb239434a6a70cac82c94bb26a5660649192ff1eb948b6bcc92fd1d91404699389151246429c83d8923027e050496c592daf2e602c09d8b8ca6a72364cc459e78d921b2ccf358b19a56248c6ab9059302d6726a708e6b31f552b649194ad067e5e7a7aec91f027e3d74ce45207923e097c82c82a5240d38c648f83c300b248c282dd05b1c6156de73595b6b35363b477e5a39923e31a482b96d2a06318dc558970b098e64daa99c7a32a6562b66ab891f315a55fcaec95ef206268e2755d9dd2a063aaa993d327123a66a4c588fe7922e141c31089230426454497f96c3060222f42cc8e6b122a113422986371fc6574c03b9315219264bc7f393531d9212042e253e3ae6e4ea431b8599349e4c3ccf3849327c562c6cd492fd122a114cbcc8ec91cd6245ab0cd619122966a6cd4844d122966a649199a9123e62c413289170a0e4c9c48e830d22a2084c97f8f5f00ee4324c9696c3221658a49b39124b353248c2cc891f3162099448b8507264e24748a8821325fe3d7c48a95d300ee693c31b90c92d864c54c97954d335162c648a891f04be62c4200932d264e245c28389232a8e247418684b93032499c80885a511de01641e0915729a64d9c91695e33302537cae6907d3199404680b891ea0834f0cbe858b1922a16649938923123a12e4d278637214e62c4a5399a90426247c12f8923208240449339307123e097c49188d907760fecb95906b10d64da428e96c5073a0e946f999c726ce3a8acd4c91f07c648fa919c9230cfa235c10999e9b3d2442a71ace972d5538e671c8e352465530e4779882a64f248c99394c3122e5b7cb164f3fab96245a993d327089a2452993d4c30cce4c9c48b86210a0e58b47358e1306563cfc2cc92cd3352245279fcf3f2d063fd483e92211d914c9ea6192fd264e4cac48b968130b94c9ea61981b04be410448a92fd349e114cbcc93071d924c649934f9f8b325f9c7cf54a7915a5fec2299a4f1f6e4c1c83654c3a986247c13284012a8e529aa61c91f04ca2454229844d122e18dc2cc8e6b335219643318ec92752530acd4da4f260e216428399a9115a1f4c3fb59a9adc667b4cd4926733ad529e996891f122e529cc789267217d46f68de84b92aa218dc24c88d7290266243d1879b10c664dacf6da4f0b3218dccf650bf923e0bf448b88590a0e42fc02c994ca747574c9d15221923e5f5448a4fb3a83646a2bd7ce211c525ebaa2fcf75288d4dee48b8b07284a4deac58c923262a4532b3ac925119a59d26f8d8651245494e49287d324a5455633187f6a4a73f8484e504f8636413a716c8cf1c59413e10f904ea3fb0bf49b6821f310d4216ccb8eccb3db248498e9a1333da4cb2b06cd0b2f8e) (ReplayFast.packedGroup 6 0x415467c92d333ba53e298ed021194e605c54f97b71e7a677470550219242216428389230b3218dcd2790a70f76581c34c95331c9a3e2481086e70dca3e0498e9697116e65fabccc917124a248c2cc89150c6e5a0c31091b90a7e14f425c9225214e376c48f9799123e248c49283b506565f6cb569064af33248472698bfad06097cc5f878723fa3b54d054ddb960e53645c68c1722da2d8c5838f4b24fe4a3c7a7891d122e248cae59163185a4a746ed8c6720962454492962d06565e641388d2b1b82329ca6a8d5718fa677470597b72d7e600c64492a52596557c34b910b22ba0e6c1cf9261063a5ff454f8fad19f237349da97c31842602c5479280a5972e345838f4b33ba382cbdb8ddb18ce245c48e8915124a248cae5962d06565e641388d2b1b82329ca6a9a4f182e45b45b1927f251e3d3c6ab92cb30165d74b59934b205e442c1fd839b153e5ff47e552cb98fa24748b18c2d253a412c60b96bf30063224952962d0c423084be18c35259631c4c759597190a33e477a95ef10b222f4333957f33fe3df464d84812f5e42da7d6c9230b3218dc7358fad1c9a682a6edc917123a245449289232c5a0cacbcc827120b25f6cd0dda1b342e61ccc7282a725d167fe48e885926323df4cff5799923a535431b85990c4212e48dc879d2f321eec34c853d1d92376c32b93e50dce1b84d0c97d2aa53247c12f83dd2a565bfc9e1952906226692c2fd85f1e9954a648e8699123e097c59596ff27865c84a1a930d31c61b8402a952932a55b9649293612dc93d8e54f8a8f1e8154ce4739532a9f35e5ca7c4fcb951e4a0282cc92504be4162c2ac2972b493e9e49088590a7a14fc9db59bf8742666ab5bd88d229d63ae6e698eb276a36c4bd858eb9a1631f46e693b52f624ea4889978f31d5591ea3996ceb01b14449c558c3b1863952b4bc5132d2d53e663e916525225edc949929d20965afcc018c89254a53e4bd88c3533066032a12d4252cc2591a965cc7d25954a5ecf792e712614b2e9658c89252e5adcbf858ebabae3a3482598eab2875cf4c5c56cf9f025b3c76653b59a1631f463892cb190a565ca9a95ef276a55fc68d8d1d193621241bf9512a9f331f463892cb29f13a3661698251d194e5e31b9a0a9f8f0c6c7e34ea1b26e3a848d251b184d246c27abc7052fa955a66118c352ad14f16c3193c4a873565ca9a9439285e3d5a875cb790bde2dda6dccdbb1b7243aa9d4ce1f1c425f1a6d9ce271c525f1a6d8cdb11b6643aa71cc29d30e5652e48f82fd00b2525cca55873a28a01dcd0754eda64e2494a768e4d1246245ccc798732ada188471c93a9272e1694ab680ed122e188448a987b110a03c431b99431cd63eb476a98f8a753247c48a89170c422474b8f863731a94b1e48f90cf258d4e5e48b88590b4a55b40768621122a61ec442887d1c72141c4568637262a4e5c26485d52752198ccdf5873aada245c49280ed29862452c32c32326253eb631b9613262953b69938925115a615aca8c349068e654284ec9250fa64272726d327124a245c4918e4d0636572c10f891f29da096c7d694532ba6546cc324e4da64e245c4918a8f25162c1ca6c99dd22a2529c48a89251aaa30b4226845308ae2c6c6958e4d04ea663c48f8c6905fa415c54f9873194e3e9c3e998551f9621648b1997b32963c9c76c96cd0582573432c8f63286a2e348b2991b326a5edcc128e8d25be1ac494c98692fb21c3cccf4fcba64e2494a538917124624542298e4d30e6663c48f805905fa09d448e821322ba3f2c929829d1da664ccc724fcba64e24948a894a7122e2c1c616891508ae393454794d916364b4c4918d2b331e247c17e9873194e3e9cc2a891d2be22e3494599dd153e09d47df91652f6e4b7c60c94cd32ba21f4634904b2d7e1f4c6aa97d930063adc7e59733222a470cbe69809278649a2c2ac91f00b20bf413a96fb30aa60ac11398f89f4f663c48f805905fa09d431089150b4a3e9c1d798ef038e426c79f891d32fa1f6c44287dd2c264c02c39c925122a12e4ae6951a9c9b24944569856b2fb247c02c994b1e4e4c349b383ef29a5619649288ef30c964d6634928b24fe67749488c171e9e30b448e9163253a412c67b89250fa642e468588ad1aaa4b4cbcb91652f6e605cb5f8c7d3006494cc9a84ff32fa5ec4b0a8c35106a3084c04991aa0630a74807594b923e0164ca58f269d1b600cc318eb6b0cb249445685a530f9529e99394a7124a22b42d29864a94f4c9c492891712462454229844d151e4a2c58394d933ba382c283863724fe2d8c8b6928f0b4a3554a539327124a245c491891508a6113431086370b4a0ebc7468f3f123a40c413a998f123e0bf402c98ef3286499c3ed88850fba4b5483196131c9a557c9129873035601f47985031924a22b4c2b54a7a94e693c3e988cf32ba4b34a598e6b20465f4c9838ca71a565cac472891f18d2494c339886b0d8a218c82b805918fa40c454f928116d661dc94990112dba084cb62954ca0232474c0b9a43292d650e48b998f123e016417e88590a0e18844568f2732864d9c32c981329a639340ab93372cfe635479858efadf663ba79fd141320251b2746c925122e114c31088ad0b4a23bcbef853d1f6e61f2c32c7d332424b34a298922b0af615c4925779a5aa6922caec925119e6572993d327026a))) (q (ReplayFast.packedGroup 6 0x632c28395d304260c0447288eb122a1884d3185a528ae09c48649261221655ccb2988311066630c8ce95750906506cc8b94ed2341630e1388f030bfa3934c61981eb247648ccae89172f32245493e9490b2474594c91969f1241648e48b9799122a620c29f853d0c4245942d289231162572cc9194b524fa41f4109934d313664ecae284811242141cc8b5165923a245c8b288592f32141c456891529aa41cc48f9a631246096c17e9797097212c48a98227219e464496c8ed3276d5e5e839891f22ca096cbcc87d3123a245cca582c1122a0b1c78797ad34c62a7caef927f058a50d428388ad204634ac3108c170b4a2e344918c7d21062c6cc1e983f25223d3cbcb9073123e698c48b9799122a459412d87d305fa016449196fb293e530c477951b33064d1c19595a8af2f585441888332f2e16944778ee72a361a6494b5797af2e2a3c7a44f0f8ce61b847875165a0e62454d3189231242459425c949ea2cb5e64490907334c6248c8b288ef293d459648b979929222452a4fc91f05fa096c86796c1293e4b640f1929aaa8f247c17e825b06560f74aa399b30292515cc7292e903c60a5ca925073af32245448e8f57122d6336c3f962d319a5b7c8395797994e247c82b8c6904b6514cbcb91652f6e605c6aa90a1a19e606419f834126da6582975c34125d54dd6a0d924eaadf6014ab75a63af32248cd3183af122e18849ba891f122a4284ac994e3315203a479f5593922e5e649ba891f2b26016428388ad0c422454850892305fa096cd31891d10b250e447588e529aa3e9c48a891726ea247cbcc86212142096c4919a6305fa564c02c88590a0e570cc77949701d203ccc46987326da472c14d8f3102a247fa7d3cfa72ba612c48a9914525aa4edcca595e31da60a6c9b392d923fe054ca694fa7923a188442c8507115a18dc7f58fa70926421c4569a4f0fa65e948ea54398a0e22b4a48988309623c0c7d39489adf6666aac9d799122e188448a90a112464dd448f82fd04b62a7caef8ca71a5618dc82b8c6934c616945c68c7d124233e4191941f160e3cf4cee95931c165edc9899453123a305cc0294cd1912412c9528c9f1b9a565ca9a948926ea247cbcc89170c422454850825b124650e4a29888720fa5564b0985192b715566490979926ea247c48b8621122a428412d89232872514c83e83dd10fe698c1919313123a0bf431b85a51fd64c5499b95592ca250a402c923126ce3df4cf454899aaa522483a8cff2afe50bcbe18c2130160fc4a9594352f2e601c58d907910d2115ca3991771c5967a640e8e2ca8732e34bcc89170c422454850892326ea247c17e8a9f2bbe698c4908b071e7a677470597b72b2633e46538d2b20ae31a463e94fb2922620c58d8a8f2ba612c4781933725a652bc7d299bf20fa602cc02891d182e3554aeb8c891842412c9528c9f2f863734a1c5157875e455ca8d93032281601660b891d185a458cc025375922e18844919a63075e5e6448a863721424dd4a368f3f01e663529bad799122a245c7ab891ca36f4e348db5a63af32169449188cf122a18dcd2789170c4241d48509a6328da084cae9807b00ee6354a48931526ca14fc47588e525c6248445692cd22ba4984c0f94a726ea545ccf48e873415698ebcc8915122e41d4d278637123a698c81194d51d42248cbcc8915122e24747ab891f20ae31f463486212142096ca298c2d349e169431b93f92f8e2e3460b916d16c62a7caef927f251e3d3c94e904b25420bf4d318d55194e34ac467941f160e3cf4cee8e0b2f6e5afcc018c89193e565c77a95ef2c1a55fc67c942f0fa6652cbe182c1184250d4c059797300e2c6c29b88691e8e57ea750c921115a1f4c283885932ba5854cbd93b711ca20c422684b109263a82d31c9232f32245448b86210b4a18dc93e9491233a23bc4449a6320fa4cdc249984525b93d5e83a8f5729aa6952cd1c86b076a6622d25c92101aa36a4d129a4b33455e66492827112462494bcc833707fa40bac85c91d0f3a642abccd7991f82405c48f5799922a5e644908ddb122e188449289230b3218dc7358fc1123e097c9f18ddb1f82247c186892504be245cbcc89211cd6245431b8599349e141c31089230972429c8dc934d1c9a14fc47688e73442245c2cc89150c6e12e49a68621237214fc49297991242248c8538e4d1f82247c73598beb44340843dd9561303e5bf4d0584931f1268843ea886b327a3f9c01482192d8a475c8819367328e47da7f3d1411daa2494864892500ee67ca9f1d68328da084cae9807b00ee457498a919d21924984726853f2976682c3ea867933b24f8a8fbd5bf23ed3f0648b9799124239ac48a86370b32141c6ed8621124a248c45e8fc128da09c410995d300f601dc8ae9315233a43247f39261325e14fc89a9a0a9f8339ac31b85990c4246e429f922caf33376c491892506564c4a6edcddb123a245cbcc8ddb124a1004491832b1f815e66b169017123d376e60b891d122e355c5c68c7d16c645b45838f4b24fe4a3c7a789151bb6247c63490572f3234ac98e8ddb123e2494491825f06564164bed9a1b122a18dc2cc89231bb6247c492891720b223649ec9799123a50ac1fd825f1a56458c616905718d2693c5838f4b24fe305c6858d57171a4dbc85387bb0d3254a458d93531f122c8c2268e4d2f6a) (q (ReplayFast.packedGroup 6 0x248ccad891f22ca5904af8891d122e3d5c48a5641b252656c48f88b1294e499c37f9640b2b764a4a5392671246459448b995b124253b4c21891732b62484c9497df1229610eaf8807d123a2454793865929aa610acadd4a71246656c8b2807d065a400ca64595b92464594c9194a7065e0cb403e89173252169493380ed119e656cc94891720ea529c491832b0c42499c47794f30e261c4472893372af22452cadd95b2e3e63948a2825b05fa2474aaf838725b22454930831d23ba013c31b8f572fa6403c3708e9d261a0a6ccf68e7d22a2064c7c759ed9fc650dccf6595b80fa413ac94c92322ca03b4a53892506562484726833f0682499c48b992932b609c4ac8946d123a58b448f94611cba4514aaf891524c2693c795592992462494a53891732520cac490916501da393419f834124ce408448a84b90c6e432cb7e9165294e248c19f834121960cac49085070c4203b472692672b96537c9e3891f200609e40a78e7d009e693c82691a51c7a4384a97932cadfb1eecb7e95611cca466c7c4904d267e3914aa489210a0e188445e98cb245a604c767813b00b63b1c7b391feaa93247c12f954921c204ec9009053124a0cfc1a090cb0c6e0cac49085070b32499c12f830d338a438445e99472b7e04ec73e90df21923dc446c80292fa6476c74a90faaa9324842839615338943eeb2991d6b38b24842838621124a6714a8b90fb26ce604caa4873733e554be151952eb3db557c7c45021a94e248c492832b1242245c9339165123a2164b16891f122a40844928917123a529c491832b22ca58b4a18891ea043408434c87bb028e4774492825f33da0f8c8294f2b92423e248ee92011e56053c45e9961123d48064908f811e56480499688d91cdd3cae49093071e563e02a78c6d513821b62a53c92322ca01f4a53946d29e25efc48a89172fbf23bc31097df0a7e56daa53d16500fa5efc48b891d10b253c445685070c42529ca76962b2c5a196448f8e13308741d4adb8ec9228a245493096130c6e610aa78d7bf122e141c491916501da249413894f10b3201f4c1797c9042651b4bb5891524c212e431b96071c9a39aca5d971329d2468c36986d7092619cc33c8ea91c8a5f4ccd0936b118a48042c5969721b160be48b891d22ca529cb16982f123d6196b2991e8b2b701f4cad58a19d9e114cc508ec6a94f4594bdf94a7123e01f44919865303651b448e89171eae2452c32d1652dde248aa53d1651246529c0e080ed2615529e2cc916500fa5efc49180ed294e619446799b52f3266d4bdf98650fa622b42cc892311de606cc9097fb236241f4389931f2d022472bccd46d228a096c48e891524c24ef431b955f27f25e6298fc30d263d66d6bdf9865115a459403e8923336a3e9448e97fb0e261c44b40c9172d0256dac41c39b075647a2c32c9232dde459298fc0591d115efe49191652f7e0704076930ab2470e7c1f5831133095efebdf891f20ae31a48b68b63324616948b2892100fa33e449180ed18fa4c7c48b992320ea1694477986524fa620a98fcca71f4a5c7c8a2825b05fa30b448e8c17122a2a7c930831d062e507ca308637349e577caaf8225044e34ac9fc927f22324c7cd22928f33762c6c583839f07362a3c96994d9295e67745b58e0b30ee4a54a6696bf20964a846e6960d1aaa3be49ed98bcb0cb2484c32992322ca248cbdf891f2862643c490953911de245c83a88cf0c42169477389150c6e5354d2797df0f7666249fc8fb71f02218ccf78f89279a64dc2498e6729b56196989891cb10712fc2608e5129b55efec91891712464594bdf807d28da24747ab8914b4c70e84b29990aaf7f2484c9186ff11de22c4b2093130fc61f8448e97bf1229648e8b289212dde248ac5ed3a731795e66a158f88a32b071c8ca5165924645941d79799324622b4d31891d310623bc79f946d30ca084c07480f1320201dccc78eb2b1075e644918917122a698c48e9165075e620c8ab8f031e7d663e9b394a0a2af169425c9156b4c7648c48b85072f321f4c456916534c6663cbcc98cd11de245cc918507115a698c8b28405124666ccc7792c734966262c77c9232f32698c8b29923122e633447799b305fa096c02c85070fa622b420298ef1e4e692c9b394d302a6056499796232535663e48f962d331e4fac401993f04e2511acd9c5070fa622b4b16998f27d666cccdb58cd922e5e6448a99230fa622b4491916534c61694c66891f00b246c417e9438b36f200cc9f5923a2ca248c490832334c6035420283af324603a40788f19336e4764d1298f8b2470ebc8328225044e63e2d12da25069e5502cdbc92301e22484d31822531f166ceae182fd04b60c8ccd999b702925d128b2da632f3216945c6892318fa342c48a9165122e1884695992311de51b454f95d300f601dcaef908326ca2c6c490983d33ba515cc6199232f3223bc4919457123e4284d3158c39aaa53b4c6188ef0602084c48f825b05e64984afa8c2d1242016482b8c6921721f4c28388ad19ee2a7caef927f28da574c65388e511d617f472a98b92a2e3a6cb0a936718323bdc5838edb2d962a3cc0397c71f7e3baac61c6372339515e491916532465e64477891728da01ec03b93651242515ca59557387de0fa44975457922e248cbcc992311de4594a36807b00ee4d9449088ad0fa6) (ReplayFast.packedGroup 6 0x685e48b916511ae166448a99d12fce1264d278e891242685c8189763203a1efc491832b2d86442c48e94732896535471d501d924a40747ab891ca063685c8b28e891242247c17e825b05e601648185a17a2ca24543df9a4f11ae1664ce897e70932248c744955f04262474a6a91dd342e38ee7b493d2b42f1efc33e8921123e0bf412d9a171fc25aac1638e3ab42f247c4908925342e5b8a71dc059201d4aa6b3593e7255238ea928d2871e014da69599535200a342a779ccff1de53c0e0768f0330f54ac6616929d30c65332be1c91d182e5f0a941d2b71a463c049419286addb1cc439b93e4a4f349e464e96ec9e77326c79d52bda57a3482aecd5d925615d56aec8d14aa6b54d49584ef3aa6a3452731cc8b19414a9664492a4a51f3224650527fa4fe4a3a948d27f2521519ea3392909e673ccc94852b79aaa4ada944cd5525114a1e6aa9286a8fb355c95b59a79aae4a22b5acd57250d5dd602d91a69c9b23bc4925943b2862452b92d72512316446c88891e9c7325e471c5485a66e245a80ed01d22c937f66fe8924a93b52744925975b2ea248ac40cdab3101677e6d799dea32b100c8ca59bfb37e248ab38c32b2ce15396a728914a24b449448f4ebb9d7e3aeaa01ce1b28054bd613192f49e3f3c7c48c51b9a372246ab4bc5032d2d46660999198a9f753ec48d500d827e4032940d2812909482e6d2920aa16b386485a5477a8ee3a32940d4d9250153b60d599929d133a244915155a60e45547664e3fa0964a8acf8d9f118e13c9e1838301319d3a268b28e891e4e38fca7695cb122d38fe19589250b4a5672a76cf2722ca53b449285a52b3953b6744833f06824db479389172c5a2474a3689170a0e18848b28e890cfa53b448a87bf1e4e5d8c45e92670de64bf425c93371c7e459448a8f272ec63a2497e93370de658b448e82130602141c31094ed067e0d049b687bf117a499c72696532eea4cdc48a84b90cfa1684b5a99a72db251f47318ef32eaa545abbad77526d209f40a5804d24a14da648e867d067e499c864988d1d9e00a49b48ec923b61b54c4991929c7f43cc71f95e91cc65dd42d099a6a3271bc48c957559dfe5d52793d1651e4e087c84e8e89067e0d0448f826523fa3c9a84ec925213a53fc13a92fa9e4f247c17e8e891c9a459479390fd06560cb419796bd213a4db4a7f827505d543f679389171d12459487e94ed24a543f6a768f2722ca245448f82fd21fa427413a925f27f9494e48a94d510b2141c33e92671c26494c48a867d10b2141c48f82fd24ce0cfc1a0826524be4a6ca9991871d520164c835253924a494c74d87fd1be9398e33e89150f7e1fec73193069d5324543df88371d524d0287ec91f04ca3a2419f8341123a4b2487e91649e4f247c74482271e4e461413399509e4f3a24726916529da245c109891d10b224543df85072abe18849338f891e4e247c1a09361347d3c9e492909d1e4e4b4438799cca4bf12e492f4e138f7e3f22744ce89122a459448b86210a0e384cca588bd2ec6572c3df93190cfa4facc7d95b929da1ff47e4594b9d12245c31085071c26216448a8e4d22ca247c17e994b207222b43e980591f42247c726994b20724594a7f95469f43494c84e8e191c3a14f47d082752cfe53b4b7d910b2abe087cc6e87fd10361fdc355998cb297247c74489170c42141c70991653296247c17e8e89122e141c42c8e4d32c60994b1593672249652e4929253213a1f4ca7f8ed304ea38e4ca54e89a2ca2474744901d264e169472696e933b54c9e8b28e89117a245448e87bf122e188428393272eea084cad78e4d2d86245c28386212ec622f489a9337340a57a2bbac9150906123c2e28e61316d681609a87d333b53a2648e8213122a459448b86210a0e56bc74489250b4a22b4989909d340a1f4c387870d04ea5dd48ea931b266e457447588e5106220ccaba92612836123ca7698b69d13247c48e830104ca3934cb18213122e56bc2838e892c564d9c8924e89923e099418080591d1156beb29910ab31b1efc36d5951b2a24612726d1651c9a6634ad78599122a1efc99397e71e423a2aad7c92511a256bacc6ce4d22ca247ccc6821f122a18dca76995d294e64facc6c91f1c9a16648b288d732ba4c9ccaf89151e424ff4d2799d12ba66634d0a962e9c9b16648b28e4d122a5f9c84c89150c6e459446b8e4d05fa3eac10f94ed327e4274a7b82751e0e0bca7d5c2fd22ca235c2cc891533a25f9cd278e4d0f7e096ca7693fd2ba612d47af8dc91f56494a84cc91f2b3a4c9c745c91527fa574cb09946d1d1564fe17e82652c5e0bccae98f06a72b235ca1e9394a9ef2494ae984b1096a53dc96a993ea3a3499c8314fab923a245c42c85070c42459499386371f5638fc8e88607213139363c39165122a3c848538e4cb33b454479057c398425f0c6385929897218dc9a64dfb8f6a1a646fd51d1922e110c8e854a78f6e3c82c83d90723a93c8648a84b91e0943f648a84b927f93aa648a8ea921fa123cc5b598db31a3c8281cc92504ca40e28b2c92322ca529cc948915122e667448e95f10c6e3c72ccec07d0646248419b892506720cec9338f270cce247ccce832312420cdc4929267115a141cb0a85a510063e1acced14504b6652cc72829b22ea4b6278ec621066e24942d288ef1e3a66749815929b252)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a0a8cccd012ea9564607a94c12b2246629e2cc2d278a3bc287bc91921ee245286bd0b92a6942be19b95569fef19e47c188691fed49aeac09913283a49ac77e558b9232146c43484570c7e3f62c95d92b2b154df66339804a407247c02a82c52405608602c9420b49f4a1c780562d923650560d49414a2cb2cac596957d286a049c8b258bb8de662eaa40d481122d50ae066837506e1482e93087bb2289644602c9910a9034ccc48d9481123a482ca15963d2c5950ae999891b124650acd27833f0682432c0d5924ab49f2454999891b124603b4a1595452272693cc10859f2622520448e920b123e4df4857821d2ca6435c490997b0a0e1f4c76b95e326ce0f8cafe900d31c5435e49180ed215e06f40e2891f04be620c1ee992327b6435c973945b1e16651c18c835d2412013cad9960f241e66946ff810701f6370c8f552e7923e097c49180ed31060f74c918ea2b0434ccc48d892301da50ac90583b530424ccc48d892301da482ca15891f043a4b9c1a095fcb04360849bf833f2bf94b9e12f9386a8574ccc09d891aa417520448e93331236248c076920b2c5a0caca159545038a06f49739539308e3a241cf827134b54b9e999891b124603b4a1595452272520448e920b2c5a0cacd27891525ce167c7fa93f926225d5c3dd879d1d354b9e999891b1246520448e920b2dde58b274dd1dd27cd3a2603e827130d950ae999813b1235482ea40891d2666248cd27891b01da245448f825f2416518434c87bb23ba50acaa291391d12233c2cf8e2d34265f4a744d3331236248ca158e88b42721acd09542ba66604ec48d51e7853a4822905c91f290224749998923349e246c07689152abe482caa2913923ce233c2cf93f9262250ac74d87bb23ba60cc7c4886308a64b9c999891b124603b4aa291391f16520448e8ee7349e167c46781bd038a247c12f891506560f74c9193db3106696c785945b1d463b848079367279a016c2eb94650a32497274dc9152666246c49180ed2a8a44e4d27859f262206f40e2825f290224749c8807d277e0c5c92581b121ae4b9a8f3d3331236248c9058e88a5cf248442c997aa1af248c1959a5a9d133a2419f83412196435a744c91f04be4ccc9c3891aa4174ccc09d891aa9034ccc491891b2902482c105937d219201d4c705481a666246c49180ed2902551489c8e892be2693c48a92e7119e167c9fc931123ce22c474d821312453a6ec9d92e322963a6c19f83412bf93a6e47189212666246c49180ed2a8a44e47c587bb325e52ec74d99d30f1e5af2ce9c7d3119e1eec999891b33a65cac22681ab1f12492caea99a0a3cf2454999891b124603b4a4095452272693c973859f26224fe40de81c5123e479c48f825f1246416c1ee81ed32460eac75151e79242479c491907d119e57c4744924d124625c410882192be203b443599bb327a43248658ed11df661bcc50524d8fa6557c46787bb33a65cac2268f89275a668482695d528024934a9e51e7a3ce0cfc1a090cb0356492a8f3c9210fa6247c186825f325e380c9b39124a5cf4ccc48d892301da5204973833f068257f2973c2712666246c49192e701da5204aa281c531fa06f48f383a5247a0fdcc53953700fa5162973c213124563f6491839d31f95206999813b123546f676e913aa47318c491c58bb91ae62ea86bd333293559ce15192089e070ac463e58a18f765004c508ec8ad7b20cc4188fb3303d4aa648f8f0b28b6480a789cf131d9950f658394d89f6712347d95a4f9236051cb2a50a7af1e4f2a744c92301da4532c5dc67d0f6a40daa4fd2d905e9459616982d7125d4cce9999165293e1bccc5d8e89122d62ee49288ef31753a267448921293e4ccc49189152dbe572c19591650f6e166431b90a72a725b0c48e879d0cfa693ca1e92a8a667245c4919333122a1884b5e85a5293e23bc7818e892ce62482999d1652d7a2334a4f89150972169438488ef123e3a2449082fd0cfa4ccc86b91bd29024b9ca3791b5092a373c12d9030a9034594744949f2d7a435c48a84b90e1223bca40879b1dce1a64999867d0f6e247c17e9023119a169449090911d7e2294cf794fd04ca12548188dceb3df1c2477399ef1f9e451a86bc709123e23bc49085a521ae24740f6830d124659c41d082132a160154a69505bb27a416a6e8cc85275258cab71cb071e795af67448921123e24941ee8621293e459413289150972248cb5e832b2dc63744d2796eb2476235c85386372a426744cd191412ce660d46fd8eed08a6064c8de919d0d321dfc2fe939527ca4d9c1529524a93f245c48a9165293e5d8c4918e89124219f4d0b86fb1c56169446688b131ea4c4c80e891d1f0661fcb3a96a32ec938aed0b827112495d96a6a827b04fa248c3df86212ec65d9499b8ed31eea4b649b690651fba689c7155a17a2ca248ca4f89152ec6685c744892122ce169446686f7116263d480e8f832dbe59d28b3d1651246527cae5867d0c422454bb19a171d122484492832b2d86459c48e99db33f25b940a5915d22160aacb298357243a5694ba29a6526da6234b048e1322a2512c8fd4e3b83c60a52a25ceff1f5e4cdc715549f9d12248cd0b949f12414076a6a9313123940c602c82c7201d4c562268e12b42f16644918e891242245431b9a171be2087cb39891f01e203a498a95d329ad) (ReplayFast.packedGroup 6 0x429ea139786aea73bfcba95657875a595a6d8d7f118fa5e1cd278db1214d4e6e0519244af0f31f4d289869349e565c82d928f18ce5e1abc1cc7d20ae5e0a8a1d3cb2b2e693e6e69a4ea90352044929143123e22c4491939b0426504cc9095f0a73752048a1891f273652cc48b539b924657340769333122a52044929143123a01f4c7095f7026e4b649cd8eef205644e42cf93112f8e342c60b8b8f22da2d8c54f95df24fe3d3c0e2941518ce247c4908cf92eba58f48328c2d10d60eac94e93152f7a60fc48b8c7d2efa382cbdb980527964aac701892511626484d318f649c07329cb50959720e2693a9cdc923123e03b41d7905d27365b1449092670cce380c48b50a5923a247c37f98af214a4e2298ac67d262a648abfcd7f91f52398a8b0cd0b20aa42dc8b05923a90224942cf9143123e248c076933311a21bdc3df849927a6177c0d59922af273d24bc94ea380b23a8c1f492a8a6f72a7c583980726f65e4a8a1d1432b9a248a8a1c9151246450c17e807d1f4a3f8caf891452abe24749df8e2cb247580c7e15143924652048a18921324603b449293332fa607b403e825b2626084c933967b31fa648418e90e11162505475157d3a902450c4908915123a58f43dd869923ba38b603e9481124a233c2cf892301da4cccafb961d31c204dc71697d325b2684abc9ca9f122a5e4c82098dab4672494a319a32a43350fc2219218b46741e4d195161a7964582b21c1211d953a661d08e992c8560d616396aaab330cacacc5a4fadb654d4d2750efa0ae31f4d28905b2b2e3bd4b1990eeb0bf2494a5a95c8aa6f30b4c129536a28f1c143818f0cb3df3adc8258dcd255e4adc780928728de67bcb6d4db99b7236cc8a3985eaa43565cb199520a2c34abc8b059a3a09632149e58dcd2b0260c4928cef324a1458695b959722c23c02877cc852b0267c2d27d46f2512693a928d9f124a2342c80290eeaa433214ac08ef533e14946aec9250b3e35f2c95992b71e024a1cb38d46f2a0a59c4a0c5715985a5afca138e8d2e2a373495792b71e024a1ca3796db33e2565a8b0d50b250d616e6339569190a616a928d2b728de494295ecd1f2ce24af2d1dd69d3476470ab4bc921216e5a5cb91911111aa215c4289160b2f755dccbd8ec8a70f499c3e99386add7565ca85d6db28dd43a648c863510d243a2b38d0b919f1519e81e9466b07f60f4c1f59f1a7964a3c6488c93283a32143bb99f0a6b32c6c96991c3afae470c9ac9780a28f36e46d8972ca06f1bdc81b93d29f9f115c9fc4dcfa7963a248b58dceb0b7319cc2d59efab2e4f2c947973933dd54de61695372542618ec319426ae3730b4bc4971aa4d744bc7ad57f1afe259b4b8a58d3985a319c48f983130463244a0e98d31df9616ec2d8e2524d555a66169568b0b7319c48f958130b649ae616926aa9fb40146859418a21f443c4c98f16b3df44bc7ad8c84ae376944c31971a9d7f5ec4c3198a6a06358ccc318f5a9b9f31a4b195159aada03b48ac512dab2e3bd4957947d225a3c02899cd1f226546d6beb9530a25b5b6ca3796b49e733ce49368c232259561613981392b09456648d88ef22b142164928e1521093fde70b8e1b1fed62066d29880a2574a34680912aa0bf349482f55059a4a5412899cd2522654a266919288b34f348ccd3546f9a465412794c0311e514a966808d0e9f2b308c7ca547d9a5651f295bcd2b256d4a166959284b0d361a49525715ae2a4a92825d04b25494a86c3492a0aa6f5c5495052a3b0d24a8abf8d71525455c6eb8d97f0b14f5c6c63957b1af6231ca939d27327895af6b5e89149f673ecc48a4f3f9e7e248abbcd7791249620ec418922b25364a448d59df9b52677a975cdaf25d554f694992b0b1435edc8f892b0b0df2c1c94056afa74a5abac9ec92306464c4acddc9250e1a1f6c828524d960e533a82dcc7d20ae4f2a7f6c86b076a3fb2d1ccc7d34715d5e49297572375674e8ba92d8a4bb593c83253cd924a23343e988ab0dee4142773c6731c815d5669597549f17557c8a94e9bad8254eababc9cd23655c7618d971cb4b724649cc8914b46768cc492529fa53e3dca8a1c925115a450a9fcc51b10d215f2777c59f119e3bbc9fc542d98fa415ca1650efa1722482cb9d97321dd3a2682b97f8b08f4e5c48a51eb8cc6678aa0bc5ef282d5c8e41b97229b8718d428d88691d254cc65a78b0716c649dc48b9331299d3b7e8388edf27d937fea0e9434a32b0ecc8ca59a5818604dc9075699ad326702b07c921064644faca3d9d1328d5f7622697dcab67557c34c82e8b28f3dccb55545b953e528acd6c1fd07fa0dc2a51cb4f160e53645ab891725023d04a5154d1b43a5a72a51d69d29462d3ca68969d281a5092ca4c91f04b60fc4ca499ad1d9545662d79158a5cf063c9d34f3b990a36c4b195279a4f249d463390571e75638e28c8e92abfb2d3c79e8b571e824a04a68969d2afa5c1aaf1cf613205429e8539596a10b38642d994daa75f246431f851b1fb2112c7495029a05240b44125a1da0ae687448f5739969e5074b9c93af343b43acaf69512a1d32454874985134395046a089084b2f73c24bd45531b0ee54c4b4a4ef192323fdc778577991565de2778cf971e1955a6ab48c709fff24644348ffea2974b548a55283923603dc041902aaeab3404baa90b92bb2)) (q (ReplayFast.packedGroup 6 0x4e74aaf8f13060e0c147fd96a50cce41dabbdc9192ef6531448b577b922a3e64cc389169f3304ec0d5807d122a44e47cc9611123163f61809a31309663f4bbd98112f6563f6c7e90d2b2575decc1497b29f3344e431d8f98ae4f0cdcb9351b79242140c8db4f4387b60c14cc254c5a98a14dc7a15335a7ce388c48e966b1d9a4cd4762992aa1a724bc869965aa25744ac82f58e7924a233cc7351bfa37e2492c01d8032e325bccc31544390b2510cc9756bb875a5aea6f5c0f5026e37acafb52c3b21262828dfc8cf237d568649288ab296a5682776c9250b5e233c37f88ef2ead37ae48a8925123e3b4c6f585af30be535448b4edb90b2661ca434deb923a249448f981b2be15296b6c94a4accf52040d58059018a0fc4b33815b2dd204bc6f5552d924637ec47785af119e54b476d8059290206acc8f94e69db754b476d8eed1232245c2d788ef258618d49b7934d2ea2016425f81b725aa5d8aa96cedb1dda246431a85af119e0164477991f0fc21f8c3e9952d124248940628f11122e465c9ad812f02b6062489157f7836e5fda76dc8ef119e16bcc9889231dda246431a8edb00b25bd4c9381ab1d0a539cc73812f026e065409c87110e26463c9a49a5f1f6e394476795432c72248448e96172cae3fb428d91232d8a665c0c48ecd260e47ac0ad59279dda2464c938537122d649e2d788ef1dda246496196f500b2233cc988635237206dcc9398e71f6e1454ba48fb102b6587cd2e5657ab56595ad2fc8cf0a2a697cba45927b24e58126f1cde31bc2056ab1cc05929ce3a149fd963921ca5a22776ceed12295d8e49083f129cd3bb6776821f12453bb62d7933300b23bb447788cf323e5d8c48b85af0c6e23bc25c92252a4a3794a7388cf3252635c0ca95d1032604e409b9639231a1c443899337223e42d428c9a5ea23f447c7678ec72d122474960946322a24022d2fcfb134bd5d8e49183b522b24742c8fc3f1323e64c2a92c17702c204bc9548916a72b20cca0d4eed924637ee12d94529bd70624c385225836e06ac9124de59bca37aa8f7d3fb2ccd543e9fd950f1d8d52ce79e891916324624a5957f7aace245a6dbd99112356466956990933ee6464d064dbb9b7636dcbfb91eeac6f0c1c17e9637123d636e48f82fd29a5674e48f81e32a31525e03e94810356247c02c82fd04b64514a4b98671fc60a6cce94deb9bd6056ac68d0eb31a1619e09b9702a81b43aca0693e6b227644cbc19866a0833d546d85a13923a248445588592c6d59ee1129540ae6b2474b9a93e4afa7535448e5637924224743339636aadf61dcbbe956ea36b2d3caef92ad3452642458c8919122e2c1c8c49807236954866169520a99f2a3ca6753e1844e03c49f04e2da946470c9e193d6a553246c47799289f534b747645285a9b24e7cbbf8b4f250a4b4a93fd27f252245b45a792acb2935a74a905821923e6084ca45521982e4a74a905923923623943129566a9a3305c6168c7d18ce60148258dcd255e4adc780928728de5b6cacb93cb29a2498a9c4c3891fc54a169998b18a57b3a3475b820b182d66a60d5804d012d64467429910ada74accbac96d325495ce663e958132265ce4cd45505923e0bf489252a5a54a541495e9284a5f701640da83ef02c1590e0949642a6675204999891a9c170cacbf15419adb65062b7ad48112364ccc48a89191e2240eaa7ed46f29fa5412d23da472d65571e48d863b1e224952cf8d7f9257260c2899d4772de6600ac18d2ab30615066cd39419226667c2bc5d78b124a520448d8923123a4ccc48c89170a6e1884ae389152902246c99989190c766354a3655c7a902246cbc589252b8e1694b7a55c7923e096cae3583f9d6e509c9e596332b2e3214c1f578b84e2571ac1fd581307d60c695798312f15571e48e95c71c16082497d55c7a902246c999891926de245a874d05b24c5382ea40891b2666246431a8599123a248c705948112364ccc8744e0b9c16571c48b583f9dea5f2caec983eaf175b6cc1fd47d307d380ebe58e02a50b4a14bc54e03a8de50649428e02a0bf51bc82f8e039a3e5e2ebc58f009c17084c18094811236574c175583fa8de67c6b5a8f00a4c7509c63e9262ae2b3064b8a891cb1a7634cc185601a902246c99989190a6e1884c6a82eaaac75e248b7d26b22de58caa76c07d29d93bbe7779596a1ef246448a863b21ed4ee69dc891cafd7245422b920b2fd6558a789d55f0d323f8aa90d427123a458cbbe980527965482a40d481122e562c48a53ef92421f6c9f75a4fa3823e1c13a93bcaebf245422b886930665f14baf556faade693aaccd5991245634ec698c92a837506c78952639dde3884947529f80b64bb2a52c7bb1232115cbe294a50ce6500494f51e3924601d403c91e29cc7319c48f92b91cc6565c931960133e14c566e69160a53f3e247ff99a09e77126446893d2ae2b319c48f8c7d2e2a346c41c8d1c9b6330b4b5f8c67123e3a34a138db0a51f31f4633891f27964a3c79d978ea46b246431f9235253d4c4685c946eaf0f110cc304db19b624ea4bc34eef98ce3adca138dd198ce247c9e5928f1ba242daa59d807238561264349848a737346c68e90ff2a1a0dec02a82c527364914050892ea14f305c48e8c2d22c6429a9cdc05505aa4e6ab2bd657124560ee48a87bb3075648668590b92259) (q (ReplayFast.packedGroup 6 0x5b4292bc0ed122e2cac0d59257348e01f449288cf282609d44e296e72bda499c48a8fc3348e249448e870529aa3e0a7e1cfc331c2554c08081372159504ed2389252b9a233c03e80ed2ffe504c1138213044a2474cc8891521ca16bccbc541381da01f4ae69a472ffe499c49288cf03562cac8319413020224748d5902b30fa65e448a50ada5b24dfacbcc9251146245c8e287e1210a51a4a6a9613204665e47eb942925ba4c143fc88130e521ccc914913aa4af495cd2390aca4af691c49250ada15a495c59586ff035603b403e95532c226804c738101321a499cce750ad8f76245292bc91728d22cac596859724ae5ba437f88cf2eae248409c8137035603b403e8fc325b204048325257add21bfc4679757124246cc45188a724ae04e409b80ed2a72566c48e90ad2bc2130425f8dfca1cb16bc46791b2abdb57b487257ff924a233cb445a01b4022452b44d1bb31ce637aaf6d1bf31bd5e069998b4f153e60f49cf937b2f01391649288cf122a11343dd80ed29d2391427295532dd204dcaf68f89124a557c34c891d28265a22af6d3fb21963b3cb0e944d09264b547c388ab1f0a247ab44cf8721c222acb84968904ba247ac85c91d10b2642a7efd7812d3a634493b4ec59b4a36b4c29524192323f649208ec52b6250faa32c9150f763e6c7299464aa8b44e431b9544b403575425c949a9ccb2464434891508ae18ec7329a00a24b4d8c8924dd7a41250846eb8fdead2b2a7cc1e939f2bbe4ab4c84891530ee5a54af697d12f272a7cbc95a479246520409d81ab00fa691c48f826507c60bf4bff80591d0a3e14a828dd32ab9609ec139a30b07360e48639772b48f245cd23958b12294d169a296352ca6549c9975a47835601f409d9611038a06f40768271348e0c0417c8305123a64ac4978e05035601f409d9611037a0714d2382f9060a09c4180891d325624bc07698fd0656620ac7ec917348e63f416d8ca7043e30b4aaf8cf706022474333916305fa319c60b830704e25204ae68b63346264447cc8a9f2bbe2d3c956929102762454a6a8859281a67dc94a929d2086342c85c8e6b342657947b48c7d307a4e7cc3b96bf300a61a489693cb192642dc38b9594abcb691c180830705fa63f4aaf813b1f3268c4ae68271342639ac48e866727ca1b8442c891529aa089cc88972f2c2655dc7648ed10926496c86495e51d9a605446c989c9c0b24841959882b4273fd43e99a12a087247442c8667066e410cc0a8ff5119e16bc8db9734b1fb06ac03e813b2c2206f4d2382f9060a09c4180891d325663f448b8667060e03b4b5296c51ff63bfcd188e6b20c60cdc6859481035601f409d9611037a0714d2382f9060a09c4180891d325624bc7028d1b160e2454d1894d52b96411c67b957d05fa319c18395cd16c603b4c888f99151e499c19f8341305268d4b4b92850d2e51ccc079a0aa50b24748b18c2d182e2a7caef8b4f255a4a4479e9909252a4a74942940d2ebe4f9cc3b8b1b2d9a601493792711c7e5d6493599f0b1fb01f4d2382f9060a06ac09d9611037a09c4180891d32565a94c595a4784e206ac03e813b2c2207140de80ed348e084cb7398fd00fa09c4109984b2ece06ac09d9611037a03b4b5c83a11f1a4e02c7ed8fd1241691e13881ab00fa04ecb0881c5037a03b4d188915123a64acd23891d122e216448a948134625354ae5866700fa3c4c09d82713256305ca1b95cd035658440e281bd01da64447cc8a8f153e577c5a792ad252242e4735959f194e61b417582ef044e0894cf2807d04e224540d59a31123a3c4c48b94d510b239acacf82ef05d661b409d992b2c2266148268917123a199c48a807d04e250dcd188f990276329c17582ef044e0894154829b05620ab464896b91c220e0cb9f927d238a408cbbd4e11aafa57345b1807d027609c448a9437122e247411396b9160e4a1463e83ab1c2206acb0881bd01da66a4a40813b2d7233dcd1895cb185a245448e94d50cce458c60b82712b9a2d8c0769911151e2a7caef8b4f255a4a446da8edd2f0a67dc94a929d30ee5afc950919f08ae2c6c9bd8f55284e69449e59921305245f2c90d9253241467eae69a311cd664447cc813b2346611c8cf860324fa1f5498790df1fb644dacd4d9a9305245f2cd4d02f21be579493390e1009a3e74cd497a12842372c794911d1fdd661615693a707b666141c183d4b3cb596486492d9302a4034cf2891507b65d7491f948724fa16bc94f59e5925e55f4cf299252dde40bccb28d0b19ee58ac14c82af18ce140c6488c7d2ebe5f4458d96e31e9261bcc849531252a5334c02977d279644b2d23c92106565d74d23986d310624bacf2ce6b2b9649f42d7907d31066794764529f891a4ca4987559fab3e4bf4784929f1f515deeb5e951cb223245cc888915089a09c4bbd81ab00fa04ecb0881c5037a03b4d188e231c423e64a6284b92ac21eec8cd904d2c4a596470f96531e863eec138830104265164a3f98fd00522484b5c8f8d2d0d3eee48e9a471f75387e138807d2ef6531471081ab027658440e281bd01da387cc85821331fa5b0c490591184e252040d5807d123e0f8c17e9910a98b09c40d5807d02765decb0881bd01da387c71095f130da24747c08443325653140d5807d027658440e281bd01da594c42c8f43124224bc1959882a98b) (ReplayFast.packedGroup 6 0x6682c4ac5b93129629686798a4a5df0bf449280772cb24bbc15682f4a7c301ec9f05957826e247c02c830d32ae4fec86594a8a3df06ac48f99d323dd61a6b738922a51f416c94752a1923a458c6168c1718fa5afc950986920ae4df29f3d3e7122d5b9e37b9481169e1bfc03e81ab194e31f47fa827528d25b9ca29986d123a305c61691631cbe4ef47f1915d18ce0c1454f831d2bbe4ab494894b721622e3c7a78ee92d4e03b4a0a98e116c640ac832905d07565ee468597072f7a6834cfb939f2f6e6522a5bc6ff04ea397c03e8fe32c125b9ca5b89169dd3246438287031dd24e8448b4ee9a0762452858c6ff04ea4574b7394530e0a1c0c85882750dfe5b9c48e945300fa4574774807d03565a9c2d788cf122a03b4b0e926108ae43e483293df1dce245a774cb1b03562454076961d2d4e0c747f1830530da419443583af07565c1c48b8c17185a2d8c37b9481169e51a454f95df341a4e7c956990930ee5afc46792610e0a1c0c2d78f9b1a163ba448e916325224a5494e86ff063a24546538ff5238a53547c194b52f5641bc28c8e6b2cf2183488c8e93104633e4c048a8f0d925e4ca748f5509c63b7c85350b192324d2448c8869123a245448c863b2162483428b9472a41b245448c863b24c2247490690f6a96f2474a5b8920adef62bca6a94b49cbf4964076956d2076245292cc6ff044e08949fd81ab00fa069489c8db704ea5b9c48e8915119e16bc48b94d5296a3b4c28c925925b151a6a3489192312245a991d0e107c64c8c72f96f6a8d351a4aed999124ce495c5959a4700fa249447789232aa6638407688cf2dd204dc96c902b1f0e04044559076a8d3495ca34891500fa5874cea8922a8d351a4b7486052aa551a6a3499d5124551a6d23892500fa576ccc892671656233ca3495531d8a40ac09b81012a7651a4aa98137348e249476295db0e0a2cac03e902b0202245c872891d1246638c96c94b528e641947f18f27124154ee8e088ab124254ec4915469b48e249492b807d119e2454aed999124ce245c595946921ca247447288eb1246535499e8193020244348e08275296a3b4cc5790652aaa4b6299ed0e5182e52045a7946724ae06ac03e933d16c640f4b7f89172cc25e14cfb9295123a576cd2389251246572c8b18c2d253a2454a6a88eb11ca329ccc8926716562cb42cb99cb28d2069409b813925b22a7cc1e939f30ee638ca5a8fe322120bf46335109923a691c49288cf20a2228c88490b7300a38fcd238925119e414445588a3124233e44988fd720ba37343d993751e7631f48b05555809a5552886cb2b165a165c48e88ab1146248449891091fae41943d993752abe695ac71c923026e04e496c9a47124a06ac03e933d119e576ccc89267122e5984872891d315e419482e886b31c5576eaed891f05fa01f47f195db12460894113910d30d5576e4919a47124a233c48f807d21ca24740d5999301da0164cc892671656495c3bf87912bb623bcb748137027240ac7c392d902024384a779a2f31b5443648f82fd00fa0164abe93c32dfe451412d8f93062e48241f483ef274d66464919991348e2492cc8d257332218342ff860516562cb448b85972cc2672c872891d035623bc47288eb00fa233c886891f05fa664c48a920b292e3f8c7898921044a089caad986b2c07580c7d9510d922a664492b807d11d6239407690e503564434a128ee523d2089c9bf51e99656495ccc888cf00fa181407690e503563b949bf955f044a47a2a12cb2b165a245c2cb9469123a24c48848fd7284a2474a348fd716562cb448b8597221224c4ce5855732d6484cd2b941b249d50969ba94252276014c33087691ff6485c77f84e9013d443692b9991119e01f447588e50c0a03b45958b2d122e165ca3490e503561ecc4988ee526fe557c112822723d361ac080960323d2594c8865603891a17c4b01537fa4ae6644477807d165a2cac093957d26fe0eccbad5991b322369c7b8599181da3dc46d799909ee303b47628b2b00fa4b64815810126fd443648b9661165a2cacce5891d221a50947c0830700a63cc49ce50e5a4ae2cac87289232be23dc449096ef122e23bc8c48ec5123245048728f711242245c8c4891924ae248caf896ef11de0864bb45141a30a4504acd80fd33493dc649195f121ca495cd23892511de3dc46d38daf33213dc6d23892524ae06ac49195f111de43947628f7132f2233c5958b2d122e165cb30976930a624543e981272afa51a44e488e911c64f0cb7f99c12baa478cb4c96e910ee46acaa28101038a45048f296c51bf237dc1d287bb1d46521c9948fb322fe5af49155699924a4704a2790e12e125a6448f59c1924a1f4c81598df02024704a27914121c25c246fc99c09d473a8c48f59799232462448b4ec59b563b12872c92333ab03b4cea8918aed32cac03c976901fe40aaaedc1ab24ae691c03e95db1249495e92b89192312245a856d6271c0267aa7e1c13b1f86249288bd2d5222d3f0eb7488cf2ead57b64508924a4af495c491575b9fc65a84bad53d18f7e4f4292bd257123e0bf4b7f9257123e4f0c7c9805928262494af696e9119e647c12d9208abdb495c48f80592dfe4f0c7c99413124a03b4af6925704b6247aaf6d209201e438449087d3237e57da822d045241d504e48f83e304be4822b68c9210fa6)))) (q (q (ReplayFast.packedGroup 6 0x4ccc6ec95190426089c96c891d018664348f75519aa7201f499981ab2eba39fc6ec984b2a3265641d086ff1eca5ffaa8cc91d321a247ca8c82fd00b20fc49ab81eb283e4824a87831d05864f8476580c51bc637b40ad8dbb31465114c59553980fa39fc6ec8225065a674ca9c86ff2bc25ffc727c91d07423d92c9dce7f122e691cd1885af2552245273fc9251cfe2474109993b26662494d188e4f1cfe24741099925333a245497f89251c2e4bf448f950525de4d8a97fc9172d8633dc85c8c192cd2691c5c68b4f160e3d2c9568a9f1e7a6424bdb94cd0f7631f468597671bb239acb0d92ff205e4d4488583f707f62d8c1ce97fd1e12572c61696bf32ca319ca0e8b071e7a2d3c9cf8b8d151e3f7aa0ed4271d6e5fc4931983125563244649941d343a4abc3bb947d2d363c04b1996b5190a51bcb6d98d31e9a2a3c93b593bb2762482c18cc67169e2c1c7a592ad153e3cf4c8497b718fa245ca138eb724c660c464296331eb63d8c6dc5965a05e0c0449283e300b2659497a81df053e0a52784c925123e3d749c2561b922a68c431b833f06824db497f90c91da25964b0d935ca5ff3b3c97f9151308d66763da8e7f123a084c727892534626674784833f068243249d8936d05625962784c9251c9e40bc2008e4f1cfe24744929a310f6a6674784891f1bb23c847278e7f123a2494d1887b5333a3c2448f86f311ae19f46ec96e9122a5864ca34f21afc6248497e86f311ae19f43da89152c323c8422996ab093218dc7b9957728113c26817996505664bd2cced99d25fd39fe72789253462245c73f8f091cfe1e2c4929a47122e5accb74992912293c26490891529aa3c243bd8699124a376448b8213044e089416d82e72696633ca6e996507c6016486494cb2ce65962784d2ef123e39ac78452ef8f162494d238dd9122e0bf41f1805925de39ac31b99291e12635c97892092b4e0a6403d9356b19f248448f98cf1cd63c2273fd333324a342c34c91631c9e2494d238b8d34622c1c7a58b4f255a4a446ec89171cfe31f4c0095cb0f3a30b48d796e9026a4d2c5b198612eba0cac6e0902f11b20fec7be8cf9122a581ca6a87bb0c6e4774845993b221650344738c17073667dc7a797fd2f6e4a7495096bf34ae1eec46c879d2f521234ccb930f0a32503c76486571d75695e82a9a5734c6144c2eb8eb91f122a3c22b8b1b153e3ce4998927524e669449478ebf25563214957927930465062d31da6322153df64928e4f30c20cac81788d9235e04d49a598010f3a1a64d188dd9122e4bf442c86671cd664ecc678f7d1d9265ec9f3851328522452c30c915124a46bc09a9a31122e248473598010cce216497e814126965ba43ce95cb0d32393c6ec960729aa1eec31b91dd21163b24cbd930711ce124c9878eb927ca61847c4915125fe3c6c86488d928525024c199a07101a4cecc4251afb0022494b598921122e216497e8e4f3462376473594cb235e2484333891710b24bf43ce8699348e4384991962b0a0637a47c0891530c2535431b85592aee46e28d7d1af24ce4444c8594d51229642e4928e4f235e0d0419f96b3124268c46ec89171d9265ec768990b2b4e4ec497f891524c245449cb54cb9242245c735866710b24bf43ce86990426089cc678f7d27ca3b24cbd86e11da23b34ad38503299560067278925123e0bf41f180592412600448f9017124a0f8c02c8e4f05fa4824a8293670d3268c4d238dd9122e5ba49a5813f122a581ca6a87bb325218dc3bf88e720b223641e2829922164d5c117936d27ca3b54ce98eb9124217547359422a0b3247c4929a3105fa245431b94d507c6016490482c72a0a4d9ca6e9059205e36a4078892124ce47f47ee93171cd63c3c9ff91dd1d923b3483092dcb0034e14c00833f06820a8c14c936d1df6527a73fce4f124a1ed433e8e7f0f6a1a6472789253462245cae59509124a68c46ec89172b9619f43da96e9026a4d2cc5d970d21225aac48a5509ad66248442c950908024d4480a90e3122a499c99191dd2031542648b892110b254246ec97e90f3a1a64b8698bb2aee18042fb901f2f0d39fe48f82fd07c6016490482c72d562452b86d8bb11ae1e7434c891712425e1cce88914af0f21647c097872e194246b7488d7065619f43da86992fd21d743ac88e711da4244885861f0c56698cc4285131cfe4ce4d0388249c9f09c44924de98a0615246f44dd99bb25ba472795d50b5e5acaaeacdd92dd257dcaea949b2ada40ec48a4e4f924237643c687931c9e2494d23891b098255dccd082fd04ca5cbc89259a19c9e2494d23891b09823764abb892125fa247a727c9171bb2393c85285af123606ac2d989210f025754cd094011bb2167c02c85af2dd257dc48d9355348e06ac4678e4f0f1a1e5448a84b7298e4b5488b95dd2d1a5994870994f1bce5a3aa00c91d332621647fd865928022452cd0cdd90b5e246cd2389211c9e1e343ca891f2bba12dc48a50a586020bf48524dd99bb21e5448b88cf124a691cc9489149d1f60a41388ffc9e5b09bcb4554c7abaa12e448d81ab298d5fde0d597f6ab3356641d089251eca46ea6ecc7950f1a37648dd8925122a12cc25b8f82a5734ae4796514b9156452a6ecda47123612e448a52a5a5664a9299ad997266967ae87099eb1bee3762ab2c91508ae1eecab286d31d1e) (q (ReplayFast.packedGroup 6 0x592e48a90232a2a18dcb2559f5922e5b7cc0c979b0fa636ac6d799f510d2699448c821325d624747d880c32aad67d6b29891730325e6c3e99a47123667d49758fb1018643ccaab891d122a18dcd23891b122a408c1099819310e5e6c93e827122ba4984b259514b3eb3b4c48b99f52f36606445598872db21f4cd23891b24fa246429b915b070a5f34d23891b123218ec48a57cdaf9a24741d098cb2e4a4984138915cac972394b5e57a7922a408cb9e97a6af9b246c48c853711563fd43e9927d30fe460c7f88ec9269a21fcbe6964b1cb2496a8add65322b6245cd23891b123214dc0a496df2f36606445587d324fa3fac312861f2f2a483cba58fb1319643cc48a973d2e49456e48c9a47123618ec48a5795922e691c48d89190a6e1474bca8914adbf6064c43833f06820f1cc1492c9123967d6c438265253667d2c74c07731d167d686799f4ae4b246448a863b2e494a6e6d38da92535606648f8265310e433cc0c99f5067e0d0494dc2272535621ed23891b24fa23bc48b90cf310e5b7c48b9a4712365e6c3e988ab319645647325887923e0bf41f199f5310e2454767907d22b23fc448c853722b5621e10f8271219e621ccb78ffca9cf539c6eb579badbe248299cc91b0b5e18d48cb56d9adb24ce410f979aa6732454b6c821f122e5b7cd23891b11de4ce4c20891f2b9624646ec95b11f7a18ec490833721660eb422b948f335a3db441c9742a91f245cd23891b2db2610448f95cb043e4ce4b6f851d291d39867309086adb35b6448c9a471236404cae98915122e14dcad8886924a956c6443888f22b5495648b9a4712365b6448c9013122a18ec29b98d508ae490c2a6855500ee574c03d9841123e4954d23891b122a18ec29b98d50a9a1554ae98ff50b764c14a1f96df2b61495692a8ed3312a517cd0f887926365c9292ada4712365b6448c9013122a18ec48b853731aa115c92185530a9a1554ae99841123e49549f78917348e246cb6c89192026245431d853731aa115c921854d0aaa574c31292f7111621ec44192472dbe2484ca191d4a7df5f0443c96df04e24fbc98d976f1c5e5c92809d255202651b448e5013adb2246448a8457348e246c31d9841123e3fd409a83ff2dbe09c449090133072245cc20891f2dbe248442c86672db22464d23891b0a6e48dab69d5972da5555e49088591f8965d6bba9172aca34ee49dd5255b48e5b6448b8919123614dc4349254ada7319c616985b2f965b4ab6cd6d92ca13dde6d28dab00ee3ddab28d15904e2433cb3d988d2ca20ebc79f5651aca2433cc469975123a0cdc09a9557123e5b7c4908667219e0ffc1389013075e61949a28ff52806691c48d822725b2588cc6389171da63ec49dc89151f8a5174a6a9613111e5d82b6cd159066e04d4aab891f26ce0ebc1ff96df04e2433c49090132db251b4109807b122e625c8bd98c6adb304d41ff83372aae247c13890132dbe24848678ff526ce03541d796d903f26234c329651208a538496c936d2c6e3f8ac63c0d5075e0ffc19b83712c5607e4c6356d992420ffc19b967d1072547448b52559236245448c863b11de12e4b7c9255312a16ecb6c583b922a09c48ae92612346574cb09946d1fc6247434b98fea8071f6c33c9402a91f691c48d89151232115ca47863b066e23bc25c925530763ef4447854d2481529648c97950a6e245ac28c919122a115c31f98511fb21454b6c5237923222aca7098cb2a3a521ca1f87ff101248da846c915211a529276dd7731db5456673f8917122a4564d239a310b5e4aa28acce7f122a4564c9d88cf1dda246cafb96e91f861e2cae4891f04b604dc09c92d92dd201f448f82fd28624e1cd2790e132ae249449188ef11c623a44e487951c8a22844e688772e1e01f49b3891d0d32248c0d5948b119e24543dd80ed2c3a526cc70813726c60ebc96c90652d8a4b5c3728eb91f66175c7c08e6d1ce6475a9b1c0ed122a06acb0e9367123a1a64467972326c651947c0972b25ae21ac96c96c49f873bb448d8e7f122a4564afb95cd3276233c48b8fc304ea1bfc3899539123e42949c38fc30dfe247c3c4877b04ea04dc09c92d92dd201f448b9a4f32625c3ccab9367123a2164a7691c69ddb39fc48a993b119e376448b85af11de18dc77692a92eae489448f807d0f121c4438982fd00b24cdc9768e6b2edd64ee73f89173276573448d85af25522452c9dc9211cfe233c6ec993b122a45643dd953904ea0b8c172825b04e609bc48f96890f7639fc8ac88cf1bb2245c47788e311d21dfc3c8891b2aa640acc6f8db72c7a419482e813722723b3c435810d20de54fcaa58eff123a3fa4b019832ad135a24c868e4eaa731eec73f91592eba376448b953911de238c474877f0f22246caa9963d00fa5ba409b81392c3a505481592d920ba612c832886b2d4a043477298531d9e552c8fd906f123a3bfcb3b8fe91f65614e48d95530272417409b92d900fa39fc8ac81ab2c3a5ba4467891730a6461476a99d332ee64bca329a63123a144c837950108823ae49ce55398f7639fc8ac93332eba233c6ec8917292206ac03e961d2a7254646d298e102720134d16958526ba61ac2d79173209a454422b844d037a457c84385d50a3a505cb78818f1dba02ac9d38dd9122e524403e82db1f394e9ec2593a72d4a590c8fc55199cfe) (ReplayFast.packedGroup 6 0x58bc48f96df04e2545447288eb24fa18dcb5c86671f8a5b0c109915d122e4984bbd4fc5ac5e247c3338ff52dbe43147e297730fa622ac93e9a47122a18dcb5e956d1fd6245c42c98191ff64c1c2ac93eaad7b58bc48f86671fea5e6cb6f90c51f8a245445586370b5e233cb5e955f30524e34b9a8916b0534d2cb17891f0cce60a4bcd96df218a41f43e988ab122a233cc1d96df1cd6245ac1dd83b1da250a496c851d2d9160ee76494d5122d5af6b17891f1fea5b7c8628fc52ee660a448a82712a2a239447587d3115649f431b96b9119e457483d92612d7a41b4c1d514d923a3064b61821328da3ddc8a68cf722ba01ec864988d122e2c1cab6895724c2442ccb3955131963cf47f593292d7a598cc2797212f5a444480c8a8f309a54742a694a324ee5f1c22696192f6e62849b393f9284e3a34c128f4d18fa4bcc58d97f11ba2616c685928d1b9a565c77992a4a18b58bc48f96df218a5ae27e2d6df1f8a39ac48b4fc5922a58bc48f979b04e241f461683072dbe545447288eb0fa622ac93e9a47171a329c63386370b5e5ae49998b4f153e577c95688cf16c63f14ab680e912ae3fac48b8b0728ea3cf499496bd151e61349cf8fdf2f6e6284746982525925e6c48a96df0c6e58bc48f951511ca49f447596bd119e16bc994907d0fa622ac7fa96b90cce21649f594d52a3a140c2ac8ec934165b0c7c096510926469c22686c90e4639d2964c91d18325b0c10992c92c36509c67b951d31966314cb397f11b9a4d9c38f97ad291a613c9798c9324ee4ea4b0c8d0b1e9a5b4a7e2c9152c5e247c138907d2dbe545447288eb24fa18dc8a6891d0f4e3f14b258ebd24c22654843915d091a124caaf93071d9252149c74fc5ac5e247c8a6891d0cce60a413883070fa622acb5c88cf1f8a51d409f96c90a3a03448354fc5ac5e247c8a6891d305241f4b6f979b2a2a23943e988ab24fa3fd448a86370b5e5ae446793293076557c8ee935f08a63b24a148493234e144c391940aada731f493196d2ad93483cba596c8b077199c31b907b297664bcb91987530661b24c1d514d922a58bc48f82712dbe545447288eb0fa649f431b96b9119e5b0c109946d1eee45348ae807b2192245c93094bb325e5af441598751f8a547428e867f1f624d9cad2813f241d58beb1793db2d0558be9ed962ea6bf18dc2d788cf20464d7c7c453dba2b25ae2b17c265253658bc03b90c900b20f8c9ed82fd241254141098f5d22ba0a641ea5505ad7201641f193db04ca0bf490482c7253658bc03b90c92a0a4d9c86089152f365b7c31b85af119e24749548265253658bc03b90c92d724f6ca82936700b20f8c17e9209348e430448a979b2dbe18dc2d788cf044a4d2c96c988d1ea20f54769900d1f26245c83e8ed7269a535443c888920de3b2496e99e11ca65d2cb688ecca5534574930829907aa555c954979f1daa1f4c7879329264a4e34b9183af279e4afc43c9710a64b247448a86371d9a4774226869b341614649928916a653245424693290ba958be132929b00b20f8c9ed82fd241258bc177934b05320a6c1ea98e92191430693e96dea7b74f6c45592a921814f6e9ed8ff52dbe16bc48a96b9119e43cc195927d30361f4c989891d304e41f43339557215e5c8c48b8e6b29aa3b24bd492dd0e621cacc0c940aa7b74304954c9212dbe16bc48a813b2aae4aa448b50c1ad724564b6f96b91242245cae5907d21820fec195825f27b642bc93e80591fea0f8c48a979b0c6e16bc4679a472d86524448e888729aa41bca5e891d2666245c02c86372f524b742498f810baa5bb4c8a955f22ba693488554bda90a3b247f594bd2c75555e12f929b00b20bf419583e3028204fc9a5979f341e615697481e3052e0a52879d6b921e604fc0a083c904be0f8c48a96df0c6e49f4a8a981b0fa623ac47282fd2696016494d9a0f22164984b2996bd23924d9cc2a8294a1e73fd448a96df0c6e16bc93e9515303643cc47588e5036e691c7f5968320fa245c99b97a925ba124c39b90872f4a5472879c25f2d724ccc1f196df24fa606c3e98059253605747d88fc52ca643cc109891d2aae245a879d8812192442a7e2d81b0fa63f14879891d2c96084cb7056dfb48e246a71ac6751c69571e48d886310ce5934498862b1fd5606648e885930315ae6b5c9a4712355ae648a9a470b5e2464b5c907d2b8e5a0ab5cd79b33eb3e5ccfa5243ab864db2bd3c74f28123dca738c9190a1e39c2cfac91920f23c32c1dc9152abe51cc249983ab033110c7fd579bb48e246c93e979b0fa6606448b891533ea246429b863b25ee3fac312813510d2115cbd392430aaa153420096b921e567d6cfa89172dbe6064bcd9a53219e5f3ad29d9f52dbe2474109910aaf9f22ac3e9866710b2442c1138225316a5f3c98459f5aca6245cb6f98192f361f4cd23891b24fa67d448c88690a6e2454811845725ee18ec9218feb080209c4312854d34a6650c87959f5b3ea2454bd990cf343d5ecebd99a471236606448b99f52ca65e6cc4387d324fa3ec41b090f32aae24747bb8915343e592abd9d333026a606448b99f52dbe621cbcd87d32f66691c48d98192f3649f4b2557b3af666064bcd87d32e023a3abd9c91d04260e741d2966304e251b4c5497b3232a659cafc81bf036605d4a3d91e1292545aeac0916b2e71))) (q (ReplayFast.packedGroup 6 0x666c4298d0b22d24004c3b8ec121ce601495093ed22853b7e48a8e211c466024491975d28da24748b18c2d182e4ccc5a79467207a2a7cc1e9909252a4a74ae68b63273e03b465390652d420ebc1d583b32e0e3b7c68598771b623d545479792a62b4c5449195cd119e06ac999955f044a089cb6793fb335641bc8b9804d20b94c5683296a1075e0eac1d9970720de61dcc0292a1262955be49188ef12425d7467c96bb0bf6182c2ff98d5209e246458d8e3728da24748b18c2d182e4ccc5a79467207a2a7cc1e9909252a4a74ae68b63273e2454a6a88cf0c1a26d4730987f18fa03b465388e511d65ae4ab788cf1c52144cb9487e3278155bec19956f2abe3c4c711844d20ca5a8417e980929d22a3c1d783ab07665c1c27196952f26342c76f9040aadf415449189212eba33e4a36891d01da329c85b98332abe3c4c83296a105fa0ebc1d583b32e0e319c685956eaa1f3b4424997752a1d41fe735985e9c6f248cae688cf0bfe18344da86f7122a5d3473093fd27d21efc71b8f3a9c271bdc4678e1331ee4fa43df844d1e75413e477904f060e17ec30585ff31aa248cb5d907f0c1a26d47f1946d2abe089c48e987f2dce460c434891508ae3894b678e55260a50dc7648ed31e3138967128e293019413e47785fb0c1617fcc6a81ab12465aec83f88690c1a413c17e971f1fc62474aaf89153326484cbf584571c4a6032827d04f10d2248c2ff89b52dce523478b949900fa5aec30691831c52389c370867320d224544348923240a56cc13995cd20ba428aa4cd5cd1f72526428d8e572716115c48a4f1792465aecb7388690c1617fc47288eb1e2e436c3308673122a115c7b68fc90f66665480350db8bfe21a43058f17136a248c30691832dce61fc76697611229413e827891ca0ff21a42279176a09f23bcaf88922a0d319cc43492611f92115c48a57619f2e5d82b5dc9232b962464b5d90691229523649087d311562164bb998cb29195aee49195cb11de248c10f807d1d9e5c7407a96bb1fc60c1c82789190c1617fc2fd89b52d7251b46f5891d12421104add832f20fe64bc86d88cf0a3640a4a085069ab965ae483495bb20f2233c2d78dfd1f0623bca2993553406409483f93aea0d301f431d85372b96661c4909069296a6224477946d28a637ec48e897d3406462c76d588992421f4cb5c88ab20a222fc463807d2b96087cc44865d2a3a4c1c41888010ff6402ca188f791f8e247c18d946b05da52fc48e92db28095b7eae980851235398648a848d1cc21752b5cd6b912455e6e31b84930ba95ae6b5c9159122e5e6cb5c89152dbe691c93e90c512420cac989891d2c5e247c999982704e241f467c8ca71fea18dc2d788cf269a535443c94bb24c652ecbcd96df0b5e49f4d2389150c6e4d3443c96b9218a24841959313123a58bc48f982729aa4714811907d1fea233cab680e925ee4254653979b2d722454b6f9a4724fa4314490832b262658bc633891f2666609c5c68b4f153e577c9568b071e7a6134bdb9805123a458c6168c1716c618dc547939f1fbe509cb1997f92b2e33e493f8f4f253a5afcbf88dcd2ada3fac0db80e90b5e233ca5d938d238a408c1ef97e70a3237d463e85d7332e3ec42ad85590a9a321475697e5343e3d8c76187a7205a3b34a0d97dca12b3b2476897a90926687cb9490870cc2425474f8ea52101498e931926122ba08949a594071d060cac76899e12e96687a741cec91da64b649b69554a4c7247448a94d5123e47142d786372046233c9949263290a14f424997290baa421c74199d8a4c7233c2d789150c6e4ca49c6891d29aa247c8e28c2d171a2d8c54f95df24fe305c7a79163253a408c6338b4f255a4bdc54799d92e526024766983d2fce1464226984d18fa175ca7497b71d5a2c1ca5184e3300a4a84a1392631b9a58ccacb8c851ec5676648f8661212a3a7c3d390809ec7245497b8b8d27da4254ae3953530123b347b199d922d6201c6858e02a9775e6cb6f85af24fa691c48a8637269a221cb5c90c512420cac989891d2c5e247c999982729aa30b45c68b63153e577c93f8c171e9e458c94e827120fa5d741ef8cf9194e3fd46338b4f255a3474a5d962f123e5ae4c13907d07be0cac4678225269652e4836906b1d92147476892d9311a5d2aa5dd15d221652ecb17891f2f365ae448a96df24fa4314490832b262624743309367304e5354138907d07be18dc2d788cf22ba4984994972920da453483d54bba4c20c7418b965307365c1c5838a8f33ee3cf4bdb939f300a5afcb4e94272fe258cc6e697f92b2e54d4a5d956d01e2255c7f59a0b2fce14646fa906d2446624c8a68c7d0a9a3dec1a78c85165a5e7c0fc942b06e2544cbe881052b022c6c779912ab417245431b8feb119e16bc994891d29aa47149a690231d92682cb948493234e113471486730dc2175484392291d4e1c8c7578fcd1d02571c2a98ee2a9775e6c46796df0b5e245431b927d24c24ca4d23934d110e5354b5c907b297641b4837911930ea1b24d055729922a18dc7649a0b28521134b94514db48e2454b6f863724fa55b47f581b704e25ae499985191bea41b47d8967b2fca6232862d6df24fa691c5c68ca72c5e319c48f89152f3618dc2d796b926662d3c54f95df255a233c5b188ab0fa6545447588e5218a30b4138914d122a) (q (ReplayFast.packedGroup 6 0x12d49fe55e386020164af158e7b1ce4214a4894e52c25391e3df867d1c4611342218e471f925f74431941aac3b4d9c38d95eaa153246ca408b4f25164ab28bbc44f22ed391e72387b121514ece31f93b32c39377e137825b04ea09c4491891f26da377c1708dc72d6a24547da95c929622484a8a988d20c65d2c085931325c95456ac589169e032a3cc3754b3960e52caac1c91b0c42560a943d2871e01377e1388ddf122a562c48b4ddfadd2377ca8a92e51246247448a807b2dbe0b846e38917230609bc78c90d5311a3b4c83183af1fee41e476452e59246305c48e807d12362a7c5c6807b25ca0b846e38919163640f48339333221660f47a78b4f32125edca668917160e601c9668921073e0e6cd158c2d22c65afc12d826f31f2247c633988d16c66014831939f075e0eccd1d8d0b151e509c9bd96332fe2398c80d93311e9a4484bfe5a2b92460b846e395cb3456623aa8ac923122e377c170951500fa246c48a863732da246429b851b00f66074b7482e110d667ec13790d526da4ebc6ee92e29bbf377c6fc936cb2db01ecb748dc726ca4b34490551580f6418c6ee8f189eeb04fc7ba4fffa4c21e1c17656b592365304afb506792324ccc833503d92324ccc5a7903ca50f4a1cb5c96b4aecf5ae4bb34e0bad72382ac24d6b93091413e82789249c27384c49259f5b3ea2492b68d6d1124961a6c348924adef5bdc492552daa5a2492784d6b91e1139feb5c8e7ea8335ae4a0c5339a67224928a5d14b12496596b5c9964b03b233c4925923b2462492c1fd6b9307d3cee79d8924a28f451c4925037a06e2492a3ed6b928f9669eb5c99a6ad5f5abc4925871b0e224927fbcff712494846b5c9210a74b4e9449252c5ad724b12cf1d9e312495c3eb878924b3fb67f449259b1b3622492c92d6b932494dc69b88924a047408c4924f919f222492bf1d6b92fc55b56b6a89249edf3dbc49250b5a16a24928e2d1c512496356c6a8924b15f62bc492587fb0fe2492b98d73112495dcebb98924aea35d444925709ae122492b58d6b92d61589eb138924ac6358c44925679acf22492a43d4871249569eb5c95a6aa3b5474492543ba8762492a6ed6b929b952d6a5a8924a92352444925479a8f22492a58d4b112495256a4a8924a7d34fa449252f7a5ee2492971d2e312493e8e7d18924a2e345c44924fb99f722492817d6b9205d41b68368924a12f425c4925079a0f224927f0cfe112493f967f28924a4775ae491d50ab8e1a2492a72c7e112495ace45189249eb31c144924f6b8e1e2492b2ec5bb124960c64e289249c1b1c0c492523d8fa624929c2c8e5124962864758924ae4f26d449255878fc62492bb3d8492f162d3c5838f4b255a2494bb38c19185a084c1809a47171a561c705892119ee5c9c73f8f7705d60bcc54f807b1e7a4324ad3990931424e1491e910b07b238341ce97fd1c1a319c5838a9f1e7a2d3c4929a47171a64941578317314a0a646858c7d2e0e2d8c64890b9273e5df4b4e9830ae4f245cac589149c17382c492558784e22492c24c92504e22c1c48b9849163624649998b4f207a249473f8f77194e084c1809a47171a0bac1798a9f00f660f4c0390c92b0e6424c509385247a5edc63389252e4e342c1578921217233dc6168925348e2e3463e98a505322d8c648939f2efa68ec6e69477255e4f2cacb96db334e3c04a3796b4b09361244929a4712365974109830104e23dac7ac923d122a236431d84570a3640ec43493f92852456417582f32d66574c930892129ca395472190ab3039612649282130602691c48d833f06824db47f19159122a612431d84571ffe245aaf9c91908ae246429b95f29fe315342be504f9246413c7f8951532da245425c95cf123a0c043dd90b12b9a246429b863b10d2115cadd8e652df24234ab086732e8e3a443be8e4929e2477c74a90f4a163245482796b9231a499c7f89515216242142d7996d22b2246429b9a3320f2247474c8dfcb2db3fc4a8a90b100fa413cb5c85af32da5664af8891d30fe16bc7f89515216201f48278fe3060e64bcae6891510d2247429b8f970c7643b4a6a84572c265d847b6861b23023e042aa85531fa964beaf8891d209e5ae448a907929aa37f2accc91901da5734467918d210a566483292670fc224741d7992f1fc60c1c48a863729aa584c764906f28524c1496e8f810ff2204c399872927aa3feaa8ad04f2a2a24827f8d04f1fe254544904ff1922a084c48e987f29aa3fc482796b9231a1f8c3f09613290206ac1128213044e2474a6a8dfd296a66f4a87504fad7206ac4da88ef0c1a17ec2ff860b1246413c48c933301da6354ae696bb10d6233c71b8e6b30be51b4be989149c6f248483282250426089c48e93fb30fe2454a6a8e37123203b492c4e379c6e089c76992d91e32555271bcec92852543c4069790ad77248c47785fb0c1617fcc6a946d123a26d4b5c891529aa41fcb5d892311de17ec30585ff31aa413c48c8b1b1c6e51b448e9163185a305c9998b4f28ce40f454f983d32124a5494e95cd16c64e7c48a94d5119e18344da8e6118fa03b465388e511d65ae44908cf92eba55bc4ca920b18ce4c5448a920b18ce1ecc491946d123a458c6168c1726662d3ca33903d153e60f4c849295253a57345b1939f18fa03b465386e708863b7caaf93f5273a) (ReplayFast.packedGroup 6 0x458c7ba8e7f194e691c5c6933334622d3c13899252d06342c616941322ba557c1128227258a5ae44908b632172216473590c91d924c6432c93ff277250347bb8e7f04e2504c8ae82272666089496289212abe59a47ba9a312d7239ac8648ec90cb24ee442c931927fe19e485c8b6326965a0c61699251a16305c8b18ca7348e2e345a78dab334e40341a095a7123e319ca89902f21c24b3c46c96d718fa6474a19903d33ee50f4bdb92c3307d50369b6987305de247c6338a9f25b64b3c85b95df281a31f4956927f33ee3d3cc1e97b7253a60fe9cf92a12d3a60fa864d6691cfe09c4a09915d044e0894962892110b24d2cd188ed125b24324c4695a7334e40bc870891f0cce58ac7d8920f33c22452a09c2711eea68c4a09902f06820cac49091dd22224b64768985ca22359a41389333282640bc195892110b242e467b833f06824db49338a9f122a4984c928d0b1cfe5a0c7bb8ca7348e2e34d188fe331ca4b6c48f8c672222199cc0c8ffb216e3bfc9438c7d0cfa0ac47b996591e1e4324c468ecd23f6123c8a898b71f92136c26e8e5b10ce218ccb95287a2c630b460b8b4f2bbe4ab47998f4f253a5df46e692af307a6424bdb98052796565cb6d946f250d4776b3482712666504c817832b1242216485c8cf7067e0d049b6926722c639fcb418c2d1eee305cd238b8d169e2a7caef92ad1e663d3c94e891524c264946858ca70d2e19648ee93ff307a6424bdb9321348e2e349998b4f153e577c95689152cd21a5c73f968324c25f1458d983d32125edc8ee8271282640bc195892121720cfc1a0936d24ce458c6168f77182e3ccc7a7929d324a342c653822725b25ae4a6e965916c6247c63382b12d2e31f49508a8f2f0260fa990cfe331ca4b6c48f8c67281a4c8496790b7300a5b345478c7d25424f2cc378dcd2b2e5a749579427239e5062a09d2611cfe5a0cc9282711eee59a48b18f75194e691c5c69a3111b2100415682af28265d741ed95772ffa3b54bcf97532b4d504e9998299282668c448a84010c6e32441578c7d055a2364b3491631cfe5a0c6168f77182e691c5c68b4f153e577c9568f331e9e4a7418b831d24c2649468582711eea329c7058da51b4e36a407893e100f6089c94d97451fba319c96d977d2ffa0cacbf196b134ca3ebc7cd95a5153e577c48a8c1722c61134bc29113307a6844755983eab4b611c735851919f2175c6e6983d32125edcc0293cb2b2e5b6c95995a52a1a41c4029818d01424912ad2d46f250d382e999829919220abc63e840116c62364b3491631cfe5a0c6168f77182e691c5c68b4f153e577c9568f331e9e4a7448a9261324a342c1388f75194e68c470582a704e204fcbcf814126965694b348e7f2d064984d1888d908025ba476a82af324a3ddc8b18f75194e691c5c695571e11382e705892119ee42e454795770d2e5f143ea91dd16365c8cbc09695284e54dcb5f9a51251e3734acb92af2db651bc943575380ee59627d7c6791f5e5d4c7e457fdacd2458c73f9683185a3ddc60b9a47171a4ccc5a78a9f2bbe4ab47998f4f253a0abc63e8299192209c494d8c672efa10045b188d9122a4984c928d0b1eea329cd1889212aee42e434b97c50faa2a3c58d97232f025a54c1f5577aaee3c22a09c91f05fa0164a094f9b922a18dc99484b11f35555e8b18e7f2d0630b460b9a47171a4ccc5a78a9f2bbe4ab47998f4f253a0abc63e82991922555c633977d078a4d2c1fb8317063a64946858ca722160e6c1a78b072e0e5ff468d8f3d151e3aacafe983e9e13245431b8b63185a305c9998b4f153e577c9568f331e9e4a74685892119ee42e47358ec9308e2a3c2498457089a502458d96952f025afc95094273006373494796eba55e5baaa85d50b28f93ddeb348e7f3462084c1808f7704e24574175807b219240bc784998b309204fc15395a5045e442ab34cf751cfe329cd238b8d266668c45a7891d1832084c18096691eee245454f95df04e24574175926100f6574c864902f1e122364cc58c2d2ece5ba409a979f16c63b5431b9329324a0abc14c82a732ca659c6858c7d1922441463389212172245c73598472e52115c6d98b1b253a60f4c8c977d273e5edc583983f300e68ea7bacf75122948eed228d0ab43f4e7cd1d4f75b4623dd4a6a8916a2d732148b54f75a66668c425a84531d9e39fc6539a47171a2d3c48e8c1904263ddc8648f09331630b4bb396e9027e04d44af979f1eea687c5b1923b22ba18dc9fe94e911b22a7c9089965054e0a64cb38e5518fa577c6858c67220a3244956892119ee42e475b854527f2448cc8e8e431cf640fa75bcb1b323260f4bdb92c32efa37349578d0b026a2d8c73f8ca7348e2e3454797811d6e43a4acb96db28de4a1ac01da513006509c63495cb18595baeb75947cb34f36ac13283e3027e569ab33d46f28f9539ea7392309e77563c3df8f3a9d0b3a14b338924b45b01d46d69a2c9d0b06aca408e84a50f4a1ccd39288a8fb4a1ca3e92b6aa0f1e74a835037b03a40daafed3332bf95e9e3a697a6ac0358044925709ae1242b4492591f87c6647c492510fa21e2462b0ec2692c39560ea409582acf709bcb3d5867a902619a6e7cdcf20b5424ea729092ab135204ac4516fa2de55a2ab1d5632ad153eea4094fab14b562c48b56b984e25ae4c52508588a6))))) (q (q (q (ReplayFast.packedGroup 6 0x52d467c89230c6e62946538fb5303a494448d891f124648ecae5958aa477246c48e891f238a52d431b8fb5303a48ec70d84b12f365ea4c64849328524b74c5094091d7248a448e891b123e4714c508eb91242248c191981d088667d440e8821102e0ebc82490512abe1ccc39698c5239948a676686730cc2202440b92290e524142928cd0b20de562c811987f24a2691cbc55251ab963b24b098b4f185a5e6cbd49429255a4a7475c943d32124e7cbdb925108865bb43df8e470cfa3abcb5556eda9a234743fe96eca477247448f987f1d914efe58394d8a06f3ed4c0e87bf33a2126433b9036addb113468d8d1d2fc2211440290010da9494667c891f314a329c5c690551e765342bbfcc2d182e509c63e8cf9123a458ca6a98a1270a62946538fb5303a5afc950977f1b9a565c92897832c6631a4a5a987f1d925e6c96e8eb92dd94f9648d89151c3a67d448d98a505fa096c48a8637303a3ed495c8e4d282601646e482ef286e24841f893e5151e24748b18c2d16c62a7caef927f171a305c7a7929d169e45b4bdb8519332e4ef49c293bf2f022c6c22b935ea77f305c61696bf0a7a33e448e9163314a329cc0190b5277e415427b923b2a154f9648e94d531424e1412d82fd1f6a6074cd8987109320a7475c900f052a563cb76936727ca1c943978757349239a4d2399fca57362946fd57edac62245a947d28f1c425fb2a88d5111d8d6296c528914af635ec495c942d18cd45be8b79a591dfa576495d919928f9634663e95d72efa6094bc490eea94b41e4d1b5133a84e43ba744d3e131f15c6ea16978321ad3e567ca971b1d1244ca7a6d77d2a6e3a26ae58c68af3b06cc09280a72f39629e82d92aab14b248c8ac98a4a27f030c197913ea06340c47ca91332ff149aebfc92aa9e5f691c7974e4db48e393283fda4720fd59b6d23966cb0e3691cc3851b3b48e46ca9afda4726be2492c73da4731cd592ed23964b12493dfed238f7ea09f691c827587fb48e61facd1da47334542c6d2390b1124968c6d239a30ab0f691cac34e13b48e384aae3da472b8e2492be7da472f9e2492cfada4733e95b46d2396d0b073691cc1c8924b0d3691cc3456f7b48e5bdaa96da472a5946fed2391beae13691cb844debb48e37aa99cda4726715686d2395a0a297691c8a559ebb48e67ac492581db48e6072c91da4732455486d239520ae2b691cb8a54d1b48e5342b00da472c013ceed238f3aa28f691c8a359efb48e67ba928da4724a14586d239160a1df691c8775037b48e40dab57da472d5d66eed2399baaeaf691cbab5377b48e4ddc4925755b48e5d529e6da4727993fded238ff69de3691c7788924aef3691cbbc5857b48e615a6feda471bf95276d23949ca74b691c9d255adb48e56b2d24da47349168f6d239a3cb3c7691ccf1570fb48e5c3acd8da4733614dc6d239370a047691c8114f91b48e3e42849da4721255b56d2396d4a0a3691c8284f6fb48e3dba85ada4721696366d2398d912494716d2391c4b1ab691cc6a58afb48e62bac3cda4730f15cc6d239730aee7691cbb95751b48e5d42b13da472c4d58c6d239630acf3691cb3c559db48e5672a43da47290d5476d23951ca877691ca1d54dbb48e536aa5ada4729695246d239490a8f3691ca3c5495b48e5252a27da47289d4fa6d2393e8a31b691c8c652f7b48e4bdaca0da4732814b8ed2392e29f47691c7d15171b48e45c27dcda471f7141b6d23906ca0df691c8378924a12f691c84b5079b48e41e27f0da471fc13f96d238fe4a157691c85554e5b48e5392d1bda47346d5aced2396b29eb3691c7ac4f6bb48e3daa7dada471f695976d23965cab1f691cac75831b48e60c2706da471c1957b6d2395eca47b691c91e55a3b48e568a8e0da47238146eed2391baa70b691c9c258a1b48e6282b93da472e4d59c677a97cbaf964accb38947cb4532a7cd14577f985a247460b9163284e6942988d75934b2435e77990d7262251f28ccd19928dd599e63e891d22c630b460b94272cce644cbbf516bab2e58cc8b59368a25f305c897926b314e31a4ae598ecaff35fe4744891eaeff565c9b4516dabbe4ab4b719908b43f2c1ca6c891725a6687c999916d12325a748c4977eb43f2d3cd0f5a47b48e248a9bdcb63169e4dec7a64f77a8262d3c8e18a9f300d691ed238f771231691ed23891b0a363ddc43494a5122952cea5989169e9b2a7c48a8f4d31a24cc28b2d18922ca2462797d04f1f6a4634a488f2f096268da726ce4d28d937be4348b1b1bdd4da667c89211de64da4a7e947ca2ef21a48bb566db03a3ed4ce88f3aae2f2d8cb8b58718c6e61c2b9dcc7d2e764f2ac55c7390e3a4b72bf6cc7d20b63742a38d33328e25fb4c55504ba09659b471f51b38e361cd48d9591398fa63b475f8c8532254aae67b95972556342c4908cf721724abab75cc7d185a3a34874904b2dd55e2ea40891b26663e5cbc5987f228e5f547865413a6662464a40891b122a245c29b903a9b9f51cc8245a51b4a2373ab33cc2d2e365e246e75535aa6a599ab41cc69123e415c71f54fba66653ec48c5a1f960e245ca6c92d3343d649648f826333a568c61b199e29cff456448c4f75af02509ac2cc8d730b13dde7bb8916af3b05d4bce550b985a305c95090e92dd73734b7552afa55e542ab34ca8f29453dde7bb8c172cd2) (ReplayFast.packedGroup 6 0x248c92892b934122474a7d98a1270a61c475c981d33621efc33e881d0db95d3e928891b00b2629412d82fd1c3618dc7da981d22a60bcc73092612e9e674414e9619241257ac80796b6ae9f2d8c48d892324a24ae4a098b4f29f6629412d82fd153e0bcc93086371f6a60748a98e61185a2e348b697b73412305cb5f891d22c62a3c945927f25264ac482b8e1b18d26014951938530e2329c63e905b2b2e3bd4ac5974f16365e049bd942731da45bcb3356b79d9a43849b396d0a2df42e48b75a0992464944c52825b0426538cc409a092d6e562a70dd8a524a2248c12d8e1b0426538cc409a092d6e562a70dce1b12363ed448e94d520fd386e70d8b63151e4a2c93f8b8d12363ed44919251206e4ae4a098b4f0c6e629454f916d2f6e4a4c9588c2d29f662849c29871194e60744908cf9277e570c9cf98a9123a305c95094d51d725afc6e68b071fbe599c9bd8b1b0a3645dc434845720f2665c71292051d92557c76998e4b1532484ae198a89c37246c49192511f6a6294c0e8e1d1c36385c76a95a1124262a4c3f891cb15362a4061960ea06f246cc529251124618dc24c92b90f7e40dca7d92511236248c70a8e191da65de4490924327c940de7e390370cee1134b0c93ad1f161b6a7e3c7bf2b1e12647da981d33a218dcb0991311cc24f4aa7dd2511236248cc5294912ba653ec10f8fc6a9f7607448d8fb524a2524425a84b129f66504d0f8b63151e4a2c93f8b8d182e3d3c48e8b4f255a0164ae998a505fa248c6538c2d22c64a746ea975130f6246458d956d287a613482b825b228a5edcbc096bf3006509c95194891236524425884b51bf9522663492092c660a74bfc942d2f063bd49b490d7291233da6ead81d12363ed49289491096a12c4ca09a1f1bfa3752ca0c3f1326265044904dd5a4a2096c02c82fd2412246ca4895d324a253ec02c98a505fa06dc04d8dd518d250846168b63151e4a2c93f8b8d182e3d3c48e9163253a61c45a78ca705de48c47008a9f1d9645b485d97b7124233dc58398052e2e3f7cb4194271b9a5e6ad0fda1f171a4a2ca7d8b4f255a246c49192512b3a6134bdb8b63273e47c402c9491096212d4ae982fd1f6a60740db989f2fde52aca10966f22965d5cca08275326246fc91892092e1208c46ea972d18323b2cb4e94cd2a5a65a2d0fcb8d151e4a2ca7d8b4f255a246c49192512b3a6134bdb91f12922629425884b5194e3ed4c0e8b632ea261ec48c8b1b2ada14f4d0f99bf2bae248467b914b2b5a31a463e905725725df4746937b1b9a416cab4971aacdf2484b0783f106460e84061966f1baa578acb4cc2d00b2629417e8ca71f6a60748a59757328231a413a99311d1a0bbccb4923124125a0c67b82312ad6373460c94272f3758ccbfc959721ae0a74bc1559d960e5362c38d25112363ed4c38905718fa2d8c547928b24fe2e3449192b928262d3c31b98a5153e45b4bdb929325625674634977d194e5e6cb4f8cf71b9a2484616981d0bae562c28d8b1b2f023a349e5959721ae5e0c9bd9562af37494448d8fb530e2415c63e8b63151e4a2c93f8b8d12464ae4a098b4f0c6e629454f916d2f6e4a4c958959d18d25df4616981d0bae5e6c653891d182e53548b196bf1de2247448d892324a23ed495c981d0c6e175424685d72f36144c4108519103a3e046e74ef19a163bc428d90ef16363dd2acec91b1f6a607431b85d72f36567448e94d51f731464c3f8ec8ab3b246c49198a5042649447da82fd04b6607494d915331020bcc930958b26ca2484a27964b0e365472928d58b123e494448d86371f6a6074ac18e61123656747dc91230b9245dc48d8923123e4944ac1959d2c623ed4c0e8fb9092656848c1891d0c6e6294767946d00ee4d941098537292a67ecc809897290d448e48d8fb5303a448ac60c301042651b46ef98c12345567658d8b8d151e4a2c9998b4f255a50f4c2697b71236247c49195cb258649447da8c67314a329c5b1959d171a2a3c9459333169e4ab4a1e984d2f6e246c48f89232b964b0c9288c2d18ce62946538b63075e3c7c109946d327a3cfc03b807b32025e049bd8cf701d252848858e8d2ac65e24818822f0452412cacb8c19188237349884f1f9236247c9288fb5123a535483f559d9a1642e483f959d1d9e535448e8c1928da01dcbc0936519ee5baaac1cfb5096a41fa928d2510a3233e448d98a5194e247c49195832ba651b448e916316c64a2c93f8b8d182e3d3c49092511e3e30b494e8c6728262d3c95693f1163650f4c2697b7300a412c6e686371f6a3e8c87453f1923a246c48f91c50c6e3ed4c0e85150b9e175cccb84cb2e9f115c81188691c823ae4ba74f1fb14a51b448e853d1c32385431b8fb5303a087cae5831b12323c7c9f88ef12a0e145436683232669560e48d891f1246560cae5958aab07246c928853d287a4a2cac18b4f255a2e34961928b1236494429e9583169e4ab431b8fb5233a3b4c67c8921124662946538b8d303a6134bdb958b216a1464bf3997109ee1534ccb92a12f8e37348748fcf163543a65838c67300a305c63e8c2d123e62946538b8d16c6687c969942721d245aa928c9211236248cc5292511d9e535448e946d00ee4d94ac552519242248cc52925128da01dc03d93652b1549465b1928b24fe2e3460b8f4f123a458c48d891f238a)) (q (ReplayFast.packedGroup 6 0x36946d498692cd658f449054e9ab4624828e8ce1b303a47448e052dba5b62452ab2d251044e36946d498692c4a5594af8891d22c630b45b18a9f2bbe49fc60b9481169e4ab4a74928327c25e14cfb9295253a59ac48b8cf92f1e369cc728c67194e42c45c797b7300a60f49cf969d2f86668a941c91525b7562c48b5565922a4564ac589169ce339c4ab256259b52089c6d38915123e63948ac958b122d53a61138da91b4e494448a8e211c4653a46d28da930d2386cc0e962524a24b6c9418da5122a245c82e958aac4b513c49054e9923e63946ec87bb089a53a4b128f84a50749449418da51b5261a411380f71d9e01f470d981d289e248448b906510d6529408697b925c2305abdccb8f24a252045a78a9f2bbe4ab494180f7044e36946d49869303a386ca27892120ca5ee4c1e984d2f6e47c4a668e0f2eba33e46858da700fa51a45b1962d22b22c1c65398e52d42601c6339071238667baa52c915303a2464a5293aea5b7089c6d48da7314a639448f92512162245ab35ce1b303a513a9cec91d03563b440269473273960de48e95a30cce60daa60c22525b25304cd2539d923a3e049ce966b25b63cc2a30c1ab29020d841ad815cb0d35ba47da96b49b5736ac6d781372d69386e9288e1b30d2247ac70c9232eba03b403e8b8f31c258b481597b720ba0714685907129a13d7eac589149c37248c9289869122e2454ac58e1b24a2525c490807d04ea3d7c0d5999328c24a6ca6b93fb122a4ecc17e82ef00b24984aaf981d24963ed4a7399310bf618343058e611fe564c67da981d247a64c2a73d25100fa06aca4094e69fe7247448a94d51f6a2164c0e8ff323964eecb2884fd21121964c234e1ba2b2245cac589149fff49847ff8ddf05e5451ebe19782a4a3494448b4f979f6a6074a278f97228d3c163a88f04a4a3494448a513fa27e2482a6bcda91b5e0894a6b525192363ed45c6981d16c618dc4918a8f251649fc9288e1b2f02648c29b93790a3641e4ccb92b928262a7c811958b1fee115c8bb8869169e45b472093f9292a370cbdb92930b02561c95890972bce688cb8594a2af03494449192b9171a40f45478b1b287a6134bdb891926662d3c70d891b314a494417e89231f6a2d8c961978133a231f482b825b1e9a61c493094372ba65244c39915d1da6557c10997e7123a5dfca6a907eb0e3246c491891926662d3c5478b1b287a2e3481e92c316c6494470d978133a2415cc2697b718fa3d34616982530e26294653951d0b92592c4908cf91b9a6204769997126f6599ac40d2511c3624645c6903d151e2c6ca1e984d2f6e246c4918b632f024cccce88b4f2586415c63e8f4d30e254742e4964b09265f9cd119491096a37f2d11c921314a096c94d9a23314a084cc409364ac97246cc0e923d2fce592c835551d9236248c48c9333169e2a3c58d943d171a40f49618b6324a2386cbc099d120ae6134bdb8c7d1e9a3ed4c0e97e72a3a494470d891926662e3481e8a8f163650f4c2697b716c6246c491978133a22d3c961905718fa3d34c0e86371f6a173c28c97e7281246cc39a871b0e6e63d4a2792dd2626688aa04c91b0c6e60747da94090b9e14647cd900f24a2386c48c9333171a40f45478b1b287a6134bdb8b631236248cbc099d1169e4b0c82b8c7d1e9a30b468598a5194e4decbc48f95185a2a3c5c68b6312322c6c48d892324a2386cbc0933330e2674481e943d309a5edc5a792c320ae31f47a6981d0c6e3ed42e797e7050a4decbc48b0705020b041629435058e502454f82fd1d7e44bc10983a121765cb448d8923042653ac9f094d51f723b449b2572dae5a3e4c9e280c5155e5b34c0496451f023c3cba091f4a177016485d8dc51f253e567ca928f285a5e0cb38500fb03a246c31b8fb50b9e248c48c9333169e2a3c58d943d171a40f49618b6324a2386cbc099d120ae6134bdb8c7d1e9a629412d805905fa329c807891b0c6e60747da940924a262944918e1b12324cccce8825b185a2e3481e8a8f163650f4c2697b716c65e04c128b4f2586016468582fd194e574c03b807b1cc251348d197c720aa3b3422996d120fe248467c91852626542c60b9802a01f403c928891b1246096c02c82fd31923934c8198791241632628c92511236248c48c933333a2096c5478b8d16c62c6cbc08b4f287a40f4961984d2f6e0bf47da891d29aa61fc7dc907f2c2663246e4977ea01f31a48078e8d314d5476490951d0e36513aa8ec9212c965472d11da232efd3e6e7da981d0cf219cc7cd91311d99592eac1964aafcf30b4c128d0b314a329c6348e8d20b65f9cb4f891d182e458c89957e7b14a329c95559d180b20bf431b8fb5303a674424c97e70f7e096c7e395d31cc24ff4b0c84532cda3b347f08e3527a20b1cb684fc79f6a19f4c5282ef053a3f1c855909329ca3724726922f213e24727e3c7bf1f6a5f9c24c981d33a23f1c7cd9131241257ac80796b6ada3482480790e12da1386e70d891b29f662849c2987124a22d8c547928b24fe248c5c690572572504c54f8b4f22da5edc9499a09123a3ae4ba7955f33624a8c22b86371f6a607428d917710d2665c7129204a54731a4c02905b185a305cb5f891d22c64ac495198a5194e565c77a9413171a2d8c48c8b1b2f02509cb19978326d25d54d1c937b31d966c6ba7955f1236) (q (ReplayFast.packedGroup 6 0x4d9cb87554184ba076caa056b5a4a2246c09790cf2d694946491925100fa4564b748fb529363d7c48b5159922a49448ac8c7d0f7e45c4490807d03564ecc742915918fa2454928807d27663e8c9949171124212649f493ad289a3764af89453123a113428d8f890cfa2464aaf95b301da49729f4d15918fa2454928807d27664fa424c8e1b303a3dcc33e87569d0b247c17e8e8530414ca6928915926523764af8891d18fa24544be9171124209cc12d807d276609bcc348fa30a3a6694113891f26aa419443594a50cfa384a994d15918fa24543df925122b209cc12d8c7d122a01f49d9826f30d24fa448f8499303a4ca4a268f3aa2e345c4137827330d24b328b8d17122b231f4928807d320a089c7f18dd9272639fac82d17122b231f4928807d320a5ba47da8dab293624649c98dd91fc60bbc96c8f03345964168b8925100fa24548ac8c7d320a12649d98e1b303a4fa4bab93d11c366074a2753d1923e01649e8925100fa372448a93b31c363764b42860d29ae4f741c58db6a7a34ca4a268ecd27a21d9cb13923d238145c6180891d05fa247c33395a322b231f470d91710e96494448a807d2766245c42c98af2abe50ec79398ff1fca4fa2c57c301123a62bc48b88591c360bf4183973100b6247c333915918fa45c43ad977324a2245403e81ab27665204ab2956d01da2464a1f92352f4e5ba4a3099c32b815e9e3a4875b123a245424c8fa32f4e15b49d68f36aacb0bf448f95652cd53cde79b9218b15f456463e8e1b22e21d2417e891f0eb60c0418389150932494403e93b3122e247448f86672b46386cbb99731303a2164c57989d306e3b34a398e4b2899456648b91592c4a494448a92db08ae24640769079292e37ac9289079122a4b6c22b891901da36941129064a0f3494448a92db08ae2464076956522b201f4490907929ae59ac48f5079a4a2245496d8457123203b4ab2892120f2494448a807d03564ecc96d8457123203b4ab2981d1c362484bab96251b6e183473085fb0c164564af8891d132a0bf4cc98f131fe541e6b35891ea5b749448ac95f1123a4b6cb12891500fa4ecc70d981d20f224640769565236e0bf4a6b920b1e2636dc87c935f2c4a494483c891901da456403e91b729ae36dc8279496a6bf2484bab938526bd46de9289079123203b4b12891f1bd646dc9289079123203b46d2822520c937ae8278db6a36f247c9289079123203b4ab291592be2247448a807d2766607449098af10b2568c33391b71bd541e68ac8da52c4a494403e90792ada14dcab28db729ae089448f91d120ca53a283cc51b20f137aeab2891f24a24564af8891d1b4a589448a807d2766386c6f588592b463c64c1c91d1273a4b6283cd25122b257c448e8da525b6245403e93b3303a41e4434958b27f203b42bf85832aca665cb6796472abe3e4483b504d923a458c48f8c67216e54828acc91522b2562c48b4da5a5b6494448a807d276660744358da5209a37648ac89171232614422b8e70a09b2454826926122ea247c6d2981d24a201f49d9984d0bae589470d944f12423f6448f807d01da0eac6d699a5021240ac82789169fb3562c48b504da2ea247c6d2981d24a2245403e93b3309a175cccb8fa32be2247443592db2c4a52045a78a9f2bbe4ab470d8b63209a245443583af1232115c7ec8916a09b513c4908cf9209a4fdcc198e9321d641bc73d926733ee114c8bc83ab1b5a49fc11294c1021261aa93fc91d22c630b45b18a9f2bbe49fc60b9295253a329c928807d122a52045a796a1122e2c1ca6a8f3d273e6382826cda522ea247cc0e8e1b289e248448a925100fa4eccc2685cf09264134af8891d10d65894aaf8f130d3651cc1839a371da63a4c4118f190cfe68b48c28ec7243a245c9b3958b088603b4cb58ffaa2eb60746d29251122a01f40d593b3309a173c82695f1123a21ac96d96251c36016417e94d7241645d49c48f131b6e3b1c9fb986712425d5c9bb860b33f5613692895f1123a36944359625122a01f49d98e1b303a146c48c80ed0a26613417e94d704b6482c9c88f131b6e446487c8e6108a6183425894dab09b4b6c92895f1123a458c6168b63153e577c93f8c1729022d3c956851b163660f4c269295253a24641d785190a264e7c68583ab076614746538da52c4a245403e8e1b303a247c633944f30fe248467c975d2c9e113422990b71d925df47688dcd230a530454796a12d2a5c1cc0291612d9a5e4c7aa9520ac9f369428d8919075e607470d891f289e33e449092db24a257c448e9163185a2d8c54f95df24fe305ca408b4f255a60f4c269295253a1464289939f1a160eac28e8ca710d6589448a807d2766593cc0e8e1b123e513c67c891d22c630b45b18a9f2bbe49fc60b9295253a1464289891524a2123424c84930b923e04b238fb928e62de436b904930ee132c40988052e0a46ec68e860b171e5342b27c5d51b5a4614a6099a52d424984b278f9b0cfa63826d6d4812eba01f40d58dad02720134139986b22e661b497359a5a30a53048ae93551e3237accd289209b4b2454b748fb52aca554cab6903aa5b7494496d80ed122a55b481d52dba4a250c448f821f122a01f49d99565294a4744ad1906512415596b748fb52bed52961da8919075a146c4358915122e52942288fd8ac4b5894ab292db24a2) (ReplayFast.packedGroup 6 0x2452b95d72b260e245ca2885131d9a69148ae829d2bd64d9cb6859e3922e49448ac8c7d33c6388481d9453123e248448a8e23301231a482b8b8d28262d3c720903d16362a7cc1e92c332125edc8478cf72cc22a3cc37969d1d1a668c9269568b3c74944c52915920762e34a098b4f1242390481e8b1b1236248ca29891f05fa3ed49668a9f307a6424bdb92c3219e415c48c923d19ee31a4c0e972b260e245c5478b0725a64a6cad59309044a5504cef8fb19c5a6014be199a2a61349448678921311a4c24a218fb133c65c3c8ea4e41a47a40ec48d981d0a3621a448a84571c8245dc48b4e41a60e20bc3398e41122d514e9998917289f562c48a5333a4a262948ac9333289e563c8678275169e40ec48d8923171a6074a2994b5124233dc85c923d30f24e14c50983110d60ebcb9b8d0b2e465f3c9308915153e2a3cc0495df2dc64ab4c8492c32f6e38347698e6b20da4b64584981f2502574c8a9946d29a1383681d891b30f262849c28e0d1eb23ed4c0e99992b415f3ec52925112464574109838707022474be78916b0634944c52903b123652d4490987931424e1491e8923289e433c7068f5930623ed4c0e928b1a16468cad08ecf2b56245c99b89152c26114ca6a92f7123a650c79f951701d2663a945d03b123652d4490928b1cd6245a945d8a522b24ccc5a7928b255a40ec48d94b5124261e4c509385247a33dc491944f2b1e09d4a298e0d1eb260c47da8b8d303a568448b8b07266e632ca6c891522766424961961308a65354bdb92f71c82650c58d95171eee1c6cb8a51a3924239ac48b5999a4a248f481d891b303a498448a961308a6607cccc91a2a96b4944c5291592076246c491944f2b1e09d4a298c2d2666433c63e8e0d1eb22d3c7da8b8d2d82245c96c9a0f32e24cdc48a8317123a305c54f9163238a535454795df296a41fcd1b92ad312633e47998f4f253a419492898a512464cccb609971182e2d3c54f95df255a3ccc7a789171f6a245448e94d520fe33e48e29023211e21ac1d783ab1a1659e47669809307a3b5cc37990930ee5a74bbb5065a0ca03c4c468b07230a5a2ca6c910b32125edcb5f92a11b9a57f4766926d1a1641b4b3c88411bde51c471683f1209949b692880d5080a49b2a27d251314a4ccc5a7903b1236248c7da8b8d303a513c4908cf92d8237c448a902332e2433c48e92d9122e4714a6a9791151e499cd1b928b22162c1c24992dd255a594c1cd94d9321247c4bdb945b24a262948ac903b1236248c7da981d289e24846f88c2d26665b0448a9971182e2e345a7891d30fe433c48b8a8f25164ab496c9791160e5364c8497b72d7e4b0ca6a9a370926561c933916319f209bcb45915d153e4984c23913108ae415458d92d31c5a600cb1f886b075e342ca85867d27a6144c2ed9a4727e62492b1fd8a524a2456481d891b12463ed4c0e944f124237c499996c1122a65c448e9163185a305c5c68b4f30fe433c48b8a8f25164ab496c9791160e5364c8497b72d7e499c137968b153e5354ac3915d24c2611c22b8b1b25a638b4c019a37092644c482a9151232a442c1cd975d062e58fc96196532c265dd48e2902319f25aa48ce92f7036e45cc0b6816f02e247b49368d0b2a1619f43ab93d30eb244f4ce5883d0eba3f5cae38ee2a8b74db4c4698f91d123f8c8329609075e342ca2d891d0f7e19f43ab9a270e4e4eac8fd545baeee516c081811116564d62a2dd33323f60234557945a9c5b2d3c7165791a2b262949289791314a4944c0e903b12364144b59918d1d62248c7da944f124237c4b60891532e22474c3f90230f7e19f484296ab0eb61ca496e94851d92512485a8e771d9a391c48b579198fa607481d891b20a25acc8c68eb126663ed4a2789212f22248c6f896c1122a65c448e987f22c6433c96c8c17185a33e45a78b8d29aa2a3c94592ad1e663d3c94e94711d92584c24998ab25ba5dd4633872919262c1cbbe94d91b9a6424bdb98052796668cacb97c31e3240ec48d90231246607443583af1a165b6c959947d28de346cbf0905522025e34a0d86e70886113480084d89e334194b5480f1311a46748c28f192d16587c54f80c527ae528aa38d251314a246c999892312425b046f89971182e2e345a78a8f25164ab47998f4f219e4b648118cf9211e3ed429e94713126449c9998b4f123637c4547928b255a2e3458394d91e466294928915919f230b4999892312425b04cb8891d22c6305c5a7928b255a3ccc7a7929d25423734b5f853d216a3ec486792d9232a408cbae895701e262348c28f19153e442c8ae839b062e59240b795fd20aa3b349368d0b20da20ec42396c723e64a04a685127a0ca21ac1d783ab1a1659e476698091dae50f4c8497b72eee5a7454f986eaeef62949289159185a248cb609971182e5afc48e9163253a31f48ca975d3006542cbf09777224e05e402f95212736319a936c1f92cf60d3c1b855fda4a2456463e891d22c6305c4919195185a4ccc490975d169e388cb30917730122c6cafe926d284e600cc8997592cce3744bd893689be337c448d503ba4a204bcc0e89232b9a246448a903b2ada57dc9858fb50c16150c304854502d256249288fb5025e06aca40981d296a513c6fe8921092665d2ac4c91f00b2647cac4503ba4a2248c48a95cd20754566c528ca6ae1f)))) (q (q (ReplayFast.packedGroup 6 0x3f5caf69a40b1ab42a4c5289150c76245c29b98d528d951e6a3c8ff12c265242a13cdfb22b242a463e942734a2565c86b97832c6661e46344ff79fee629485489150c76245c29b95f108ae4fe4a3c8ff12c2652427f8d0a910d214dc28b8ff11edd61de84792512b7a577c9568f3d32125edcc3b8b8d28d25734b0597d6a2bb629448f825b22ba0a74a9159a3aad2668a93dd5bd2bbe4ab4c1e9908b1b342a429b89169d370ebcc468e9aa7f342a49fc8537122d4fe685489170c6a5c9cc509385122a115ca29851b27f26364a2085850b0217c493d4e9b9d364942a20d0a9122a115c31a94530a365104c6c50a9a4a256f448d8b8f2152248cae694b2a153248cc5292512152246c097807d2bee535cac850a9a4a2504cc5295bd1bf63d148ac891b025e01f485481ab171e247c63390cf2caa24644918dab2bee46b4ab695f1122e4b6448a8a9f26aa44e448e97c334523f8c8da915d258651dc9309553314a247cb0495f1123a246448a84572b46216433398191ff643c47b6555399f2554c434910f330e31f485b99a29edb216448c845710d2443c7b6923d0a9e4552b2ad251123604bcb2a8922aaa749447a2891b025e554cd2d508fa11e4942aded413169d37ee6168f459e8a246c6fd891f122a56f449098f31f2d37eec528dfb12453d167a289232862247a7a2d8a51246087c03e89171e8a413cb5a54b3953e52caaded251314a248c10f95bd123636ac097807d2bee03dcb8e55bd922e63cc48c95bd123e21a449195cb2be62452adec9232b7a674c9b698a51f49674ec52925131e6246429b89150c76674cc5282fd122a63cc48c863b1246087c12d9600b3a70164098970326e23e92c79c92324a2629448b95cd1236572c6fd891eacbb5974c795621ac424942a29d45332be245cce98923289e089c81d544fa4a26294a29891f32be674c491944f2d826392a27d44f122d674e13799d2a0774944caf892331f2513acafd8a528a6657c4918dfb123d657ec52925132be504c5a78921247a514c48f82fd18d240ec48d89231f6a2e34c0e8915153e577c956825b1cd6415c867923121c20fbcc8f9857270a17e4303929b2f4a3c1463e983d25866424bbe97b7122e2c1cac585372a2e465458d93672c3a601c901916523865f9cad5967b26113c1648a8fe108a63c12bd2d7a5122d48c681d891b1cd6514c48f891504b6504c5a78a9f2bbe4ab4caf8059124248f417e8c69171a48c4904994f1c0250d448b85370a7e26b458d983d25866424bdb8ed7261a4c1c583980723863a34b4191bb0c0e4e14bd251bb923e096c17e891b1f6a60748dd949d29225f9cae996131c661ffca1b9264a61b562ca09891b0a6e248c12d8921247a629492893672a2e032c0bb9195057e0b0c867956d00b2248417e929b261a4d9c0da922702b6594cd18530da61a67ac0d996a5279e45246fb816d2a2167ae928936733d6056ca219a309daf40eccaf892328a6247c490891504b6016417e92312412245cac582c71c024d9c91e8f9327ae3b5c98393e1036a489c9249653123a4ffca0553e1a4a24f84bce8b8d28262d3c54f95df255a246c29b983d32125edc9619195123e0afc16190cf20ae2454ab6805905fa31a498696a5213645446df8dbd33c6181c9fe8c7d2efa4f3cad596692fcd5e969288915260e113481d891b20465e94ca191a50b1e172c91c53cfa79e089498459e392365244ae9809c9cd7248481d891b1cd6245acafc9212076246ccaf8e6b122d657ecaf99e312423904a29891f00b248f417e903b12363ed496697230ffe245cbd1829d2bd6589ccaa5723a2b2248491e981d2e465f1c81d8b8d28262d3c720903d16362a7cc1e99092f6e4b0ccaf891509325254cf189bd10c6219c616945318d2246c7da8917160e4b4c54791bd1d1a5a0c95597f92c66509c60c93a52d5e584c8988f6b30b2467476687630eca5932cafd49512423904a298cf72076248c54f995f22b2629c81d8b8d28262d3c4908e41207a2c6c48d892328a6247c17e8fb5259a2a7cc1e99092f6e31a482b8c7d25865df4cf18867123248f467b95d300f60b74ab89385303e446c48b990126122a3caa099df160e4b4c7d8511ba2b22a7cc1e891f20ae504c17e8c6925564f2c746980522362a3c58392d31c59629ec52915920762e34a098b4f1242390481e891b1246514c48f8fb5259a2a7cc1e99092f6e31a482b8c7d25865df4cf18867228a574cab8915d270a084cc0f98052f46629acafd159314a31a448f905718fa2e34a098b4f207a2c6cc1e92c32efa3734c8497b7122e2a3c58392d3237a3a3482d959721ae5e0ca3697c2a37b2d3c71691bd23855256c52925133c626f44908e4128a6247c02c923d05fa40ec48d89231f6a607493086c30d9e5254c529261207a2464490923d123e0bf4634891b12463ed4caf87ff2e55657ec52925122b23b5c930941300b22d3c490891b12463ed45c6995f18fa4b3482b914526e22a7cc39915d307a433410992c332125df4bdb92ab300a5ceaa4ad307292a4984bd15495ae46525476685cd259a4514ae998c1123a690c33196d1122d5e8ec528919124248f448f82fd1236248c7da972ba59a451448b807b320261cc6d79308b3c762944909453123e016491e82fd2076246c4918fb5303a4b3448a99e30cfa657c24c972b2f46) (q (ReplayFast.packedGroup 6 0x42a48de904f122d46f649189152f8242a48de89191efe19f4ac7863b31ee514a8dec921237a342c74dd2512d82433c96c83af06463a6c93691d8a37b4944ade90a91bf662948ac97c11e8a245c7bf867d12425b048de913f18ce2e34ac78cf9160e3d2c95692911e5e471448a902331ee2a7cc3b96932bae51dc8258dcd32e25f0cbfc9597255e346c68e9055109221147234f2fb14a494448e89212d8265c28dec917237a2c1ca6c51bda37a42a4be093f91e5e24528decb1b171a2c1c54f9807151e46f289fc923122a44fc9b656d58a6e5b5289fd2511e8a2484b60913f12324e6448e536d92420fc402c82fd26da4944c5282fd219e3c929b6c07700f64db496c8f61230a4ba40f182a105295f0692890a92f82247c4918fb528262e34ae68919122a482ca205413b14a504c9e196ff165a2cacbe0891f00b20bf448b9189123255f4093825b228a0c74c368f932ae64822a09d41321523ed4be0891f00b20bf4be5963107e268f49fc97f72c420314c1057cbaf9643848f35631a4a242a47da97c1123e016417e89231242245c5839a3d27f25fdc29b96312eae4b4c58c95cd21564ce4af88e33151e2454976891d2c262a7c42c86591e82474cb669650b47b2c1c58d8a9f300d42ae85497570c6a3ed48559a3d2692465c48a97ed2c254b4e58392d2a3cf6294be0891f00b20bf412d91e722894386be59251314a42a448f89232f82245412d90cf21c260741f8892133764ef496c8ed32c263c14c2b57cbb14a56f48ac8f45123e5f2c1f88cf712465f0454f95df255a096c82b8c7d24c231a4c1e8b07277a4b0c8e19877257a668abe5d7cb1a164014ade8dfb1e8a4564a69891f12462a7caef92ad20ae31f49308c69160e61dc79e92c323865df4a3b95691b9a416cbc195971de654d2be5cf452b7a37ec8ac891f18d2248c54f8b0730ee3cf48e1947720b6565c93095692f06534c82b8c7d2bbe4ab4961977d1b9a5f2aa69d8a5282656f48ac8dfb24a2247c49197c1228a0bf402c825b24120a6414b94d3153e577c956929120ae49846348cf719f25a7ca4b834906aa0d8c48b8b07123a305cb0f98771e7a458c7a795672386634448c967d1a154986c52891f2f8245149308b07299d401680297f51241559e8548fb527f2559aa67d0a928263ed448a8a9f288218dc58d94532d9a533abe0d0a9123e016417e8923122a5f049c299011e021efcab68919324a0ebc33e8f7f124248f448b853d0a7e62447f09051306a589aab6d0a90a6e245ac48c2e131213c0603e8b8d1e0242a46fd91591e8a6294ade97c1122e14dc54f8c6900fa2e34aef92ad307a4b0c48f905718fa5df448c992519ee37344908923270a0ebcc8497b72ada51dc82d959721ae5e0c79f97c29e0342a448a86371e014e1648b807d270a2454b6f9490a70b56f46fd91591e8a42a448a902300fa2e3454f95df255a5f04c1e99092f6e4b0c48f8c69270a5c9cc6c85fd12323c04c92947712425a0c955905b1b5e4564ade8dfb1e8a42a4491807d171a2a7cbe0983d31b217f47808c692bbe4ab4c8497b728ee2464c9292c32d064aacbfc97c30426247c82d8f7f26e2248491e9727122a3b4c48b96af1ed645748e04daf9b5e4db29b8d5bd1e8a45648548d0b00fa2e3454f95df255a5f04c1e99092f6e4b0c491956d18d2247460c821326e25c9cc6c85fd25c62464c92892119ee42e478096eb1efe457448b99bb23823dac99b537180fa2454b6f9491122d3c0684795bd153e5a74a2996cd1e015f0685489150c6e5f02c92d25100f601dcc928922af83494403d807712465f049fc891926e22484c92d92531694dc69289413215256f48478dfb1e8a456448f805926e262849b690cd00f6248cbe093f9123201dcc5a807d171a2a7caef92ad307a6424bdb92c3122a5b7c17e8c691bbe421cade941324a242a48ac8f4500f6248cbe093f9123201dcc5098b519ee247c9b890d521a262349b6807d171a2a7caef92ad163660f4c8497b725865c9cb6f891518d264041d7914f22fa245c583891d300a4bdcc039683151e3734c9c90a92826494448a8923122e535448c83af1da65b7c48f87bf27fa5d34b0c96af1fc24544cdc954f2136071c0b490611c0e4becada92f9269e121c770912909d564e682d959721ae5e0c8de97c2a10f514c76c96cd091a2a3c843986f09be5a7404a947732725a0cbe1926aa37b504c8de96cd2945628685497c127f22464b9398a1270a36bc8478f452b7a649403e8b8d153e577c956983d32125edc9618c69123e31f482b977d29c65a74a2996cd1e0136bec529925123e098c49182251b5e2454b6f805905fa38e4c9995eb2c4e3dfc91e891d26ce37dc8e0982d22161d4c3a39653210e3c3c8e48e7927295f068548fb52f81538e6fd91591e8a33dc6e68921124631a448f947720b6565c95590d729c6451ababd0a9303a3ed4bab565da15218ec22b965d29aa3fc476455f1a15257c448f93f9122e3cbc48a55f1b14a42a448b8537122a57c431d93f908ae51e4c5295bd21524944a098dfb22b23d1454f95df255a4a4448a863b122e57c4547927b171a5edca9e902310d2115c7128ff729c64fe4b2e905700b2433c63e8e1d1c2e19e4a7298d5036e189430f9945227e04c4b8190cd19ee4454be894a32a6e60946e69427183251cc7e486d92e7a) (ReplayFast.packedGroup 4 0x56f46fd91591e8a42a4be091bd122a3dfc8b1904f171a65c460b8b071e964ab49488f4f253a423c63e8cf9254237349579597300a6294928892112463cb4b6090cf25b26392c02cc67300a4f2c6488c930c6e1ddc9994f2da4a256f46fd98a51efe458c8278b8d32e2305c5838f4b255a4a447a7929d219e248c49096c125b20cb4796826f31ce4fe474d9a0f1636342c54f983d30ee601ca6882fd00b20fc4c2a54d1a2b23d14ade908f19f265c48de92a11b9a4abcacb904f171a31f463394d1300a5f5c6ff93cab1cf42a47bf904f122e2454a6a98e6a09f245c854904f2f81423e48b89152f8242a46fd9159211e24848278b8d237a346c68e837f1092544c7bf837d27ae65c460b9163124631f467c987f123240f4833977d24a2248468d8d1d06fa0dfc87f975d232a3b2c928919504b624841f8805905fa5d74bce8e891e1638ea765cecb217a3b6402f939aaefb3d3c633929d2efa50f46e697b72f865a74ade8a8f153e61babe1d7c11e8a45646fd8c67237a346c4908d1d06fe2124a899971182e31f4be18c852b023bbc9b4543dab7a50f4c84587fa1525f04827987f27f242a4b2e96d4b2e34944c528921124646f4af889192d8265c2c73d0a92f82639c7ac8dfc9eff4944c528923237a248448e95f112325b04cb851bdaf82))) (q (ReplayFast.packedGroup 2 0x3ed448c891d279a57c27dad0a91f6a494485497c1209e0cb49898917122a2474a6a907ea4a3494482797c130f242a2928d2512152413cbe098f91d9e245cb93907eab47413cad197c0a09f413c48b89191efe61fc48a504fa09e24844918dfb2b7a2c1c7a592ad171a5edca6c99089bf737ec74d8d0a9bf7) (q (ReplayFast.packedGroup 1 0xc047ff8915122e560c31b9727279a657cbb6907eab47245c48a97c1209e568c85493cd2dee615a9e6c917279a3ed448c987f12294f36be0904f2152) (ReplayFast.packedGroup 0 0x248c82790a92f8261e4c52904f21525f04ad1891d0426)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000008000008000001000000004000000088000000020100060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000008000008000001000000004000000088000000020100060000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000008000008000001000000004000000088000000020100060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 44, 53, 87, 91, 122, 156, 183, 207, 231, 234] 0x48000008000008000001000000004000000088000000020100060000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

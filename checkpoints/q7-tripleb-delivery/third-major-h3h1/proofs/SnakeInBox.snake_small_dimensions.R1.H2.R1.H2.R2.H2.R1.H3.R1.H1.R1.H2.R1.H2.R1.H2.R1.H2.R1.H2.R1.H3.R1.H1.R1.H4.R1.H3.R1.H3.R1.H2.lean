import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfe17c2d857) (leaf 0x128820))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x115623444))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x17e2ec5b8b3)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b633c658c3)) (.fork (leaf 0xd219c32849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2744a81d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1f61ec3583b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xcb58f240)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca19431825) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x6704e)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc2b837) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbc5712e0)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61ac3184b) (leaf 0x133836))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x20238440861)) (.fork (leaf 0x14227448821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x15a2744680d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12581a)) (leaf 0x1722dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd619c32863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3ec798db)) (.fork (leaf 0x114197) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61dc39853) (leaf 0x138840))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb355f2bc)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21a432849) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x18628c41803) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd2d9e33a)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xee1bc34867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1322240c809)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e434839) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc3d802fe)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b43584d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16224446889) (leaf 0x144681286))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdfdb836e)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822f45a89d)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b235464859)) (.fork (leaf 0x1021c437831) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3cc6b8d3)) (leaf 0x15e2b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21e434867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xde19c17827)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcf597242)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa324628c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x640a813024043084)) (.fork (leaf 0x17627c4d893) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1fa3746d89d)) (.fork (leaf 0xee19c2b837) (leaf 0x128649276))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc05792f0)) (leaf 0x1de2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3646a895)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c62ac51883) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f63cc71873)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xdcdb2362)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe61ac33863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x85)) (.fork (leaf 0x1b22644a889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b634c4d85b)) (.fork (leaf 0xea1cc32855) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11b806)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3182b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xca15424845) (leaf 0xde19c27847)) (.fork (leaf 0x1822844f89d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13623445883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd65a5348)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b232463889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10613d) (leaf 0xba1540e815)) (.fork (leaf 0x1ba2844e895) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea15429845) (leaf 0xc758730c)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b235c4b857)) (.fork (leaf 0x1da1b42682d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16e2bc53827) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x146685508))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe2dbe24e)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 10 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e2644b893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1be35c678c7)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21a433829) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1422741081d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da39462865)) (.fork (leaf 0x1021f43a83d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcd593242)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19631c61883)) (.fork (leaf 0x1ca1a432825) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x7506a)) (.fork (leaf 0x1762744d88b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23746d89d)) (.fork (leaf 0xee1cc2b837) (leaf 0x126645274))) (.fork (.fork (leaf 0xe214426811) (leaf 0x11d80a)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e635c69893)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf61cc35863)) (.fork (leaf 0x1c629451883) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f63dc79873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdbdb035e)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac32863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1722644b889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f637c6d85b)) (.fork (leaf 0xf21d439865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xb5563234)) (leaf 0x1da2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e234467851)) (.fork (leaf 0x104169) (leaf 0x107607262))) (.fork (.fork (leaf 0xca13422843) (leaf 0x20230440841)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15226444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd4da2246)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1111c7)) (.fork (leaf 0xce18c23827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x13a2340e80d)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11f88e)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21b43284d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1ca2d452825) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a22c448889) (leaf 0x145683504))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe0dba372)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 10 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2d45683d)) (.fork (leaf 0x1021842f851) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f63746d8cb)) (.fork (leaf 0xea1cc29833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb155b2b4)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21c434865) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xda1ac1682b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x14622c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xd159b244)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca35462845)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12620c09803)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x106a0b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11e88c)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1aa3144a855)) (.fork (leaf 0xfa1b435865) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de33c5788f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e638c59873)) (.fork (leaf 0x14224447889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdedb624c)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe619c31843) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x5602c)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb956b236)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b635469893)) (.fork (leaf 0xde1ac3184b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xae12423843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1c22844f899) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x114a27)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd85a9248)) (leaf 0x17e2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2844e81d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d2394718a5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x120890)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1bc35867) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1622bc568ab)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1aa2744a893) (leaf 0x148689288))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe3dc024e)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe16c2781f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16a2744a815) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1f63cc5d8b3)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1b633c6584b)) (.fork (leaf 0x1d21a433865) (leaf 0x130830))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ba2744681d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d2394628a5)) (.fork (leaf 0x102a03) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x121812)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19631461883)) (.fork (leaf 0xea1a432825) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x72064)) (.fork (leaf 0x1762744d893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xee1cc33857) (leaf 0x125643484))) (.fork (.fork (leaf 0xc214426811) (leaf 0xbd5732e4)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b635c69893)) (.fork (leaf 0xf61ac2582b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xda1ac32863)) (.fork (leaf 0x1c22844e821) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x15e27c4888f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdb5af24a)) (leaf 0x1ee2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xce19431843) (leaf 0x12a824))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x13225c4a889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1e61cc31833) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb4561234)) (leaf 0x1622b45288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c234467851)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x106605262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239464869)) (.fork (leaf 0x15224444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x123896)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0xde1a433827) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x19222424809)) (.fork (leaf 0x17a2844e89b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c6789f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac2682d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16228448889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe05b9370)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0x10aa13) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1181f7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b23544c859)) (.fork (leaf 0x1021c436851) (leaf 0x1378be))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc728e3)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d21a433829) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c4d897) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x20220430841) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x122894)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17627c4d88b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc157b2f4)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21b43584d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb212422809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e638c698b3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xdd5b3364)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619c31823) (leaf 0x12b826))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x87)) (.fork (leaf 0x1b22844c889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f636c6585b)) (.fork (leaf 0xfa1d432855) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb8569236)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61b43582b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xa213c2684b)) (.fork (leaf 0x14227c4e821) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x19623c45883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x124898)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a232462889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61cc3585b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xc8589310)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee35c63857)) (.fork (leaf 0xe21bc3582f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3945a8a5)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2644a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe35bf24e)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16e27c4c897) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1c23646a899)) (.fork (leaf 0x10416f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ba36c6a8d3)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a433849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xda19416825)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xce595242)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c631c61883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1dc33837) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbf57723a)) (leaf 0x17e2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e636c69893)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023e440879)) (.fork (leaf 0x1c629c51883) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f63cc718d3)) (.fork (leaf 0x19e27c4788b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xdc5b1360)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd619431823) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422644a889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1d439865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb6565234)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1b43582b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xea1942a845)) (.fork (leaf 0x14227c4e899) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da3945686d)) (.fork (leaf 0x1922a444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xd5da4246)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19231c62889)) (.fork (leaf 0xde19c23827) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc6d8623e)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee3646b897)) (.fork (leaf 0xda1942682d) (leaf 0x13583a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x12e25449883) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12789e)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 10 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2d44e83d)) (.fork (leaf 0x10218428821) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f63746d89b)) (.fork (leaf 0x1e61d439833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb255d2b8)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21a432829) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1be27c4b81f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e23a472869)) (.fork (leaf 0x14624c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xd1d9c336)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219c31847) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x18620c21803)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021e43a859) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc357f23c)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xda1ac3282d) (leaf 0x110619268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdf5b736c)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2023045e8b1)) (.fork (leaf 0xe61ac31843) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x5b036)) (.fork (leaf 0x13e2744d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21dc33857) (leaf 0x13a844))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xba56d236)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61bc3582b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844f891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023c4768e9)) (.fork (leaf 0x15a2744688b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd95ab248)) (leaf 0x1722dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d234464889)) (.fork (leaf 0xe21a433865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ca38c62865)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xca58d240)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1ac3382f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1722dc5a8b3)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2744c895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe45c124e)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c6a899)) (.fork (leaf 0xde1ac2782f) (leaf 0x13683c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1ee3cc5b8b3)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b633c6588b)) (.fork (leaf 0xd219c32829) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xea15422815) (leaf 0xcbd9031e)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x18e31461883)) (.fork (leaf 0x1ca1b434865) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x6a054)) (.fork (leaf 0x13e2744d81b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1dc39857) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbcd722e2)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xd618c2582b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd219c32863)) (.fork (leaf 0x1822844e821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63d479873)) (.fork (leaf 0x13e2444788b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12589a)) (leaf 0x1ee2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822fc5789f)) (.fork (leaf 0xe619c32863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x117197) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be36c698cb)) (.fork (leaf 0xe618c29833) (leaf 0x1388c0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11a804)) (leaf 0x1da2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c234467891)) (.fork (leaf 0x1d21a432829) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23a472869)) (.fork (leaf 0x13224444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x123816)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19e31c61847)) (.fork (leaf 0xde1a433847) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x15222414809)) (.fork (leaf 0x1422744d895) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021e42c839) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc4581300)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1b43582d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1a224446889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe05b924c)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822f45689d)) (.fork (leaf 0xfe17c2781f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x112a23)) (.fork (leaf 0x16e27c4b893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23646a899)) (.fork (leaf 0x1021c436869) (leaf 0x13783e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f63cc6d8d3)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21a433849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xee19c1b827)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2022043f879) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x122814)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ca324628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b627c4d893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc0d7a2f2)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba35462855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63cc59873)) (.fork (leaf 0x15e27c4780f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xdd5b324a)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17e2dc5783f)) (.fork (leaf 0xd619c31843) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x7)) (.fork (leaf 0x1722844c889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f636c6589b)) (.fork (leaf 0xf21d432855) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae35469893)) (.fork (leaf 0xf61b43584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xca15426845) (leaf 0xee19c2b847)) (.fork (leaf 0x1c22844f89d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1de33c5786f)) (.fork (leaf 0x19623445883) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x124818)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d232463889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744a81d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc7d8830e)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ee35c63897)) (.fork (leaf 0xe21bc35867) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1da394568a5)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13a2644a893) (leaf 0x144858))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe2dbe37a)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xbe15c2781f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2644b893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1be36c678cb)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21c434867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ca31452865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcdd94242)) (leaf 0x16e2d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca19422825) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62744d88b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc33857) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11d88a)) (leaf 0x17e2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c440871)) (.fork (leaf 0x16629c51883) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15e27c4788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdc5b124a)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd619431843) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b22644b889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f636c698cb)) (.fork (leaf 0xf21d439855) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb5d64234)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233c48851)) (.fork (leaf 0xf61bc3686b) (leaf 0x132834))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba15426845)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19226444809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd55a3246)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1131c7)) (.fork (leaf 0xee1bc33827) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x13a26c4681d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc658523e)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235c63857)) (.fork (leaf 0xfa1b43284d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12781e)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 10 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1021842c851) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16e27c4b817) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61d439853) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xb1d5c2b6)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21a432849) (leaf 0x131832))) (.fork (.fork (leaf 0xc611421803) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x18622c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xd1d9c244)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19e324638c3)) (.fork (leaf 0xee1a433863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4d81b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021e43b839) (leaf 0x13c848))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc2d7e23c)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1ac3284d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdf5b724c)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x118a2f)) (.fork (leaf 0xe619c31823) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x5a034)) (.fork (leaf 0x13e2744d893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21dc39837) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb9d6c236)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b635469853)) (.fork (leaf 0xf61bc3584b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822844f891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023c4778d1)) (.fork (leaf 0x15a2444688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd8daa248)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b234464889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee15c1b817)) (.fork (leaf 0x1ba2844e81d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1f61ec3983b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xc9d8c240)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde1ac3384f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17e2ec578ab)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148689510))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe3dc037e)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13e2644b893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b235c64859)) (.fork (leaf 0xde19c2782f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3946a8c5)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1de344678cb)) (.fork (leaf 0xe21a433849) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3b472865)) (.fork (leaf 0x104a07) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x121892)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c631461883)) (.fork (leaf 0xd219422825) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x73066)) (.fork (leaf 0x1b62744d893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23746d8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xbdd742e6)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xde1ac33863)) (.fork (leaf 0x15629451883) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f63dc798b3)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdbdb024a)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xce19431823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1422644b889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb4d62234)) (leaf 0x1622b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e234467891)) (.fork (leaf 0x102169) (leaf 0x106e06262))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239454869)) (.fork (leaf 0x19224444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd45a1246)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xd219c23827) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2744d895) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11f80e)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1da1b43584d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x16a2b452825) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a228448889) (leaf 0x145683286))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe0dba24c)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1021842f859) (leaf 0x129822))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb0d5a2b2)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21a432849) (leaf 0x103e00260))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e2844f897) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x12622c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd0d9a244)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11e80c)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba3544a855)) (.fork (leaf 0xe21b43582d) (leaf 0x134838))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e638c69873)) (.fork (leaf 0x12223c46889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12681c)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1c61ac33863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x4f01e)) (.fork (leaf 0x1b22e44c889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ea1d432855) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb8d6a236)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf61bc35863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822844f899) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1121ef)) (.fork (leaf 0x1962ac45883) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd7da8248)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d2394718c5)) (.fork (leaf 0xf61cc3583b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb215422815) (leaf 0x120810)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21bc3382f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17e2dc578a7)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2744a893) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe35bf37c)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021c437851) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1be36c6b8d3)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21a433829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x15a29416825)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021fc3783f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xced96242)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2402803004003004)) (.fork (leaf 0x1762744d81b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xbfd782ee)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e636c69853)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023f44087d)) (.fork (leaf 0x1662ac51883) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f63cc718b3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619431823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x104139) (leaf 0x5)) (.fork (leaf 0x1722644a889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f636c6989b)) (.fork (leaf 0xfa1d439855) (leaf 0x139842))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb6d66234)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61b435863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23bc678af)) (.fork (leaf 0x11e23445883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd5da4346)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a232463889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2744d81d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc758723e)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b42682d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13625449883) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe25bd24e)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 10 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3ec798db)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f63746d85b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb2d5e2ba)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d21e434865) (leaf 0x105603262))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x18624c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd259d338)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd219c31827) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12222408809)) (.fork (leaf 0x1b62ec4d893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021e43a839) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc357f2fc)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1da1b435865) (leaf 0x110619430))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3545a895)) (.fork (leaf 0x16a2b4548a5) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14224446889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdfdb824c)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2023045c8a1)) (.fork (leaf 0xe61ac31823) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x5d03a)) (.fork (leaf 0x17627c4e89b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21dc33837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac2582b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb215c2a853)) (.fork (leaf 0x1422744c821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023c4688b1)) (.fork (leaf 0x15a2744888d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd9dac248)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d236464889)) (.fork (leaf 0xf21a433865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13a2544681d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ca38c52865)) (.fork (leaf 0x1f61ec3585b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xcad8e240)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc35867) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2744c895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe45c1380)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x186187806180c20c5a15cc35105730eb415cc2b9074d0fd65c983f5972a0f763028a3a813b186c04ec09d14790f4e60b83d386ce30621e7cc35079f30dc0b8c6f102e328f40b8c171148d0f2e61283cb951e309a1e0cc4307830dbc62240d38c9e034e0698a3e8207300c081cc0102072a245eb40fb97d603ee07d8bec8017002c081cbfd02072fac081cbed02070834081c00b02070f8c081c40902072ff4081c10307832eb41e0cbbd07832f3c1e0c00b078310241e0c20b07832ff41e0c10307832ffc1e0cbe307832f941e0cbd707832f2c1e0cbbb078310745d5420d978208365428bc282072fb4081cbeb02072e8c081ca791749002e221800b8206002e204800b977e002e1f1800b9762002e203800b9742002e1fe800b9722002e106800b8796002e1e7800b87a6002e1ee800b8782002e00583f59de20fd67778b208017002c59743c187822cf21eec3f5168d0f4e1ee8b54879f0f4c5b243cb87962dd2106c3f71705040e204810387c6040e105810387fa040e200810397a6040e5ea81039782040e5e18103977a040e5d68103975e040e5d18103974a040e5ce81039716040e5be8103820608361ed820d879e08365ae820d96be08365ac820d969a08361068b4a82072db4081cb6702072da4081c103082d110e204844387c6110e105844397ce110e5f4844397ae110e20d8443979e110e5de8443975e10765cd841d972610765398b9488372f5c20dcbc108372a045e144198832106e5a4841b86c62d2a20cc3cf1699105e34c8a3688132ecc204c36d17690f8e10583e3880e2e7a105c4090417105c105c3e304170f6c105c3cf04172dbc105cb7104172da4105cb5d04172d7c105cb5904172d34105c20b1695105e2008b7e88130ff45c64407880e1026200840987ee2e02203c3fd171d10065bb840180062de21fecb8507fb0d945c343f787960fde1f18b7287970f4c1e5c3cb16c50f4e1ee83d387a62d4a1eec3f507bb0f745a243f587ea0fde1fb83fd9dde0ff67768b1e87ef002c59643f587822cea1f1c3cb07c70f6c5b043cb87a60f2e1e58b5087a70f741e9c3d316850f761ee83e387c60fd677683f59dd62c721f1c00b16550f761e08b3887b70f2c1edc3cf169d0f2e1e983cb87962d021e9c3d307b70f6c1eeceeb07bb3ba458d43db80162ca21e9c3c1166d0f3e1e583cf967e0f3e1e783d387a60f6e77383db9dca2c5a1e9c00b16490f3e1e08b3287970f2c1e7c3cf07a73ba41e9cee716310f3e0058b2687972cd41e0ca331661002e5178b2280130024005cad100150e76004839d959e002a1c3c009070f2b34005438180120e06565800a86ff00241bfcac10015001e00480079552002a002c005000f2994003436f800a0dbe531800686db00141b6ca61000d000e002800394be001a000c00100072974001436780020d9e52d800286cb00041b2ca5900050d8e000836394ae000a1adca3506b728c4528432994660ca65178a4e863b28c418eca3514990c2e517830b9466292a184ca1b00150c1e50c800a860326fc00542ff92de002a17ac87f000d0bbe43d800685d321dc00342dd90ea001a16dc871000d0b66437800685af213400142d59096000a169c84900050b464238002859f211400142cd9086000a165c83d00150b0e37f800685531bf400342a38df6001a150c6f9000d0a7e37b8006853b1b44001429b8d92000a14cc6c700050a5e31b8006852b18d400342938c66001a148c631000d0a3e3178006851b18b400342718c56001a137c629000d09b63138006848f1894003423f8bda000a11ec5e9000d08ce2f380068463178c003422f8bbe001a116c5b3000508362d88002841716bc00141d1800e07462d68004839f001c0e7c5ab0009073600381cd8b5200120e5c0070397169c00241a9800e06a62d280048333001c0ccc5a30009062600181898b4200020c3c003030f167c0004185800606162ce80008307000c0c1c59b0001060600181818b3200020bfc00302ff165c000417d801205f62c9800a82f7163c00441798b1a00220bbc563001105d62b0800882e7156c00441638a2200220abc50f0011051e20e8008828b0b74002414385b600120a0c2d9000904fe16b8004827b0b54002411385a60012086c2d10009042e1678004820f0b3400240f585960012079c2a3000103c6150800081df0a7400040ed85360002075c2970011039e148800881c7061c00240df830a001206dc1830009033e0c08004819705fc00240c582fa0012060c17b000902c60bc8004815f05dc00240ad82860002055c141000102a609f8000814f04f400040a581620012051c0af000902860568004813f02ac002408781520012042c0a5000901e6051800480ef02840024075813e0012039c079000101c603b800080df01d4000406b80e60002034c0710001019e035800480cb01a4002406380ce0012030c0650009017e031800480bb0184002405b80be001202cc05d0009010e02d8004807701640024027804e0002012c0250001008e00280238046001a010c00500430084003401f800a007e00f8006803b001400ec01d000d006e002801b8036001a00cc0050033006400340178002005e00b8002802b000400ac0150005004e00080138026000a008c00100230044001400f8002003e0078002801b0004006c00d0005) (ReplayFast.packedGroup 6 0x1fc604d8ba48fb330043eccc030fb31b043ecc6bf06b51f5e6cd87d79b5e1f5e6d887d79b421f5e6d187d79b2a1f5e55e8d8a8f8f0d6c3e3c36d06511ea64f987a98f12278a3d3c2c10f4f0bdc15247a59106175a3d1c89d0ec51df651d877d8dca1df651d877d93e61df640c87b08ee717f43da476d8f6228ea3b4c6e50f611d8e451835a8c7b18f43b1c5bd0b711d860b8876181361d863e3820e854328ec150c9f50f590a567368295891639ba11ec75d047b0a8411ec23d06b509c651b827184e20a5614a86a08e9b1ea451d42a18eb20a86150875c8e970d343a5c34306511d1e41787478dde1d623a2ca3d0e8b085c3a2c20f0e8b02443a2c3290e8b088c3a2c21d14a5086610c8a3c8933292424cc4fb0931169652085a58ab2169619485a5808e1692085c39f0217042c1d24741858e11ba39ec1970e7b13940dd473b93fe28ea39cca370e731a8c39cc26d0e6f1abc1ad4735862e1cd60308735948a1cd622b8735889e1cd60a1873581b60ca2399c5610e670ca4399c03501ed1ca60b6820e8e4b1204392c48306511c5e05f871781860c2a388c43f0e2310f4185470794821c1e1988707866a1c1e5368707881a28da17eca4905fb221417ec2fd14811c16521870591c21c1658388e284db28dc136c6a304db09b434f47038ab20c42380c8dd14851bfe29886ff8852149a37ec98f14891bee48886fb922a0d6a37cc9410df32bbc4a146f782a6115237aca450deb120c37ac15308a51bce52486f3899e1bce55c84c88de328fc378c2830de306342c946e1948e1b8615f86e189021b8623c86e1952211ca368ca3d0da3059c368c225042117564ac85d592c62952029c0530bab175452046cf857e1b3e1dc83a08d9b2894366c8cd0d9b197c49c422b99ae08ae1158cd88b4f23342d346c7947e1b1e40686c68bdb3ac42f6ceb30bdb17b4366c9f714851aee27d86ba8d97291c365c4fb09991b2648486c9920e0d6a363ca3f0d8f1c34363c63f0d8f20a42f0432f865e2902361cc8b19411af64b289448d770b1c19b411d823a28da34dca490d3710c434dc4fb0cd51a664728a428d2f13f433546858c8e1a1646689408bbb28142ee467d84ae28fa336c6db0da5199e333866d8ce21a8a310ca490c4313ec310466b898e2922327ce9d0c9f0e0474f463b9546095a31bcdf30c6f0ecc6fa409d823e28da04dc09b013b027451b46359b8a376a319c2d1063918c6719863186fe38d2314cebd0c5118be3eb8a3c8c5b2c4c2eb462b948218ae281832e870f0e1c7634629870e3b12302c605148510364b6840d881a2902312c6250d49189e33386278ce2189e30f862595aa1a9a310c421098d187e333861f8ce21a9230dc96d0c3717442ef460b8c7617c2302c3910c0b2ab41c945f38ed217ce3b68a548bdf39b42f7c4851cdd17b675885ed8a6e3aca2f4c89b0bd32b6444c43879d820e1e1c38ec28bbf177c51b45e789f6291a2f2c7a10bcb1e7c18e45e3946e178e33685e38cee1a922f0c7fd0bc32c1440145df8d3e177e57286a08bbb282452a45db8f3a176e3cd831c8bb328fc2ecc1f704a9175e32085d792ca24f22e0c2930b830b0c1ad45b78eb216de57c875a8b6b205451d45b3940616ce5038a548b632184448445588a6115655684548443335c110c22119b116be0b785af89fa074a12cc259147d15e62bc8a4284ab095451f45ad919a16b63ce85ad8c8e17c22d5c4750b572acc23b45a9918616a64ae89428b4f232c18e45a59482169619985a595620cba199c333148115961c3856484bf28fc12fc28304bd168e12f8a3e8b43108426642e185ce0b86170830a8b3f29142cfc44f0b3f115c2cfc0db0b3f1204194456f85e215ba2ceca3d0b3b282c3e6459b86ce166e3ca859b8db21b4a2ccc16f08dd165e3ca859593ea27722c9c25f0b272a9412c458f8762163e1d683288b1b203c2c6c81714a916264f185899626277a2c2c4230a4d15c647f85708af30ba42bcc8e10ae3240c1ad456f85d60c2a2b1ca3d0ac7151c2b1c093041d15860918561824a0ca22afc36b0abf0da4185455d947a157610c855d952608521aec89714810ba652182e991ba0ba617488e086b30d741acc35906150d7e1b0835f86be0c2a2adc8ad127d156619c8559867e0ca22aac3650aab28dc2aac07b0aab01fc2aac3290aab016c2aac065023d150e7718ef2880f101c69d453f880e34e229dc4071a6d14862038d348a3b101c69943c18782313a28ac3c11899144e1e08c4a8a230f04624450f8782311a1e7c3cf188114161e78c3e89cf0f3c61e44e3879e30ea270c3cf18710f4e1e98c2289bf0f4c61044d787a6307a26ac3d3183913161e98c1a8987002c60944bf88122ef225ac409177512c62048bb8895f10245db44ad84162e6a1fec3fd171512a61fe8b88880310045be441988022dea1edcb6d07b710641edc3db16bd129e20c8b5a82b328bc0ac40559466015215bc2b7094f216452244a592761296585893e894727d4251c6030f6912864a984a192ba24fa24fc40b0229126617284d088f7230c23dc95d1271111e3b1844795b21d82221c65908872894402441d9482107627d841d858e0caa20bc6bb082f1af452a4119823228da203cd2f080f00046984043946e010e08a80438086046a1fbc36507ef22dc1fbc8cf07ef290c1fbc08100f5)) (q (ReplayFast.packedGroup 6 0x28ea3d6c7ad14751f4e3e98a3c8f9f1f3c51e4841800e21021c6c38d1485213e000884e91232644522458b912229021cec39d0b151ffe3ff8a3e8ff71fec51f463986da18e246cc8e31485235e46f8a42854b0004152461d8136187651a861c91ab238452145eb800617aa44dc89b1481226644c8a409127224c5204895912a2902227c44f1489234e1b3814887170e2c521438f871e290a1c8c39114850e561ca8a42883f0dfc20f43938726290a384c36f0e11233e1b2807a916b0d8c01442df800a0b7a451c457148911362268a4488a7114c522445188a2291228bc471148d11e623c8a4688ef11dc523447588ea291a1c0c3810a2d01b6001806c899f133c52444c989922922266c4cd1491132e2658a488da70d9c3694213842628f210ac215147908461088a3c842f085c51e432d865a2902268c4d1149121de4ca8a449007265c5224801873a28aa19ac33514810cae1958a408ff3002451646a9900228fa353c7ab1475045e08b8a36822b045451b425b84b628fa12ec25d147d164e2c98a3e8d4b1a9451b45f186ca17c2351c6a9146d1a7e34f8a368d431a9c51b44d78d4228da258c803147d12363518a36890f1fe451f4401890e10062468a52817b135c05ec0bd0803302c200c10308033004200cc0308033034200c6b5080328dc200cbed08032fc4200cbdb08031004258cbc10963034c5e1420d9782083632e8bc2817b21dc05ec4b1017b2fb405ecbeb017b083405ec4b1017b2fac05ec877017b02f4451c40111472f74451cbc5114712bc451c7f111470fd4451c4a911471064451c8391147129c451cb57114729a45ac420d97ae08365ed820d841a100205ecbc1017b02f45e1489784fa0982364cdf30d931b246fa488d947e22363fd888d95f61ffa373ca3b0dcf180c373c9f50dcf1b9c3d5488b929a222e32684a491130bdc444c2fb06150f4e52383d38aa20f4e52383d382de0f4a443c80b110f180c34748439492210e2678843899a210e51488439576210a442ca37110b0a2c442c04b022921fe642887f8ede321a43ec42d0615164600485918ae616422d7c0670b5f016c2d7411b823628da43dc90d10f7244c52a483990722daa258c4b117e917b62f68eb690f317b475a487789622fda1fac3f5172d1fc63f88ba690eb00dc43ac067062121ce51e8873813221ce145820e90e328ec438c7df0f5d21be6d0886f8682368a436ccd710db1f8c66c486b949221ae26e886b89fe21ae21084ce90d328ec434ca5510d31674434c7e10f5d219e6f98867920a37d2432c93b10cb0b3c3804113861e044e089831090b30bf442cc2f9127521463bc885183de21461ad884d800a0ca2425cd1510970a04689484999ca2126673884999ae212666c8849999621265538cc28f9b1f3451e484790521fe2422c6590ff1210e17e893889ff13fc523483f82de11da41ec317107b299c18948358566290a416ca3d105b1544416c091041d1d0651e8741842e1d06107874188ee1d0603c87248d2b292434ac4350cc713f426345b982da16e64128a3c8b3b27bc2cec9eb14a9131e26784c7956e131a157ca45055f0abc2cec48108a5130e52284c38566130e298844e896b28f425ac099095b15441074289947a0a2630c859c850320b4140ca3f05030a04144c289095b28f4256c835146d11ce51f847384ce19f212bca3f04af099c12bc2570837080420dc1ff06150f161e2841b920a290a198c3311481102652284098852102626d844e87c711cc52343d38a0e1d021e7c3630b710f2e51d83cb8f660f2e57a87ae878328ec1e0c9f3075f1b743d5420b946e082e08c820b94ee047a07dc3af01f70eac52940f9927a03e6586893880170f2c005c83d00170f04005c3cf00170ff4005cc3300170f4c005c4b5001712b4005c00b01f3082c07cc3e301f3102407ccc1301f3300407ccc1501f32f0407cc41b01f303e407dcbc301f7300c07dc663172903e65cd80f9975e03e607d80f9978603e65e080f9980603e660080f9974603e65d280f981f2130e34a8a3681f72ef407dcbab01f72eec07dcbd101f72f8c07dc0fb17f112b625684c39796130e261883f82062f7a25ac4c3096b040c25ac4b5107f2f8c41fcbfb107f002c60a483d833a31721e5cc71079731bc1e5c83d07970f2c630483d87fa20f6617883d8a0a20f628a84df833a316a1fec4df07fb20f41fec4b107fb2fec1fec3fd107f12d45f2483d982220f6258883d97ea20f65f5883d97da20f6607883d980620f65458c0089630ff4258cbe109632f7c258c41b08030f6c5e343fd87b60ff62568bcc87b712c41edc83d07b720fc1edc3fd07b710041edc83907b520fe1fa8b98907b1fc45d44839907220f651b883d96d220f62e98b6690732d9c41cc05316d120ce6908833800e348a415cd5b105700146ae48219ad2208617e8d6a90332064410ca37104338a4410c4111c4d20667138819881a38a2278ce8909e313c474545ed8bda206675988198e763ac22f6c5ed1489205e7698817873a3b5225fcedb097f002476e44b5895a12d65e884b5897e12d63f884b587c62eb2256c4b5095b205c256c3f50959205e3f88baa833b31440cecc53033b0674524480f9a9e203e523880f85923532107c20f1479201e2d38807863a201e44089388ffb28ec3fec9f30fe71b943d547f19746) (q (ReplayFast.packedGroup 6 0x29144ccc9f313b9086651e8219842e086653d821890fb132443eca9b09a110ae215887c932f0a9c152499582a606fa4c9c1fd132707ec18549918062262a21dc1d50877075c2c7416982d2234a21cc43b087310e418541b7836e264654a81b8931f07544c7c1d706512636068898d88060f624c5c2b3131713b4187473b8a62149a29bc73b0a6f14dc52241a7805e069e0d388b4931319442f8498792e6261e4ba831c930b1e2451d498390c2213a4c0c94f13030fbc521497b9c0225ee701897b8c6e25ee6f389779b92374a24cc4db0933292424cc421093125c626d897185ca1332484ca4712131544484c16d08dd23fe7278e5e8a43390c290ce1f0a4123f66fc8e0a91f7373c6f448f79b9e378a47acda71b7923be6bd8d90906735ec6cb482190662082464ccdd19e5214666e8cf89097188c663483b9962331a415ccb11999143e2878ca0833b067463e481798ca31f2407c19d18ed14766328c7689c712a4271c84b1b5112a625484e39056364a254c80f095312a4271c4e30a3b14746a2480f901e35f2254c817095312a441dc8ff1a15205e3e3881791fa33d23e3c64f0f8f23ec66f464f8c46193e47b8cc88c47188c327c8f51965188e287862391de328a287c4e10a1f143c64644e1833a13862708c78833b13140cec19d18cd00a60078029801a00a61b18029809a00a6170802880f70d9403dc0bf00f7020403dc1f500f5182e1a6860b9142182e455860b86861f1a2f6c7710bdb079c42845879192161e2fb858786ca161e3cb85878c2a182a20ac83b0c45015e20a80568a1b161c28643db87b6242220cc3db08332fc420cc4190bdb205c60444c587b6131626285ed8c9e2fca278c4f10bd920e641c85ec920b13c4482496f907224124b6ce6b1cf525ae7348e7a92c739ac73c49559cd239e24a9ce491cb1252e7248e56926f385c29f49359be2381a499cdef1c0d24c66f88e04925b37bc702492b9b8a3772494cdc71bb5249e6ce8db2924b367c6d949219b3e36d248fc5131b0d101e67f840692373404203491999aa33a2489ccd319d1243e66a8cea921b32a465e400b80163262485c00b192d24265f884c487b724241edc3db179124265e28bdc897f3b2c25f45159d9212fa282cecb1d9d137e7648ece817b02f464044a7817a31fa005c0bd0017002c64143fd894e31a205ec909017b137c05ec515017b141405ec0bd07fb0ff46184909894e31b2483c4a718d512fe76684be870f3afc1c345ed9d5e17b2482cead0bd921e6755887892033aa443c44f19d0e13c241cce8509e1206674088388fe339fc3f8453f9c4a14fa29dce230a7518c671086318c62206640c8e2c8c6318c471c484b9b1e20ae4078d788a27352c28945119a921442273cd4709cd20866a184e2901f1474407c821101f20ac407cd41101f203c6a8482b9056357a410c8211ad9101e688840689ab343c26a44af9a1a12ba419cd090951147647f851d8a3a20ce419884b9a0e212e4258d16906720cc69248ff99e223f666d88fb998a23de65788f5993e23be644850f98ea13860ce8c62898b301c20c419d902e06760ce84c58a1e131627084c59852131660284c4833b067462a481797de193e5e28bd887eb2d641fa454396ae0fd225fc543097f12fc327c8171db112fe25f8ee08a87150c327c64f11df205c76b464f897e3b7a278c64f09e33a6c278c4f11d21193e3278ea4907320e4477ce9911df13c474748398c9e3a8a3f8c7f110733a5c41cc4f11d191fc63278ea08a7f14fc3f8c8191c6114fe3188e3c8a7714ec29fc8191c5d14ee3188e3a8a43148429dc8191c5514863188e368a27144c290c5210a77203c6ac45219056359a289c8211ae9144628885138a2614864078d568a2720ac6b24511904235ca273c4e70a231444289c80f1aa914464158d6289cf20846b844e389c6139e2738511901e354a273c82b1ac1138e4108d6e880f101c271c4e309cf212c68f44e3906634b226ac53f09ab1354271c84b1a3913564198d2a895f14ec257c4af09ab212c68d44af906634a2254c521095312a4257c84b1a3112a64198d26894f129c254c513095302f4254cc2d09cd129e0ce8c5888331064253c511094f138c253c4d5185510660ce8c5687eb12bc1fac7f107eb0fd420cc4a908331064253c4a710711ba63748a3a886f10dc52348359d2620d627f8e94882325d4208c6dd08231e54369440d9c3a103670d840d881a104670d841187de3872206c94f1485068620681a1882228da0a4c367029306840a4c16902911e9e51f87a7832e11ca22bc9f308af291422bc9f908af27d422bc83508ad000600087a691db0d9c476c42711db053c0a4463d86c618f2336c3670cd91bde52286f789061bda333c667146d23961b2860a91c7291c471ca0b11c72834471c5991479187e30f8a368c37186c51b45ad86ca16b2313c627146d0bce17682f385ca0bce17988e388f62902470c9f311c325cc4ee48df9806237e35a8c00898f131c524411f874a047e55983a680b328dc02cc06300b3016408f48dd80ee237605183a291b70ea446dca7707451ece49d87b395da250a3d8ca3b0f631ecc3d8cadf0f61002641b80098012236e4d888db92d628b222ac455148917a62f48a408bc3178451f40b386da02ca237c46f148d1f563ea8a3c8fa31f4451e47af8f5e) (ReplayFast.packedGroup 6 0xc725a4c16d11a52d1e3298b47919a24e20d1c2c5073d017e0dc805f80be06fa0cfc19f0347068c1854847908e28fa5a2c19714912d0e0d58b43835a0c2a5a0c4cd16832a742684b3f90922cf66558cb4839728dc0e5c1cb167b171439c47eb8fda1fae3f5835a967728ec59dc78316731f7c1e54ad984ce2b660cb81b885930b24523413d876a04f609e83288c173684305c60b1b450eee4a68ad8876b0ed41ddc3bb14a52cde3cc8b379416276a59ac79914792cce6018b338d6a3002552ca43154b372c552c63715492cc62be8b318b0224fa597ca3f165f0694597c27b04b92cb673b8b2d9cba3982595ce6d165726547374b2989ca2ca60cb8b2789922c9e56384ca964b28fc592c267164b065c2d145c38676170e19e8a528b77170c2ddc5bb079d2c8e5248b2389ca2c8e0c784cc96431e24590c791164328f4590c1f9163f09ec2d14b1d94822c764378dae8f9f0e1c3e7c9010f9f18a458647cd8f9e1f3657e87cc8f171e2c51d4b1b892a291a58cc3ff16330d3c1cf4b17901228ea485ca45121727c4485c8550df9002e41a800b9216002e0058b1798e60762005c4a700152c3e5248b0f9c7e2c3e21b8e40906b309441ac835161f3094587cc2702a920d652288358dd2309a2a1c83514910fd62a183f5807a0fd2586ced1097d2c263298b098c2617c2530ca3f14c302e4530c28314c12c1e0cb8b0789f6134a582c87f18c12c065238b01858e2c0627d846e95f706540164995934e26564d2835a83ab07544ca46f1947e1bc605c86f095f3026c57cc61907452bd615f8af5875a236a578c3e107b12bbe3298aef8cae0c72576c04d005b00b445a4aeb87ba2bae301839295cb282c572c55307512b7e56d868c942728f4509c60d14252b763588add8d66295215bca43056f0adc56cc6030e011a6656e86988c0b0f74302c6030c0928365068ad995b626c256bca3715af0d6c56bc5c70e712b5651b8ad58d5a2b5630686a4808300ac020c04111692b4e27e84d295a3184c47249b1947626c63ee89b0941b28ec506c7dd141b1b8c3b646938d621a4e408869285871a9c161c2c30f5d255e51d8957902a28321f7c3ef12af255c5214689806222d2118c233046308c43444acf946e2b3e30c85de8d731c942d5407d811601f235bc6b90d6f1adc52a4a59848e2962566ca3f159b099c566c19704b12b2e5248acb832e2b2e26e84c894633704518cdd9146337ac5184ac589fe225251cc5470a4d135e51f84d784f628e21a6c76706b50a361a6830c848f0a34123c24709ad2b0e5238ac382ca2b0e24185aa8fcb335c3f2c7e519b113ae2758aa8958328ac558c5330ac92ab651d8aad8fbe2ab630083da955314d41ce4aa59ba610666f38dfc87b728ec1edc7ad07b72bc43d7410387b6040e08184189547112423b4a9b9b562a5e6bf8d948eff32143bfc77f190d128e36f84a3902a128a54ace6d152b269c73741d9990a07660ec8c86952337cc548c3bf1be92a3e01981c09517291c545c3e315172ac423b4a899ca23982542ca3b150b290c542c28f150b18041504a8189be145253dcc8514f71de46434a79995a32d253ac28304b11bee2e7831c852f37cc14bc6fb1be90a3e14b828f851e2352539c2c508dd29be5238a6f8a7a29be23f83e294d307cc534c1f50615299e13b825894cb02340594a639482298e44a8a6396120d72530ca3f14c3099c530c18d04b1297e6428a5f8ee2321a52eca4714bb397452ec5ef14bb255452ece6514bb39d451642ab85560c2a515c47f14551b5636a86d2946324d4518c97b146324dc518ce131463252c518c53b146129463ed8a5094b7174451b4a5984e2235252bc6d306390e060f0838094a31f8452a4a4f9bd6380203ec07d119d29367008e12949734f4525c2b51a7d28e60d28254946b13ec26845d984fa176244dc85f113528ce3ef87ac94632554518ce47146328b4517ce53145f399473a43c5878a0ca2516c96f145b2064516c387145b2404516c4df145b18a428a46f18de228fa515c47d14a51bc613386f0943b1f7c1ad4a1b8fbe18e2500ca01148d0a161428a5294331c2c50cc70f0639285e65a8cca90fb21f45244a138fbe1f4a506c6df0d4d280623e8a0189ee11da4ffc5f70be127ee51f89fb84aa27ee54b825a93f328f44fcc6ed13f31f743ea49f7949227de0cb89e9949227a626e86f2936720344e54873947a21ce2a8887382de21ca29bca010a6f14dc52147ef91521fbe4528a548fd320243f4c9b310090ad615b82b5856a290a3b1c7630fd31fac3f4c7ed13d11d8e3f487638fda1d8e3f787638fd61d8e3b18a5493d3229c1ad49d989ca276601c830e93ab0c744eac9bd079d273640489cb8e1a20120e0c1bb03832a340e049c9822627264c781ba8d2f063c34b49c789fe271e27d858a93831c744e0c197090d26fe30689bf8d5a1aaa4dec71b137b1c6418e49bb8e3a13224dcc193061526de04d89b781321a7a42dc85310b7216c42749b5880626d605d83d8847b162c11ec895047b0b6411e49b38e2a26ce389831c884b109c212c42506151426523850982de14262a8850987a6142644c8509912a142616485098a1211ba4d8c6e30f5926b626d887c934314dc4d0c53113c1077e2a481df8aae276a0edc1db03bf077c2c7499f83e605224cdc437133710844cdc4311337)))) (q (q (ReplayFast.packedGroup 6 0x30264f08c078b022922602ca37180b023408d4bff803e2ffe00c858e97fb21544734bdb97b628f23e6c7cd14792fee13e8a3c97f327d44f04bf7941627825fac43317eb10d41854bf38f2227725f8c0c9119d0a9638882a497df1b643534be98c9a2f9e4128be78f3226ca5f2ca3b17cb180c5f2c8150ff92f8e5248be38ade2f8626d84c897bf384c29d4bdd809e22d206bc0d706151d7e3b5875e97b709f42ae46eb850227ea36ac6eb0da928e60fb8a3895fb28ec57ecafd0d4d2f6620283d88ab725342ad4a6b819229ae066830a823b28dc08ec11b023b29ac08e4835906a252a5eacd771afd2f4e55e8bd38696294a5e8c4e117a3143c5e8c6c317a307646394bcf89ca2f3e2e181ec979b253449f409d946e027608d809d94da02725a6cdfd0c632d34318ce0f0c6126764ce8e6e825f04bc5e6c6b5146d0d363b5834c979713f45234bc998062f266008bc9825e2f265998a3692db392c4b6ce5112db399c4b6c96d179325bc5e4c38717932c345e4c62917932404596cb2d10312936526853a869736841a5c34b1b452f1e42a884e957b368c55ec3471b4123f66d088fd957a368a290c8fd0a412f165248bc589ca2f1638e84cc977f29045dfc965177f174444a489b9482226e4ae889a8af715ec5dfca29147d2ef651b8bbd92ca1a7a573c96515cf25344a246a9947e1aa624386a995ce1aa23e8c7d30fa32bdc3e845378a6e28ea5ddca37177709f408d4bb18c8e2ec62fb8bb18f0e2ec25dcc191177306541854afd95fa1d320a0c14106512ede51e8bb799822ede4368ab399963382517ca47145f13f4517c475145f2acc5c4431b969628ba035c88900d70c6c035c06b023d2c763eb8b1c823304644c74ae988f62ba657485a8976b250c5dacae912710eee4fa83ba94cb0eec5214221845608861108a5288ef1584532410d88de04360868476976728ec5d9c7dd07b523064608bb3918a0c725d8c8c51763185c2f84baf835a2ebe0068baf85e22ebe0178ba8880300bc1874127824e1006094840188021582424cce7109321245d7ccc119952eb61a98bad8a921bfa557c25d155f29fc12a432f94820cbe198832f955e0cba312c625146d2eae22d8bab88ba0e7a5d4c30b17531c5c45a4ba78b9e2e9e3878ba58b7a0f3a5d1c1a1174725940214ba186ce15ba5cfc49114a52e7645b8b9d929a24ea5cdc981062918f6387863c8e5328f4394c5510e512e660648b94972f335c5cbc7eb19b12dce13381ba95572dcc49c41ed862607b6555831083d307a40f6c1ed14a52e5604a88ce816b02d45cac0b706152e4e2428a4687d30fa45294b9182262e4643a8328971f260449f4b8d9696394a2ffc5ff06b525c628189709717291c5c5c4fd08dd2e265238b8989fa11da53ec493148d045e33081178cbe0c7208ac115022f29f408b4b878592236a431c88110c7213c431c86110c7218c46d4b85874a2e1655783a282a3053c0a8c151112129c64408a5c871f290c1c7c395071f29c41c74b8385620ca2315c0510c55200e4018a449703202c51d4b7d89ca2df2579c99515e7000c1944707927e1c1e252870690072244401caf310052dfe0018b7f87720ca25bec03903711c0e172870296f727d43534b79808a0ca25bbca4516ef0acc39a4b7588f62dd64ae8b739106201a5b8c80b14752dbe1f689d896db0fb45af403b8076082a3eac2810fa9064e0c98a3a96d7282c5b5ca4716d72d2451e4b6994762da60a88b69829e2da63538b6993e62912374c1550379064e3c887fc82c305840c9c19311a5046608c86e980ee04520aac1550dd31ba4522410b96ce042e021810b82160ca23c5cd8b0f1736b43c5cd7711dd16d62da87fc83f31e2c0fcc1f914792d9e51b8b6782462d9e047811a96cb28fc5b2c57d16cb031c56641ef990a07be64381ef83ce07be0f7832896c7102c5b1c099073d1cde356873696c30acc5224b5f85662d7e26d830e96bb06e45aec0cb03752b8651b8ae1891a2b8657086a096b717442464b59824e2d660948a5296af0584469499786a2265e1628996828b05141944b55905227325a9c58116a715dc4ee4b5180622d460ca81b8862b0c3418acab706292c3e5218b0f87162c3e55f838c94bb259452ec65912710dbe1b7835a856f290c15bc9f5056d1a6652186998d32235a516ca3f145b1934516ca251119150e2a18a2d9cce28b64b68a2d965a28b2518c63f096110362a1840d881a28c65878a319b6228c66e18a319b5628c249bc54314b9241e2a18a2c9073150c41c4835881a24da290cb0f0a43103429047f18a861fc2318c40d0c61208641a89068f8f292c41044e79496139a1fac83507eb0fd43e3c7c719f114465258510923f292c48f44a7906a129a1fec83507f906761fa819d906a067205ec835017912a641a84a9949612a61fa84a8909720d4425c3f51095193e41a864f87ea193a271c3f509c720d4271ca4b09c7138c6de480f87ea203e41a880e969f0fd45a7c835169f1f1c679450f906a143e1fa850e89c320d4270c3f509c1131641a84c587ea1312081c83502070fd40814623906a188e1fa86238c463332486c00b121925be2a1896e89e3150c27849058a86241240cc5431031254e587895292972c3c4a5453b881a14ea29fc40d0a7f386429f4b4d961e39125a5cb0f1c8d192632286498c92) (q (ReplayFast.packedGroup 6 0x322e047811e911b28fc446c80b11190b7e39282de991328fc644c7911119320e6d08c838e96368a640c099157d1f5e6d787d78fae32066d08c819b46320661c8c819afe32064508c81972e31fe2578c7f99c233da63ecda1181f303c6d14c79877e047a1a8c351061531de1a98c6c957f2afc1cf4c758dee31b255fcabf074131c6050832895ff2bfc4ed4c6f954a18c2261ca450987108c2614c6d8b1e31b657a8c6d874a31b6047832898d7253463543bb8776290a60dc87118350e560a7844e813f0e3404fc09f072931ae30188e698d3290c634c60318bd292e0b688ec895f292c25747c794961f1a26aca4b09a9246e525891a880f292c20344a9949612a2271ca4b09c5319e04c8c67823e319e021858e98cb282c632c78913b5318e16385e898bf290c62fc9f50e012bfe57f89e495cf19045734c5d948631761948c5d8b1e3176156839298b707e46054c598e5231660f98a3c98ab291462ac30b18ab053c62a4c578aa2315e04883a286df0dbc1944c55948a31562128c558e4a1152629c4db14912b1627d8ac498a302c4628c0af037d1cbe51d872f8c061cba627ca3f189f09ec12a4c4d948231364b2823c989714bc1ce4bbb946e2eee04c8bba91771bbc208435786ae22ee45d8a4298932924624c42100df1374266406980d201be037820e80e301a4038c071073d311e1d48c47810a0e7a494c5451253154c4f143d987be0f661a783d8920f27d4483c8b113bd0c6e6bf831b9b360c6e58e831b92420c6e6e1831b92520c6e6eb831b925a0c6e6f5831b906a0c6e700831b92aa0c6e5ef831b8636241a58ecd9b163931161a78c4586ae12922cac8b70b29310e01c8ad8988318fc620c80b10092c366e98b0d9bda2c3649a8b0d906a2c364aa8b0d92de2c361c38b0d961a31063148c419202310640c8c419cea31067328c41971a31065ef8c419c0231064bd8c3f90ce377a53ccce514f3212453cc86d14f11f5612c87d58c761f5261eca91187b0a5c61ec0030e49288e3cc8a23944630f650489e0987729f461dcb1b065110de21b8a488ebf17243af47eb8fd628ea597ca49165f1394597c197099129fe51f8a7f965e29fe53f84d68f0332143c0c781190d30e66d08c399156368a61bcce3186f32ac41d4c359c9639424ddca49137713944dd421596360852619c8831867173c2c54a35949228d651a8c3395321a6a618c5c918631dac3ae4c2f93022762330ca250cc30604330c17f0cc319845ba45ff8bfe290a579ca2515e71e445aa421594fa2bca060ca3d018309f4060c2150183030410740db81b6228a2ffc5ff0af12bb651f8aed8f322bb2616ca49185b1394616c1970de51b6e13e820e830b06040c2c1850db71c2c36dc6db185b1bbc6114b8b81420852336c9750cd929b65238a6d82de2e2a198ca4106630cd4198ca6d06611d9e3ca87678f2e0c72384c6df0e131f74384c7670e1130ae5208c2b8a0e30ae028832a87d30fcc1f44c299696276a525cd051497207468140bd949602f605e8c29954231ea05ec0bd19252a866428aa1990e2a865508c72984f36e4613cb4b1b6d2e4e7368b93972639ba612ca3b184b27cc3534c23930e295a610ca3b18431e44610c9f51843180c610c1551843202c3534b45968a30864dd8a3e95db28fc576c82515db1c742434599948e16662a3859891272904449c9af1127229c4494a35886228d23c9c19b15d919563c98a3a8ca3194432ac655063910e60098439801e10e65238439887230862a38c2182da0f8a60fca3b183f27d460fc78907b51cbe51d872f93ea1cbe40a872f8f2a2fba395c72b0e5f1cbc3534c1d98c2307640b8c1d991e30766488c1d83b23076639851c818f28fc063c0c7183b099c31dca3f0c7718ec12c494f9486253e4a788d48bb3176451f4c1b85860d6a60cc65d1833169c49c4c178c7e20122e9cdfd0ba737fc2e9c8670ba7377c47b40538ba6014e0298a36982b00f41e74b4b86ae2d2e45b8a42959f10cc567c43501a9246651b891992d22b3a0f0c8b7123107760ee81e183c2163a553c8c3154f258449c4a83947e2a0e33e8a839506097248cc9f1163d243e48c890f921e2a9e66b8aa799b22a9e6678aa799862a9e5538cc08dfb291437ec9f30df92c7e4ee8b1f960627924a9ca3f12a7069458f494b946e252e5f5894b841a040a3a0c741148d14fe29f895289cf14fc4a544af895e139a253c4a71925292e05e8c9492a72d2c4a9451396963952288c5110a27292c289c5131b11304e2888d848a7714446c140d79c2a14ea06ac0d501ad190e06986438c8628da32ec0d30cbb197451b481d903a28ea32dc0d30cb7196c51b4477804211da608c3ff18230684608c40b1823303451b497192e229220b0c14b02c128c651f8a31905228c20e5c1a903952bb605b8aec96532ca45244a0d941a28ea34bc697149126263c789898bf626220d3c2f1034d26b652489ad85da26b241fca47107f151c41f499785d6265e21989968c7b172c31e4c0f9142303e3a58c0f91560dba5cfce6d173f39bc5cfc295173d2abe5578a3e95f7030c57d4b4196822922304c7870c1317d4304c6090be113ae1f584ea88e3291c238c10708e3050c23847138f1a1c4e36c87138e261b4a24cc4991491205e41088168c2f17e430bc6170b5930364a68c0d8c8224fa605cb531491) (ReplayFast.packedGroup 6 0x303e6ef8c0f9afe303e18d8c0f9b2a303e5488c0f981e1032699c6c3196d34c6361883a9a5f37cc697cdf51a5f2a441b74d2d90f218a264ccc9911e934ae6c08d9486df24541b74d299076325a693cde71a4b36ac692cca71ba532264058c889a473214691cc871a4707bc691c36d0ee134867288d219bce2d3267bccf7095d05161d48145988e051268fc0371a3f0cfc1894d1d8132030261acbd7186b28dc61acbeb186b2ccc42547cf9bd61f3e49a87cf92f61f3e41a87cf97be1f3e4aa87cf971a1f3e73287cf9cea1f3e40c87ce95371d9c2ca4137826e294a442c0991109265654d8ca69137212c64b4651813618922e9ce6d0ba7265473745cd94821736450889a834f37540d3cde7034f174c0d3cc351bf902de02580b7816e069a1e7c651079f0c741e7c5cd079d33e63d78cf98f5a33e640e8cf88f6307ec0b446df8dbe1ec228cc5191a3b157c68ec0a9089d045604c8114931318544c44d1b91de23d268cc7851a331e1c18e4d17822a28da3f9ca3b0fe727f43f94d1599ae34566598cd897f728fc5fdc1f917f71e245fdcbfb04a91b6e36d8a3c9a27119425a4d119b4234463f78da28da71bbc3694279914609e622982798a6e09e2687ca3f1a1f13144464d0d8dca2bf22ecc64d0bb319042ecc5d9146d2b566398ad49a1725944a04d09845e1a3a683c78914750ebe4fe83ae9537363454dca41153735dc54dc86f15352b564078ad49a0b173c1e7498390aa260a5bfccb306512a062788a8190f22a0256bca9115af0ca456bcdf315af0ee46fa4ad58d862b5658280d295a32b5456b49e59be627966fa89e5952227965bf82968bf317e456847718ee227963bc835a8aaf155c4f2c54713c9340e66b8ce09a0327d451d428f85d20a3e147835a807f340451f402b805600fa680c2631a0309cc12e4cff9be633fe1db8df499f305540df47478ba21d1a67ac9fd141933ce6ea8de691e323c464e4cf18f0e2b4264dc771037531e6450835a94cf22b4533c95d128122d651f88b584c6299a191c031064722d4191c323062530d631b8dc880cb3004032cbc900cb0194194489f8fbe227e3ee889f94a2227e44f835a95030e1c540c629150130562e78c14920324043144c27929a309e4568c268a5314a461ac52d14a5309e3208c2792c225025e8c8ad17a325846064b0d90c217a2424cc9b18f10c6e613831b90920c6a49bc8491619150e42485438a26150e2a18937926e30d2069cc9b01a7034c5e8496d909225b265fc8490a851036613840d90921032654c849126d23d661388f487eb034c1facc9b07e924ae613892a8c6b309c31a419d81a60672425c0d31097326c425464f81a6193e64d864e901f034c4074b4f81a62d3e64d8b4e8a1f034c287cc9b0a1d138606984e08207034c08146c399361b0a311cc9b0c47034c311490d99362432005cc9b0017002c654cca9197d0e1e42483868c5321243144ca7984e3702652cc9b194d236664d8ca48ae3309c6e142dd84620b762b882dd86b60b7616e88d8807f00fc45a4579858615e2675c2e90b8128763ee8a1c805300c401444e3829e234a13cc1550d4d04ae13c812b825630120afc15f11a50f961f289d88953326c254cc270953034c254c4a909c723d4271ccc509c51f3e42487cf920a1f3a4cacc3b132b0db44ca4ce98b1e290a673cc3b0a2d29b62a88a6c847b174411ec26d0479214642884ae99bf00e466a4bf393e62fca66ecab50619336e0d08cdb92c20e8266ac14f19ab13b40dc439386ae0e4e45b839298532784614cb151851334e3a38c9e999b28dc666c96516b533263098c9e998f13b41864b358aa22cd2662cd8b198b23f46c64849948e212675c88498aa63aea315ccd1109107763158a4083b7076c0eec1dd01f532f64de8cbd90522012351c09b0d47023c3514cb38fc632ce1148a3c8b831a9c2e0c5c10f5d05a60a78168993b290c64ec8ad193b253446a4c9b993632760fc8c9c99632924658c4e510f92cfe51e8b3f99862cfe6678b3e995f1234657c675079d328e01b8ca3867e07b2650cb8d1cc9327e4408c9f91060c72200c3ed080110265228409856610224dcc19b137132664778c9791921f1a649ca4519270acc649407b812e01ee1aa807a89d709a42754c95947e325613e8c9594d627ea649c53111452e9e159831691ef192c47bc883174d148647b852098f3034c63cc1ef18f32f245e84bc399ae2f0e1128cd8956708a4559ccab15673364559ccb515652f0613e8bc1832e2f061338bc181722f062bb8260970709f45c1c0b9164928465208a11881628460288a10942b292450ac429142b15d44d648c1863a2306460884e94232904508c50314230b9419543d981a60f6651b83d997d60f6659984e0841b0f64069cbc101a72f0c069c20d01a7034c51b4655996e19566658c3683f307e432ac655147d1b6e04c86da8f1f14ec6cc44c58f1a13163c7831c87b313141ecc10307b32ccc5f640d581aa0f661ff83d88c3b065c20ac4e509950c1e13783078f7e0c1e18384158c3a10565088415882a28521a2c2b5068b0acc1dd413182620d161a2841e80cb0174032c065062524460478c7886df0ee41b7c91106dd16b604d85ad813216b62d68a3c8b3f29142cfc3290b3f0ac42cf42df97060b7e2c782df85be0ca2646c2c7191b15445b14c8b8762))) (q (ReplayFast.packedGroup 6 0x368c4b6c96d11dd2b8e51b8ae399922ef23cdc79b1a0527e631789f995c627e266fcbb719ed051e0a38a529463202c5184c919b1632466ca8c91948232462a18c919922337e3188cdf9b42337e6d18cdf9bfa337e4508cdf9bce337e66f8dd299fb040c28e4cfb9b3233e66d788d883cf024c4674137995604de51d81379b1604de52081379aee04de630813783ce04de4778137826e325a66fcd8b19bf290466fcd7719bf34e466fcca519bf368466fcda319bf20ec66fc3431ab1079e6bb81e798c2079e47a81e783ce337a648cd99192336bc648c571192324b46484cf18f063102652cd39194b329c652cc39194b23bc652cb97192d246651b89198ba22466417891899233654648c8d9192334e4648cdeb19f530de51d8c37995630de4368d28975f29245d7c577175f28fc5d7c57b175f28ec5d7c791175d30ce1a98c3381f60e9260dc65f1837045c60dc9bd11752ace55988da97f723bc5fdc63117f723d40ca4baf947e2ebe326888c8f9f2f043e745298a522912495cded1c01047604c811c83d732140f5c1eb190d13c673884f08ac707f42b14879811a345a2b1ca3d0ac70a2c2b1479b99861e6e51e879b98361e6e43c8c368bff07342ffc1990bfd1dc669e8c848b272ee42c942159cda085610a8e6e8ebb32143aec771190d06262e2875c830b06240c2c79b0309246e008891b801e2eba288c91b0a21101e2038510923f246c48f4505880e247a1c3c3870a09137e1c384de8ae315c44954bc18ae2376246cc5711bad129e2538ca4817b02f465244d599fa1352291cc9111b10b8e2a98a4685bb0b7452140d585c6035228cc5230a312bce1ed8cf8877f0efc51f4845908a28fa4c1c79117f522be45789828bb319742ec4aa583ee2f02536ca6d148d187630e8a48917330cc52047b18cb22bca36ac4370dab16042674477803e11da2fdc8b90bf510be21787b08b5717dc67841a78e161b5207ec5ab148d014e02980fd850203f607e848c82c310d40b0405580a601520acc15502b106560d38aa4805306540144323832a0c8a3e3cd550f8d0ebe1d78a3a851b00dc1464b4f969e1f1a6b0c49d1ac3126c1944217904a085e3c1880480f3083c03cc079042d34866708850949b37b4526412b825628da257cd210ca90fd61fa84ae9abf191c6afc64b06393576361882a9ab720ec6accd230d8531ae4fe8c6a9aaf28fc6abc27d1aaf07dc4fd4d5599562d3a540ce7115032064540c7f1150110661228419849a083a06bc41901ad307660e88d8994f36b46534d53904a1aa2294ca2b0a51337e6558cdf9476337e47a8cdf8952337e6d08cdf9b46337e61c8cdf91422e5a0c8c2670323064466f4d219aa2338265fc1f9197f1e244394c47988e0ea257cc4631cd92ace15f83289297252c559c20d156729845eb461b8136186a546c8db151b0ea4546caf9151b06842ef45298a52114243cc6c310f3001443ccab303dd18a66018629826630020f3cc8503cf321c0f3ca5f03cf079c305431b9aee0c6e6bf831b9b2a0c6e18d8629906a18a673686299cde18a654a8629892a2a32278c4f10c531fc4314c3870c5321e4314c5050c5318a425f445188a22912546cddf151b2794546c60b151b3804546cdab151b2f7c546cca7151b2e34546cdd3151b348465f4959947625663018959929a256657e89598cde24ea228c8a308a32a342284029819a00a24a3c94712b325644a14169831605a209bc7c7026f2e5c09bca7b169d04d66008135826a04da3eac7d51aa720743d74d5190da330a6a7ca3f1a9f2abc6a7c5931a9f030c20d4115822a28da3b1ccd70ec71d8c66c4b7f99ae2dfe66c8225844a2dfa3d8c18b0f61306e6618c1b99c2306e61b8c1b98362e5a464c7c711932324114ccd704533364114cb97045308a46a7c2251099353666b8d4d99b235361148d4d844a1562422c8271089352e2898e649a9300f4345426184c60982452cda1114b22946d1496d914225b61a1896d8f8e25b6691896d9a622322424cbd710933184424c96d10931b0c424c0051091351e52f860a98f3368463ccda318f330e463c4c1b94f61b0a2e3c5c715c11e1e51d87878f0e306e3238c1b98363426684868a91fb28fc47ec71708e51e2e653878b91fa1e2a6a2cd951a71350e6f98d439bea0ede1db8d43877a294a57dc94b15f7083457dc10315f72f5c57dcbed15f7043c57d4cfb9c0233ee6e98cfb97be33ee6f38cfb8a7e33ee5a6854294b333ec26a491d923a296261dce6d187730ec73743bf8f060efe40587fe86df0efc1b741a38a8a068e18581a38abe068a623cc470283019c0a04c8f991e23626a0c46508b125b65eb896d98c225b6361896d81a625b652f87d8926f064452549359c9624d66ef89359bd624d649a8937906a24de52289379ba624de4bd89379bce24de5ef89379c9624de49b896d971a25b6736896d9cde25b654a896d92da350624a8d4193ca2d3269fc08f1a7f0efc1d04d3d8bda321a69dc091043517ee2fd89149a7336ac6534d3793ea34de3cb89dc9a6b00e45b9432385ce0c8a607cdd31bcd24563c38b08881b37cc206cdf5081b2b5c206c3bd081b0edc0f4431b9b320c6e490831b8c6a0c6e6bb831b9bbe0c6e6bf831b863610366ca840d9be610366fa840d881a245648a8c0f9b42303e6cc8c0f9242303e31a8c0f9aee) (q (ReplayFast.packedGroup 6 0x51e4b681479782051e6f581479c02051e5ef81478a7e051e51e81479476051e3c4814793e2051e7048147929a051e506814792b2051e30181478c16051e50f81478542051e57e81478bc2051e3f081478fb6051e33781478d86051e4a081478c36321a073ca4501cf0644073caa901cf15bc073c71701cf0d54073c08101cf2b34073c39701cf03dc073c0e7028f14cc0a3461b8ef617522f0cea70bc333042f0ca3d0bc328ec2f0ccab0bc321b42f0c83b0bc3325c2f0cbfb0a85176652d8bbc8af329242bcc4fb0af329042bcc5790bb3289444545cd869e17361be85cd8752173646d85cd8c360e8a2bcca3d0af329242bccac70af320942bcca3b0af3202c2bcc4bf0af319342bcc5190bc114a604a811e8a330bb459744bf85da26ea1c3c387097d0ede0bd8a4883fb17341ad41fb991e32d20bdc17b03f7065c0fdccc9147505ee0bd81fb82ae07ee52281fb885207ee26e81fb975e07ee26481fb85e207ee52281fb89ba07ee21481fb8a3207ee2af81fb829e07ee46981fb88a607ee2328a4682f7055c0bdca4502f710a40bdc4dd02f72ebc0bdc4c902f70bb40bdc2fd02f71bcc0bdca4102f7058c0bdc17b03f725340fdc5d914cd05ee0ab817b948a05ee214817b89ba05ee5d7817b899205ee176817b85fa05ee379817b948205ee51e817b82c605ee4ae817b85d605ee178817b929a05ee48c817b976a05ee533817b8df205ee32e817b947e05ee45a817b883605ee541817b93f605ee40e817b84d205ee140817b82f607ee52381fb948a07ee21481fb947607ee30181fb929a07ee51e81fb948207ee4ae81fb89e607ee2a281fb93ea07ee29481fb8e7607ee1bf81fb941607ee3c481fb943e07ee51081fb993a07ee47881fb8af207ee3e981fb91d607ee2e481fb912629420b1ca4702c728ec0b1c16303f7065c664416389f6058e5208163876e058e5d7816382ae058e52281638852058e26e81638992058e0fd816385fa058e176816385d6058e5f1816383fa058e3c2816382ae058e5228163975e058e214816389ba058e264816385da058e27d816382c629023c2cc950f0b0f9451b43b7975e0ede0ab83b7948a0ede21483b789ba0ede1db878586d21e161b5878593721e165f18785829e1e1628d844e876f0edc523452d820614b65f683e5929a0d721dbca3d076f2ebc1dbc157076f29141dbc429076f13741dbca3b076f13ec1dbc4f3076f13e41dbc9f5076f15141dbca41076f0edc1f2ca3b07cb0f94296c19719910f9627d83e594820f965d783e582ae0f9652283e588520f9626e83e589920f9617683e5944a222a1dbca3f076f065c1dbcb2f076f0bf41dbc2ed076f0bc41dbc2eb076f106c1dbc527076f1bfc1dbc789076f14b41dbc94d076f180c1dbc35d076f23541dbca37076f2a0c1dbc81d076f098c1dbc279076f0edc1f246d794761b5e3ee86d78f0a1b5e36b87ac83f707ec52544b9959612e610084b88df72b5c37dc40d151d1af636e876c826b04d460143f590a20fd66a883f48d1f1744136468b90160f2a33ec6590d7917061768cb08b5b02ec5ec40c7947e031e0cb80c68a2b304c6cc450d9c02143629d850d99f637aa285ca3d0a171bb4285c7dd13f112e60ff856e87cb118c46d43c1937a295a1aec6411a150bbe6ca82ef992e36020aeca4102bb17240aec8ab14c5015e02b815c85b72d74194425785da0f92117c783045f28743da41579492055e0ab822f958e291a003cdd3000f34e4003cda1000f368c003cbd3000f001c3f74157929a055e0ab822f8c9a08be285822f949208be117825785da095e512893a845f2ebc117cb2f045f332451d4163944a222a0abc50b02af29240abcbaf02af058c0abc15704ad058e28681639476058e52481638a16058e5d7816382c608be5638a4682c725340b1c60302c727f40b1ca3f02c7065c0b1c4e502c713fc0b1cb2f02c730b40b1c2ed02c70bc40b1c2eb02c7106c0b1c51502c712940b1c94102c7299c0b1c9d102c7274c0b1c1a102c725940b1ca3702c72a0c0b1c81d02c7098c0b1c26902c71a3c0b1c68b02c730940b1c3c102c700f40b1c22f02c71ba40b1cceb02c717040b1c16305b7215c16dca4705b7216c16dc8e705b713e416dc54505b70b6c177c2ef06bb30cc1aec35d097316b437d4157947e055e0cb8157887a055e5638157887e055e25c81578852055a12bca3f04af099c12bc19704af2cbc12bcc2d04af0bb412bc2f104af0bac12bca4104af095c33ecd4f0cfb197433ec0b90cfb0a0433eca370cfb259433ecccd0cfb19ec4a04515929a1456301851593fa145651f8515832e145632e85158c82145632585158c8e145633e8515946e14564c38515903a14564c185158782145618e851590aa14564578515909e145662f851591ce14565238515859214561a98515876614562a288da8a1b2924286ca410a1b13ec523450b9a06142e524850b958e291a26fc4df0a290c8e37486a682b728345684157947e055e272815789fe055e01c8157907a055e13381578e2e055e621815784ae055e5b9815782ae056e6a7815b96ba056e0ac815b8646056e0e4815b82f6056e0ad850b8a1a142a681ca3b1a072ebc681c2fd1a072cbc664ca3f19931e44664c80b145912c651f84b18f0612c641284b092db35dc4b6cd3912db329c4b6cda112db) (ReplayFast.packedGroup 6 0x58e4ef816389ca058e5248163944e058e51e8163947e058e5208163832e058e264816385fa05064a681418c2e050653381378c96261a073ca3d01cf2924073c16301cf039c09bc4bb026f12dc09bc4bd026f12ac09bc137028320940a0c799028306540a0ca3d028329240a0c163028304dc0a0c799028320940a0c0e7028327c40a0ca47028313ec0a0ca41028305e40a0c57d028315fc0a0c6a902832c7c0a0c719028325cc0a0c1411475065652281959a020656610819588a606562278195832a06f62be81bd8afe06f635481bd963e06f64f081bd8e3206f652381bd8aa606f627d81bd8dea06f623181bd948206f62e681bd83f606f631f81bd8c9206f651b81bd85a206f620181bd8d3206f669f81bd8e4a06f603081bd806e06f61e681bd862606f662381bc83f7223451d419582f206562f38a4082f3289c44541418c92223209bca47026f292409bc0e7026f28fc09bc57d026f382409bc581026f33bc09bce7d026f12ac09bc4b7026f12ec09bc163026f3a9c09bcddf026f318409bc3fd026f31cc09bcc7b026f330409bca3d026f02f409bc00b026f13ec09bca41026f362c09bc13702832f5c0a0c94d028308340a0c4a5028314740a0c6470283192c0a0c6410283148c0a0cbed028332ec0a0c8490283333c0a0c90f028319540a0ca79028313540a0ccf7028314440a0cc13028336640a0c921028305040bcca4502f339340bcc6f502f317bc0bcce5d02f335dc0bccd7f02f32c740bccd9502f315c40bcc7cf02f334e40bccca702f336840bccda302f3182c0bcc8ef02f30d0c0bcc7e502f3297c0bcc065113505064c381e0826f292409bc4fb026f362c09bca41026f039c09bca3f026f15f409bce09026f160409bc56b026f33bc09bce7d026f12ac09bc4bd026f12ec09bc179026f058c09bcea7026f377c09bcc61026f0ff409bcc73026f31ec09bccc1026f28f409bc0bd026f002c09bc267026f30bc09bc4a5026f35dc09bcb6f026f00e409bcdc9026f2dcc09bcb5d026f103409bc137028337240a0cd77028333bc0a0cea7028331840a0c3fd028331cc0a0cc7b028333040a0ca3d028302f40a0c00b028327c40a0c1e1028339740a0c975028325cc0a0caef02832fb40a0c103028314740a0c523028332ec0a0cccf0283243c0a0ca79028314140a0ca59028314ec0a0cd99028324840a0c635028336640a0cdc9028335dc0a0ccc1028328f40a0ca3b028332ac0a0c86d028332d40a0cccb02832edc0a0c7d7028333dc0a0c8d9028335fc0a0cd95028325b40a0c935028325f45324137948a04de72681378bde04de51d8137995604de4368137997204de4898137999e04de28281379cba04de672813794b204de29d81379b3204de49081378c6a04de4968137906a04de4aa813792de04de1c38137920204de40c81379cea04de7328137971a04de5ef81379c0204de6f5813791b204de6d781378fae04de3058137999604de52f81fa81cf291c073ca4901cf15e4073ca3f01cf33bc073c4fb01cf362c073ca4101cf13e4073c4f301cf2b1c073c16301cf3a9c073cddf01cf3184073c3fd01cf31cc073cc7b01cf3304073ca3d01cf02f4073c00b01cf39f4073cd7701cf1464073cb2901cf3824073c2fd01cf14b4073c51d01cf148c073ccbb01cf333c073c90f01cf29e4073c50501cf2964073c53b01cf3664073c92101cf04dc073cd7701cf33bc073ca3d01cf3304073cc6101cf0ff4073c0bd01cf32ec073cccf01cf29e4073ca5901cf14ec073c00b01cf243c073c50501cf362c073cd9901cf2484073ce0901cf1394073ca3f01cf065c073ca4101cf3a9c073cddf01cf099c073c03901cf2dcc073cb5d01cf28ec073ccab01cf21b4073ccb501cf332c073cbb701cf1f5c073ccf701cf15c4073cd7f01cf3654073c96d01cf2f04073c0e7028337ac0a0cdc9028324cc0a0c97b02832f7c0a0c53f028306540a0ca3d028321b40a0ccc10283362c0a0ca41028335dc0a0cd7f028336540a0c96d0283377c0a0c97b02832f7c0a0c53f028300e40a0cd99028324840a0cea7028339740a0cc9102830c6c0a0cdf302832a440a0c40d0283392c0a0c141072f0fcc6634195948a06567268195971a32a209bcbd7026f253409bc35d026f2fb409bc849026f28ec09bccab026f32dc09bc655026f21b409bcccb026f33dc09bc7d7026f35fc09bc571026f365409bc96d026f2f0409bcdeb026f24cc09bc97b026f2f7c09bc53f026f0e5c09bca3d026f28ec09bc789026f27d409bccab026f330409bc83b026f35dc09bcd8b026f290409bcea7026f31cc09bca0d026f178409bc543026f31e409bc631026f073c09bc195026f1f6409b4397948a0e5e7268397971a32a20a3ccc1028f30dc51e40e7947e039e0cb80e789ca039e17580e78072039e13380e796ba039e5b980e79886039e6bb80e799de039e51e80e79982039e63080e787fa039e05e80e79976039e66780e794f2039e52c80e78a76039e00580e7921e039e28280e79b16039e6cc80e79242039e17e80e787da039e18680e780ce039e2c780e781ce051e31b814782aa051e6c581479b32051e70481479aee051e67781479482051e6608147947a051e51d81479956051e4368147996a051e6658147976e051e3eb814799ee051e2b881479afe051e49681479b2a))))) (q (q (q (ReplayFast.packedGroup 6 0x327c1e7c8cb079d2b463728ad193e621da565cb0315971f0c3b64ac789b62e9a1ffca4107ff0ffc20e4ab994522ae65988a3e8abf28a451f454985fa1526172854986ba29021cfc017073f00441cfc55f073f15241cf4aa983422aa6201893c951f323c547c87f183929e60cb8a798e3a28fa47ecb450991149621e8525887e149629288fc94c713cc531c4f916b104a63ce8b08823728dc08dc12902370fec08d4a5b895e33da52bc9871489195652386558652195639286548b6325742d84a0f993e29724fdcb7b14750e3e45b838f94860e3e158838e92fb25f451d49f9865227e62ac89f9857a0cc24f3c8b7181926ce0b789b38516086a4cecc510b1d261645b888a850b222414249838a06260e1728b228777290c1ddc8b7077525f62bb8cc892bf29144afc4dd072b0e54522495993e625664c389e68e6b0b2439ac861157d027e04f87349277055449dc6e5037d01be281806e88ef11dc49dc21f1277089c52949358f2224d618e8935930e24d636e83c091eb140c03748f189fa2c8a196cab5065923ae52488eb8aee2cba000c43d0001164e51f85938e2e164e4fd85938402164a0cfc19f17b9239e65a88e7967e239e6688a788b2728fc2c9c2670b2522be00f88af803222be04788af8b1e0e92455ca3b11572054686489f946e227e417889f8c82227e2e88bbc913b15dc6044623886e24a2257c20d095f2084257cc7b095f323c257ccb7095f188c257c4af14750b1652382c5858a22762198a6c913726f46a94893944a224e45b89dc8b5b0f842d6469794921a5e219869687eb193c1fa485199862d3a425ca4910971084425c4fd099d0cce5208333865a0cce55c8332875b07e41d6c79108e50e3e5a5838f875a0e3a424c1f91093313c424c985147902c6058884981be08421cbc397149120c651f883184fa20c653489fa901b139458347fb89ba2c1a3ebc40b0839125e4f88496895b28f4256c16f0959126e41489b2892f261c4ee41dd892e077624d8b5881b7036c2274107820e0772062c0e3018b03140e94107820e0caa107c095041d0ce619c87d68ff318d449647ef831e1f964c781d2850b1e4c185427584ea0a123ebc2bb06691f563c887d5944a16523e9c80d182d1f3e3cc8bf68f0b327c57344d3948e134e0b78b88827f069409fc57d09a503d609f80f489171244245c48b14a503d607a85168e771e445fc46f9831e3122188c33b0621087610e85c28de72594379cc9f01f101be0c7806e8dc71e345f7461b947a186e145861a8bc328dc2f0c0510bc30a2c2f046c393522952334ce7d103119560b28b888c93267473645bb8b760c7220ac18f0829186e51e861b8a8e186e0b7820e8bcf205c2f3c87f191d178651b85e1881604522e6c0490b9b0cfc19745a9885213422bcca370af3048c60245539016154e32687fa8a5b338426a4133980604ce6008133826614b22a1c7df0ee514b65e4852d9ac204d2117c1a9045f1b8c11744ff89fe2922073c0e70a5b291c296c4fd149112f60aa8ad8896f15bc26444ab9b5e15c21f9cc9707e721b451d43cd94760f3642583cd90da325a1dbc42913d1039e45b80e6872f10a45f1434381722b3218dca3f0637080418dc0c913f507ee3d381fb83fe07ee1008194837b227444f4195949206562b78b2e82c7146452440e781ce291a0abc14702af33040abca3d02af36540abcd3902af25b40abc7e50c15051e52081479b1a051e4378d4481cf039c524414192be0506507814190621fe2073c14101cf039c0a3ca3d028f05ec0a3cac7028f058c0a3ca3f028f15f428c4141948e05060738141947a05060a0814782c6051e0bd8a48828331840a0c3fd028331cc0a0cc7b0283055c0a0cbd7028308340a0c51d0283148c0a0c0e7028305040a3c17b149105065248141947e050651e8141941605064a6814189f605065638141948205064ae8141837a050652081419cfa05066c58141947e05060cb81419d4e050651e814199820506630814187fa050605e814199760506667814194f205060058141921e0506677814194b205062888141941605064a681419c1205064338141944e050650f8141944205060bc8141984e05065338141828e05064f88141941605064a68141828206565338195915e06564ef81958c96176a0a3cbed028f19740a3ca45028f21240a3cd07028f13740a3c655028f1bd40a3cd01028f33dc0a3cc13028f36640a3c921028f35dc0a3cd7f028f2c740a3ca3b028f15c40a3c603028f051c0cacda3032b30e40cac8a5032b182c0cac89f032906f62ad81bd8b5206f632581bd910206f60bc81bd8bb606f66808c08832b1bb43ea41479c9a051e52281479afe051e6ca81479a72051e5e081479262051e41a81479952051e5c6814797be051e70081479bda051e6ea814791ea051e0a388ee82f30bf4594415781ce055e51e815782ae05e61db8163944a058e3cc81639416058e68089e082af0edc0abc15702c7039c0b1ca3d02c7282c0b1cd0702c734044f04157944e055e524815782ae058e5228163947e058e073816389f6058e56381639482058e68081639596058e0b18179832e05e61338179947a05e633481798cde05e65be817982aa2bf20b1c2fd02c72534533415781ce055e51e815782ae058e52481639416058e4f8816389f6058e56381639a0e) (ReplayFast.packedGroup 6 0xbf4170c47b05c3230c170ca4105c32684170c2e1107b0b8c41ecb6b107b111441ec0a71515009e21d80278cb6009e1258027849e009e129802796b2009e17e802787aa009e51b802781a2009e5ce80278192009e52380279486009e1598027804e20f6524883d898e20f65f1883d85d620f6606883d829e350221dcb5908772adc52443d596b20f561ea843b85ca29221eaca4107ab2d641eac2fd07ab0f5421dca250877259421dcb470877297421dc8cb0877196c21dca3b0877202c21dc791197907560ea843b887620f62c7883d806e07022c2c5310b0905360a68b568b3b136c56943c792b616721c5c3ed071700e44c5431794860c5e2998317878e0e2a01ec317007b0fbc01ec313007b00f441ec83d0d192d661298b59849e26ea371c6e3147526ee5f08a4882bf05340af448985ca26ea093c127091312245acc48f16b11fb604d87ed81320a8e51b82a390520a8e32c85d8853f0a7c15145ed990e17b664285ed99ae17b666c85ed9a2a17b63f685ec99a31394668c2e519450e46521839181060e42019c3290067263c019c03316e50a8e151876c846709b4119c48d046708cc1ad4a7394e6291a369ca190da52d864be8b448a6f290c29bc53716c327cc5b0cb61161d32c64cd8a46995f0b94657ccaf148122866ca88a19a7222864508da298c734546314caf85fa32be1768a5c8b43136c2d046cb886e1b2a2c2c5450b0932a60108ca9804632a65208ca985ca32a62ac8ca9857a32a627d83308d13066c344c2f10d1114665248519832e1462138ca3704e317441384ca5812e12b2648c16b01f9095e15a82568b5329242d4c4db0b51318e4368c63972e318e51e8c638006318e5e18328833f030c0cfc02f033d317e03b8c4f81420842623c41b0a4d16c62d88a40873b09ac1ce46c9948a1b260a786c9884e114a1e2c6c9078b000c1e24c39947630e64fa8c398c061eba12cc28104b3209412c4c37948a30de1588c37890209e25f9c98717e530ce0c2831c98571514615c35315e9233e1a989dc892f22f424b4089930e02264f987d080ff01fc044c089119d114637b84508f9f14dc3e7c5310f9d1b8652386e188421b8627e86e195861b8651b86e18dc230ae32a8c2b8ac2082e022820a827f0bb409f4c27881e16422d7c4dd109501b60eb806d808a01b6092806d806601b62d7806c984313d4610c50114a52cee51d8b3b8bfa2cea60bc551182f108463a4c0d8616303621584e297f722dc24b4bf985fa2fe62728bf98072044a5fbca4117ef102c5fbc2c718552fbe1648c628d73291c35cc4210d712f762e58cae97b31d9c4cd4b8f87be2e3a5deca930c15228669c88a1994a22864508da0976f18c45dbc6371bf92ebe51f8baf94d229fa3fac65d0feb1fd42d140dd81ba2f5a228ca4508a30ca4228c72508a12e9e07384ce968b29245a2c4fd168b10c426749b9949226e621a866a910f290c443c64d110f2534443c80b110f180c443c9b9110d181e17684148beb29142fac4dd0ded013e1788990805b013c01645f18bea17c630385f087ff2d141ff4a91858e2a4258bc01f162f006458bcb4b162f22dc58bcce91709253e4a78b17856a0c3a588c03116b92a7e51b8a9f8c822a7e4b0862493ab0c744eac5cb13a9143e4be86fe894f129c287cc850a1f02f4287c3fd0a1f3184287ca9f190d0fd61fa8a3a84ab095451f44af8a1e12ba0cfc011033d296e2878a5a9137226c51f48f591ea2922117c1d1045d064e58b819295a32b4452248af918622be5a588af916e22be4578a4291e323c4524406f80de292219cc33914811f5e3eb8a408df313f437c449b8c7e126a2a9c553147d28c65188a3e882b105452445cd8b9a29022e0c5c11491278e4138cf08bff073c2ff498989ca29223e8c9e30fa32c444ee436b8fa228f203ec36b00fb080403ec0bf00f904a646681289307260c524400186d200023c9c2fb0f2522ce4598988878b0f146f945e78bce30725c4c3df13212a6600e8a99803207ba549c0231527007c0f74a918aa20e82237c2ed14910e9604b83a5874a233a079c8cd13fd03be07780f381e611ba442c885146d047608e8a3689af28fc26bca6909ad27b652389ed8aa21b8228cc86b148d0e961bd83a480b70cd402dc05b06550f5e51d83d787ae146652485198a3233224dccd0919d5134652484d18cd6134654c84d080c3136c03049ab89b62d02400c9ab100327b4400487d947621f6372887d8ece21f640a8c24903f2c544ed4801903e200239bc2fd0e6f314c43e447989ca11e601c847987da11e6381847985ca11e65ae847996de11e615389b888eb291c23ac47908eb2a4c23a40c7947e031e2be80c680eb021c03ac075042102160528085810a0842228c2b108a10f166fa83c595220f12350ca370d431cdc350c35b0d43183c3504b7b8f222dee4f989e2969f28ec5a7c9f314192d1617c8a4090e321c451d437786ee2d161bd88a2966f291459bc421166f28ac22a47fb88421fee2be87fb85f21fea438c5fd10e1095613e825594d2095258ec4e503d903e64b280f887230ec41c8432d94820cb6283832d80a20cb61968c2a9613139469a4b07944a2c0e4618b038f9e2c0e58a8b3695cf27cc4ef489393e2224a152c2a506152616512898483270f740c943cf8c7e0f3e1e78ae78b7a201a1e7ca0f079f)) (q (ReplayFast.packedGroup 6 0x28fc4e5c80b147526d617b832a8de30834378cbd70de3040c378cbeb0de31bc44dac80b147524962e8892592ca26fa153c0f7054f0a9c05a4921918624862f38921841a24865eb89218d0e2486337892192c2248649f89219492248655c8921928224864908925901628ea490ca3f124305e452348e5902a28ea2f1cc730bc721fc2f148c191ce2962445ccab11cd21762be885d916e222a28fc2e30a3f147c4ed4277949209de2dc82779592260a130c27704c1214e279885389f2294a37aca450deb108437a454985da15223e6c965168d17c646685f0804b0094523466b95aa20ea127c8cd19790096012824f85ca2922012c025049f13ec5244025804a093e127866b84a619aa15eca47057b0af43e6c48108e915a6461856996963232277ccc3199509a613484ef8ad213be2778c4a8f3706845da477592421dd64928775998a36623b0c54518ed1c765ad8a36873f102c1cfc099073f0b041cf451d841a1472384c2a716dd196e524865b89ca2d12312c3dd15e50efe32683be8c3f292430fc4e5099918660918619811e04822f2c79b19ed04660e281188bc731ec64743159a3a28f201ac035062911be23789b48acb20944e5440185e21002245c551148d0ea652983a98aca0ea62458a4685270ea4149c3a305270a4c2f1c8db0bc72a3451b429383420a4e4db8a3c84df09bc149c2930c4909fe139827f84fe294a243c71d18911076524841d8afa2ca21ebc57f07af15f424343c190ba0f0642988c085bf253453342d58ed617aa169c82f05a718643e6424b999e3392121c6ed0e1108fe56a8d2880e328945ce4025948e00960128071819a01c6064807197ea2922012ca37004b0344012c965004b0344012c2df004b009c012ca45004b10dc012ca47004b0094038c2e300e32cd4038c54500e31624038c9f3147500960d08025948e00965208025858e00960388025949200965208025886a00965fa802591120096012841c83bf32140efcc8703bf1dd40efc77b14a9034652380d19492034606881df959e0f5a068ca4901a3196c068c25301a3009c068c0d103bf2a2c0efca4503bf077c11fc23f04870bf4121cb29148d08fe51b823f905208fe512823f8d9a08fe49c823f927a08fe16a823f937a08fe3b0823f8b4e08fe36e8a3a83bf196c0efc24303bf092c0efc25303bf009c0efca4503bf03440efca8b03bf2cec0efca3703bf20a40efca2503bf17940efc1df047f1e4451d41df81a2077e16981df8cb6077e54581df946e077e51281df83be08fe466823f997a08fe4058a3a83bf093c0efc25303bf13940efc2fd03bf2d5c0efc0d103bf0b4c0efc65b03bf090c0efc24b03bf2a2c0efcb3b03bf28dc0efc82903bf28940efc93f03bf077c11fc3c1047f187c11fc027047f291411fc23f0bc7178c612461f8c3e23922f2c6cd0bcb24e42f2c93d0bcb0b542f2c9bd0bcb1d842f2c5e516b3291c5acc55116b3261c1e0476197ba28da2f1c80b14750f0651b83c190520f0665e83c18bc60f0633b83c18ec20f0624683c18b960f025abc43709912cee51b8b3b944a2cee51e8b3b94762cee4f18b3b95a62cee38d8b3b8e322cee2d38cae95a72ca45234a8b8cb62a2e5128a8b88f62a2e5218a8b84962a2e1218a8b95162b4e51e8ad381322b4e5238ad38e522b4e4cb8a6a95172894545c65b15172094545c79915170344545c2531517291c545c17915171b34545c93915170b54545c9bd15172e0440249d9969627661a98c2893ab184c30f41d783ae275601b873c8433139410cc73d043308644eac0370b1d20f605f883d8e2e20f62b7883d854e276233ac5f70251034652480d1948e0346068867584a619d632d8675959e19d621a8675886619d65358675944a19d651b8675905219d64ea8675999a19d60bc86758d9a19d649e8675927219d633b86758cea20f6465883d907a32f24eaca4113ab291c4eac2e5165120f63cf89d48d370fb434dca430d37260434dc8b7127d1a2e51d868b8f221a2a2dcc5b914910866067821998a208622dcc5030b730b9420a43378ab20cda271c2e50c3911ee45b8bcc81a3093c068ca4901a3094c068c0d108f7132427240d1948e034623d80d19482034652480d18cb6034617e80d189c603464e380d18ba203462e780d1946e034606885b9819216e636685b9944a16e65d0880689c7094c271c24f098d11ee524847b849e11ee129847b898e11ee27d8a4688d7289455342df944a0b7e12982df85be11ae524846b8cb611ae1798b2e80930124235c1d703a506fe01b81bf83ae06ea067c0cf037f037c0df443b90162cea1eaca4907ab0b9434d42e194760b863c8876c85bf28ec16fc79105bf292411cca250473230c65841d59476075652181d5916e07564fa8886829b13b40ea405f9786017e4268b96804f009c02fca4900bf10845234027944a009e1ea8027946e009e064802784a6009e127802797c6009e11c80278cb6009e1258027849e009e129802796b2009e17e802787aa009e51b802781a2009e51d8027973a009e52180278192009e013805f8f22017e170805f8876017e523805f9016017e1b3805f829a017e271805f814e017e2dc805f900a017e38d805f8e1a017e60c805f99aa017e02f82df898e0b7e0d082df860a0b7e2c782df88d60b7e23682df87420b7e04782de85c3) (q (ReplayFast.packedGroup 6 0x16b452140dd82f2291a056c82f015b0f5c056c57d015b28fc056c89b015b232c056ca47015b02b406ec8810cf902b646580ad8afa02b651f80ad957602b62ba80ad948202b627d80ad890e02b652280ad960602b64b980ad83c202b628f80ad948602b61ff80ad858e02b60848b18815720bc492406b800201ae524806b85da04f2000c0ab00032904000c00100d704f4035c2e5149100060008a48802f0d5c00bc8b7002f0e9c00bc3b11485000606e8001924200062f38001820600065f58001815600065208001881600060008017841a005e5eb80178cde005e343801787fa005e00b806b821e01ae03580ad901628ea035c10300d72fac035ca4100d7102c035c20d00d72f5c035c0b900d70144035c28300d702d4035c18f00d719bc035c68700d72074035c94b00d7097c035c06b015b0aec056c98f161101ae106806b97ae01ae520806b820601ae5f5806b881601ae028806b8a0601ae076806b8ad601ae2b9806b817201ae141806b816a01ae195806b866601ae17e806b90b201ae259806b898201ae5ce806b86ae01ae521806b948e01ae03580ad815a039651780e582861fba035c10300d72fac035c28300d70834035cbd700d702e4035c18f00d70144035c79300d7102c035c30b00d701ac072c09501cb076c072c0e50241043e6648a3a802f31cc00bcc7b002f323c00bcc85002f321c00bc1eb002f1dec00bc2cb002f07c400bc017021f202c51d4017947e005e05c8017821e005e081801797d6005e106801797ae005e64380178596005e64280178ef6005e53d80179482005e3c980178816005e33780178cf2005e34080178042005e00280178ee2005e00b81a38206068e5f581a3841a068e5eb81a3947e068e05c81a38cde068e33c81a38d0e068e34081a38132068e13e81a39476068e59281a39036068e53481a38572068e52181a3834606de34e847a802f005c0dbc81b1475005e00b8a3a821f07bc087c08f021f043c0dbc2c7148d043e0db810f821e0a9e52382a78fae0a9e17e82a790b20a9e5ce82a786ae0a9e6458a42836f28fc0dbcacd036f2c940dbc573036f15ac0dbc1f9036f0ed40dbc3a7036f0e840dbca3b036f0d5c0dbc2e3036f24fc0dbc9e1036f259c1e34017947a005e3068017905e005e3c48017943a005e50980178c72005e31780178bba005e3a1801785fe005a0d1ca43034711ec0d1c8b70347259c0d1c95b034721ec0d1ca55034718e40d1c30911a903960728b7281db2904076c2c11369037640a8a3a816b083405acbd7016b040c05ac61917d502ae47280ab8bce02ae10680ab97ae02ae34380ab802a02ae52480ab85fa02ae4b280ab8cde02ae08180ab97d602ae1fe80ab903a02ae01c80ab815602d610680b597ae02d601c80b58d0e02d600a80b5910602d617e80b592ca02d633780b5820602d65f580b5903a02d652480b589ca02d605a80dd8ba203764b280dd97ae03761b680dd802e03760f780dd947a03765fc80dd81ba03b634d80ed944e03b651280ed80fa28fa05ac771016b048c05ac13d016b129405ac69b016b11ec05ac357016b169c05ac30f016b0e4405aca43016b0d9c05ac383054d02ae27280ab991e02ae63d80ab98e602ae0c780ab836e02ae0dd80ab96ba02ae0e480ab964602ae26580ab815602d651380b5894a02d634d80b588f602d61ab80b5861e02d65c880b5872202d652180b5870602d607680b5824602d605a80f6827b289c09eca25027b2b4c51f407d832e18ea00ac62d06b9000649080018bce00061fe80018de20006639800198f600066478001949200060008015802a01f609e807d85e201f603e81a3901628ea09eca41027b04f40d1c883034722040d1ca49034708340d1cbd7034719bc0d1c1a305ef15dc17bc57b05ef343c51d41a39492068e0d182f7901628ea09ec015027b290409eca49027b083409ecbd7027b1a1c09ec103027b2fac09ec5d7027b15ec09ec13d05ef202c51d41a3841a068e5eb81a38206068e5f5813d947e04f603e813d95f60d0a00bc82f137d0056524801585d60056524801589ca005600a80178aee005e51f8017901628ea00aca49002b10f400ac4c9002b065c00aca3f002b202c51d400194920006106800197ae000633780018cf20006081800197d6000620580018f2600060008015841a00565eb801594920056081801597d600563c9801585ee005603e8015901628ea000c001002b174400ac965002b04f400ac015002f005c0d1c39f034728f40d1c82f03471aac0d1c09b0347068c523413d841a04f65eb813d949204f6081813d97d604f63c9813d80fa04f64058a3a80fb083403ecbd700fb040c03ecbeb00fb28fc03ec0b900fb106c03ec5770f4d00066438001990a00060f8800194920006000807d89f6291a000c20d00032f5c000ca490003040c000cbeb00031e4c000c1eb00032a4c000ca99000301f4000c40b00032924000c369000310f4000c2c10003000409ec4d1027b0cac09ec567027b15b409ec109027b04f41d3407d887e01f615d807d83de01f64e5807d89a201f6388807d80fa164e51d8593901628fa21fc103087f2fac21fc40b087f292421fc20d087f2f5c21fc32b087f043c21fca67087f2b2421fc43f0b272dc42c94a679492299e2688a678aee299e51f8a67901628ea4e5c5771397) (ReplayFast.packedGroup 6 0x38665c80e1921e038628280e1923e038667680e191ce03860708115841e291a070ccef01c328ec070c80901c311bc070cced01c32894070c79101c3038408accef022b28ec08ac7b117d9038608180e1904203862f180e18f62038613d80e18072038613380e1831a038651b80e1817203865f480e18c9a038647b80e1930a038666180e1939a038652180e1999e03863a980e187da038667280e1931203865e180e19a2a03860c980e18342038604c80e1822a038608e80e1974603860e380e181c20cbe0e1832f98ba0cbe29b832f82aa0cbe1978c44832726140c9ca4303270fb40c9c3f70327064c52443f78c9a0fde51283f794760fde40483f7927a0fde36683f792720fde34183f7900e0fde37183f7938a1c4a197c6830d4d064e01c819385fa064e5fc819396da064e399819383262912083c103104102be3c880af8c9a2d52008c011015f33b4057c505015f1034057c0bd015f0ff4057c821015f3184057c103015f1b1c5f64011815e00461fe8011817a00461978011820e0046520801180220fde51d83f6865f2fac197c103065f179c197c32f08e332ec238c91f08e332ac473446f947a11be660846f90da092a1fbc79107ef0fdc523443f824610fe04180f680bf345402fca9900bf1e0402f43f794920fde27283f7832e0fde17283f7944a0fde01283f796520fde27d83f7849a0fde26683f797ea0fde4cd83f7812a0fda083c0af020f0ff4083c0bd020f002c083ccef020f1414083c90f020f32ac65c40af948202be057810785ca2922057cc61015f02bc083c821020f02f4083c00b020f10fc083cc61020f2904083c10708df1934237c5b908df28a4237cbe708df28f4237c46f08e31e4451d446f98c211be520846f8936178221fc5e3087f32ec21fc90f087f247c21fccab11cd1036005840d921e10366558cb8865f002c197ccbb121d041e05781079042041e05e81078016041e67781078a0a041e4878107995632e205acbf5148d02be13380af807202be52080af820602be5f580af817202be21f80af949202be27280af815e02d608180b597da02d663080b58f6228ea057c40d015f129c057cc73015f0a0c057c051015f140c057c40b015f02d4057c32f015f041c057c559015f263c057c7ef015f02bc0e1440d99de1036282840d80161036206890e887f065c5244011802210fe410843f817a10fe005843f887e11be008846f904211be05e846f801611be173846f801a11be676846f833e11be639846f98f611be547846f997611be487846f923e11be65588e6887f141421fc90f081b32ac65c4011820600465f5801180221036007840d801a10361428a48857b291c15ec4210579079620681e583c607960f28d42887b1544523441d89fe107627e8758882b11c420ac0f50619104e38c8846880b05ac47643ff94760ffe30189fa87af193c1eb43f39b160fce6ca814687c315f41f0ca290d510f5e1f9885087ab2f241eac62907ab21343ec43c787c211ba085ca3d021728dc085c099021709f4085c31502150ed64098840874f29241d3c4fd08290b6e15682db89ca0b6a169c2d314790e8664283a1990e0e8654c83a18ef2174a0a3c14707431e2c69c439f92fa2eb202ec2e300bb15144ef403b80ba00ea1c8c31d07231b64369436d92fa0db6218852686bb34e41aecca706bb3314477435983ee0d666648a3a86af1c646204289947a0a2641782898dde0a22199c1ad17c50cae51b832b8ca60cae30985d8861f1e742fc408b81160e8a184ca490613063c5a242ff817a0bfe25382ff90420bfe639894a85f31b2c44942f794d20bde525830a85971e7c165c8290fa50aee52382bb97ea2c0215ccadf0d210a9e61882a795ee1d7a12bc4df04af16041c3420f9492083e176841c83cf300c0f3cc0103cf2f240f3c6bf18f9076e377859a839307443f541378c8e04da0dbc27d036f13ec0dbc413036f15342c841a39476068e40a8768827b28dc09ecc05027b0234627409f948a027e276809f9486027e159809f872a027e1ef809f9712027e1ac809e824329a40f3410f91621cea084ca4902130b9451a40ed9b1a03b652080ed90de249a072ca4301cb03940bd4001800203b663080ed902a28ea072c2b50e0103760c780dd8072037627280dd8c0e03760e481ba817728fc05dc57d14c102b617180ad9416083a035c18d04bd00060358001800202b652480ad815a02ee6648a3a815b179c056c103015b2fac056c20d015b2f5c056c0bb015b15f4056c27d015b2dc4566406b949201ae03580ad8bce02b610680ad97ae02b634080ad947a02b609480ad820602b65f580ad800202b605d80ad8cde02b634380ad9a0e02b605680dd81ca03762f380dd820603765f580dd841a03765eb80dd8d0e037633780dd8002037651e80dd8d02037609480dd80d6037605d80dd9a0e037605680dd8806037606e80ed969603b645b80ed948603b61768af081bb259406ec94501bb220406ec0dd1135039652080e585f2039620280e581ca03b60768109869e2bc2076c2f901db28f4076cd0701db1a04076c12901db19bc076c68701db290c076c10901db03b4087ca45021f1fec523410995da042644d81098212043e3108a4682132914084c97302130784084c3d5148d03b652180ed93e203b612b870081cb2d2c072c8b701cb)))) (q (q (ReplayFast.packedGroup 6 0x35fc26a443b887628ea04ecb8b0139143e1a9850e8df315ec37c474389ba1d0e0cd8b268e7708045a1470d9b0220ca380c531188d05ae0b5835186aa0d4237cc57512711bc621b86f1898e1bc65e58a488dc728fc371c0b914e9153e24d854f9a62153e5e4877084b728fc12dc5a304b72a7412d432f8a9e0cba36cca370db32fac36cc8df07f11b4e73686d3934639ba366cc790d9b21bc52046c785da0e2a353c4ab0d4f1a4429d469d8c7e1a7641489c08bc708342f1c5e318c11a6e163869b8aa21a6e2058c808ae331cc2b8456799f2159e2b38691998a3652235c65908d51a0651b86818132010a0f6c4db03db2b1c0f6c1ed0d0326046a4442b861610ae215895e8627170c189449d8446127624e8ab08cfb07dc1cf464f8842193e27d864f85ca26aa31dc2e50c77291c31dc4fb0c77108431dc4db0c772d0431dccc9147518e60418b0e87f334cc1fccb0507810cd6520833586760cd61fc833488130554204c6e508132914204c531081118c638c88ba841728dc105c1250415148e58f852393ba148e0fc8872841b0834291cc8f0a47148c318caa10a3918b6655862d8c5a28ea317cd5d0c5b31fc316c4cb0c5b21b4316ccc31a610f1631883c5878a37f2310ca370c432fac310cb33101d186e64781d881972c24065c0cb16f9181e520860791122fda2fcca410bf30b1c50845f1948617c64fe88d68bcf28f42f3c9930c35178620585e1858e2afa2ebc2270b8516b62578b3e8b3b06842cec95d0ec1127e028849e837b06f450e459b92ba166e46289388b2728ec2c9c6030b2727f4455458589fa1fba2c1cccb0a59040e0818583991e160e2918583954233f22b8c1070ae331ec2b8c5230ae3178c2b8cc6119f901ae486806a81bb002c06ec4af01bb243c06ec46f01b915b6005856d895e15b6487856d967e03720cec1070339159e6d888d88a9b36c45e0453b9b6215c229bcdaf1781149e60987748a3f304c6cd44e38a761dd226ac53b1b35134667184d48997338c67b44a7894e32e2259c4a7197502f605e8cb8895f02f465d400b817a002a069c0d31055126e069883a8783034c65b420d841a205a1c8c20d1041040e0818816831b0f0418e4033831a00ca1abc78d06ad0bde5dc82f68243003409041c79a320e4208cc1c70231125e210859c890f221c51d43f5895e0fd2238ca2517d1104e2098a3e83b71c2c0ed40ab8c8202aa00bc8c3002d103651e840d81322f6a203ca2910b90ede1db8a48880b138c52443bf877e28fa1fbc6530be10f1e1a783c687d72d8452443cf93ea14da1a1c3530b090cbe1438c26830f061c24b42e783f21fd20cfc2e7033d0c3e1a18a3e860f230c58b41ad85c60c1a0c5c18b080900ae066802b85e200ae0d6802a85ff22fc187426987d609a20e4c6f91491064e0d481c881a3259406840119aee004208acc7b022b017c647406b921e01aa03ec26700f9038617880e185d629a206eca59080d02be2158be280d723042034011802201ae03580af98c202be1fe80af817a02be06e80af947602be07080af8a0a02be67680af99de02be48f80af80d602be63080af87fa02be05e80af802202be65580af997202be47380af88de02be60e80af949202be08180af97da02be31f80af97d602be41280af8f0602be08a80af945202be2be80af93c602be1ab80af8e3602ba06eca3d01bb330c06ec40d01bb141406ec91f01bb33bc06ecced01bb28ec06ec0dd032731840c9c3fd032702f40c9ccab1971037659f80dd999e037660e80dd99ca037608180dd9786037668a80dd8bda03765f680dd97d6037664780dd9052037600080dd8c7e037663d80dd98e603760c680dd9492037627280dd806603760c980dd8fee037638d80dd8e32037606e82ff85fe0cbe320832f92ca0cbe4c0832f8d360cbe00a832f944a0cbe513832f85fa0cbe51f832f9652291a17fc96505ff2fe417fc7cd100d037613380dd8afa03720c9c18d0327099c0c9c0b903272c842214115832e045605c811584ce045644b811583e604560fa81158ade04565948a4681c301ac070cc6101c30ff4070c0bd01c3002c070c90f01c332ac65c40af92ca02be0c9880680d70384035c0bd00d72084035c10300d72fb4035c6c700d702bc035c0e100d702f4035c82100d7040c035cbeb00d702e4035c26700d7129c035cc7300d70044035ca3b00d70454035ccef00d70bfc035c06b065f1414197ca27065f0f3c197c103065f2fb4197c965065f23dc197c641065f28ec197ccab065f21b4197c90d065f244c197ccc1065f07cc197c1f5065f064c197c807065f1c2c197c1db065f10dc197ca47065f0cbc52443cf947a0f3e66183cf83e60f3e0fa83cf94760f3e65583cf921a0f3e48983cf817a0f3e41083cf82060f3e5f683cf8c820f3e4b283cf8d360f3e52383cf94920f3e05e83cf90420f3e08183cf97d60f3e25383cf98e60f3e14183cf831a0f3e01c83cf89ca0f3e2b783cf80da0f3e0898b7e8597126c165c70d05972594165c2cb079f1e841e740af81c202be05e80af904202be08180af97d602be25380af98e602be14180af947602be23880af87ee02be08180af815e2fb2238cb6514910fde2c183f7944a252a197c56f11e1064e08181938cea2fb208ac0bd022b208408ac103022b1ec45f640e18022038600580e19956) (q (ReplayFast.packedGroup 6 0x290a013ca49004f3324013ca45004f00ec013c1d5004f047c013ca37004f0f1c013c737004f09ec013c0270237289408dc3ed02370acc08dc11b02bf15e40afc08302bf0ec40afc1a102bf0e4c49c411b8236057e28082b0823700ec08dca370237292408dc1d50237047c08dccc90237291408dc1dd02370fb408dc4db023701ec08dc27b0237026408dc0270237046c0afc20b02bf28940afc1a502bf0aac0afc89702bf09940afc2b102bf13d40afcc2102bf03ec0afc54102bf12740afc53302bf0ca40afc38f02bd0cbe280832e8563136c158c1a5099d0aae52282ab834a0aae0f98be283bb13640eec53503bb0fc41ce41d5948a075608f81d59992075652481d5946e075601d81d584f6075601381d58416075604c81d5823607562b981d58ad607520afc15f03bb0f445bb415f946e057e522815f910a057e08e815f83ba057e2b0815f81b6057e0af82aa83bb29140eec2b103bb077445141d5948e07564f681d58aa207560b781d58caa075650081d5810607561d8847680771e4401dc1d50077047c01dca250077291401dccc90077292401dc1a50077291c01dc2c5007727b401dc4fd0077154401dc16f00772b0c01dca010077134c01dc4db007700ec303c84b0c0f28dc303c16f0c0f1544303c0990c0f2f9c20c403b948a00ee23f803b804e00ee51b803b89fa00ee197803b944a00ee0d2803b8c3200ee51b803b89fa00ee197803b8aa200ee04c803b84f600ee013803b834a00ee11d803b849a00ee2b5803b8076181e30389b28c331cdc30cc6190da70fec369caa90da72604369c04f0da713ac369ca690da7098452946198aa2186651b861984f618665228619910a1866340861998ea18661aa82f68c0f0284303c21f0c0f2eec303c3fb1455161602285848b2323342c8ca250b23327c30c411f8c9a047a24fca37093f290424fc49f0c0d047e512811f823e16464048591947a16463c885648a97152c2c846198c9a18663c88619919a186646586198b4e18663f486198eaa186638a8ba48317102c0c5c0510c31047e664811f9492047e522811f834a047e523811f8b5e047e522811f948e047e524811f89fa047e405811f944a047e51e811f9992047e326811f89ba047e038811f9486047e3c8811f834a047e11d811f849a047e0c5811f829a047e08f86d38da621ee524887b8c9e3322369ca410da72594369c8430da72334369c8cb1979047e521811f9492047e405811f944a047e326811f946e047e2fc811f842e047e38c811f8e36047e0e4811f8b4e047e178811f8ade047e1a8811f86ca047e04a811f823e1ade64f8402893f025424f464988360d0a038ca4900e33324038ca4500e3291c038c4fd00e31924038c64d00e3136c038c0710d6f0bf45a04649948a19265248649948e192627e8649999204fe26d813e80770ca401dc98f0075105e32484178da6105e20b86b682d72bd40b5c16b021921764948859812a2afa215c08108551c463f1876c8d8328a45a245d58c92175636985d48d232914348c4dd182d052e63f814b901e052e314814b844e08a20a4c30b02931c440a4c14b0291087610e85588a6f377c29b454d9a7231ba29bc97b0a6f37ac0e0c53703831a442a6403b80760702113cc03044f1b04600422382ee088e1118227844e2aca428c64910a31b4c52a484d812221361d88b84908f11045514425884a29ca420c6b510832b8462f483b94d221ca213ca47084f109c648482b9696233a0c9cd81032736540a3402399b2008e0c98cd68043008c010c021190520860cc882183521b320e8c1cf03a3074436648178032205e00d8c829027291c409c9e11027266c409c2e302191ffe6bb851e8d6f39b435bce6f0d6f192435bcb2b0d6f268c35b47fb9cde1fee63f87fb934a318a32fc0390cbf0fb432fc2b30cbf0e2c32fcab5198d074e27e81d3831e074a2cdc65f0b351f9603c87e4876f0edc3fdc9e90ff710dc3ea47f79aba18b21aec35d1ba5186e63d861a889b14cc226477599861dd23faca290feb15f43ff4773943a1dca296ca450a5b27f4296c8551005079e0f38d3889a31344296c86d0a59134669984d08ee71dcc1ad47d39a7215323bfcd7f0efd1de6305877889a3330c268cccb09a31f4c26847f187ce28aa02fccc300bf017c51e477f9aee1dfa28fcd7f0a3d1dfe3f7877f91421dfe3bf8d308fdf35dc3f7cd950fdf22843f7cd390fdf2ef469847759a661dd23f5cd331ab9181630282788acf35fc2b3c8a11ba5147e28f856680bf32ac02fca1700bd1f5e52487d797ea23c23e9ccab1a61017e316805f80be31fa3d0c57d13591e7e0d687b488070684201c40317690f7e17683df87be2632331ca490cc710c4331442b948a10ae159842b809e10aa3ceca490f3b10a40374793947a1e4e048879399661e4e62f80b28f1b34b43c6ce7d0fe11e2e5bd878b93c21e2e4668986865b2904196c2c7065b102c19641bf837e267214cc3cb05331db414cc5f705330a644034781917a1e064f88bfc8ef731cc3bdc5710ef7203c1fc44ef947613be65584ef8f1213be65a84ee8ef3318c64c43c5878a39423bacccb0c591da62328078813b28dc04eca3d013b023404e475f85660c6215eca47057b13ec15e46b9948e1ae627e86b887a30bf41e8c1a107a30f4449c475988de1d6665688e689ab) (ReplayFast.packedGroup 6 0x144a2a5c2fd071514d632e88428a27193449c44e78c6e124e49884939256124e273849288ef255423b443d856210f2280c9310a0324ac20344f583b205221fbc96b07ed13665278492893f35dc271449d86ae12766f3849d906a127618b849392aa124e5ef8477856211de650843d870e10f673a83f0880f20d4203cbdf080f2554203cca107ef0ac41fbce7507ef137c1f8c81905450f1e47f8e728783144c4b1439d8a26399a1c7cb8d12c50d5e6f58932862f37ac701400b8016244a165c00b121d0ac6753896e85573a9c48242a39d4e24020bec17d15810a664208a3684470b8c673417382e6088a09ec13d147909de27c854a821b043451e4253831e16ba02fc05f147507763a18a4881e7191c07941d590520d5a090c0c9024106fe2b581dc833f2c9c524419d8c9e2922069c15f01a5061e3cb83f682d7060c0c34169801a067a0afc20d078104fe210813f89fa04fa043c087149105260ce8c8e823f18d4498411b89da1d7a08bc493022f269408bcb1b0ef1021e0438117822e046e55d811b804e046e2ba811b8f22046e2bf811b93e6046e3e8811b948e046e21b88f0822f045c08dc02702371e4411c4117810e1702086c093021b01cc2ae406d831e01b6145806c81e3282c08740cf8ab2033e2e180cf81060c5a043c0871491023651e808d82de158a043c027010f291c043c08d010f09dc043408d8f2202364f9808d944a0236461808d847202363e8808d91c202364ba808d822e023617988f0810f291c043c431010f033c043c0b7010f13f4043c08d010f291c043c18f010f1394043c6c1010f2904043c027010f10c4043c08701e3166c078c11b01e1023651e808d82de02362a3808d821a0236046811f85d623c2046ca3d011b0a2c046c547011b05bc046c18f011b13f4046c5e7011b264c046c08d023f024c08fc7e5023f05245bc411b937a046e3a7811b8ea216c2078ca4701e3063c078c4e501e31b04078c0f1023715dc08dc7830aa503c652380f1831e196a067c027019f033c078c79101e308e44c140cf946e033e01380cf9482033e06780f1804e03c651b80f18cb203c652380f1886203c604380f1831e03c627280f18d822a9a067c791019f2894067c661019f0224067c6150545021e17e88f080e328f4038ccc100e321b42c1402780e2009e40580279492009e3268027804e021e52380878f22021e51280879336021e4668087919632f2038c071010f2924043c027010f291c043c435010f3324043c433010f28dc043ca6b010f0a0c043c49f010f1e44043c437010f2894043c64d010f266c043c8cd010f232c043c591010f1fa4043c7530e2501c65248071804e01c65238071886201c63c88071886e01c651280718b2a01c65218071933601c64658071919a01c65a58071884201c6522807193e601c64948071999201c63268071886a01c62198071946e01c65358071901601c60258071819e01c60438070819f1934067ca47019f21cc043c9bd042d01c62728071947a01c604c807184f601c60d28071846e01c6534807183ae01c6078807191b601c62c78071837e01c2013c027010f2924043ccc9010f0694043ca47010f13f42634071819e0842013ccc9004f021c013c24d004f0914013c02700e3291c038c3d300e312b4038c7ed1481009e66480279492009e2be802780e2009e32c8027804e046e4f9811b8f22046e2c0811b810e046e21e811b849a046e122811b904e046e523811b87a6046e0b7811b9482046e4b2811b8ba2046e4db811b8436046e3f1811b9016046e4f1811b8d16046e14c811b8f4a046e08d866680e328dc038ccc900e30934038c071023f21cc5234071949201c60438071948e01c65368071857e01c2043c087023f292408fccc9023f1e4408fc4e5023f069408fca47023f193408fc4fd023f160408fc80b023f260c08fca41023f259408fc11f108505360408c5c823f233408fc8cb1979046e524811b9992046e523811b89ca046e326811b89fa046e3c8811b8b02046e0d2811b8bf2046e4b2811b9016046e421811b919a046e4658cbc810f2924043ccc9010f291c043c57d010f28dc043c5f9010f046c043ca49010f3324043c027010f15dc043ca3d010f021c08fc581023f0b8c08fc791023f27cc08fc78b023f193408fc80b023f1c6c10b411b930a290a043ca49010f3324043ca3d010f291c043c253010f28dc043c04b010f13f4043c16b00e3202c038ca3700e32924038c4e500e33324038c64d00e315dc038c02700e3291c038c4fd00e327cc038c79100e3094c038c23b00e31604038c1a500e3085c038c63100e32c8c038c71b00e30bf4038c78b00e3169c038ca0900e3100c038cbf300e30464038c0f300e317dc038c93b0f3d012e0258688807707cc0b440278c9a009e013803b948a00ee664803b949200ee523803b834a16ba013ca45004f3324013ca49004f18ec013ca41004f009c01dca25007715f401dc23b0077093401dc573007715ac01dc4070077136c01dca4300770b2c01dc11f0077292401dca470077154401dc4d30077291401dc4fd00772b0c01dc16f007727b401dc2b30077332401dc63b0077290401dc0270077259401dc27b0077069401dc14d0077075c01dc3290077024401dc21b0077021c01dc21f0077210c01dc7f10725009e013803b80e2))) (q (ReplayFast.packedGroup 6 0x29e4354474f8042348a3a1cbd70e87160c3a1c77b0e8734cc35fcc030d7f300435fcbc90d7f1afc3b847379996179238ac64f17bd0efe51f83bf904a0efa021ca370087024c021c07f0087010c2cf47138b22392a37cc8fb176d193e31b892a8bf318dc498458598e6147224bc985092f253424bc8b7092f28fc24bca49092f152424bc5f9092d006600c85848b8f1e845244497834a125a274cd8109d3064c327447d8d5e171a1c0c47d070313a41c046eb94921bae21089708dbf27e452046d38f3221122afcc070abd1b1e08186c7996a1b1e5eb86c799961b1e63f86c789961b1e011859a87d7379c1f546c1817a0b2a15ec2bd17bd0f863cc83e1904a0f820e0c1c10d8310bc360c97709391aae6bb88328cb72f5c32d46a798e61a9e5eb86a798c21a9e28e854e8c432f5c31046a18042356a327c0f10c9d153e698854f960a153a345cd210d170084345c1d11ab519c6010867183a2348a32dca370cb72fac32dcb330cd515d66c58575948215d652c85758f1e15d63ff857599f215d663f85758046182a25fca49097f15d425f44779c9611da32cc1931ba5193e6ef864f8a6e193e1ab84068c5300ac18545df946e177e1ad85df8d42177e30785df8c86177e37585de8bcf22dc2f3c5e707c9186645b8784835706ac4dc46159ca218561ce86158b761856158861589be185659682a288f7190c23dca8708f711ec30acb0b1739184e31483d68c0f1f2c2c445f98b0217e62be85f992ca279a09bc4a5026f04dc0f045e785fe327a2a7cbd70a9f153c69843df82520f7e30983df8ce21aaa1a7c34f07bf15f41ef454f94be153e24d854f8a9e179e0e787d880132824004443d9a6210f6582849a879335dc6bf43c39be60f0e6fa83c387860f261e4885287830f0421e45e39c96178e737842e8b8335dc254423d948208f611e8a368b7739744b545af91ee30ca2cdc7d9093516661e08a808b2317bc523458d9c9a1636522858d948e163672e858d8bde16362738a428a0318dc28045838722178a2bfc78907b50fc65ef83f18a7e0fc61e083f19a960fc615883f19cea0fc61f882568a97372c2a5ca430a97127c2a541c791ee071a2bcc8cb11c1158e4618c6487b7230c1edca0b18110a463ef829185220f6a29aca0b0a691586505890688ef291c23bce5d08ef2e7c23b455d80722f3a2a9c4b3167d10965238425884a0c2a2a5c7ff0a9718d4217453591622782289ce610a270e1c289ce7707e110be6ef842f8c6e10ba067c515019d13c60b2822289b329a44a944ad83f212b63c484ac898b0a8c12b407580ea1316042879285173684145cda3051722a4145c8a505170a2c36644839a22120e3f386cc885f24b4217415b92ca056e320815a88d719ec6664413905e17621f5cca107d739d41f5c81907d724c41f5cb4d07d720d41f5ce5107d70f041f5ce6109e10f160698c7e876f2f4c1dbcc83076f087c69d439b948e0e6e1cd83b7886229221cdca47073701b41cdca3f073729241cdc1a5073715dc1cdc4fd098d0d1e4eb834793a20d1e4ba834792e60d1e5778938851716341454115998604562d68115822a092a186c34706190c9e57785ba857b34bc527428b8fba1b7a078cbd50381033e5ea86a6811b0f7445540879486021e159808787da033a037ce5d00df291c037ce7500df39dc037ce6d00df39bc037ca9500df3984037c495078901b6043806d948a01b6289806d949201b6036806f948201be172806f80de0236043808d948a0236524808d80da0236520808d85ca1e72037c7d500df10dc47a406d8a2601b6013806d80da01be524806f915a01be043806f948a01be037808d8a260236013808d80da0236459808d92c2023632c808d94920236456808d811a03c651480f18df203c62bb80f1910203c644180f1993e03c62628412811b021c046ca45011b2924046c429011b1cdc046c027011b01b4046ca1508d501be3ea806f944a01be21b806f831e01be523806f89b601be657806f89fa1332036ca4900db009c036c51300db021c036ca4500db28dc036c08d00db2904036c18f00db140c036c05100db0edc036ca2900db01b4037ca4900df0234037ca4100df021c037ca4500df0b943ce406d8faa01b6078806d821e01b621b806d948e01b651e806d85c601b6471806d80de01b6036828b85160af615e83278caa0c9e1938878823b1c7c57e408d804e0236043808d8a260236524808d946e0236523808d948a0236210808d87d60236046811d944a047627e811d89b604763c8811d873604764fa811d8aa204760b7811d915a0476409811d821e0476471811d89a60476241811d8ac20472217c83509b1023629a808d87d60236523808d946e0236524808d810e0236522808d811a10be217854b8ade072229ac3eb0a6b021c29aca450a6b292429ac5130a6b009c29ac4db0a6b291c29ac4210a6b13f429aca370a6b03c429ac83f0a6b166429ac4830a6b120429ac5610a6b0e6c08e43eb94920fae04383eb948a0fae52383eb8a260fae01383eb89b60fae51e83eb81e20fae0c783ea8737009c1cdc95d073729241cdc513073722b41cdc18f0a6903c651280f0823b0e6c08e45139486144e0438513948a144e32f8513810e144e52285139486144e52085138a96144e5248513804e144e4ae8513944a144e46185138d8e) (q (ReplayFast.packedGroup 6 0x6840e5454d8c5e28ea111ca3b044733bc111cbd704470e44111ca3704472ccc111cbeb044713d4111c4af044706ac111cc6104471b64111c62b04472964111ca47044728fc111c20f044735dc111ca4904470694111ca43044713f4111c6410447104c111c9650447116c111c0ab04472cac111cdcb04470b2c111c5110447138c111c6350447076c111cd8b044718dc111cddf044724b4111ce0904471384111c1d9044739f4111c7890447088c2a6ce4b0a9b10842a6ccab0a9b2d3c2a6cac30a9b034c2a6c60b0a9b18b42a6c5750a9b35fc2a6c7f10a9b36542a6cd390d55088e677822394b2088e72e82238a9a152a0edca4703b728fc0edc20f03b738240edcc6103b71b640edca4903b713940edce7d03b733bc0edcdcb03b7290c0edce5d03b706740edc2e503b71b2c0edce4b03b710bc0edc51f03b728ec0edccdf03b71f2c3d441ab946e06ae41781ab948e06ae51f81ab949206ae27e81ab8c8206ae0d281ab8356076e51f81db9492076e0d281db948e076e27e81db83b6088e51b82238c82088e0c28223905e088e195822391ee088e4b28223900e083a0edca4103b706740edc2e503b717340edca3b03b728dc0edca4303b7291c0edc81503b71e240edc9f303b729240edc2e503b70b1c0edc64103b706140edc82f03b713f40edc4e503b723c40edc6cb03b7266c0edc7a903b724a40edc82b03b7169c0edca0903b728140edc63d03b7172c0edc5bd03b7245c0edc29303b720040edc68d03b70ec40edc58f03b72b740edc16503b726a411141ab948a06ae51d81ab827e06ae37581ab89b606ae21081ab902a06ae52081ab968206ae2e881ab865606ae47b81ab92ca06ae17e81ab900e06ae00a81ab976a06ae0ed81ab853606ae33381ab938a2bf206aca4901ab0b9406ac99701ab15f406ac1ab01a9152e288854a866f102c19bc051066f0b9419b4129946e04a641381298c7e04a6507812992ca04a6252812993aa04a209bc94d026f22dc09b46ab9bbe1aae72e86ab948e1aae70486ab892e1642067cd8b019d051e355814690f3292443cc4fd10f3069443cc421098d21ce5248873965221ce4a685489097303c422c4e9108b2a54422cd81108b064c422c537108b13a4422c613108b39b4422ce6f108b2d34422cb1b13c91fce0fc87f28447088c568416b82d621162ca8845916e21164a6884592ea21166af84a4907720ec51e462f9cba18be523862f948a18be726862f8bde18ba2a6c1d90a9b33bc2a6ccab0fed125652184958c6e12566ef84959b96125627184958c6a125649684959b16125672e8495948e12566bf84958a3e12562a584959b2a12563f884959cda12567378495952a12561ce8495892a1536305854c8a7b141c29ec53d0b8518be2a5862f995618ba421ca250af121062fe8b38907f1cbc6af4755978631fa225c78f0f1506e626e81b9889606e2309cbdf0c2714fc3094259948a09660cb825989ba096612c87558366115230ac9f30c2b261c2c446138c2a184e38983c0844f2fb4113c6a7044f31cc113cc61044f2f5c113c613044f089c3aa46ad8b1e11f2306c60d0d5907066ef81c09067291c419ce5d106717bc273481f86d61b3236ccbd70db3083436cc3d90db1204e67c8813925a204e3f884068c273184309cbed0c272f5c309cc730c271a9c309c61311911fc66ef87f18c6e293a3f4c1cb16550d061a089da8fcf230c3f3ca0b0fcf157c3f3c81f07b51646637839d97be0e761e0839d8a7e0e762c8839d9c960e722ddca470b7713ec5a045138f32144e3268513944a144e40585138af2144e0ea8513997a144e2d385138bee24520a5ccc302971e4c0a5cccb029731fc0a5c5ed0297330c0a5c7930297332c0a5cc73029732ac0a5439d9ca20e761ce85138b76144e15885139cba144a3f2c0990fcb15444d947d5947a1f562a887d581321f5613e87d58db61f5662c87d582e21f5618587d586ca24d21a0cb1513c10b5635782d586820b523a7c8170e9f20842e943f78e9e346a1e0cbdf078314fc1e0cd4b07830fdc1e0c55f07811e4e5eb87938b061e4a309cbed0c2728dc309ca990c251afe5eb86be8f43100c39a479f99f21e7e28f879f80421e7e0e8879f9a461dd23cec3910f3b08343cec4af0f3b057c3cec62b0f3b29643cec51f0f3b33e43cec67114b51e4e6558cb482972f5c0a5c14b0fed1afe30886bf8d7e1fda3c5ca430f17372c3c5ccf90f051cde661873797ae1cde106873797d61cde1ec873782be1cda2c6c775152d124e72e84939c9a124e2c6849390ce124a3c1ca470f0739743c1c5ef085d1df640a877d8dca1eaa303c7890c0f181c20946bd8bee309217dc55105f70bec35ec8890d7b05b415d452992a614a618e8529903a1af223ec3550a51116e23e8a3680f339b403ccc3b00f3116c03c47799cda1de661d877988ba315a283ca470a0f0b1c283c5070a2d1ab62fe86ad8d5a286a0a2ce6d028b39bc0a2c45b028b12540a2475f95b61eb23aacc970eab17b43e346118fee184643f86118bda184663083c48bbf1df452245398f2214e640585398c7e14e62c38cbc87d7374c1f541cf8332073e0e785de86d728f41b5c61106d71f7c1b5452b8c7a0c721b6c52b06db14e41b643eb8c9e0fae5ef83eb9bbe0fae31b83ea8ea3065c3a840d79bbe035e31b80d68ea3) (ReplayFast.packedGroup 6 0x51e6e5814797ae051e1c88147807a051e2c18147895e051e5f58147946e051e59981478ef6051e31581478596051e677814794b2051e28881479aee051e27181478c6a051e4b281478c82051e5248147947e051e055814788b6051e0a281478826051e5958147832e076a03accc300eb01e403ac7ff00eb35fc03ac7f100eb10bc03ac39d00eb39b403ace6f00eb0e8403aca9500eb31bc03ac9a500eb051c03ac73900eb1f1c03ac28100eb318403ac19700eb334403ac61f00eb117c03a41d9947e0766523820e83571e240d5ca1f035723dc0d5c61503571f140d5c5dd035726bc2db4145946e05164178145865603563c480d58af216ba03cccc300f3332c03cca3d00f31dd403ccc7f00f328ec03cca9900f329ec1144049946e0126599804997d601265eb80499982012666f80499afe01260c980499b2a01261e680499a7201265498d46807b28fc01eca47007b00f4024c55f009301e4024c03d0093157c024ca4700932924024c4fd009328fc024c04901ab28f406ac55101ab05bc06aca4301ab265c06ac1a501ab1a5406ac0690c3901e643c8a4480d328fc034ca3d00d309ec034c2f100d315bc034c06909ad012601e80498abe01265eb80498722012651b8049966601265f5804989ea01262578049859601266778049947e012672e8049948e01264178049809201e652080799b1601e652480799cfa01e643c8079834a01e672580798de201e65898079943e01e651080798c8201e666680798d6201e603c80d5947e083a03cce0900f335dc03cc50500f328ec03cca3700f320bc03ccccd00f3105c03cca4300f318dc03ccdcb00f3377c03cc9f300f31e2403cc60700f3277c03cc75900f3281403cca5900f3344403cc78f00f3138c03cc4ab1025012601e80498abe16e201eca37007b2ccc01ecbd7007b2fac01ec4f5007b33bc01eca3f007b372c01eca43007b397401eca47007b0e4401eca49007b39f401ec997007b069401ec145007b28f401ec5ad007b15b401ec27b007b296401ec13f007b153401ec079007b33bc01eca37007b2ccc01ecbd7007b2fac01ec4f5007b0e4401ec145007b16b401eca59007b28fc01eca3d007b09ec01eca47007b05bc01ec56d007b290c01eca49007b13f401ec997007b39f401ecdcb007b06ac01ece09007b153401ec1d9007b28fc01eca43007b291c01eca49007b265c01ec145007b153401ece4b007b06ac01ece09007b088c01eca3b007b2f5c01eca37007b2ccc01ecbeb007b13d401ec145007b205401ec9f3007b372c01eccef007b2f5c01ec391007b15b401ec5ad007b296401ecd77007b138c01ec635007b291c01eca43007b28fc01eca49007b13f401ec0d5007b382401ec19d007b392c01eca3d007b0f4c01ec2e5007b09ec01ec16f007b330c01ec641007b069401ece7d007b397401ec4e5007b012401ec075007b10bc01ec51f007b00f4225cc7f0897332c225ccab1969088e6bb82239476088e6778223946e088e599822397ae088e5f5822389ea088e1c88223828a088e2d6822394b2088e6c582238f1e088e6e582238ada088e24f82238c6a088e52182239986088e73e82239cba088e24a82238446112e67c844b885e112e736844b9cde112e4d2844b94fa112e631844b98fe112e59e8cca83b329040eccd8d03b303b40ecc86f03b30b940ecc3d303b318d40ecc5cd03b328ec0ecce4b03b3372c0ecca4303b339740ecca4703b327cc0ecc07503b310bc0ecccf903b335dc3c740799c9601e6630807983b201e6107807989c201e670480798eea01e629380798c6a01e63ff8079885e01e6225807980f216f64f98a3a80f3139403cca4700f328f403cc16f00f313f403cc2e500f30f4c03cc04900f31b2c03cca3d00f3154403ccc3b00f301e42dec84d0b7b07e4415444b9c12112e520844b9aee125209fccef027f2f5c09fc391027f16b409fca59027f15b409fca3f027f292409fc1a5027f39f409fc4af027f0b2c09fcdcb027f397409fca47027f291409fce4d027f28ec09fc5ef027f04fc225c6eb08973824225cd8b0897127c225c54b089718d4225cd770897088c225454d947a153613d854d948e15360b7854d8aa21536524854d89fa153626d854d88421536423854d968215364cf854d85e215362b7854d94d23292111ccc3044733bc111c02104470744111cc63044731fc111cccb044732ac65a41ab947e083a01ecd4d007b2dfc01ec229007b0ab401ec6af007901d651e80758aa201d661d807580f201d603a81ab83f2068a0a2ca3f028b39f40a2cbd7028b0e440a2ca37028b2ccc0a2cbeb028b13d40a2c4af028b0b2c0a2ccef028b291c0a2c1ab028b31840a2c1d9028b083c0a2c4e1028b1b640a2ce09028b18ac0a2ca59028b14440a2c54d028b28ec0a2c223028b291c0a2ca49028b13f40a2ca41028b0b940a2c5cd028b28fc0a2c19d028b392c0a2cdcb028b2f5c0a2c391028b28dc0a2cb33028b2fac0a2c4f5028b12bc0a2c1ab028b31840a2c6d9028b18ac0a2c2cb028b33bc0a2ca59028b14440a2c0ed028b18d40a2c1a5028b13940a2c6cb028b260c0a2c2c7028b21bc0a2cd8d028b083c0a2ce09028b20bc0a2ca43028b19040a2ce7d028b39740a2c9f3028b1e240a2c82b028b35dc0a2c78f028b33e40a2c42f028b174c0a2c1450b7b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa403acb4100eb1b2c03acbf500eb24a442c403d807a01d6512807580ea04a651b8129807a04a631f8129948604a65238129828e04a603a8129948204a601e8129948e04a60948a3a828f05140a3cc89147505165248145947a05162a881459482051641481458c7e05164cb814592ca05163f68145947605163c88145901605160ea8145988205163d88145841e051634e81458e36051640381458b4e0516272814586ca05162fb8145995e05164cd8145833e05165e28145849a051612281458476051620c81458e52051623281458616051622b814596a205160aa87aa825328dc094c63f02531e64094c1d50253278c094c88d02531c6c094c20f0253169c094407580ea051651b8145807a051631f8145944a05166448a3a80eb292403ac2e500eb291c03ac4fb00eb00f403aca2500eb28dc03ac19d00eb291403aca3b00eb292403ac63f00eb1e4403ac80b00eb210c03ac69d00eb32f403ac8cd0093266c30f403d946e00f6599803d97d600f6521803d8c6e00f66e5803d9bbe00f672e803d948e00f65eb803d872200f651f803d99de00f601e804998e601262c180498ef601263108049895e012631580498596012652c80498a2201260248075948a01d67268075947601d62f7807580ea051652081459b16051624f81458c6a05164968145828a051e7048147906a051e6bb814792aa051e3c781479492051e73e81478562051e12b81478546051e40c81479cea051e650814797be051e52781478ffe051e67c814780f2051e0e8814790da051e055814798fe051e3ae8147995635720a2ca47028b28fc1074075948e01d60248075948a01d60ce8a3e809328ec024c1d9009301d4024c55f00933824024ce7d00932924024cbd700930e44024c03d0093160c024c4af00932fac024ca3700932ccc024c77b009318ac024c2cb009333bc024ca5900931444024cc7300931884024ca3f0093290c024c6370093372c024cddf00933974024ca4700930514024c9f300930764024c07500932884024ca1f00932c4c024c55f009328dc024c64100933824024ce7d00932924024cbd700930e44024c03d0093160c024c4af00932fac024cb3300931dec024c62b00930b2c024ccef00932964024c511009331cc024ca3f0093290c024c6370093372c024cddf00933974024ca47009320bc024c789009316ac024c049028f01d40a3c55f028f29240a3ca3f028f291c0a3c4fb0809012652080499b16012624f80498ba201264b280498826012666680498c6a01266bb80498d6201263598049882e012649680498f1e01260d5804998c2012659480498f3a01262a480498fe2012633380498cee0126203804987e20126725804998de012602481478c0e051e3e0814792fe1ed20a2ccc3028b01e40a2c527028b1ffc0a2c635028b1fc40a2c92d028b184c0a2cc6f028b2ca40a2c2e5028b29040a2cd8b028b35dc0a2cd7f028b22840a2ccab0cb501d651b807583b201d670480759cfa01d65eb8075872201d601e80758b0601d6257807597d601d659980758ef601d63158075859601d6677807594b201d6288807598e601d63108075948601d631b80759b9601d66ef80759cba01d603a8145948205166c581459476051624f81458c6a05166bb8145925a05160a3814599de05165eb81458722051601e81458b060516257814597d6051651b8145966605163bd81458c56051652c814580ea05166c5814583b2051652081459aee05163c781459486051631b81459bbe05166e58145859605162888145893e051631a8145925a051651d814593e605164b281458ba2051632081459c12051673e814598e6051672e8145905e05160558145828a076e19581db88b6076e57081db98c2076e59581db8f3a076e3f881db885e076e1ce81db9c96076e63781db8092076e30381db92fe076e4c381db8f4a076e33381db8cee2bf20a3ccc3028f01e40a3c7ff028f35fc0a3c7f1028f0e740a3cc6f028f22840a3ccab0cb501d651d8075946e01d60ec80759c1201d673e807597ae01d61c88075807a01d62c18075895e01d65f58075966601d63bd80758c5601d6165807599de01d652c80758a2201d663980758c4201d652180758c6e01d66e580759bbe01d672e807580ea051e07681478c6a051e4968147828e076e6e581db97ae076e1c881db807a076e2c181db895e076e5f581db946e076e59981db8ef6076e31581db8596076e67781db94b2076e28881db80ea076e07681db8c6a076e6c681db93e6076e51f81db948e076e0ce81db9c96076e52481db85ca076e27d81db90de076e0ec81db8c82076e70481db9cfa076e52181db9cba076e41781db8f12076e0cb81db89ca076e30f81db8d96076e4cd81db9252076e6bb81db9946076e3c781db99f2076e21781db8ba6076e61d81db8b8a076e35781db8d460c1a0a3c079028f1ffc0a3c7f1028f0e740a3c99518dd01d64f98075947e01d65238075833a01d67258075949201d6172807589f601d651b807583b201d632080759c1201d673e807597ae01d61c88075807a01d62c18075895e01d65f58075966601d63bd80758c5601d6165807599de01d652c80758a2201d663980758c4201d652180758c6e01d66e580759bbe01d672e80758ba201d64b280759aee01d627180758c6a01d6496807580ea) (ReplayFast.packedGroup 6 0x88e01482239482088e305822387aa088e53482238c6e088e6ef82239b96088e5eb82238722088e1068223895e088e035822391ce088e52c8223893e088e31a8223925a088e2bc82238fca088e3f182238446089663f822581a608965f682258cea0896082852884473824111cd8b0447372c111ca430447377c111ce5d04471ffc111c7f104470e74111cc6f044734e4111cd95044735dc6bf420798e6081e28e82079aee081e3c7820799f2081e3f88207873a081e63782079a72081e6ca82079afe081e3fb82078d7e081e1d0820797da081e21782078cea081e0558207820a081e7258207930e081e3b8820785ee081e415807e8033007400c40df94d2037e13e80df8132037e2a880df832e037e0b380df82c2037e10d80df8616037e1a880df8fc6037e06f82078c4a04820b9ca4702e7290c0b9c03d02e70d3c0b9c86d02e707c40b9c55102e702640b9cabf02e70afc0b9c27d02e72f5c0b9c39102e708340b9c4af02e7239c0b9ca5902e701ac0b9c78902e727cc0b9ce0902e7265c0b9c02902e729040b9c3d502e7182c0b9c01902e7163c0b9c1db02e7088c0b9cc6d02e711f40b9c97502e705fc0b9c64b02e72d2c0b9c2f702e72aac0b9ce4b02e735dc0b9c96502e712540b9cbed0789006652180198c6e00666ef80199b9600665eb8019872200661068019895e0066035801980520066473801994b2006624f80198c6a00664968019996a006670480199b16006601e80199cba00665238019953200660b9801982de00620b9cc7302e714740b9c7f702e71ffc0b9c7f102e70e740b9cc6f02e705cc69c41f1948607c631b81f19bbe07c66e581f197ae07c61c881f1841a07c625781f180d607c601481f191ce07c652c81f1893e07c631a81f1925a07c665a81f1859607c670481f19b1607c652081f19cba07c666081f199be07c63ff81f18fe207c61ce81f198de07c60c981f1992e07c60be81f1803607c600f81f1952607c661d81f18a9607c672581f183d607c62c28d3083d7007c0f5c01b03d7291c0f5c1650d7105f6305817d9a7205ce1e48d948063290c018c6370063377c018cdcb00632f5c018c39100633184018c20d006312bc018ccab006301ac018c0290063239c018ca590063127c018c635006324b4018ce7d006321b4018c2cb0063065c018c4e5006300f4018c34f00633824018cd8b00633974018ca47006300ac018c2f100630334018c6890063012c018cb29006331cc018c56b006315cc018c51d006300c40b9c3fb02e704440b9c0ff02e72fb40b9cc0102e7034c0b9cc7f02e71ffc0b9c7f102e70e740b9cc6f02e7064c0b9cc9702e70f5c0b9c54f02e732140b9cc8702e72a4c0b9c3a102e707ac0b9ccc102e707c40b9c58f02e7152c0b9c55102e7294c0b9ce4b02e710840b9c17d02e7081c0b9c173044b0e645374031806208961b182259486089631b82259bbe08966e5822597ae08961c8822598c208961068225895e0896655822580d60896473822594b2089624f82258c6a08964968225996a08963c4822593e6089601e8225948e089611282298aa208a604c822984fa08a6111822982ce08a65888229903a08a611a8229843608a63f1822981be08a6374876c844b21b4112c789044b27cc112ce09044b00a4112cd8b044b00f4112cdcb044b290c112cddf044b3974112ca47044b3304112ccdf044b1ffc112c7f1044b0e74112cc6f044b064c112cc97044b34c4112c54f044b2a4c112cbed044b076c112c675130d088e2a882238f12088e4f9822383b6088e6368223930e088e4ec82238f9603ca0edc92903b720ac6364075807a01d65218075948e01d60148075948201d606a807591ee01d603a81db8422076e3ca81db8f2e076e2d386b680eb065c03ac99700eb28f403ac09900eb09f403acc5900eb29ac03ac55100eb0d3c03acabf00eb01d40edc1f903b71e540edc79703b71b6c0edc0c103b7169c0edcc9f03b711b40edc46903b72ed40edc61f03b72e8c0edc2f103b5084651e82118132084613e821198b208462a882118dca084640a821193e608464cb82118af208463fe8211834608461ee82118bee08464c38211943208466118211905608460b8821195ea084609082118422088e1858223805608920edc35118d901d651e8075813201d613e807598b201d62a88075902a01d64f98075932e01d63fe8075834601d61ee80758bee01d63688075930e01d6415807598da01d609086288053291c014c02900eb157c03aca2500eb28fc03aca4900eb0b9403ac4fb0c3900a65238029948600a601e802980ea00a60148a4880eb28ec03ac69b00eb28f403ac82500eb1e6403ac1db00eb067403aca4500eb292403ac9f300e9076e4058a2c83b329140ecc4ed0ded00a60148a3a83570b940d5c4fb035500a65238029947e00a60ec8029948e00a65218029807a00a634d8029947a00a63c4802985ca00a627d8029881600a6163802993e600a627280298052076e0cb81db8c3e076e36581db90ba2fd20ecc19d148903564f980d58f12035640a80d581aa076637281d98bee076607981d9919a07663da81d98f7e0d020d5c029028f2fd430f412992ca04a63208129905e04a60c2812991ee04a62d38129900e04a61ef84a480eb0b9403ac4fb00eb102c03ac2c700eb139403ac75100eb)) (q (ReplayFast.packedGroup 6 0x6665a8019948a006621080198bea006600c802184fa00862a88021869e00867048021932e008601080df83a2037e69180df8c5e037e28e80df98e6037e0b780df865e037e26980df90f2037e01880df88fe037e2b580df94d20eda066c78b019b35dc3c7404390fe010e01e80438032010e13e8043800a010e522804389b6010e5218043948e010e4cb80438052010e5208043832e010e73e8043808603361fd80cd881e033608280cd97da033602580cd94d2033617b80cd926e033606480cd81be3252021ca4500871084021c5f50087065c021c27d00870264021c5510087136c021c34f0087265c021cabf0087010c066c8f7019b1084066c4db019b0acc066c82f019b19d4066c5d1019b2594066c641019b201c066c367019b1c2c066c6ef019b1074066c61f019b0bf4066c2f1019b0054066cbef019b0d44066c3ef019b0a34636404380ea010a025cbd700970e44025ca43009700f4025c005009732ac025c0bd009733bc025c34f00973824025c0cd00971a24025c04b01ff03fc088cc730223160c088c79302233004088c80f0223239c088c06b022329643174105832e041613e8105948a041626d81058222041608281498d1204ae12a812b94d2037e2b580df8b46037e13180df83662cda021ca6900870bdc021c0c900870d54021c3a5008501d615f8075832e01d62a88075805601d61788075819a01d60ee80758b1e01d61948075989201d65dd80758ad601d6095807588c601d60508075825a01d6558885280332f5c00cc3910033291c00cca43003300f400cc005003332ac00cc6c1003302f400cca45003317bc00cce4d003333bc00cc34f0033382400cce5d003311bc00cca59003301d400cc815003300f400cca4300330d3c00cc0290033290400cc8f7003321fc00ccdcb00332f5c00cc3910033291c00cc005003332ac00cc0bd003311bc00cc6c1003333bc00cca590033144400cc49f003318d400cc7890033291400cc4210033136c00cc2b3003317bc00cce4d0033382400cc9970033362c00cce5d003317d400cce7d00331e0c00cc54b0033337c00cccb50033160c00cc4fd00332c8c00cc2fd00330bc400cc0df0033205c00cc01919f1037e2c780df81be05261b2814986aa052623e81498806052646581498b4e05260e38149853605264e281498eda052657e81498fba0526575814987aa05261f78149829205ce00a8bec81bf2f5c06fc30b01bf315406fc36701bf2f2406fc5a701bf052406fcbb501bf25945f6407598c201d61068075996a01d666f80759cfa152a018c0cd009500666bb878e800b33bc002c075000b00c4002ccab000b39f4002ca43000b18dc002cddf000b372c002cbd7000b0e44002cc61000b0834002c56d000b00a4002c5ad000b2964002c49f000b18d4002c92d000b291c002c997000b00f4002ca3d000b0264002c27d000b3164002ca6b000b1544002ccc3000b0d3c002ce5d000b05cc002c019000b3184002ca43000b0d3c002ce09000b362c002cddf000b1a24002c04b000b037c002c111000b00140bfcbed02ff089c0bfc6c702ff36040bfc19302ff14540bfc5370b2100665348019861600661a880198182006603f801995ea0066641801980320ca20b9ca4302e718dc0b9cddf02e7372c0b9cbd702e70e440b9c20d02e715b40b9c02902e716b40b9ca5902e7127c0b9c63502e724b40b9ca4702e7265c0b9c03d02e728f40b9c09902e709f40b9cc5902e729ac0b9c55102e7330c0b9c34f02e739740b9cabf02e70afc0b9c0df02e729a40b9c30b02e70d440b9c0c102e701fc0b9cc6d02e7320c00c40df97ae037e10680df996a037e66580df9486037e1a780df9c12037e6c580df9482037e6e580df9bbe037e01580df8096037e5bf80df98e6037e63f80df8a3a037e3ff80df8fe2037e1ce80df98de037e0c980df992e037e69880df9526037e52f817c80632f5c018c391006301d4018cc6100630834018c4af0063065c018c4e5006327cc018ccef006300f4018ca4300630d3c018ce090063291c018c997006300a4018cd8b00632904018c6370063372c018cddf00633974018c789006321b4018ce7d006332ac018ca0d0063239c018c06b00632964018c49f006318d4018c92d006300c406fc1f101bf154406fc27d01bf29a406fc0df02e70f540b9c60b02e705cc0bfc1a102ff0fec0bfc40f02ff00640bfc20702ff06040bfc17f0447192c111caab044735dc111cb4b04471e3c111caf5044733e4111c32904471fc4111cbdf04470e74111c53f044731bc111cd3904473654111cd7f044731fc111c0d304472fb4111c10504470954111c5a3044701fc111c56b0447098c111c2f708ed081e677820780ea081e63082079cfa081e655820793e6081e3c48207941a081e0188207948e081e5218207807a081e4cb820789ca081e1a7820790da081e0f8820781be081e0b982078052081e52082078c16081e53482078c6e081e6ef82079b96081e5eb82078722081e1068207895e081e035820791ce081e52c8207893e081e31a8207925a081e65a82079c12081e6c582079cba081e1038223807a088e677822380ea088e63082239cfa088e655822393e6088e3c48223941a088e0188223948e088e5218223932e088e2728223869e088e436822383e2088e06f822382e6) (q (ReplayFast.packedGroup 6 0x261c013c85b004f1eec013c7b7004f0d34013c773004f16fc013c5c9004f009c025c21500972144025c3b1009702cc025c7a300971b142f54037948600de31b80379bbe00de6e5803797ae00de1c88037807a00de00280378abe00de5128037948e00de65580378d8200de677803794b200de2888037805200de24f80378c6a00de49680378f1200de5a78037947e00de520803782f200de4f980379cfa00de5108037943e00de5898037869e00de70480379b1600de72e8037902a00de372803791ee00de4558037834600de42080378bee00de3f080378fb600de24180378b5e00de30a8037930e00de42d803785c600de3dd80378f6e00de3b980378b9200de0138037948200de10a80378baa00de4288037811e00de3d180378e6a226200dca43003718dc00dcddf0037372c00dcbd700370e4400dc0bd003711bc00dc6c1003700f400dc0050037289400dccef0037296400dc511003700a400dc49f003718d400dc92d0037330400dc55f003739f400dca3f00370d3c00dce090037362c00dca410037397400dca470037083400dccb50037337c00dc7ff00371fc400dc613003731bc00dc1930037325c00dc17d0037006c01bc01f006f2a4c01bcc3b006f34c401bc407006f147401bce4b006f21e46394027804e00de43c80378a3216da013ce4b004f101c013cd770a1900160028a3a8033174409440059992001652480058052001601e8005948600165238005800a006600c802797ae009e1c88027800a009e01380378b0600de2578037859600de6398037807a00de5218037869e00de3268037901600de7048037948e00de4cb8037805200de520803790da00de2388037842e00de73e803798c200de6bb80378e3600de38c80378a3a00de2d38037894a00de1f78037806e012e326804b9016012e10b804b8e36012e38c804b8b4e012e013804b98e6012e5eb804b88e2012e630804b8a3a012e73e804b8722012e2c1804b895e012e165804b8f22012e014804b9b16012e6e5804b9486012e72e804b93e6012e289804b97e6012e4cc804b8682012e511804b97da012e2fb804b81e6012e304804b8e86012e117804b8f96012e0d6804b8c56012e038804b8d9a012e3da804b923e012e24f804b8f1e012e4bf804b92f2012e31a804b99f2178a01bca45006f393401bc04f006f32ac01bc8e7006f32d401bc037009729a4025c2f7009724dc025c3650097283c025c807009706840104037923e00de52380378bde00de6c580379b9600de72e8037998200de0388037999600de24f80378f1e00de2a580378c6a00de345878a8033265c00cca3d0033026400cc27d0033316400cca6b0033154400cc1450033193400cc80b0033290400cc4e5003300dc00cc1970033139400cc997003328f400cc099003309f400ccc59003329ac00cc5510033051400cc64d0033202c00cc7910033290400cc9f30033210c00cc01900971e44025c8f70421006600c804b809601662728059901601663c8805986c6016617880599652016611d8059883201665a8805982e201660aa80598d7a24d2025ca6900970c2c025c35100971f54025c12100972bd4025c07f00971c6c025c88300973054025c3dd00970ca4025c059064500de5228037856600de37a8037804200de01b804b832e012e51e804b8132012e2a8804b8c9a012e015804b85e2012e027804b83ba012e2c7804b9892012e1f7804b8832012e236804b988a236a01bca69006f0c2c01bc351006f2fc401bc07f006f2bd401bc3dd006f0ca401bc555006f00dc025cb9b009707b4025c2fd1551010e51e80438132010e2a88043957e010e340804398ce010e15f804383b6010e194804386aa010e21b8043827a010e2b7804388da133200cc9f3003328f400cc27d0033026400cc55100330c5400cc0b100331b4400cc237003324ec17040059cfa001600c8005998600165eb80058722001652380059486001601e8005800a010e65580438d82010e05e8043948a010e2f780439c9a010e6778043869e010e70480439cba010e021804b832e012e73e804b9486012e523804b932e012e01e804b8032012e51e804b8132012e13e804b98b2012e535804b800a012e522804b89b6012e014804b9482012e43f804b809601d651e8075932e01d64b280758c8201d603a80cd87f60336207810480eb291403ac42100eb17d403aca3d00eb026403ac27d00eb316403ac55100eb136c03ac99700eb2afc03ac2bf00eb01d4066c02b019b013c066c329019b22bc5c7407594d201d617b807586a201d636d807597e201d623e807588ce0dda025cbed00970084025c3fb0097103c025c04b0255010e6308043841a010e4738043996a010e52c80439996010e2a580438bca010e28e8043827e31ca010ca4500431084010c5f50043265c010ca6b004309f4010c09900431544010cabf00431a04010c07500430d44348401997ae00661c880199486006601e8019800a00666558019817a006652280199c9a00666778019869e00667048019805200666c580199b960066021801998c20066106801991ce0066035801994b2006624f80198c6a006673e8019819a006673e801999de00665eb80198722006652380199486006601e8019800a00666558019817a0066021801998c20066106801991ce006652c801980d6) (ReplayFast.packedGroup 6 0x33c038c3d500e308fc274405d9476017601b805d869e0176523805d932e0176002805d8156017601b805d869e0176002805d80e20176520805d930a0176677805d8f1201760b5805d8abe01766c5805d948e0176025805d97da0176436805d9cfa0176301805d93e201764a6805d916e0176704805d932e017672e805d97ae01761c8805d89ca01760cb805d965201760bc805d995601762c9805d969e017605e805d98c20176106805d91ce017665a805d80d6017652c805d893e017603f805d9982017666f805d8a2a0176067805d811e0176725805d80ea01760d0805d94ee01764a0805d8d0a0176325805d930e017602e809181620246002809193e2024601b8091869e024645b8091948e02463c48091929a02460388091948202460b580918abe02460bc809190da0246025809197da02462728091832e02465948091930a024665580918b2602465a78091932e0246301809180fe024604780919c96024603a8091834202463428091928202463258091930e024602e809199de02465eb80918722024605e809198c20246106809191ce024652c809180d6024624f8091996a024666f8091819e02466c580918a2a0246660809185e2024673e80919c12024672e8091886a02465fa809186a2024604880b39abe02ce1d780b38dba02ce33280b38f5a02ce60180b38fbe02ce24d80b3992e02ce27480b39cda02ce10a80b388ba02ce5ff808a8163133c058c4fd0163039c058c6a701630dcc058c3790163325c058c3a301632be427440ab947a02ae2a880ab8d3602ae04c80ab84fa02ae52080ab98b202ae4c280ab94d602ae05580b18abe009a055c94d015722dc055c16b01571294055c79501571e5c055c64b0157357c055cc9f0157261c055c85501571e844274091916e024642a80918f0202461d98862811f0acc047c421174d01fe594807f85e201fe0cb807f84fa01fe013807f94d201fe12e807f819201fe535807f903a01fe5fa807f82da01fe5b488d280eb2f5c03ac39100eb02f403ac00500eb290403ac98500eb33bc03acc6100eb083403ac06b00eb239c03aca5900eb127c03accb500eb0bc403acd8b00eb39f403ace0900eb18dc03acddf00eb397403aca4700eb330403accdf00eb145403ac0cf00eb24b403ac07500ff001403fc98500ff33bc03fcbd700ff0e4403fc0bd00ff083403fc8e700ff296403fc51500ff00dc03fce7d00ff22dc03fce0900ff397403fca4700ff10d403fcbf500ff0d4403fc09500ff11f403fcbab00ff0ecc03fce6d00ff31ac03fc4e900ff215c03fc59b192d01d6267807589fa01d607380758d4e01d61818075992e01d66bb80759b4201d66c0807587e601d668d807599e62112038c78900e30014038c9f100e322dc038ca4700b30b9402cc4e500b3065c02ccb2900b31b2c5a9404b8f12006a01bca3b006f332401bca47006f00dc025ca45009728dc025c005009722dc025c94d00971904025c549009718ec025ca4100972594025cb31165100f645b803d929a00f62a4803d8c8200f6210803d89b600f617f803d905e00f60ce803d968200f6520803d89fe00f627e803d8ba200f6055803d92ca00f6598803d91fa00f66698c4c806f28ec01bccc9006f291c01bc005006f00dc01eca37007b001401ec8b7007b253401ec549007b190401eca47007b28f401ec551007b083c01ec01b007b21cc01ec1f9007b1e5401ec797007b157c01ec56b007b15cc01ecb31007b1bcc01ec1a1007b290401ec2c7007b13ec01eccd1007b2afc01ec707007b0cd401ec339007b024401ec33d007b156401ec167007b145c01ec745007b123c13f4037946e00de3c4801b93e2006e272801b832e006e45b801b929a006e320801b90e6006e2a4801b9662006e605801b92ca006e3658a40800b2924002c03d000b290c002c0050037289400dccef003728fc00dc55f003718dc00dcdcb0037377c00dce5d0037291c00dcbd700370e4400dc99700370d3c00dce09003739f400dca3b003700dc00dc0050037290c00dc03d0037157c00dca25003728fc00dca470037265c00dc01b009728f4025c099009709f4025cc59009729ac0134037948a00de72680378bde00de43c8037995600de2c18037817a00de4738037996a00de035803794b200de24f80378c6a00de4968037880e00de52780378ffe00de66f8029947e00a65948029804e00a6178802981920bda013ca3f004f2ca4013c2f11061006e3c4801b93e6006e002801b9486006e01e801b8abe006e523801b932e006e512801b947e006e0cb801b9652006e178801b8036009e2a880278132009e13e80279062009e53480278192009e535802784ba009e5fa802782da009e5a48027903a009e10d802782aa1c4200dcbd700370e4400dc03d0037290c00dc0050037157c00dca250037291c00dccab00371b0400dc0bd00371e2400dcb4f003728fc00dc0290037290400dc179003721b400dc9f3003739f400dca210037287c00dcb1300370d3c00dce09003733bc00dcd8b003718dc00dcdcb0037377c00dce5d003711bc00dca590037144400dc49f003718d400dc92d0037006c013cc61004f2054013c6e5004f23dc013c8ab004f068c013c037004f2104013c3dd004f17dc013c7e1004f1f8c013c7db004f120c013ca77004f16bc013c615004f)))) (q (q (ReplayFast.packedGroup 6 0x12e51e804b8aa2012e301804b902a012e46a804b8fe6012e69f804b862a1692022c005008b291c022c021008b083c022c94d008b22dc022c04500972904025c04b00b7291402dca3b00b7136c02dc42100b70d1402dc60300b727d402dcc6900b71e2402dc2e900b7017402dc55f00b72d4c02dc89d00b7129402dc2d100b7282402dcd5f00b70a7402dc29b00b71bbc02dc72f00b7016c038c7c30541016e073805b9682016e17e805b928e016e36b805b95fa016e3d6805b950a016e1ad805b9036016e3db805b94a2016e2e4805b8eee016a02eca4700bb001402ec01b00bb083c02ec04b00bb28ec02ec8b700bb291402ec34500bb108402ec04500bb290402ec98500bb0174038cbd700e30e44038ca4700e3012c038ca4500e321e4038c58300e312bc038c2cb00e30014038c02100e3006c038c20f00e322dc038ca3b00e327d4038c94d00e3180c038c2e900e31e24038c34500e31084038c4db00e317bc038ce4d00e30114038ca4100e32614038ccef00e33824038ce7d00e33724038cddf00e33974038c81500e309e4038c48500e3090c038c7d900e330f4038c07100eb0bac03ac54900eb2fb403ac77b00eb18ac03aca5900eb144403ac49f00eb18d403ac92d00eb101c03aca4f00eb1ffc03accdf005101c65238b2880bb065c02ecb2900bb131c02ec2eb00bb00a4073405b935e1d92025ca4700970014025c0210097006c025c20f00970114025ca4100972614025ccef0097362c025c94d009722dc025ce09009739f4025cdc90097377c025ce5d00972f5c025c391009727c4025c1370097157c025c04b00b7164c002404b98c2012e0cb804b9652012e439804b841a012e51d804b9956012e175804b97da012e257804b8c06012e15b804b8f12012e436804b996a012e473804b80d6012e174804b9362012e03f804b9aee012e52c804b8fb2012e660804b81ce012e66f804b893e012e3c7804b89c2012e2a7804b898e012e3ff804b9afe012e31a804b992e012e210804b86ae012e450804b9c96212a022ca47008b0014022c4fb008b0b94022c19d008b2914022c0450097157c025ca9d00970784025c4370c3d0116523804585ca2ca201ec815007b27d401ec603007b1b9401ec0450f55006e51d801b946e006e002801b948e006e00d803d948a00f60ce803d948200f601e804b948e083a01ec8b7007b253401ec641007b259401ec3e5007b2cc40bc401b800a006e51b801b948e006e01e801b9482006a022c3bb008b23dc022401b841e006e00d804b8f2a012e3cb804b916e012e64f83e4807b008401eca47007b001401eca37007b012c01eca3d0079011642a8766807b0b9401ec4fb007b0b1c01ec9f5007b180c01ec197007b083c01ec405007b187c01ec01b007b157c01ec8b7007b1e5401ec797007b253401ec641007b304401ec865007b1ecc01ec619007b0c7401ec705007b016c01ec363007b08b401ecbf5007b0ae401ec097007b1abc01ec36f152100de172880c804301c4010c03700430d3c010c05d00432914010ca4700430014010ca3b00430674010ca41004322dc010c94d00430114010c55f00431294010c64100432fb4010c647004300f4010ca3d00430264010c27d00433164010ccc300432f5c010c39100432614010ccab00431b04010ccef0043362c010ce7d00431084010c5ef00433934010ce0900433974010c02100eb100c03ac2fd00eb327c03ac8f100eb35dc03ac72f00eb31cc03ac58300eb052c03ac50500eb35fc03ac6a700eb154c03ac8a100eb296403ac49f00eb1e3c03ac0cf038101c651f8071944a01c63268071991228ea022ca47008b00f4022ca3d008b00dc022c05d008b2914022c34f008b0014022c19d008b2904022c985008b265c014403d806e00f61a7803d80ba00f6522803d948e00f6002803d947600f60ce803d948200f645b803d929a00f6038803d8abe00f6252803d8c8e00f64fa803d8f1200f644e803d88f600f601e804597da01164368045930a011667780459cfa011630180458842011626d8045856601162f780459c9a01164cb80459cba011637b804580ea011652280458842011637b804585c601163c4804593ea01163018045916e011640a8045983e011637380458e5e011661b804584f2011657e80458f6e01163dd8045889e011664f80458e3e0116393804586ea01161be804588060116223804595ca011608c804598da0116141804588ce011602281d280eb318403ac075011f09f4047c7c3011f30e4047c2a1011f2074047c155011f2d44047ca6904b501d6655807597ae01d61068075996a01d61c880758d8201d605e80759b1601d652080759c1201d6660807588de01d652c80758a2201d624f807599be01d628a8075819e01d6217807581e201d60c98075992e01d624d807582fa01d660180758cca0b0a038c03700e30d3c038c00500e30174038ca4500e3291c038ca3b00e30674038ca4100e32614038ccef00e32f5c038c39100e332ac038c0bd00e321e4038c58300e301ac038c8e700e32964038c49f00e332d4038c03d00e32fb4038c86d00e31e24038cd8b00e339f4038c9f500e3180c038c42100e3136c038c5ef00e33934038ce0900e3265c038ce5d00e3065c038c6f700e300a4038ccc100e3023c038ccdf00e3255c038c51500e3) (q (ReplayFast.packedGroup 6 0x1e6e5800782f2001e65580078ad6001e4738007996a001e52c800789c6001e31a80078c22001e3ff80079afe001e41980079b2a001a055ca3f01570114055c00501570334055ca4701570674055ca4101572ba4055c88301572204055ca3b01571d9c055c8c301570d04055c089015723e4079407999de01e60228079800a01e651f8079819a01e65238079833a01e652080799aee01e65eb8079872201e65248079884201e626d807995d201e617e8079968201e627e80798b0601e62578079859601e62828079947601e66398079910201e644180799b1601e673e80798bde01e670480799b9601e651b807997d601e648c80798c4201e65998079815601e666180798b5a01e61fc807994b201e603c80dd89c6037606780dd8ffe037624980dd9afe03766e980dd91420376655865a819b28ec066c0dd019b033406fca4501bf024406fca4301bf28fc056ca41015b291c056ca49015b06dc056c4fb015b0b94056c005015b230c056c04b015b27cc056c27d015b2ca4056c4e5015b065c056c059015b15ac056c6cb015b2d04056c1ab015b07e4056caff015b155c056c093015b02b406fccd101bf030406fcbdb01bf11a406fc6df01bf087c06fc5d70661037651d80dd819a037652080dd90de03766e580dd800a037602280dd946e03766bb80dd9b1a037667780dd97ae03761c880dd97d6037659980dd8042037625780dd81ba037e63080df8db2037e31580df94b2037e3c780df99f2037e16580df8a0a037e49380df8c6a037e32080df954e037e17e80df92c2037e72580df948a037e46180df9c12037e52180df947e037e72e80df948e037e4f980df8096037e39b80df932a037e6e980df9492037e73e80df89f6037e27280df99a2037e02c80df89ce037e5a080df9876037e2e980df83f2037e73680df88be037e0e580df850220b206eca3b01bb033406eca4101bb001406ec04501bb28dc06ec8c301bb292406ec96101bb190406ec93f01bb254406ec94901bb2a9c06ec2fd01bb28fc06ec4e501bb065c06ec6cb01bb2bfc06ec0dd01bf23e431340dd948a037637280dd81ba037e16780df8dfa037e4d480df8e62037e34985b281bb281c06eca0301bb17cc06ec58701bb1b9406ec81501bb02ac06eca1901bb08b406ec73f01bb1a4c36140cd948a033602280cd9476033600280cd9186033657480cd9106033644080cd8ece03361a080cd8112033647c80f2816728fc059ca490167065c059c4fb0167187c059cbd9147502c60fa895281571d9c052c5870111024651f8091948e024604880a5814a02ae0ce8a40814b290c052c091014b0acc052ca47014b17bc052c005014b28f4052ca0b014b3304052c045014b230c052ce09014b372c052ccef014b28fc052cbd7014b0e44052cae9014b35dc052ca49014b39f4052c19d014b0bf4052c883014b2204052cc53014b1084052cd8b014b176c052cb41014b0d04052c9a1014b13f4052ca3b014b036c052c8a3014b31cc052c583014b21b4052cbb1014b1204052c4af014b0374052c759014b023c052c065014b2964052c289014b127c052cbed014b18d4052c77b014b203c052ccdf014b1ffc052cd7f014b124c052cd95014b374c052ccab12d902460028091947a02464618091948a02460258a3a811f327c57440758b0e14aa038c15d03f9016e40a805b8112016e2fb87fc8097282c025c7890681011e2e282d4808b28fc022ca47041d00160028a48807b079c335401b9b2a006e00d88a0806339b4018ce6f00632a5408b402189ea160a00dcd39003719c461a4005800a006e6648a3a800b0084002cdc9000b001400dcddf0037397400dca4700372f5c00dc3910037006c018ce7d0063083c018ce09006322dc018c94d00630114018ca3d0063330c018c05b0063157c018c56b006315cc018ca9d006300c401ec05b007b157c01ec01b007b011401eca3d007b09f401ec099007b291c01ec551007b001401ec021007b083c01ec94d007b22dc01ec047007b01c401ec2e5007b27c401ec94d007b22dc01ec2c7007b102c01ec04b007b00f451d4071948201c601e8a3a808f2914023ca3b008f18ec023c603008f27d4023cc69008f2904023c8d5008f11ec023c4a5008f1904023c647008f1cbc023cd5f008f327c023c2d1008f2ed4023c403008f2774023cba3008f1b3c023cbbb008f07e4023c40d008f0c54638403198c200c610680318b5a00c60238031948a00c67268031947600c62f780318c7600c6301803193ea00c652080319b1600c61748031930a00c6252803199de00c632080318ada00c652c8031995600c65f68031893e00c636380318c6a00c63ff8031893a00c66e98031832600c6113803180620176162883a808f2534023c8b7008f01c4023ca3d008f09f4023c099008f1544023c94d008f22dc023c40b008f0b94023cc8d008f2a44023c1ab008f07d4023c10d008f0c54023c177008f0294023c21d008f1aec023c04700bb0ca402eca3b00bb0ee402e4071948201c651d8071894a01c60b5807198d201c63ca807190aa357a02ec6030e09016e022805b948e016e00d805b947a016e04c805b84fa016e62c805b800a016e107805b80b60176523805d89f6101202dca4100b7261402dc19700b72ca402dc2f100b70bac02dca6b04a9012e654804b9476) (ReplayFast.packedGroup 6 0x374c055c7630157153c055c64f0157325c055c3c1015702b437c4069812201a66c58069948201a651b8069816601a66bb8069800a01a648c806980be01a66308069966601a667780698e6e01a66bf8069800e01a62af8069998601a65eb806997d601a60108069872201a6257806982be01a6315806994b201a63c7806987b201a66e580698f3e01a673e80699c1201a616580698a2201a624f80698c6a01a652180699cba01a652280699c9601a60558069947a01a2055cc730157006c055cdd3015502ce51f80b3841e291a056c3f7095102ae05580ad8a0202b61d08c34813b159c055405f946e017e02f809d800a0276458809d800e02762af809d947e0276523887280bf2f5c02fcbeb00bf28dc02fcb3300bf008402fc39100bf12bc02fccef00bf32ac02fc06b00bf024402fc8e700bf296402fc49f00bf28ec02fcd8b00bf290402fc00700bf157c02fc00500bf397402fca4700bf290c02fcdcb00bf18d402fce7d00bf027402fcc7300bf246402fc62100bf330c02fc05f015b1ffc056c0ad01672914059ce4d016717bc059c0b30183291c060ca3f041d02ce70480b38a0202ce6bb80b38efe374a056cbd7015b2fac056ca37015b2ccc056c021015b0e44056c4af015b33bc056ccab015b01ac056c091015b239c056ca59015b127c056cdcb015b18d4056ca43015b0014056ca41015b0274056c919015b31cc056c621015b017c056c7ff015b330c056c43d015b1744056ce7d015b2924056ca3b015b161c056c969015b362c056c007015b157c056ca3f015b291c056c0ad016728fc059ca47041d02b670480ad918602b647b80ad9aee02b66bf80ad914202b66e980ad815602b672580ad965202b617e80ad8a9202b628c80ad8b6202b62c580ad8ece02b643e80ad8c2a02b647986268157193c055c5f901573974055c0ad148d0276524809d94760276055809d800a0276003809d8abe027651f809d948e027643c809d834a0276522809d8de2027604e8069948e01a65248069947e01a60d2806989fa01a62638069886601a634a806982de01a62a8806980d202ce0cf84e4815b1404056c613015b00c437c40ab812202ae52080ab800a02ae48c8a3c813b282c04ec789013b27cc2c4409394be024e0e7875c8123001c048c55f012328fc048ca4701232924048c2e5165101e650580798f1201e65d8861480cb1e24573400799de001e51f8007800a001e523800797ae001e1c88007800e0196458806580ca01e6704807997a201e64a6807997da01e603c8091948202466c5809195d2024625280919aee024652480919cfa024617e8091910202466af80918122024e51e80939986024e049809d800a0276003809d80ca027603c809d94820276574809d910202764a6809d91620276252809d8c8e0276441809d930e027654d8a3a81272914049ca3b012717bc049c4db01271084049c9f50127165c049c79501272d04049c29b01272784049c4fd01271cbc049ca070127280c049cc730127160c049cc610127154c049c51d012715b4049ca5901271d0c049c49f01271e3c049cccb012732ac049c3ff01271794049c6a70127089c049c8110127206c049c0cf012735fc049c8a101273444049c0f10127346c049cdd5092502460228a3a80f328fc03cca4700f3292403cc2e500f313ec03cc079012310dc048cb4109c901e60038079947e01e65238079833a01e6522807993e201e600280798fa201e60fc8079916201e603c8091947a02462ab80918122024e032809397a2024e51b809384fa024e524809389f6024e1728093929a024e2728093832e024e51d80938356024e056809381260276064809d856e0276060809d813a02ae68f86de8123291c048ca4901230014048c00701230194048c2e5012322c4048cae901232204048c883016501e60038079947e01e65238079833a01e65228079800a01e64588079809628ea032ca3f00cb291c107404593ea01163c48534807b253c46b40079b96001e6778007808a001e0028007947e001e0668007948e001e0ce80079482001e6bb800797ae001e1c880079492001e210800789b6001e574800785fa001e5a0800789fa001e2c18007895e001e16580078a0a001e003803d8b5a00f652c803d89c600f631a803d998600f6055803d9c9a00f603c803d947600f66c5803d9cfa00f6521803d856600f6048803d9c1200f637a803d995600f665a803d999600f62ba803d906600f66e9803d807a0196159806589b6019651f806584fa0196574806585fa019621080659186019632080658b0e01962508065811e01965af8065932201961b38065932e0196535806594d2019612d80659a2601960d88452807b2fb401ec14b007b35fc01ecd95007b00f445040079492001e5238007947e001e06680078842001e26d8007808a001e0028007833a001e520800795d2001e17e80079682001e27e800798e6001e5eb80079486001e15980078156001e46180079106001e44080079476001e3b380079416001e4d0800781b6001e45180078902001e032800789fe001e5d88007811e001e2b18007853a001e3a3800797da001e407800788fe001e4f0800793d6001e4f780078282001e726800799de001e6bb80078722001e2c18007895e001e16580078a0a001e27c80079b16001e73e80079c12))) (q (ReplayFast.packedGroup 6 0x23aa027ca3b009f290c027c791009f27d4027c8b7090d001e42a85f0800b28ec002c007000b0014027c069009f157c027c04f00bf290c02fc60300bf27d402fc10f00bf018402fc64d00bd01860348061800e018640580618f22018651680618afa292202fc55b00bf23a464e404f948e013e003804f8f22013e405804f80d2013e2af804f80f2013e048804f800a013e461804f945a013e126804f813a013e520804f8cc2013e574804f9102013e29c804f946e013e04f804f80be013e524804f8472013e326804f85e6013e26d804f9682013e250804f8566013e030804f96be013e11d804f848a013e128804f947a013e49b804f809e02ae37a80ab815602b60da80ad835e02b668980ad86a202b610c8604815728f4055c2af01571154055c55101571da4194405f93e6017e4cc805f930e017e4bf805e813f01a404fc55f013f001c04fc005013f024404fc09d013f290404fc64d013f230c04fc661013f1e4404fca45013f0d0404fc999013f261c04fc8f913fd0276003809d80d202763c8809d90160276516809d84a202762af809d800a0276524809d8c9a0276179809d84720276523809d89f6187a048ca49012301a4048c57d199101e603480798abe01e60038079901601e63c88079800a01e65238079960e01e6522807980f2024600380918f2202460348091949202465238091800a02465838091948a02462108091904a02462af8091808a024640580918fea02461f0809185da02463228091937a024646380918f9e027a03cc64d00f32ec403cca2d00f3085c03cc19d00f31c6403ccb75148101a65248069800e01a63c88069800a01a651280698c9a01a611c806985e601a66648b2e800f28ec0034027947a009e13e802680bf17dc3d540278132009e4cb802798b229aa00dc78900371f7425140078036001e04880079482001e00380278abe009e51f8027800a009e52380279492009e10780279652009e0cb802789ca009e17e802785d6009e4618027943e009e510802792ba009e013805f84a6017e1a2805f90d6017e210805f8052017e267805f947a017e3c4805f80be01a630180698ac201a616f806981ce01a660f8069902a01a6397806987fe01a66af80698e3e01a616b8069854e01a202fca4700bf28fc02fc20f00bf001402fc8c300bf009c02fc34500bf292402fc4e500bf024402fc01b00bf001c02fc55f00bf2ca402fc2fd00bf287c02fca2100bf065c02fc86b00bf108402fc4cf00bf0bac02fc02900bf28f402fc78900bf282c02fc36b00bf027402fc78900bf282c02fca4100bf257402fc8c300bf27cc02fc07900bf2d3c02fc06500bf192c02fc5cf00bf22e402fc97f00bf250402fcac500bf217c02fc94900bf0d6c02fc8a700bf294402f409d8dea0276726809d99de02765eb809d87220276655809d817a0276237809d94b20276129809d8b060276035809d893e027665a809d99be0276067809d90da0276279809d89f20276639809d8bde0276704809d9cfa02766c5809d9482027672e809d948602766e5809d89d602763ff809d8a0202766e9809d8326027664b809d813a02ae66080ab947a02ae5eb80ab94d602ae36480ab9aee02ae09980ab9afe02ae33580ab9b2a02ae5f680ab9a7202ae16980ab8dda182a04ec8b5013b35dc04ecd7f013b365404ec157013b34e404ec51d013b2af404ec60b013b318404eca2b013b09642854069837a17a202fc75f0ed9009e00280278122009e5208027948e009e51f8027841e009e4ae8027800e009e5108027943e009e46180278036009e2af80279492009e594802785d6009e178802785fa009e2728027832e009e522802793e6009e02f802784fa009e013806994d201a63218069819201a65358069950601a64a0806997ea01a634a806982da01a65a48069903a01a64a48069899e01a60aa8069896a01a63c480698eda01a627f806992ba01a603c80698f7a01a63dc806994a201a62e780698eb601a61808ac480bf392c02fca4500bf001402fc09100bf290402fca4700bf28fc02fc20f00bf257402fc8c300bf2f5c02fc39100bf001c02fc55f00bf32ac02fc6c100bf02f402fcb2900bf0bf402fce0900bf292402fc4e500bf065c02fce7d00bf362c02fccef00bf28f402fccc100bf11bc02fca0b00bf1e2402fc07900bf2d3c02fca5900bf0dac02fc06500bf192c02fc8f700bf173c02fc6cd00bf144402fc49f00bf1bc402fc6d500bf0b7c02fcc6100bf271c02fcc7300bf160c02fca4300bf372c02fcd7700bf147402fc85f00bf32d402fc63500bf1e3c02fc75d00bf337c02fccf900bf34c404e401b800e006e2af801b947e006e002801b948e006e51b801b8036017e4588872803728ec00dcbd700370e4400dcbeb003728dc00dcb330037008400dc4af0037017c00dcc610037057c00dc62b00370b2c00dccef0037296400dc5110037024400dc49f0037372c00dc6350037290c00dc3d90037001400dca41003725a400dcd8b0037001c00dc55f003728fc00dce5d0037291c00dc0b30037382400dca1f0037288400dc1790037292400dce7d003735dc00dc19700371e3c00dc9190037174400dc73700371e7c00dccc3003735fc00dc5f9003701a400dc5ef0037094c00dc86b003731cc00dcbbf0037162c00dc01b0157217c055ccab0157) (q (ReplayFast.packedGroup 6 0xc007cbb1001f2904007c95d001f282c007c8c3001f013c007c8f7001f1024007c815001f1e24007c9f3001f0614007c959001f261c007c5af001f150c007cc9f001f287c007ca21001f0634007c861001f17a4006c9f3001b1e24006cb4f001b068c006c35b001b1e8c006c8a714a1000e00280038036000e52480039476000e6648003948e000e218800380f2000e4cb8003801a000e5238003800a000e52480038036000e51d80039992000e4cb80039482000e027800391ee000e2048003902a000e3c480038862000e03c8003830a000e5a780039082000e61280038b4e000e1ee80038bee000e64f8003930e000e0e3800390b6000e1ad80038006003e2e4800f89ca003e014800f8402003e0ff800f8e7612da006ca45001b1924006c00d001f003c1994029949200a65238029932e00a61a98029886200a65cc8029968600a62638029899200a627f80298ade00a60148160809f0014027c01b009f2924027ca3b009f3324027ca47009f10c4027c079009f2cbc027c4e5009f065c027c2f1009f0bac027c4cf009f02ac027c005009f006c027c353009f006c027c005009f2924027c091009f28ec027ccc9009f065c027ca47009f10c4027c079009f2cbc027c2f1009f0bac027c41b009f083c027ca41009f05e4027c04f00bf2ba402fca2500bf2a0c02fc26300bf139402fc4cf00bf13cc02fc4f900bf09a402fc36d00bf294c02fc3e700bf0dfc02fc9c300bf1e2402fc81d00bf21c402fcb4f00bf1b3402fccef00bf2f5c02fc39100bf160c02fc4af00bf32ac02fc06b00bf239c02fca5900bf127c02fcd8b00bf35dc02fc78f00bf12ac02fccb500bf288402fca1f00bf230c02fce0900bf31cc02fcc6100bf147402fc86d00bf39f402fce5d00bf151402fc64900bf03ec02fcc4700bf392c02fc09f00bf372c02fccf900bf17e402fc83500bf017c037c3e700df0fec037c13100df0bac037c2f100df0e0c037c2ad00df0c0c037cb9900df107c037c30b00df04b4037c1610651017e575805f80fe017e1e5805f9982017e66f805f8fc2017e3ed805f9afe017e0ef805f90a2017e3f7805f9a62017e6e9805f992e017e327805f9a36017e5ef805f8df2017e47d805f9942017e728805f80de017a055ca450157130c055cc930157053c055c46101570d7c380409f870a05ea027ca47009f2924027c079009f0014027c431009f006c027ca3b009f3324027c197009f1394027c4cf009f13e4027c4f3009f2cbc027c2f1009f0bac027c41b009f09a4027c353009f0db4027c09f009f2f5c027c391009f0244027c583009f12bc027c079009f0014027c01b009f291c027ca49009f10c4027ca3b009f3324027cb2f009f0bc4027c2eb009f106c027ccab009f239c027c197009f1394027c4cf009f13cc027c269009f13e4027c353009f0db4027c135009f1e24027c649009f2914027cb4f009f392c027cc2b009f083c027ce09009f31cc027cc61009f1474027c2cb009f39f4027cd8b009f2904027ce5d009f2894027c64d009f202c027c631009f2614027c43b009f085c027cd77009f372c027c6cd009f1c6c027c91f009f249c027c5a7009f18d4027c3d1009f32bc027cc8b009f2fb4027c215009f07bc027c0d3009f0fd4027c4d1009f1454027cd7f009f3514027409f9506027e131809f81f6027e529809f87f6027e1f3809f88fa027e098809f8616027e0b0876081230014048ca49012301e4048ca470123198c0c74079800a01e64be8a48809f03c41f540298a8a00a62ce80298ec200a62c78029881600a65c3858a8037006c014ca410053013c014c0050053291c014ca3b00532924014c109005315ec014c577077d006e523801b80f2006e027801b8122006e51f801b813a006e522801b8932006e521801b9476006e301801b929a006e014801b902a006e47b801b813e006e4ae801b915a006e5d8801b8e5e006e4fa801b803602ae18e80ab993e02ae2ff80ab85ba2c3204fc091013f28fc04fc005013f00a404fc8f7013f28ec04fc815013f290c04fc94d013f292404fc04f013f01e404fc09d013f291404fc4db013f291c04fc499013f180c04fc431013f22dc04fc72f013f27d404fcc1f013f0eec04fc789013f006c04fc2e9013f235404fc345013f1e1c04fc28f013f1b9c04fc279013f0c7404fcc9f013f000c04fc231013f113c04fc2cd013f1c9404fc51b013f17a404fc1a1122100a60488029947e00a60028029948e00a6027802980f200a604e8029948a00a651d8029949200a62188029948600a60cb80298052027e263809f81ce027e15a809f916e027e4fa8a64813b290c04eca3b013b180c04eca47013b001404eca49013b10c404ec593013b27f404ec197013b131c04ec94d013b22dc07240919486024603c809181220276523809d800a0276524809d886202760b18984812328ec048c80b0123013c048ca430123024404ec005013b291c04eca49013b10c404ec4bf1309024632684b080f3292403cc04f00f3001403cc57b00f315dc03cc3bf147501a6218803680c313dc030c3490701013e002804f809e018651e8061947e018613e8061948e018604c806198b2018652480618862018651f8061949201862bb80618636065202fce610b3100a651f8029949200a62bb8029886200a6014805f85d6) (ReplayFast.packedGroup 6 0x8603c8021987e02aa002cd8b0cb1000e00280039492000e4be80039476000e66480039476000e5248003948e000e00280038862000e0018021946e00860108031905200c640580318f2200c601880378912110a018c0e50063291c018c03700630084018c003006328dc018ca250289008651d8021949200860728021948e008600280218862008601b8021947a008651f802183ee00862a38021804200c652280318dfe00c62988031856600c61b4803186c200c65a1803197c6257a010ca3f00432924010c0050043291c010c06900432904010c03700432f5c010c003004328dc010cb3300432fac010c02100630e44018ccef006315b4018c4af00632cfc018ca5900632924018c0e50063291c018c005006310c4018ca3d006328fc018c0d7006335dc018c4e300631744018c031007f230c01fc961007f190401fce09007f07dc01fc547007f330c01fce5d007f139401fc069007f065c01fcb2f007f0c2401fc03f00eb037403ac26900eb21cc03ac17900eb362c03ac4c700eb0bcc03ac54900eb31cc03ac3c300eb372c03acac500eb271c03ac34700eb1e3c03ac9d300eb287c03aca2100eb252403ac62100eb217c03ac86100eb1e7c03ac76300eb027403ac09300eb047c03ac77500eb2a5c03accab00eb19ac03acc9700eb0d7403ac64f00eb2f7c03ac53f00eb255403ac0b300eb170403acd1b00eb318403ac6cd00eb069c03a40b38df202ce6a580b3819202ce05980f384ae03ce3c680f39ce203ce54480f38a1e392a06bca4901af291c06bc00501af10c406bca3f02c500c60018031946e00c607980318c8200c6704803181ca00c60028031948e00c65248031886200c601b8031947a00c651f803186a600c651c80318a5e00c6661803197ae00c6599803197d600c60108031995600c650b80318cfa00c67258031948a00c60fb803186da00c651d80318c6e00c66ef8031872200c62578031967e00c6677803194b200c62a38031859600c672e803189ca00c60348031832e00c65978031861200c601f8031948200c66c58031803600c6263803185fa00c6335803190a600c62e8803192ca00c600a8031938e00c6265803186fe00c655e8031875600c66bb8031929a00c64a88031859200c626a8031952e00c604880318fa600c66e58031852600c66928031906a00c63f88031906e00c6411803181ae00c66f3803190a200c66508031969a00c64aa803081e7291c079c00501e72924079c43101e728fc0b140f1947603c62fe80f184de1d32018ca890063033c018c0b30063095c018c78d006339c4018c3c7006300c429040e59476039652480e5948e039600280e592fa039600180e5946e039652180e5916e03964398cc881bf1c3406fc35d1bcd03760e681ce813b28dc04ec961013b190404ec417013b214404eca9f013b208c04ec60f0fd101be31b8078806f001401bca47006f027401bca49006f10c401bc97d006f151401bc997006f28ec01bccc9006f037401bc003006f28dc01bca47006f001401bca49006f28ec01bccc9006f1e2401bc82f006f25f401bc431006f27cc01bc03700df2904037cb2f00df1744037c96500df01bc06fc2fd01bf2adc06fc19701bf133c06fc9c701bf0b6456240dd948a037628780dd8c92037639d80dd85e226ea04ec003013b28dc04ec005013b291c04eca43013b22dc04ec09d01bb291406ec42301bb253406eca4901bb25f406ec54901bb26ec06eca7901bb03740cb409d81be0276524809d800a02764be809c81bf290c06fc00501bf291c06fc0e501bf042406fca3f01bf1e6406fc00501bf291c06fca4101bf261406fca4901bf10c406fc0df1475039600280e592fa292206fc00301bf28dc06fc00501bf28fc06fc4bf1461011e2df804681bb28fc06eca250da5034e2b880d3820e186a067ce770cd1033673a82aa819339d433440c19cfa0ac2059ce7d107102b62558356815714ec1ab409f8c6a0d5a048c4ab125901fe29d892c80f314ec498406f82b628da035c28b147501a62bb806880bf33d451d404f85f6291a021c291147500a608a8a3c804f07cc49b401b8a22127a007ca59001f01ac24f4003800a000e523800380f2000e0848003800a000e00d80039492000e001800f947a003e0078027948a009e1ac839e801f003c013c003004f28f4013c005004f006c013ca49004f28ec013ccc9004f291c013c079004f009c6ab400f9476003e3c8800f800a003e00d800f9492003e512800f8c9a003e001800f947a003e664800f84fa003e4f9800f86b2003e523800f8862003e2a3800f80f2003e597800f84d2003e272800f832e003e179800f898e003e1a9800f8132003e18a800f828a003e013800f86da003e394800f8086003e130800f87f6214a001c005000701e4001c003001f003c014ca490053291c034400f800a003e03c800f8006003e523800f947e003e3cc800f944a003e524800f8862003e244800f904a1aa2001c01b00070014001c3530007006c001c0050007291c001ca49000710c4001c003001f2914007c4db001f324c007c2b3001f28ec007ccc9001f01e4007c00f00530804014c1ff005315bc014c397005316a4014c19b0053118c152400f8006003e522800f948e003e00d800f800a003e03c834280070014001c01b00072924001ca3b0007))))) (q (q (q (ReplayFast.packedGroup 6 0x36e21583ce818b031406dc4971b9503166ef80c59492031652380c58842031627e80c59586031631b80c58bde031670480c59cba03163fc80c5906a031606480c597be03163f880c599f2031640b80c5990603162c780c5810603161c98bb481831684524404b9186012a05bcddf016f292405bc7f9016f147c060409d83e60276534809d8ade1c22032c63700cb377c032cd7700cb019452440938f9a024e18e80939432341201dc42d007501963fc80658126030202eca4500bb0acc02ec60b00bb2f4c02ec53301b50146505806480130024028c05100bb292402eca4700bb13f402ec0b900bb0a0c02ec1a500bb01b402eccbf00bb062c02ec2c700bb017404ec6e3013b160404ec6eb013b0cdc04eca45013b059404ec0c5013b027405bc9f3016f188c283409d948e027627e809d82ca02760628a2e80bb292402ec28300bb291c02ec00900bb102c02ec27700bb0b1c02ec0b900bb062c02ec05100bb13f402ec1a500bb09ac02ec26500bb0b9402ec33700bb1aec02ec16500bb031429e40099492002605b8009873600260d280098012017604e805d948a0176072805c813b292404ec09d01e703fc079ca4701e721e4079c57301e702e4079c1a501e701b4079c0b701e71084079c4fd01e7136c079c4cd01e70bac079ca6901e7097c079c26501e7291c079c42101e706fc079c16f01e702dc079c4fd01e71544079c07b01e71094079c0f3133d03fe52480ff948203fe00480ff92ba03fe1cd80ff918603fe52380ff89fa03fe0d280ff947a03fe07280ff948a03fe21080ff90f203fe26d80ff8b8e03fe2c080ff899a03fe17e8bb481cb1e24072ca0b01cb230c072c7e701cb1bc40324009949200265238009813a002605c80098506002603680098012039659280e584ce039605c80e5834a039606580e587da039605b80e596fa03964cb80e583ae039601c80e58152039621f80e5861603961a8814c8013291c004ccbf00130274004c0b900132924004c1a5001301b4004c00901cb0b14072c32f01cb01ec072c0b701cb0174072c4d701cb29a4072cbf501cb0c2c072c56b01cb097c072c7e501cb267c072c26501cb1f8c072c0f30bbd00265238009997e002652080099492002651e800981ca00262c08009801203fe21080ff933603fe52280ff919a03fe46585ae80132924004c0e500131604004ca3d00130e6c004ca47001332fc004ca4100130424004ca4900130694004c06d001302e4004ca47001332ac004c3ed00130e6c004c01100130274004c0e50013099c004c57d00133824004c581001328f4004ccbf001318dc004cddf0013362c004ca41001313f4004ce5d0013372c004ccef00132b0c004c5ef0013136c004c2b300131334004c2fd001335dc004c0fb0013249c004c0390013331c004c7f9001310fc004c74b0013002407fc0bd01ff11bc07fca5901ff1e3c07fccf901ff1fc407fcbdf01ff14fc07fc0c901ff393407fc9f301ff15e407f4109948a04262bc810593e603fe45580ff8bee16ba004ca410013041c004cbed00132054004c015001320bc004c00901ff2efc07fc95101ff19ec07fc94901ff1a0c07fc9af01ff1d2407fca5101ff0ed443440fb87da03ee6d080fb990603ee182843e81e70fb4079ca4701e713f4079cac301e7136c079c2b301e7109c079ca2b01e71114079c44901e70fec079c3ab01e704c4079c6390b3d03960368a6081bf2bbc379408f819a023e323808e81bb292406eca4701bb037c06ec58101bb15f406ec39b01bb27d406ec8b701bb02e406ec28301bb069406eccbf01bb148c06ec89d01bb266c06ec2e301bb0cb406ec94d01bb22dc06ec0cd01bb23dc06ec0dd01cb191c52b40df8172037e52480df834a037e03680df9092037e5f280df90f2291202eca3d00bb017452340dd9492037652380dd89fa037605d80dd85fa037662984cc81771ecc05dc94301771b8405dc1a116cd02761cd809d949202764fa809d80da0276530809d8176027605c809d850602760d2809d84ce0276590809d916e02762c0809d948e027627e809d913a0276171809d96a6027621b809d8c0602764c1809d94820276066809d8c8e0276320809d8cde0276325809d97f60276105809d89ca0276522809d9682027661b809d8caa027617e809d8f362d9a037c06f013b20d404ecd25013b1c5406440059b160016002809d9a560276327809d80de027641a809c81af13ec0a340d3992e037a064cca101930e3c06440ab8c6e02ae6ef80ab8fa602ae3f880ab97be02ae29f80ab9a4a02aa066c94d019b22dc25240c1906a030204ec955013903064aa80c18fe20276060809d97be027604e82568157379c055cb4d015702cc055c55f0155032606480cd819a1312067ccab019f330c067ca17019f362c067ca3d019f28ec067c5e5019f2a5c06740ab9a9602ae4b580ab818202ae05583868127296404940cf9a4a033e55e80cf8696033e0e880cf8442033e00280cf9a4a033e3508c968167352c059c96b01670304059c4df01570a8c055c0c90157033c055c71315110276151809d99420322049c7ff01271d542ba40918f9a32f203cc0d3096501d63f5862c8063377c018c637006300c403ac86f012100fe159803f89da00fe66e898a800f001c521403799561b02018cd8b006301fc018cd77152d) (ReplayFast.packedGroup 6 0xce1de8033976600ce030803384ea00ce46880ba805b2914016c879148d00262108a4680030004004ca47041d00065248001948e000627e80019cba0006004800197d600060838001946e00060d2800187360006036800199de00067048001800200b613d802d82de00b6019802d998600b601b802d806a00b64f9802d807600b603d802d858a00b62a8802d84ce00b60168041808601065208041995601062c0804192ca01062e88041817a01061f680418072010627280418a9a010672580418112010621b8041886a01065fa80418982010638b804186c601060208085964202162bc80859336021646680858b4e021636e80858802021620a8085856a02165bf80858dfa0216125808594b2021600d8085810a022e50b808b8206022e630808b9432022e395808b8822022e3a9808b8c82022e339848c811328dc044ca490113291c044c27b011300b4044ca4101131744044c96501130b14044c8f1011329b4044c2fd01130bc4044c56f01130b24044ca6901131ca4044c58b01132c94044c09b01131d5c044c65d0d3d021621b80858aa202164f980858b2a021641580859b96021603280858ef202160428c3a807700d401dc001007709ec01dca470077002401dca370077292401dc1a500770e6c01dc06d0077230c01dc2670077002c01dc03b011301b4044ca4901130004044ca47011305bc044c4fd01131604044c04301131a5c044c55101dd00ee01d8089954e022617e80898fae0226478804f8186013e590899a8077195c01dc65300770b9c0444035948e00d65228035949200d62108035806600d6000803582de00d613d803589fa00d60048035946e00d60d28035858a00d62a880358c7600d60f58035948200d64b280358ba200d61f68035856600d6060803585fa00d617880358a1200d65348035905a00d63a080358e9600d2019ca4700670004019c16f006709ec019ca49006713f4019c009006728dc019c1a500670e6c019c06d00671e24019c03b0067099c019c00b00670fb4019c03900671394019c2c500671544019c02d0067010c019ca4100671604019c96500671744019c57900671054019c033009f1e24027c579009f27cc027ca49009f1b94027c04f011710dc045cbf50117266c045c58901170d8c045c5a701171f24045cacb01171c84336404f9492013e51b804f91e2013e17e804f8ade013e1b3804f95de013e417804f8bb2013e049804f8f82013e396876c8067032c019c033009f020c027c04f011728dc045c2fd011715bc045c36701172bbc045cae1011719ec49e404f8fae013e061804f81ee013e3208298808709ec021cacd0087030c5d7402d948e00b62a8802d82de00b60d2802d809e00b615d802d818600b201dc0010077291c01dca49007701b401dca450077099c01dc03b00870724021c56f001702fc0584001948e00060048001946e00065248001834a00061cd800180da000651e80018f120006062800193e60006072800181fe00062c080018116000652080018002002e0798dca80030e6c000ca47000328f4000c78900030314000c9f300032924000c1a500030394000c06d00030024000c0ff00031604000c08b0003362c000cd77000333bc000cbeb0003041c000ca3700032904000c965000332ac000c0bd000311bc000ca5900031e3c000c86d00033304000c00b0003006c000c5790003099c000c6370003377c000ce09000313f4000ce5d00031fe4000c0010087392c021c2b300870304021c1eb0087036c021c0ab00872a5c021cc7f0087285c021c103008704146304001873600065248001834a000651e800181ca000631b80019bbe00064368001801200065f58001820e0006660800180160006036800199de00066558001817a0006237800194b2000600d80018ff200066c580018f1e000651b8001948200064b2800193e600063c480019cba0006320800188b600065a780018002010e30580438d9a010e065804380861832000c835000332ac000ca49000333e4000c0ab00031fc4000ca9700032f7c000cc7f00030324000ca1700032cac000c00110e103ce2fd80f281172924045c4e5011700e4045c26701170fb4045c4fd01170694045c2c701170164045c19d0117260c045c2e5011705a4045ccd101172d2c045c43701172dbc045c7d701171624045c92901170ad4045c08b02132724084c703021313c440140ff949203fe1f680ff946e03fe0d280ff8b7203fe37880ff8d2a03fe1d380ff948203fe2c480ff907a03fe17e80ff92ca03fe56680ff802a03fe14080ff8c8203fe33d80ff8d0e03fe34180ff8d4a03fe3df87ae81e722dc079c9f301e71604079cc0b01e715e4079c97501bd036e17e80db87da036e40b80db9906036e2c780db8106036e1c98bb481170ec404540c58012031651b80c5949203160d280c5948e031652280c58dd6031652080c592ca031627e80c58182031617e80c590f203162c080c5856603166c580c59c9a03161f680c59aee031651e80c590da03165f580c5820e031666080c5801603161cd80c580da031667780c59956031605e80c588de031652c80c5803603163c780c5818a036e52480db834a036e52380db89fa036e52280db8182036e17580db90f2036e2c080db87da036e1cd80db8f12036e46180db9416036e1ed80db9342)) (q (ReplayFast.packedGroup 6 0x79402fc15500bf2d4c02fc7f900bf397402fc04f00bf1ffc02fca4f00bf2f7c02fc06d00bf15e402fc97500bf357c066404f9956013e521804f916e013e4fa804f80ea013e52f804f94f6013e4a6804f8c06013e14782a080830104027ca37009f00dc027c27d009f2924027ca41009f290c027c8b7009f013c02fc55f00bf2a7402fc3bb00bf030402fc0cd00bf0b4402fc2cf00bf165402fc0c505cd013e524804f946e013e01b804f817201f2020ca37008300dc020ca49154900de5208037946e00de05c8037948600de51e8037818e00de01b80418082013e2af81368083290c020ca37008302e4020c041009f031c027ca3d009f1e24027c037009f3974027ca49009f065c027c267009f032c027c001009f31cc027cbed009f3184027ccfd009f0044027ccef009f01e4027c46f009f2964027c49f009f21b4027ccc1009f377c027ca47009f15c4027cdc9009f3824027c0c9009f32ac027ce4b009f285c027cc7f009f1ffc027c09f009f017c027cd77009f27940274037946e00de05c8037808200de0638037949200de0cb803784ce00de0658037802200de6778037800200de639803797da00de03c803788de00de52c8037893e00de51e803790da00de66080379bbe00de52380378ae200de6e48037948600de7048037948a00de72680378bde00de6558037942e00de63f80378ffe00de04f8037819200de2b980378ad600de37d80379cba00da064ca4901931084064c197019322dc064c4c701930d1407340c79492031e2bb80ac80830104063ca43018f164c51e4041818e01066778041948e010652280418bde0106726804180220106000804198e601065f6804180f20106237804194b2010624f8041947a01064368041998201066c580418ae2010652180419b92010670480419956010650b804198fe01063ff80418a2a010672e8041808203266bb8a96818f2924063ca37018f02e4063c577015b2924056c197015b149405640c5946e031605c80c5880603160748bba818320fc06640bd83f22c92026c04d123502ee3b58188816f357c16f40b380d602ce497891c8163065c058c577016302b4058c0bf072d02b62bb81fa812f10a404bc577012f12e43d340418082025e410801a81270494049c12308a1022e51b808b8172022e205808b8116024e0f9810a81172d8c045c2c1050902264b280898b4e022660c808994ba11ca03fcddf00ff1e3c03fc63700ff2a5c03fc07f0113392c044ca45011302dc044c74f015502163f8808597be01b6522806d9c9a01b62f7802c80d728dc035c9650d1d0186524806189ba01860dc8ba6809f20d4027ca4f009f2f7c027c02d009f02cc027c3a1009f2d34027cd3101a5010e40a854280830084020cddf0083006c020c02d0083205c15e401b9bbe006e3e9801b815a006e016801b97be006e3f8801b862e006e6e48d26801700244fb40018002002e00d800b947a002e524800b80da031a000c01b000328f4000c27b00030004005ca4300172924005c1a5001701b4005c8b700170104005ca410017010c005ca47001713f4005c26700171394005c00b009f00d4027c4cd009f013c3eb403585fa00d6178803585d600d601a806194d22c92021c01b008728f4021ca49008701b4021c581008729fc021c1f5008707cc021c56f0087291c1d34041948e010652480418082010e2c0804382d2010e00080439486010e45b80438036010e51e804384f6010e1e980439336010e5fa8043812e12b2020ca490083140c202403b8ff200de527803397be00b6524802d906a032200dc01b005b291c107401b803600b61cd802d8f1200b6000802d948600b64fa802d949200b645b802d948e00b601680338b0200ce02c8033826e2902016c06d005b2924016c1a5005b291c016c695005b13f4016c4c7005b10cc016c717005b00b4019c01b00670004019c593148500b6584802d838a2b3200dca490037291400dc01b005b15f4016c0091359006e522801b9492006e26d801b9c9a006e655801b8736006e3c4801b8002006e521801b93ea006e6e4801b834a006e036801b99de006e704801b8012006e4b8801b9b16006e016801b8ae6006e2b5801b87b6006e6ef801b948e006e72e801b89fa006e2f7801b9aee006e266801b85e2006e175801b803600ce0008033948600ce5248033834a00ce5228033873600ce4fa8033801200ce4b88033948200ce01680338b0200ce26d80338f1200ce523803389fa00ce266803385fa00ce01a803385d600ce178803387b600ce45b8033913a00ce17180339aee00ce2f780339cba00ce5028033941200ce6ef80338ad600ce6c580339c1200ce00880339c9a00ce65580339b9200ce036803399de00ce556803380d600ce4938033806600de3fc8037906a00de1338037819200de5ef8037949e00de67c80378f1e00de52c8037806e00ee26c846e8037318400dcc4300372c2400dc1910037099c00dc3fd0037055400dc1e500370c2c00dc0bd00371b0400dc00b003711bc00dca590037006c01dc78f00771fe401dc8350077032401dcbdf0077293c01dccf90077208401dc1d10077287401dc6030f5900de0008037948600de05e8037820e00de06e8bea806b02e401ac65d006b03e451b403383d600ce52380339be600ce6fa803393ca00ce56b803399fe) (q (ReplayFast.packedGroup 6 0x2924022c007008b065c022ca43008b22dc022ca45008b0644022c045009f157c027c03d009f01f4027c009009f131c027c34501cd0116522804580660116022804f833a291a022ca43008b2904022c96513cd00f6524803d817e00f606180ae8077292401dc4290161001e04780079c96001e5218007916e001e4fa80078166001e03580079aee001e0e680078332001e14b80078066001e0c380078c02001e5248007813e001e2b580078ae6001e54e800792fa001e2af800780ea001e172800790de001e02780078002001e6e4800799de001e00880079c12001e63980078072001e27280078082001e01e80078d96001e48180078b2e001e6ef8007948e001e72e800789f6001e30f80078866001e21a80078e2e001e022800784fa001e1398007800e00ee5f5803b817a00ee6c6803b8ae200ee056803b924e00ea047c075011f0674523406b816601ae524806b813e01ae2b5806b8ae601ae54e806b92fa01ae2af806b80ea01ae172806b809e01ae019806b948601ae45b806b93ea01ae677806b89ca01ae365806b981601ae523806b833a01ae27d806b8c3e01ae219806b886a01ae38b806b808a01ae035808f90ae023e062880280d72924035c2e500d700e4035c4e500d7290c035c8b700d7165c035cd3700d7291c035c27300d702f4035cd7700d70044035c04100d70004035cc7300d709f4035cbeb00d715c4035c55300d72964035c4e300d70a04035c19d00d7392c035c4fb00d73974035caff00d70b8c035c6e500d721bc035ce0900d701ac047ca43011f0104047c001011f31cc047c553011f2964047ce4b011f22dc047c597011f34dc047c6e5011f06a4047c023011f2a54047c0b7011f037c047c52d011f242c047c723011d02de6c680ba80d70d6c035c0b700d7037c035c06b01831c8c48540b7816e030666b80c18456030663180c18406030607a8312816f02dc060cd8d0181031617a869881831354060ca97004102f673680bd9cde02f614a80bd973e02f624880bd87d20c4205dcd770177004405dc4e3017721bc05dce0901771e3c05dc02101772a5c05dc4ef18fd02de2b880b789de31fa059c07501672914059c19d148d02b62a980ad94b202b667c80ad8f1e02b63c28d8c813f292404fc075013f0b9404fca47165100866e4802199f200860108a42805b2924016c197005b14946164021804200b6692802d803600b6016809f90ce2932047c34d011f0d6c047c2a9088d01d60198075948601d6520807592ca01d603a808f8abe279a003c965000f1744003ca43000f22dc003c9f5000f0a04003c27d000f02cc003c007011f25d42cb406d949201b60cb806d80da2ca203ac03300eb01d4047ca4702f101d65208075948601d645b83e480db0384557404f9486013e027806d947a0102027ca3d009f290c027c033009f013c036c18500db179c520406b993e01ae45b806b817601ae193806b911e01ae4b98bc6800f2594003c5d1000f091c003c06b000f09c4003c00715dd013e522804f809e01b60ce8a46809f2914027c033009f28f4027ca41009f2594027ca43009f013c036c55f13cd017e524805f832e017e523805f8842017e263805f8a32017e0bc805f938e017e44a805f8b6e017e16c805f8dda08ca027c033009f0004027c82f009f2904027c5d1009f291c027c789009f290c027c9f5009f1464027c179009f2ab4027cc4d009f180c027c721023901165248045817a0162019ca49006700cc022c2e5008b28dc022c0b9008b290c022c8b7008b27d4022c4e5008b065c022c6cb008b0104022ca3d008b09f4022c07d008b316c5924041916e01064fa8041949201063c4804180b2291a01bc19d148d00ce51b8033817200ce5218033916e00ce4fa8033949200ce5208033948e00ce01b8033818e00ce019804180a2010613e804180fa010659280418abe01060fc804196a601064ba808e80672924019c04100671394019c03900672b64019c15500670004019cc7300672fb4019cc61006733f4019ca37006702e4019c0c70067290c019c0370067219c019ca47006701e4019c57100673724019ccef00673824019ca4500673934019c5ef006732ac019c8e70067003c019ca590067017c019c27d006701f4019cb250067157c019c573006715ac019c1f900670114019c04f006735dc019ce5d0067033c019c7ff0065017e05c805f818e017e4fa805f947a017e2bf80c880a322dc028c9f500a328f4028c78900a3014402fc3db00bf25d402fc97300bf05e405b4033925600ce08f80328083290c020c03700832904020c04100bf157c02fc72f011d010651b804194920106020805f817201f2020ca3d00831e24020ca43008300dc020ca410083010402fca4300bf00dc02fca3d00bf1e2402fc8b700bf27d402fca4900bf282c02fc89d00bf28dc02fc0b9015901062b08041948601061dd80418e5e010647b80418c2e18ca01bca47006f290401bc001006f31cc01bcbed006f01e401bc571006f28dc01bc0b9006f290c01bc8b7006f27d401bcdc9006f292401bccef006f382401bcddf006f00dc020c27d008332ac020c8e70083003c020ca590083010402fcc6100bf099c02fc03900bf139402fc19700bf01f402fcaa500bf2c9402fccfd00bf06ec02fcad900bf157c02fc57300bf15ac02fc1f900bf) (ReplayFast.packedGroup 6 0x644016ca47005b0bdc016ca3d005b20bc02f40219482008600e8021948a008628c8021800e00861f68021807200864c5802185fa00865df802194920086159802189ca008656680218502008652380218dea0086010802d807200b6133802d87da00b621f802d8e9600b65cd801480431904010c46b0029007600e802180220086677802194920086000802198e600865f6802180f2008651b80218ae20086445802194b2008624f80218172008603e8021947a00864368021998200860638021800e00861338021948a00866c58021856600867268021803600866e5802189ca008670480219956008650b802198fe008628a80218ffe008652380218bde008637a802181f600866bb8021952e008672e806e803b2ca4523401b9492006e0cb801b89ca006e01c801b800e006e4fa801b916e006e00d801d85ca0076365801d805a0076020801d947a007600e80218abe00862b980218ad60086605802195fe00860fc802185c6008658e802196de008619e80218676008615a8021870a00861bc802186e600860108033817e00ce061803381ae291a010c65f00432e0c010ca370043099c010cb25004309cc010cbd100432e14010c84d004301ec010c205004311e4010c3a91005007600d801d94920076172801d9652291a00dca410037006c00ec965003b0074010c55f13cd007600e80219482008600d8021916e008617e83e4803b2ca4523401b9482006e00e801b9492006e0cb801b89ca006e01c801b84ce006e003801b87da006e51b801b8172006e21f801b818e006e00d8021804200ce2af8033949200ce05c8033818e00ce00e8033806600d609b8a3c8043008401ac55f026d008651e802184fa0086592802183f200865f28021819600865c881ba8037001c00dc3ed003700e400dc267003728dc00dc0b90037180c00dc0c70037000400dcc7300372fb400dc079003715c400dc43f0037362c00dca410037007400dc9f50037292400dc1970037139400dccef0037004400dce09003701f400dc3ad0037222c00dca3d0037330400dca59003721b400dc49f0037291c00dce5d00372ca400dccab0037285c00dcc7f0037145400dc01b00430074010c0b900432924010c19700430eb4010cbe50041006e725801b97ca006e630801b8196006e56c801b80a2006e67e801b81f6006e0aa801b8f5a006e3ef801b8ee2006e10a801b9a62006e177801a806709f401a401d80720076003801d87da0076522801d803a00ce01f8033916e00ce5208033948a00ce01c803387da00ce4c5803385fa0f9200ec007003b291400eca49003b00e400ec267003b0fb400eca37003b02e400ec037003b290400ec045003b157c00eca47003b00ec00eca49003b291400ec3ed003b00e400ec267003b02e400ec98b003b291400ec421003b076400ec3ed003b00e400ec43f003b180c00ec4e5003b0bc400ec2eb003b00cc00ec733003b03dc00ec815003b0074027c093009f30dc027cc55009f0dd4027c1f9172900ee0c8803b8076262a022ca45008b28dc022c037008b362c022ca41008b001c022c3ed008b00e4022c0b9008b180c022ca49008b025c022c001008b31cc022cbed008b01e4022c571008b06fc022c2b3008b3934022c9f5008b065c022c4e5008b33bc022c011008b3824022c519008b22d4022c30f008b01f4022c3ad008b222c022c287008b28f4022ccc1008b2964022c86d008b0024022c49f008b2cbc022c4c7008b0bf4022c0e7008b32ac022cbb3008b2ab4022ca17008b0174022cb93008b31fc022c515008b3974022cd77008b331c022ca97008b01c400d400b8016292201dca450077108401dc1d900770fb401dc039007710fc01dc8b700770bf401dc033007715bc01dc73300772ba401dcbb50077007401dc1a10d5900ce5228033856600ce2728033810200ce1c48033872a15ba003ca49000f001c019c55f006700cc01dc2e500772ca45234033948600ce00380338abe00ce019803b916e00ee520803b948e00ee0bc83e480432924010c4e5004300e4010cad90043065c010c26700430644010c44100430184010c03d00f9001e02280079492001e003802189ca008601c8021832e00866308021806600865218021916e00866778021802200867048021800200866398021807600867258021809e0086437802185ca00863658021805a008602080219332008669b80218b2e008651e802183f200866bb802180d600862b980218ad6008652380219cba008627d80218c3e00862198021886a008638b8021964a008613e802184e600865f58021817a00862b8802199fa00862a9802194b2008627180218c3200866c680218f1e008605d8021804201d62f6858c80d72924035c2e500d72ca4523402d949200b62bb802c809f00cc027ca43009f2904027c96513cd00ee022803b949200ee003803b89ca00ee01c803b95b200ee0cb803b84ce00ee019803b948600ee0c8803b837200ee220803b889200ee01d804f809e01ae45b806b93ea01ae4b2806b80d601d645b807592ea01d64b9807581be01d6577807586ca01d625280758ade30ba035cb1f00d72664035cd3700d7165c035ca3d00d707e4035c0df00d7327c035c18300d72154035c94300d70224035c84f00d730bc035c2c900d712ec23a404f9482013e0ce8a46808b)))) (q (q (ReplayFast.packedGroup 6 0x330400ac46f002b21b400ac789002b012c00aca59002b377c00ac49f002b18dc00ac7f9002b0054010ca3d00430354520401598c20056065801595b2005667e8015990600560aa80159956005650b801598fe005628a8015815600566958015992e005669880158ee200562fe8a3280270d8c009c02b0027261c009c329002724a4009c82b15e9003e523800f801a003e520800f9492003e002800f92fa003e2af800f8036003e6e5800f800e003e677800f8002003e639800f8976003e260800f801e004e009801594920056175801585e2005617e801593e600562728015807200560048015803a28f2009cbeb002715c4009c013002b0054010c2fd004327cc010c4e5004300e400e4015998600562a980159482005617e801595d20082009ca4100272594009c5d100270bf4009ca3d00271904009c01300290086008802194b2008624f80219cba0086524802185d6008617880219b160086704802180f6008617b80218ade00867258021921200860b680219956008615f802181fa008650b80219aee008603280218ff601fa009c67b15c1003e524800f85d6003e178800f801a003e6c5800f800a003e4be800f8abe003e00d800f9b96003e0cb800f8072003e133800f800e003e677800f8022003e704800f8002003e639800f946e003e5f6800f8ae2003e03c800f8012003e51e800f9982003e237800f90da003e025800f94b2003e72e800f893e003e00780138f12004e2bc80139482004e5248013820a004e06580138322002a007cd77001f01fc007cc7f001f32ac50b400d94920036002800d8ad600362b9800d92fa00362af800d8036003601c800d800e00361f6800d99de0036522800d948e003672e800d93160036655800d948a0036520800d9b960036524800d8002003617e800d85e20036175800d801a003e5f5800f801e004e03d82f6801f31cc007c079001f15c4007c8e7001f2964007c00f0027362c009ca4100273824009ca3d00273304009c86d0027285c009cc7f00271454009c7ff00272ba4009c03101090036272800d948a0036159800d8dea0036210800d87da0036133800d8072003621f800d832e003617e800d85e20036175800d801600361b3800d802600364af800d8d9200360c8800d829e003662a800d8a660036093800d83860036033800d83d2003607b800d91ee00361bd800d8b4e0036201841e80170bc4005c3ed001710fc005c56f00170204005c0f700170494005c35118b900265348b82800b2924002c00500130b94004cb29148d0016005800593e6001600d80059b9600165248005832e00162728005807200161338005800e00161f6800599de001600880059c120016000800598e6001652080059b16001600480058172001605f80058cba00160618005946e00165f580058ba200164b280058ae200165238005965200160bc800597ea001617580058ade0016263800586ce001627f800589e6001627c8005958a00164e3800585b200161648005801a001651e8005998600162a98005804e0016036800582da0016534800594b2001672580058502001613980059cba001646980059956001624f80058bb200161368005847a0016119800582aa001650b8005813600163ae80058046001654a800598fe001628a80058ffe00160028021947a00860b68021989600861a38021887200862a38021934e0086109802182a200860ba8021856a00861868a52800b0014010cc97004334c4010ccfd00433184010c5b700431c84010c70f00431c8c010c2a900430a7c010cc190043273c43b400d946e0036417800d84660036376800d8b6e003664d875a80132904004c00b001327cc004ca4900131394004c039001301f4004ca3d0013291c004c17900130074004ca49001301f4004c1970013002c004ca4700132904004c179001328f4004c3ad001311cc004c0c7001327cc004c4e5001300e4004c26700132834004c009001b02a4006cb7d001b070c006c6e5001b1dbc006c105001b2054006c8ab001b010c006c8cb001b25cc006c579001b216c006c773001b19cc006c67f001b287c006ca21001b1724006c00d0bd500266778009800e002600d80098016002606380099492002603e8009832e00262398009948e002672e80099652002651b800997da002600480219c9600866e5802180020086639802199560086253802188de008652c8021947a00864368021998200862b88021942e008663f80218ffe00866c580218a2a00864f9802187da00861d6802180720086506802184ce008621f80218022008624f80219c1200862b780218102008607b8021824a008661d80219aee008654b802180fe008603780219416207a00ec015003b1a1c00ec683003b2bf400ec8ab0979002651e800993e600261f68009949200260cb8009807200261338009887e0026594800989ca00261598009837e0026004801d898e0076010801d81020076039801d81ee007600e838c804315bc010c1910043053c010c1c30043331c010c06700431c94010c459004314cc010ca630043023407b401d8a66298a005ca450017002c00eca45003b292400ec197003b00e400ec007003b0fb400ec001003b290400ec01d00431744010c9650043262c010c2f100430bac010c021005b02e4016c0bf005b1974016c03d005b) (q (ReplayFast.packedGroup 6 0x34000c6cb00030054000c97d0003157c000c0390003004c000c019000328f4000c07b00032924000c0090003065c000c2e500030004008c0d7148d00060048001800e0006133800180720006524800189ca000600280018abe00064be8001802a00060cb8001803600062b980018ad600061728001801a000636580018026000600c8001947a000658e80019a9a000619f800199de0006000801198e600465f5801180f2004608380118052004652c8011998600462b8801190de00466e5801180220076704801d92360076192801d9b1a0076076801d808e00762e9801d948e00760ce801d9c96007672e801d9aee00763c7801d99f20076037801d952e007663f801d9956285a00cc9f30033292400cc2e500330fb400cc789003320bc00cc18500332c7c00cc5790033169c00ccaef00330d8c00cc5cb0033003c00cc081003303dc00cc63d00331ad400cc9230919004e52480138012004e0cb801389ca004e1728013800e004e13380138036004e00280138ae6004e2b58013801a004e365801392fa004e2af8013809a004e0098019947a00665c1801983ea0272006c039001b0fb4006ca45001b003400cc11b0033007c00cc0830033021c00cc13901ed00565248015801200561728015800a00562b580158ae600564be80158abe00560cb801589ca005601c801584ce0056003801587da005651b8015887e00560268015801a00564f980158d9600560098015947a00565c1801583f200560fa80158fa200564cc8015891600565a5808a8027012c009c7a90027003c009ca4700270b8c009c0950bc1003e524800f816a16ea006ca45001b0acc006c11b001b1564006c153001b070c006c1e3001b038c006c44d0b8500265248009800a00260cb800989ca002601c800984ce0026003800987da002652080098012003605c800d817e003632e800d84920036120800d801a003e520800f8172003e51b800f92ca003e32e800f8abe003e1f6800f9492003e06c800f91ee003e41e800f86ce003e60c800f900e003e17e800f8f2e003e2fb800f8716003e522800f879e1df2006c0cb001b06ec006cad9001b0034007ca49001f1394007c039001f2904007ca37001f2594007c55f001f0bf4007c56f001f24f4007c191001f2914007c9f3001f291c007c01d001f19ec007c65118b100364c5800d948a00364f9800d948e003641e800d972200361b3800d814e003600a882c80132904004ca490013065c004c4e5001300e4004c2670013001c004c3ed00130004004ca470013003c004c009001b2594006c013001b003400cc0cb003306ec00ccad90033190400cc98b00332e4400cc8750033020c00cc43f003303dc00cc13b00331c7400cc28100332c9400cc1f300330064010c1590043015c02a4015946e00562e88015905e0056571801c801b2904006c009001b2594006c005001b157c006c641001b23dc006c00d002b1e5400ac797100d0036003800d94920036007800d80120036520800d8002003647b800d902a0036320800d80220036677800d98e600360068015948e00560098015804200565f5801580f2005600a8023820e008e014802394b2008e24f80238dca008e661802392ca008e4f98023800a008e4be80238abe008e00d80239b96008e01c802387da008e70480239cba008e05280239316008e72580239aee008e677802394b2008e000802397d6008e2b880239b16008e03f80239956008e0118027942e009e68a8c7e804732ac011c0f10047285c011c21500c900865248021807200861338021800e00861f68021970600860fc802180320086080802181ee00861ee85b4803307cc00cc1f50033065c00cc0390033265c5d4401592ca00562e8801593e600565248015800a00562af801589ca005601c80158f12005601080158032005656c801582aa00563208015913e005657080158f82005633c80158ce61ed2009ca4100270024009c96500271744009c00f00270034009ca4900270014009c55f0027065c009c4e5002700e4009c2670027001c009c3ed002728f4009c0190027032c009c1bb0027004c00ac641002b2e4400acae1002b020c00ac12f01ed004e27280138072004e133801387da004e21f8b908013003c004ca490013065c004c4e5001300e4004c2670013001c004c3ed001328dc004c43f0013008c004ca4100130034004ca470013003c004ca37001333bc004c0070013006c004cdcb00130014004c55f00132924004c97d00133974004c01500130084004cb83001307e4004c009002723dc02d4009800a00262af80099492002651b8009970600260fc80098916002613e8009800e00261f6800984ce002601c8009887e00264f98009932e002604c80098012004e2da80138346004e2fb80138da2004a011c0cb00472e440dd4021800a00862af8021949200865c1802183f200862458021800e00861f6802184ce008601c8021887e00864f9802192fa00860cb802189ca00860258021841200864cb802180120086015802181aa0086065802185b6008600980218652008618c8021919a008615f8021828600864cd83e2802b000400acc73002b2fb400ac079002b15c400ac3ed002b099c00ac039002b28dc00ac43f002b27cc00acd8b002b292400ac197002b139400ac011002b382400aca3d002b) (ReplayFast.packedGroup 5 0x65c006c4e5001b2d74006c007001b02e4006c191001b002c1c540078002001e00280078c9a001e51b800792ca001e41280078656001e512800783aa001e4f180078e36201a002ca49000b065c002c4e5000b291c002c001000b1e44002c005000f001c006c19d001b01a4006c2e5001b0be452240078002001e0028007930a2902002ca49000b065c002ca3d000b291c002c001000b1e44002ca25000b1934002c00d000b290c002ca49000b001c002ca3d000b291c002c001000b2894002c48b000b0014007ca37001f003c009c8cb14e10036520800d833a0036034800d89f60036172800d801a004e52280139086004e30f8013946e004e4058013849e266a002ca49000b1394002400f8002003e326800f87da003e133800f8072003e0cb800f89ca003e5ae800f8e7a003e51b800f9052003e068800f999a003e009800f85fa003e5c8800f8106003a009c79100272894009c80b0121003e09d80f6800f0004003ca47000f1ec4003ca37000f2894003c791000f2924003c197000f28f4003c00d000f001c007c98514810036524800d8ad2003627d800d85ca0122003c001000f2924003ca43000f28f4003c7b1000f28dc003c4e5000f291c003ca41000f122c002ca3d000b01ec002c27d000b2924002c7ed000b001c0024009901200263c88009944a002660d8564800b2924002c997000b0fb4002c0b9000b0014004cc590013067c004c30b00130934004c23b001300bc004c02b00130c54004c43f0013044c194400780f6001e4cb8b42800b28f4002c27d000b01ec002c099000b31642b740019492000627280018012000617280018002001605f80058186003a000ca4900030024000c2e500030014000c56b000315cc000c97d0003157c000c01b0003065c000c4e5000300e4000c2670003001c000c3ed00030054000c00d000327cc000c6cb00030004009c0cb002706ec009cad900270554009c6410027197c009cb6f00272c74009c70300270ad4009c33d00270cec009c083002710fc009c891002703dc009c6b5002703ac009c0770027028c009c0a100271574009c013002f028c00bc077002f0c8400bc31f002f005c00cc99900332bfc00cc1f900330b8c00ccb250033336c02940139236004e0088013947a004e00980199186006654f801991f22bfa009c54100272e14009c37107510046025801193e60046524801185ca00461f680118f1200463d48011801e00464158011948e0046171801181020046163801181ee004646e801180c63172000ca4900030024000c19700031394000c2e50003001c000c2670003006c000c005000315cc000c56b0003))) (q (ReplayFast.packedGroup 3 0x94004c19d001301a4004c2e500132914004c843001327cc004c041001318c4004c6cb00130164004c0090017290c005c5a700171cf4005cb5d00170d8c00840078002001e5208007930a001e52080078002001e0028007904a001e5248007832e001e27280078072001e13380078f22001e51280079486001e1f680078c9a001e4e680079886001e39e800796ba001e003800b8172002e21f800b801a002e522800b8c62002e405800b900a002e38d800b8b4e002e252800b8d06002e5c8800b96d2002a006ca43001b2924006c001001b2894006c039001b099c006c791001b0014006c825001b1934006c9cd001b) (q (ReplayFast.packedGroup 1 0x60018001999200060008005841e291a000c0390003099c000ca4700030004002c791000b2894002ca49000b1394002c197000b0014003c0070013) (ReplayFast.packedGroup 0 0x1476)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8044008001000000080002000000000000000008020000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8044008001000000080002000000000000000008020000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8044008001000000080002000000000000000008020000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 77, 87, 157, 175, 204, 219, 230, 234, 243] 0x8044008001000000080002000000000000000008020000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3b472865)) (.fork (leaf 0x1da1b42682d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc4581300)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2d44a893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xfbdf025c)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023c4768e9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x145683504))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xe619431843) (leaf 0x111e1c268)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d632c5586b)) (.fork (leaf 0x1e61cc29833) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x123816)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1622b41882d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x107607262)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13623445883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12a8a4)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x11a804)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11ee36270)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d239c728a9)) (.fork (leaf 0xee1d439833) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcbd9031e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x114197) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x101dfc260)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021fc3783f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe65c5250)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c668cb)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11762726c)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ea1d432855) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12589a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x20238440861)) (.fork (leaf 0x14227c4c821) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x10ce12422)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x85)) (.fork (leaf 0x10d18f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf3de0258)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbcd722e2)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x126645274)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 29 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x10c16f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xc7d8830e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x15222414809)) (.fork (leaf 0x16e27c4b893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfedf63ea)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe35bf37c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3ac578ab)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x114621440)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf21d439865) (leaf 0x141852))) (.fork (.fork (leaf 0xd212423809) (leaf 0x124818)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xda19426845)) (.fork (leaf 0x17e27c4b81f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x109e0c416)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b44688b) (leaf 0x149862))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12b8a6)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb7d68236)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x122e3e272)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239c54869)) (.fork (leaf 0xf61dc39863) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xca13422843) (leaf 0x122814)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xf616c1d81b)) (.fork (leaf 0x17627c4d893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x103e003fe)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x18628c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x129822)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1de3ac738e3)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdd5b324a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da3345688d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1348b8)) (leaf 0x1ee37c6b857)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x6704e)) (.fork (leaf 0x1a224446889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf7de825a)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc0d7a2f2)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12a64d276)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c718a7)) (.fork (leaf 0xde1ac2782f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc658523e)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x14620c11803)) (.fork (leaf 0x10e195) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfcdf23e2)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3cc59873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x146685508))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1622bc568ab)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x11361f26a)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xd55a3246)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xf61cc1d833)) (.fork (leaf 0x13e26c4b81f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x108e0a264)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x112a23)) (.fork (leaf 0x19623c45883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xae15429813) (leaf 0xee5d5254)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb5d64234)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1398c2)) (leaf 0x1141df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 32 1 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13666527e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xcdd94242)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722644a889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x102dfe3fa)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14622c41803) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe75c7250)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c6b8d3)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x118e2a26c)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x10e1ed)) (.fork (leaf 0xfe1dc39857) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdc5b124a)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023c440871)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10de14426)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x4f01e)) (.fork (leaf 0x14224447889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf5de4258)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11d88a)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x128649276)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021c437831) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc9d8c240)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e27c4b817) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xffdf83ee)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf61ac2d83b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe45c1380)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x17e2ec5b8b3)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x115623444)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xea1cc32855) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd8daa248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xde1ac2784b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x2023fc60881)) (.fork (leaf 0x15e27c4888f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xf1ddc256)) (leaf 0x1131c7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x124e42274)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1e61ec39863) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x620bc1682b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x105e04262)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15226444809) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xea5cd252)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xb1d5c2b6)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x138840)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021e434859) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x2b5))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x110e1a268)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2102202402803004)) (.fork (leaf 0x13625c49883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x12e8ac)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc2d7e23c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12c651278)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 16 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21bc2782f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x11f80e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfc5f13e0)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12781e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x63e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13583a)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd45a1246)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c4781f) (leaf 0x1528f4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x132834)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13623c45883) (leaf 0x148860))) (.fork (.fork (leaf 0xae15429843) (leaf 0xed5d3254)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xb4d62234)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11fe38270)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61d439863) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x121892)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722644b889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1025fd3f8)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x2022043c841) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe6dc6250)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba36c6a8d3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x117e2826c)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf21dc39837) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdbdb024a)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xea1cc32863)) (.fork (leaf 0x1822844f821) (leaf 0x15687c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10d613424)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x87)) (.fork (leaf 0x11318f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xba15429845) (leaf 0xf4de2258)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xbdd742e6)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x13b846)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021c437869) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x120810)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf61cc3583b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe3dc037e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x17a2ec5a8b3)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x114e22442)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1d439865) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xbe15c27847)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10a60d418)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2444788b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf0dda256)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb8d6a236)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x13a844)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1e61dc39863) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd0d9a244)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xda19416825)) (.fork (leaf 0x17627c4d88b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1318b2)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15224444809) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe95cb252)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xb0d5a2b2)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11be3026e)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3ac738af)) (.fork (leaf 0x1021e43b839) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12689c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ea3545a895)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x110619268)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x73066)) (.fork (leaf 0x1a22c448889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf8dea25a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11e80c)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13c8c8)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc758723e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x12222408809)) (.fork (leaf 0x16e27c4c897) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfe5f525e)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e638c59873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe2dbe37a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac568ab)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xda19431845) (leaf 0x113e2043e)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13be70280))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd5da4346)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x20230440841)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10960b414)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x10ea1b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb615429843) (leaf 0xeedd63aa)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb6d66234)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x121e3c272)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 17 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 32 4 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23a473869)) (.fork (leaf 0xea1cc29833) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xca12422843) (leaf 0xced96242)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b22e44c889) (leaf 0x150870))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1035ff3fc)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe7dc8250)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239c728e3)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1378be)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e23bc758e7)) (.fork (leaf 0xee1cc2b837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdcdb224a)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023f44087d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15787e))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x10e615428)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x5d03a)) (.fork (leaf 0x1a224447889) (leaf 0x14b866))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12d8aa)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbfd782ee)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12964b276)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xcad8e240)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xde13c1780f)) (.fork (leaf 0x10d197) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x130830)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14585a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1288a0)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba354668c5)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1368bc)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf21d432855) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd9dac248)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x10c611266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x20238460881)) (.fork (leaf 0x15e27c4780f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12c828)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x125643484)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1e61ec39833) (leaf 0x1408d0))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd259d338)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x106605262)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1922a444809) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xeb5cf252)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb2d5e2ba)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x11de34270)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1de39c5786f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144e82502))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xd619431843) (leaf 0x11161b268)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2402803004003004)) (.fork (leaf 0x1a62cc49883) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xfb5ef25c)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc357f2fc)) (leaf 0x3603c0600b11582a048030)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x12d653278)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 5 4 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da39462865)) (.fork (leaf 0xe21bc3584f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc4d82302)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44c895) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfbdf03de)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4768b1)) (.fork (leaf 0xfa1ec3983b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe0dba24c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2bf))) (.fork (.fork (leaf 0xe619431823) (leaf 0x111e1c436)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xae12423843) (leaf 0x123896)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4d897) (leaf 0x152874))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10760740c)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15623445883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xecdd2254)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb4561234)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11f637270)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61dc3a873) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x121812)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xbe15c0f817)) (.fork (leaf 0x13225c4a889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1025fd260)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe65c5388)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3ac668cb)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x11762744c)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21dc39857) (leaf 0x142854))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdb5af24a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xda1ac32863)) (.fork (leaf 0x14227c48821) (leaf 0x185703604))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x7)) (.fork (leaf 0x11218f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf45e1258)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbd5732e4)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x126e46274)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 29 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021c43786d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x10b13f) (leaf 0xc8589310)) (leaf 0x16a2cc51833))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19222424809)) (.fork (leaf 0x1ae27c4b893) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xff5f725e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61cc3585b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xde14427847) (leaf 0xe3dc024e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1722dc5a8b3)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x114e2226a)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf21d439855) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa212422809) (leaf 0x124898)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xea1942a845)) (.fork (leaf 0x1be27c4b81f) (leaf 0x154878))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10a60d264)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023fc7b8df)) (.fork (leaf 0x19a2b44888d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf05d9256)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xb8569236)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x12363f272)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 32 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1e61ec3b873) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x122894)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x14227c1081f)) (.fork (leaf 0x1b627c4d893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x131832)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13224444809) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1298a2)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3cc738e3)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11b62f26e)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1021e43b869) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdd5b3364)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10fe18268)) (leaf 0x1be35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x6a054)) (.fork (leaf 0x16228448889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf85e925a)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc157b2f4)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13c848)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc6d8623e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x18620c21803)) (.fork (leaf 0x16e2644b893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12f82e)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e638c69873)) (.fork (leaf 0xfe1ec3983b) (leaf 0x144858))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x17a2ec568ab)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xd219431825) (leaf 0x113e2026a)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x13e26c4781f) (leaf 0x153876))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10960b264)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19626c45883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xee5d53a8)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb6565234)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12163b272)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 32 3 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23a4738a9)) (.fork (leaf 0xea1cc31833) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xce595242)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b22644a889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1035ff260)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18622c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe75c738c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x13783e)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1121ed)) (.fork (leaf 0xfe1dc39837) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdc5b1360)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2023e440879)) (.fork (leaf 0x16a2a4528a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x10e615266)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x5a034)) (.fork (leaf 0x16224447889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12d82a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xbf57723a)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x128e4a276)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021c434831) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xca58d240)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xbe13c0f80f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x128820)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x13683c)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd95ab248)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb215c2a853)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15587a))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x133836)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2023f470881)) (.fork (leaf 0x15e27c4788b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf25dd256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xba56d236)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x125643274)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1e61ec39853) (leaf 0x140850))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd1d9c336)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x105e04406)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19226444809) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xeadce252)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb255d2b8)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1388c0)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021e434839) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b7))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x110e1a432)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x610a212422843084)) (.fork (leaf 0x1a626c49883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xfadee25c)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc357f23c)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12ce52278)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee3a4738e3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11f88e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x12620c09803)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfcdf225c)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x146685286))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12789e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee39c5b8a7)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1358ba)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd4da2246)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x13e26c4b88f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1328b4)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15623c45883) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xeddd4254)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb5563234)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x139842)) (leaf 0x3bc3f8700df1ac3384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e23a473869)) (.fork (leaf 0xf61d439853) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcd593242)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xee15c1b817)) (.fork (leaf 0x1b22644b889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x102dfe260)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x12622c41803) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xea19422825) (leaf 0x11862926c)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xf21dc2b837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdbdb035e)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xf61cc35863)) (.fork (leaf 0x1c22844f821) (leaf 0x1568fc))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10de14266)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x4e01c)) (.fork (leaf 0x12223c46889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf55e3258)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x11d80a)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13b8c6)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021c437851) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x120890)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xffdf825e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe45c124e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc5a8b3)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x11562326a)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1d439855) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd85a9248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xa213c2684b)) (.fork (leaf 0x1be27c4781f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10ae0e264)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023fc7e881)) (.fork (leaf 0x15e2444788b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xf15db256)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb956b236)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x13a8c4)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 18 5 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1e61dc39833) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd159b244)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x15a29416825)) (.fork (leaf 0x1b627c4d88b) (leaf 0x151872))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x105603262)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19224444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe9dcc252)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xb155b2b4)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11c63126e)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1021e43a869) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdedb624c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1111a5) (leaf 0x2b3))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x110619430)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x79072)) (.fork (leaf 0x12e25449883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf95eb25a)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11e88c)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x12be50278)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc758730c)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1322240c809)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfedf625e)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1ec3583b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe35bf24e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x17e2ec578ab)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x11462126a)) (leaf 0x1ba36c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xba15426845)) (.fork (leaf 0x13e25c4781f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x109e0c264)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023f47a8ed)) (.fork (leaf 0x19a2444688b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12b826)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x11b806)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x12263d272)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 32 5 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61d439833) (leaf 0x13766727e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xcf597242)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x103e00260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ea3545a875)) (.fork (leaf 0x18624c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe7dc838e)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3ac728e3)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11a62d26e)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23bc758af)) (.fork (leaf 0xfe1dc2b837) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdcdb2362)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x134838)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x6604c)) (.fork (leaf 0x16224446889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf75e725a)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xc05792f0)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x129e4c276)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61dc3a873) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10210418821) (leaf 0xcb58f240)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xba1540e815)) (.fork (leaf 0x111197) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1308b0)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee39c6b8c7)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xd219422825) (leaf 0x116e2626c)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfa1d432855) (leaf 0x13f677282))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12581a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xf61cc2d853)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10ce12266)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x12c8a8)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbc5712e0)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x125e44274)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 29 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d638c5586b)) (.fork (leaf 0x1e61cc31833) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd2d9e33a)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x106e06262)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x11e23445883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12a824)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb355f2bc)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11e635270)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x114a27)) (.fork (leaf 0xfa1ec3986b) (leaf 0x145683286))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe05b924c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2bb))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11161b434)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x640a813024043084)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xfb5ef3dc)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc3d802fe)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12de54278)) (leaf 0x1ea3b4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a9a7a4c8e706a23d1e03180c89e8b239c1a8806701913d0e16a82d31d4d3d061b383730e5a1e8a79fc2ad05663aaa79ecd751b093bce7798bd29e773bcc5e84f399de62f3a79bcef317993cd67798bca9dd33ba45744f339dd22b9a798cee915c93cbe7748ae29e5b3ba45704ed39da62b6a795ced315b13ca67698ad69e4f3b4c56a4f259da62b4a76bced715793c8e76b8aba9e433b5c55c4f1f9dae2ada78eced715693c6e76c8a5a9e333b6452c4f179db2295a78aced914a93c4e7728a389dbf3b7c5144f119dbe289a770cee114353b567708a189dd7282c7758ed513f93c3e77589f89e1b239436b4f0b91c21b32784c8e10ae93c1e47085069e0b239426f4f0391d201ec780c36b01c13bfe29c86809dfb15f42ee4efb9d62140439c84fe9df303944744ef797ca2f9c77ac24911e13bce5e38eb517913bc632b86590cb619747568eef8e461c9c4814ed18412161c3254da191d203846d080e69d9701244784ecd80c6017a76dc7f30fea3aa26d3c8ef050a369c1464ed795623acc5594ed3959e16245684ecf957e24dc5604edd95d605045764ee995ba3aec56f4ee3950a035c5434eed9dda2a5c5428a871dc63bb47738ed9152e3ba45258a5b14da3bb454c8a7514fd3b8e52f892f14c13ba65438a85148224945214eed9dda3ba476c8a5d1dce293c7718a3f1dbe28bc76e8ecf1da63b5c76d8ecd1d96360c6c089be9d973b2c4e64ecd9d9a276a76dcedb13c93b5e76b89f29da73b4c5014ecf9d9e284a76ecedd14413ba676c8ee71dca3b7c7708a7114e6297c5308a5b149629345208a43147628a450d8ee91daa3b444fd89fd13ee27ac71989e89dd3282c5028a0701be3ba2776ca7515053bae77589e71d5e27a2775ced113d53ba62a388e89db3294475c8a529dcf3b947718a3c9dcb3b947738ed91daa3b445068a0f140e27ec4fe89f713d638c44f44ee79dc22872772cedf14553b8e7718ee11dba287a771cedf14593b8650a8eb7142d3b7e5118eb114493b767678ed914213b3e7698ecf14013b4e76b8ed313e13b5e76d8ed713c53b6e76d8edd1b0235fc4de4edd9d96272a76dcecd13b13b667678ed513fd3b3e7698ecf13dd3b4e76b8ed313c13b5e76b8ed91afe35f44dd4ed99d96272276bcecd13ad3b567678ed113d93b3e7698ecf13bd3b4e7698ed51afa35ec4dc4ed59d96271a769cecd13a93b4676789dd1da23b4c6bc8d7713693b4e76589c29da33b344e84ecf9d9e3b446bd8d79136d3b4676589c49d9f274c766c8e3139d3b2e46f89c09d9300244b7800a9d8f00244b6800a9d8b00244b5800a9d8700244b4800a9d8300244b0800a9d7f00244a6800a9d7b001448980069d77001448880069d73001448780069d6f001448680069d6b000448580029d67000448480029d63000448380029d5f000448280029d5b239447088fe9d57238c46f88fc9d53238447288fa9d4f237c47188f89d4b002c46e80089d47002c46d80089d43002c46c80089d3f002c46b80089d3b234c0054e9b919e002a74cc88300153a5e440800a9d2b1f440054e938f9e002a748c7cd00153a3e3e5800a9d1b1bb40034e8b8dd6001a744c6e9000d3a1e37380069d0b1b940034e838dc6001a740c6e1000d39fe36f80069cfb1b740034e7b8db6001a73cc6b7000539de35a80029ceb1acc0014e738d62000a738c6af000539be356800a9cdb16540034e6b8b26001a734c591000d399e2c780069ccb16340034e638b16001a730c52d000d397e29580069cbb14a40034e5b8a4e001a72cc525000d395e29180069cab13f40014e5389f6000a728c4f90005393e27b80029c9b13d40034e4b89e6001a724c4f1000d391e27780069c8b13b40034e4389d6001a720c4e9000d38fe27380069c7b132c0014e3b8992000a71cc4c7000538de26280029c6b130c0014e338982000a718c4bf000538be00384bd000938b600384bb000938ae00384b9000938a600384b70009389e00384b50009389600384b30009388e00184b10001388600184af0001387e00184ad0001387600184ab0001386e00184a90001386600184a70001385e00484a50015385625080089c27127c0044e11893a0022707c47b0011383623c80089c1711dc0044e0988ea0022703c4730011381620d80089c0710640044e01882e00226ffc415001137f620980089bf70ddc0044df986ea00226fbc25d000937d612d80049be709640024df184ae00126f7c255000937b612980049bd709440024de9849e00126f3c24d0009379612580049bc708940004de1844600026efc21f0011377610e80089bb7086c0044dd9843200226ebc2170011375609680049ba704ac0024dd1825200126e7c1270009373609280049b97048c0024dc9821e00026e3c10d0001371608580009b8704240004dc1811e00126dfc08d000936f604580049b7702240024db9810e00126dbc085000936d604180049b6702040024db180fe00126d7c05d000136b602c80049b57015c0024da980aa00126d3c0530009369602880049b47013c0024da1809a00126cfc025000136760028023000d366e0028021000d3666002801f000d365e002801d000d3656002801b000d364e0028019000d364600080170005363e00080150005363600080130005362e000801100053626000800f0005361e000800d0005) (ReplayFast.packedGroup 6 0x2dc286bcc8b0f02323286ad09906de156407150d391de0a146f68286a1a31bf413b879ea19f17e40cd8ead1d7a3aaa866cbad21322eaa865cb7d16de252c5b850c98f0a240a863cf4f083e0c0a862c28911dd430e47380c91252031a860c7b10f5a23bc1328284a17f1a6433a50bd8a7219d285dc40b11e142e647790b7851a42d648b8288a16708ec47950b1815e125c0f150af913a226c48150ad91422294479823b076142ae7b687a2a1531df43bc8902a14f1414852c8e701a2245c06650a3847611641d84f878a2e3e1a850c409026a0f8a84fc6f7213b1344389509b8b4616a475450998d3a23b410486a911d1425e47681e9200d425647681e903b2424e0d681ab1d4d424628b855aa11f0f9c0ce815aa11b161c2ea4eeb90ea3e02771c2a711e13b662dc85bb1d513b9e1bd83eb07613b9675784cc9ddb16d42d68ea89bc723ac31e89810c7137266e48de31d4d3c662bf86590c993c6e39c87351d513b5e4748ef9124603aa769c313061e2402774cc3b057e30f2767c7a1134a1e72844d0891d9e3ba47698f23159a3b5c78d8f191dda3b947738ed9155a2a6c5578a5f14ea3b8c52f8a9b146202c44734ee3947229347718a6114be2a7454d8a41148603542a188e89dc7296c5248a5914de29fc7718a929e333c645348a7514f93c6e53a8f1b14fe2a547768aae9d9f3b7457b508996122c1c8448ecf15f142267918ac91e563ccc770cedd15e93c8e7918ee11dbe2a548448f1b15013b865558edf151e2a145438aa9153a24cc54d4edfa11229d453e508b9e2e2992844cf171e3229aa78bcf172112422c76f8ee1210e3baa845d079146d42268388a46a10f421c4748a0709ba2812843ca05204a281a842cbb91d7e2eea841cbf31d7a2fd2840cc010dfa300a83fccb91fb232ea83ecd19205a346a7decfbd1a8a116c6a14fbd9f7a23da789cd651d8e359a83dcd6d1d9235ba78dcf1914de3c6c8388ee714953c6678c907b20f23c4a83dd071149141e651888eb14663e244734edd95d63b7447685bd15d941de2c386950ca141d647b8faf20e73e64447507194823fa45214f9b8b0e1a547cd506f91ee225444b874b1f5d41b675c8eaaa0d723dc44f8607112941a61238275044d419e2be85daa0cb116c442844ca0c718ec475506199fa0efc67f505f9f023aa282ec75911e5416e31988eaa0b3175473185d8a0af01cc7555055991632347fc878b11e5414e0cd8156a0a323dc44789a71129413e42289911099413622488f6a09723dc45c87e7111d37a61818de90611412609f83f102b5411e3ef87e11d51369e477828d1b4e0ee41d88df51ba63aaa822c68911ce00dc065504387da0df41d85041813a0284753503f870e0e14753503d8e421cac756503b9e7e0a1a81cc75b11e540de22c837b089d40d667e882319fd40ce3c4878d1d5940c642187ed11e940be3c487850f1a3ab42f98902a05b0ff443088ee9e1723bc4798e850eb608f4785502b91da080c814c1311ef5409e2e2815d1276055a7e3c2c71f8d409602588f0a0471d3429e879c9f331d347cc50218052239a80fc6ef1d5140763a586ef0f3d3ef66a18d451f7a228c479501b8b0e23d280cc5dd12e6176a80bc8251052240a80ac7eb0fd23aa2809c2a511e140063e19000a0232c8c59c500f8d8a3ab2806c0e911d1402e3b188f2a0131a84288861f1f69401e0ec88eca00b0f14480500391d2080c07550018d5623527ffcd2d1d8634ba7fec94503b13e8e72d8fa29ff70dec2264ff999160c5c6464ff799fa33fc41788311d593fd610580ea9fe703ac4744ff19d5a1b143b14fef8d421a9477c4fed91d224840724feb8b3e21227f4c07d0a3223a27f3cc5f18e93f966628ec1198d3f766a78fdc9fc723a410180e49fc30dec2224fdf91e210241524fbb9f7635627eecfbb1aad3f0e7e188f29fb7207440d89029fb30db44784fd78b32160c7c24fd5916e22c44814fd38de61c4a7e8c81311e93f3e0d788eb1f9b19643294fcb916e1a7c46a4fc991ea203c4d988129f8f11642234fc58c1615a27d9c8c51f653f0e178895305e53f062f285dc9f7f17942f489029f7b350c2308d449f77354c7628d549f73188c3108ea89f6f3dc44474fb591763ece2c386489f631bcc3d04fa98e923ea27d7c61f0c3a3aa27d6c5a710953eae2cf884e9f531d1c7544fa78baa26242eb4fa5876a254c1db4fa39d1a3ab27d0c1db11d93d9e7b388f29f3f075c4764f9d8d3219e27cdc61b117619227ccc74b1d513e5e37988469f2b0aa44784f939d8a11f27c8c8ed040607827c7c1e111d93e3622388f69f17099c1308ea69f13019c28288f29ec309c47b04f87917a19227c2ceb30c2215b42b44f83914222427c0c5830ba93dfe759856d0b4615a27beceb3035e16142b44f7b83c225240ed4f79862a0c447554f7791ee226c4588f729eeb228445282ec9ee7225447b4f718fde1fc47544f6f8f761efc4814f658ef63d927b6c7af0f52240a7b5c2e105c63a9a7b4c8f511661b4c414880e9ecf3a143af8f658efe3ab27b1c8ef1e923d347b0c26b1d4d3d7e2c187f10ad13d767a288f29eb7177c4c285d89eb303bc0788eaa9eaf22bc450844a9eab11b42214f538e5e1ccc7544f5188863d3e16e82db1d4d3a16479875b1d0a1d7a7a6c8ef11ce3d241a88ea7045e0a127a5c2d1059a)) (q (ReplayFast.packedGroup 6 0x15da90cc8c90a3d485e46686ce9f7b23342ff4f13919a142283ec8cd10d141c610a82129e473c8c545907120fa2a8a796cf231e5a3c4c5464fff9ffe3ef28f1cfff23c5477e8ef91e2a42b33ec685521399f2342a908ccfb1a11483e67c8d08a41b336c675520b99b633a2904cca91da9481e6448c9aa40b321c64d520399123262900cc87193147fe62f8c76a3fb318463a51fb986e31328fccc39189947de61c8c4ea3eb3c7c6104ef3972e3bca8f9cb991de547c65b68b80a3df2dac5c051ed96da2e0a8f5cb4116ad47a65a18b58a11342245984f17a1122cba791cf231e2e299a791ca6314f53cf66ae8f3c9e43356c79e4f2b9aba3582799cd5b1ac1479e8f38b189dc3479c58b5089a3ce422458d4f2f9e5e2c028f3d1e71dc23ccc7958f211e462b2a8f3cf2f160947967978b029e7b357c79e4fbb9aa23eea7decd411f79478e69f8fbca1cf34f487351e19a76439a7ffcd171ffd477e68a8ffea10f344c843507f9a22421a787cd0f1e1d3b5665b8ed49e2332d47884fe599663f9483f8cbe9fcb3f9466551dd98ce476e62a91d9987e43366148ef7a102304a78fcbe31e3d3c9e5f08f269e532f7c794508397b63cc2840cf352102420c5ec8ef717d1420e8418bf6a10342046024ef397523bca79dcba71e753ce65d28f38a10b2e8479b4f35a3ae3cd48428b9f219a2eba842d0851779475e5c491d596e6474e5ae91d19692473e59b91cd96423c765868f259dba2bea796caa120e13b7683e8edd1e5a3c945618a9f1e393b7676e8aeea0fb2a24789ca6314ed3c564fb8f14a0f727d478a4f3d9e7a41ec7898d6aa0f741ec6b94f3d9e7a41f47898d68a0fb41ec6b84fff9ffe34ac83e8d209fff3ffc69a5087a10e34a483e8d1ea10f3ffc6994f0f9e1e349c83e8d1c9e1f3ffc6984ed59daa41fc6614ed59fca333a788cf1120fe3302788cfe5199941e683c907f197941e67f28cc89e3f3c7c83c8ef717e141e68418bfe9e3f42046064f279e4e3c7c77b8bee9e3f420c5fe4f27a102302a794cf291e4e3bdc5f64f27a1062fea794d08118113cc67988f291dee2faa794d08317f13cc68408c069de73bcc79890cd176d3cc68428bc49e773cec79890cd17693cc68428bc29e733ce479890cd17653cc68428bc09e6f3cdc79890cd17613cc68428bbe9e5f3cbc7988f21158e3ca2797cedd15e541c68388f2f1e4e3c7c56250719dba2bc278acf1520e241e47888ed51e1e421a8e5c03911cd47263f2856f0c2244f28e3ccaf195a471c6568353195d471e3d888f2a05f1e2c8174f5191ee11b47a850c99916323482a90c8a38b23b409f9096a0cf178c83351c391da1a6485e50b3913e229445090b3077141a675a9068a3833ac4049807500bd46fe85e88eca15b227c8564ffb91ee11647fd4fc791ee0b1c22c8fc7129211328decfc711ed46ee057819f03fe12640a681e2a3733ac403c805ea36f3ac403182c900bd400676490009f973b247e54fcf83463f3a768c1ff1da146d684c8210a36723dc16f8f549ebf3acc7af51b18be2064c54e8a9b0ac2433c07f88e6a35f14f43068efaa35b101c7648365091a128a8d5cdbd1b620c1a8d4cdb31b7e0c1a8d3c30d12460c1a8d2c79f12fa1e928d1c8ed200e24f40ee51a191d618f44ba863aa33f37b46fa83b4a33b23dc2268949088d3fb67f6900c9faf1fc47eb519b9d7202428ccc44b11ed465e22188f6a32b113447b51938c7223aa8c8c63711d5463e31e88eaa31b0bb4479518b9d6a1ae28c4c80f11e9461e40b88f4a30b204447a51839d8a232a8c0c80d11e945fe40a88f4a2fb3b1c24d517b819a239a8bcc67b11d945de33b88eca2eb3ae429751738ec223ca8b8c75d11e545be75a8226a2db3fa4472851aa2d71d7c47951699d821f4a8b3c71b11dd459638c88eea2c73acc088516185d623ca8afc2ef11e5457617888f2a2b70bd447951599d820de28abc2f311e5455675d8596a2a73ac402f5151818e239a8a7c0d111cd453606488e6a297032c4735149819e239a8a3c28511dd45167578026a2870a0c47751419d7a097a761cec3083944fe75b805aa27b3acc2b4513b9d7e088289cc2a311e144de14688eea26b0a2c4775133850e23ba898c71111dd44be38988eea25b3b1c468512b8e2e23ba894c2ab11e1449e15088f0a24b225447b51239d922352890c88f11ed447e33e88eca23b18d4475511b912e23da88cc89311ed445e44888f6a22b038c474511381c223a2888c44511ed443e0ee88eca21b077c4764f7b9ef623b2885ceb109fd44262ae88e8a20f156c47451058cfe23b2872c67911d9422e33a88ec9dbf3acc30985810ad13c867908edf154a2a9c54e8a9b14ea239c07b88e9150a2a2c53c908b14be14ec5304edf9dbe2a1487288e714ea29e48458a5f01362982881c1ff03c544064768677131e19ea87fc27504f63a9a87ec8f71176186c82850fb8f3a26843d150f9963a17ac58f50f786fe3a9a87ac0e711d143ce2f18efca1e33d6c82c85e71d5943be47882a1054a0914876cdab1d5543ae43a90e99096268c4215087a10e282276fcedf151d3ef67de8d48a1cf3ef46a350e59dbe2a4283cd079146941c68388a44a1bf23ac28190dea1c7210c42390150e021332870c71511dd437e475865b0c71437647a8d2310ee349286dcc3b056a30f286ccb6f0cbe) (ReplayFast.packedGroup 6 0x4172810c03b204245129cac34b06aa2402938c17d24e14e4e9228343234940ae4768097205546a699d92a51d5546ae8d591a9229d4e4645d87e711314e3e7548eed27154e367ec87c106194e2e29b84db1dc94e2635d86d123154e1e54e80f715353a06740917ea70b0d0c19e5383814e02943cf538191d24dfe29985371d514c0e479930311dd4b8e983858725c63bb27bfcea9202a16147bf531791de1eb498b537d808a4de29bdc7dd11314de60159144a6ef38cc7189106a6eb23dc45e9118a6e723bc38f885322cd4dc642f8faaa6df00bc8a252ed80da4bb2740ce8123014db6231936b88a2113a9b4c8ed03d204fc7d053679baa3aaa96fcc5b18e6320c96f536591764aba980d30122cd4d8e15c8eaaa6c301ac976535f80c647029aec3e512014d6e2f18eaca6b333dc90a92d926af341c6768cf0a6ab1af48c5535399e234029a8c169254d4d3e22e8f92a69b23ac32d850326894d2e22f917ca69331b49a3cc7f19214d16475919112fe464a9a1c5110c913c8e53a8f229e2b019492d507ba0f600e478a5341988a4cfe60c8c2ea67b04c499a533b91e6019418a8fc2a6732c740c28b1ea66f322c1938c8ca66b3aac92d933380624a9a998c57d22fe39ac2ee532f99c233c2996cfe90c914c16846858726094cae58e85f9163d4ca65a38b4e9cd315ec2ee8e690ca54c9e77a830ca64b15ec3288e690bb94c8e01592a6a6433964756531fa01a37a47ac531d81e223a298dd31b0ca54c663f99318a067322c8198c8ca637396c72b916a9cbf402c72f9038a6331afc8c55317a486392298ac27904e63a9a989c19f03423a9a988c8ed03d204c47d0530f963a17c458f530d97aa08fc5eb530b995a492c657530997aa490c5eb53078b0e21d484693059c86177296fd20724824824652920b1e224b7a978c65725e14c0e36291671d12402a980c97122c94bfe2809014a5fb1b1473f900aa55f196495752fb8a023aa297ccf8922994bde54e8a9b01fe040c75552f5a27a3aa2979c8e90406444a978c65d12054bbe6418c94a5db01848a952eb992a3292974c04724e54b9e6ff8900a5cb426c42252e38a2a1922970c87521194b7e9078cd925b24b7667292db99ea341296cd1df20fe3eec8f08f331fba3c82815d02b11d94b5e43c9122a05707a481552d5834639944bc8fcea5a7196c75652d184f209cc84952cf90be167c43a8846a59b2d3c5b152cb91de134c42f90e1133a44aa964c50122154b1e4768f9f1276443a962c4cf1dc939962bd86590ca139b67368e650ca13fc647788570d9239268978e4922cd3d9e4798f671eca140c7f852c39eca3ab43629172a5830fb485052bf88060f8a95ec5b7212d4aee47681e703ee3dea7e7c57b1f9d4ae62c38517118a1922831c8af08c223ca72ed11d1cba418a95bc09f01463a9a95ac685252e1a02959c8ef07e200dc8a352b19d524a7477252af8afe1942942c1a325094ab6429884ca5571a14954c59b0d0149ee22c927aa54f056c49a8160a54b23cc11c831122b54a8e869925b02b54a86083810512014a7e845898b22f14a762d785ab1d514a6e09d8ea6a5330d8c04c833ca52f16942d08ea8a52b134477252938fda23d2948d13312a244d2783c8f30a0222b447986c9247d3f362bf8fcca4fb23cc93e8f06a51f1f643ed8ea8a51b1a142d38680a517143432d92898ca6261c327528788c2116488c5285814a4952941c46d08e24482940c18703163de293fc81f10423ab293ec06711cd49ee2309116a4f3169c42c884ea1ef0df487b527791e6499c92d80651f8549d6117916ea4e700ac0518133228949c608c815ea4df23dc236919724db06a40d38ea6a4d723bc0179256a4d308cc8b7526782fa06047bc5265826204dc845526383d207cc8bc526184623a9c08b8383034e497e0909162a4bb055c49c8158a4b705f40c08eaaa4b302bc1b1833ca4af23bc11d83fb228d49560fe81e90262078a929c03503020572928d0d3226605646d581131d55493e016814b22894936298910aa4970d5c3dc88f2a4931f8c3f28ea8a48f1bec3ce5245a48a1ec41a988f2a48b1ed44774e778f621eb447788e707e200dc8994e719ce239dc8c04e739cf239cc8c05243847a1b2c4775241992a325c7fc8c7f18c631b291fc8f30f5a40e291ec8ed0b361a1488f523b91da16bc29f908aa4731c8415a88eea46f239c8a7891f229548d6032917aa467337c679523199be33ba83cccd5196241e2917cc8f193d48b66348c80a45731a463d52299882315a913d0811855473e60a8c2aa10730546185085a10a420a8eacb751715475e5ba8b909e6b47345af4f3196962d7a79bcb4b16c93c7678e8b389dbb3b7458a50cd95fa2c528edcedd161d477657e8b0ea3b347648ee8c7ca3b347648ed8c6aa3b33bdc8ec8c589def3bdc8668c429def420477b8c2ca103420479b8f311e6a2f72840d081182d3cde8e98f3723ae2e8a8e9d1d323aa2e328e9d1d123a62dda8e8d1cd23a22d828e6d1cd239e2d328e6cf1d239a2cea78ecf251e3a2c92792cedd1e4a2c42766ceb11b1a3d0c7664edd9e5a3b7457f52259b12361c75780451f16009a911cfd90f8d4886758809d00c6068402f50cf8be2064c8674fc58b561f6c75985830ade3f12763c68b1d8e1edc43288ab11a1487e43f86d8a43b21fc272521b9192))) (q (q (ReplayFast.packedGroup 6 0x519c48f915f11d6227c11c942f28b9519e479915b11d6227c11c942f28b94c9e36a9326a8bb23b409d83ed022e3e948b18dcf1d563694a2e9100a48723cc11d9242a8cb3b044815463892a23b4475860f2859490e479835122b5514e70e8e1928a623b2a2fc6970c913f7e0248fdea87b49143cf544d91ea461c4c29184a16f125447690b70c1e23aa85bc8e7022e42dca268493287a23cc39b8eb3085210e4a2f93cb1d5223cc3d6873711d622847838501248640e2a2fc495289a045c477945f285e23aaa30c03f1fd9517e476813b28ae4404a2ec68911d5516e3d688e728ae23baa2cd16b1f133e24473524387da490c1d8545787e2370aa16d42d11d951568098f9521763bd48c054538d0a4a5c8bb54398c1e228444c50b7a89a124ca1e88f3092a42dc37c9438a8a3186c45d8898a26f3adc1908eaaa8731cdc3cf87ad11ce04eca1c87ad11de49144788265226d50e647783f111de23b434a861b253e498c6e1513791de0e941d681151e7e44da6e1c03702b142de37c944d092650f44798737085210e421e879f248a1eb447388ef07d642dc47783eb1b863b9c1db8def1b9e3aac019903b11e142de4788265216e369ca1c839f0276458aa1cc3b7022a50e481dc8ef04ca40eaa26d43d11e61254476853f0a7a23d47b8944d11d5513e35f92431dce23baa26c73711da183c45088bb1131512e450911c9f373fa403d8f9aa88f0daca2354499d6e3ab2a23d41506063fa47cd50b79bde37cc85b54458daa462aa21c89f113150f61f6849508fe122421c843d287945262a0931d2291510636a88f4a87f0124474543b91de0d44959514991ce00cc1a89148a85f23b43078685220150ce43a8dc69f731bec37c8fb89b8f1bcc9b8543d91da50f46e3860f11d5371e4758dc31b8e239ca19942f122a07bc0ae8ed31b9a06647bc5433a86650eaa1ec13b022e458aa1dcdc71b8636940af8dcd1ef150e60198eaaa86f3aa47b886d5286b1bbc8c55429a85223b2a19d42911d950c684c8650a85f23b434a923ca85b1a5491d542b8fae22e444c531d8a724c7447354298d2a48f2a13c11b02b95096342868902b536ce77c8db32225508e29f8f989b4350746d08de91d55508604d853b11d13a268b38e491d123ab2a0fc8bb2241507647480ef00e243d26dcd14d1b72452aa0dc3e5257d506647b81a31ea94e1616180a506c24e12a0bcb1d163e064c0cd8eaaa82b0dac03d83029eeb08ec7ba541391de08ec1f59146a82305646e8815aa0df23dc45d906ea81f03cc07a8900a10337dc75552df8d324aaa9d4c079236d3f8647b84591fc13c7601791db827a05627dbc8f711763eda796cf231e5a4e1c542516191e645844ad918ca0f749147ec832d0f493e7629c8f9ca6b33aec75650dda1ba4d62985d30b1616239c83d8a7523b640449cd8f1ca38f43748e393a91896317462292dea5b3437496c5209a38e482283cd3a9238e41e2787d0dd1e1d3f968e38fe4a3cb4c2c8f25085a6124212986d30b26124c348408c309e534c247944f27a6123c9a8fad30923e93b869858ee09e5f4c2c7974edda61a4c2c76e51e7a616479a913d30d26164c249134f35a6164c3479a51d1a6164c348e851d9a61a4c2498591d89def4c3498593091dee315aa06d30d2616476a8e9d30b261a474aa05d30b261a3c72792d30b261a3c92796d30b261a3cb2791d30b261a3c8a8e6d30b261a47345b251eb9e2e47aa8f4cf1723d1477e86e91de9fff43747ff51e3a1ba478a843d0dd210d41fe86e907ea41b4ea4906520ba752482a788d1c71e213b568e38cab1da950269d48cd6a80f4ea466c5405a48608fc479540391ce03c4018914ea80314cc3a6879c9b4b05646d2815ea7ff05140a38ea6a17f42fc47653fd91da44344988f8ea7f705340a78ea6a7f3214442a8902a7ef198c3308eac9c7723a41b590f51df201dc0228ea69ce3185c30c869511ea161c7388ea9253a38ec84653f5a79a456448053f383d204fc0ac53f18d3216c434053efa29224548bd53eda2e226748b553eb91d2026487a53e9a7c237bc75553e79ef23f0a9f2c83f22ed4f8e477802d25214f8618d8323120144d647782b3006644d29efc84b27bb21d447a4f899f1223aa9edc26904de3a9a9ecc8ed0272425a9ebc8bb0b0e19429eac8f318ca3fe49a453d383fa44329e8c8ed03fe025c88753cf91da07a409f8f8ea79b0abc1588900a7971bd49e4c7ad0f3d4f1e61388f11892312c9e2d0db185e303c60c53c3a752471c66e8c2711e2306c6178c4b18ba31c46418c95194a3c4466c8ce5277e338466b8fe51942324463f8c6d18b64f066228c4721b6303c8e753bfa1ba33dc9ab921523c641fc9decfbb23c23f749d353bb8c96264c32453b9892e422a9dbc6970c324d0a9daced910854ece30488eaa5cb217c97253b18cb6143432653af892e41429d6c82311e94eae7ec9126a113215c4264f17a6163c5c8449339161542267709088a75333449498cd2a6172afc08d8ac0a61b41ec4735309a6124c3447951c791ce471c98588eea74f358c79e52c3a58623ca9d2c5330a22442a870c8ed012e080c9884e83812e04f49be509f91de134484f8e8321c14e8e47b88bb0fce3dca9d0c34324b14e7e29b84db25294e7647380a103d200ac8a6539ba1f22be29ccc13d26f14e5e47985030f1a) (ReplayFast.packedGroup 6 0x512467f558b91d6227c88e556f8d2a1a84ab788ec9be723c4122830d1be63e52ac4c5610ac63ab2ac3d0630846449285dd0bb22fd56161a1943cab070cf41a3833f12013d1e4738ea7256e3d1aac0c8ef07d608c48a3557f8dea4b12abec6f30faa21d442b884eaaf7050c9be557991ce0d4401b90c2aaef51dc76655759fd23bd43ba836b060555ce29885351d5155c60c1817f120155be05788e8aadb21344c68842aad7424ca779162aad331c46828c8319ea3254a859472aacf2be48668b2716524ce458591dcaacb23b405281e91ffb23b47fe8fa0aac723cc3d8916aaac32304891537b9176181c44f937aaabf231c8c0555d8d7e3c6c8c5555b858e3b4c185555987ce4afaaabc8bb0c0e4abc9698650a8ff3ad4710909328fe23daaaad4211f321e72aa9ceed0ba9554684c81fd0c9d553e6488c9321ae31e4915502589ba4094474554d91ea161c43a9180aa970b2c39b88f2aa931a848465547814a239aaa2c189031a3de2aa1cc4521b623c2aa0c8ed200e24b488651ed8d2e422a8f8d1f123da2dbc5b88b6712962d6aa9fc495207e465a78fd4ef08b246729e8c1a327a13ca647b91171336446aa03cc3b187a436c39488eea4134824a034ed59daa501a905ced524153ce679c8f289dc33b84595520da3ce2cb2a03d40724194c26a038ce69fcb3f946478ca29e4f3c9c9848f1f184554f67938c1ea8133c9c60e4fe59fca5022788cca71e2154ee7fc88f3206617dc2f990c8aa7321d447a550383e6239a9c0d46f11da029c7d082032701411e8239502a98f3884a6355379c3a386437d94ac9ea7387c7a9553590ea1f9c9b8553391ee4ecca0f5531a1fe3a9c87b9268a7430b0c9d05331a66223d296ad3b325a954be39b9438a9f33884a7c54f38e6253ca921d06324854e7e2ce939ea6fb02549be52fda5fa23ca98cc6f126314af62d892bca50b125c942552d8c1a1404926524f84e2493a766cd871d993dfe7118f7ea8930f24a24552b86fa0b141199068a91f523c47653eda7da23ca9ccc0a127314a7e94f88ecaa53182c2b685a122794a4694888eea19b47948665527a1321a5c7bd5235a46a239aa92c8e900de43d2a76c60529d9548e84c81ff2775548637d86f91d51547e45c911aaa3b23a4806892d2229546e3648857225d54664509118aa2f380448055158c1e445aa89d16f1d4d54460f58900aa1f23dc81f9110aa1b23dc24a9110a5d74bac672550b994a3c42a84d2930fce4442a83c1472a0b011c8a255039d523bb42c0860329fd4dd647b87311142181c9ba55018b0253fe2b7913ca9fb1f9c47b54fb9d023ab2a7cce1d0e5e1b54a63512d915644b2a7bc6d3260e3ab2a7ad099260d53ce450945d8c0e5172a78cf7f1d5153be1c083831d4d416e475905b223953b6280949aa9d70d9c19e4f7f9c3e386c3018f7ea9d302a40568ea6a843508447354e791d243d448c900ca9cb411c82754e3a412482aa70c8ed0d2a1bec2d894d4a9bf1bcc47754c9a06a23d2a61d4c329922402a6ecf252816404499c8b0aa9b723a487a891b1fe5536664894d7a81232847f254d5a99e422a868c26529424342a69c8e900923f8aa3ad47527e94d6e2f3935aa9a31a5c34054cf8c32185c75454cd9b36366497b88e6a9971a5c47452eba80e320c9758f10a99330ec83c8c3ca98f411ca62c6c32315530e61e8c3b057623c2a60c2bb057a240283cc2bd11e148be9179078a97b1ceca5e54bf9d9e52f616388f2a9771be476c501f8dea407aa5cc8f7222225748cc54b78a7e14f480a54b58b721fac42154b38c9e260c3265063a0c623aa796c8e714ea50845308f2ca96323a40ff90f4a95f04e409e8ea6a7df4fbc47354ad90ea3bb44214f539ea64b2282dc99320b552ae6f98eaaa9532d6c86c8b6316f1529e4738a751e59529683f92dda80e4b72a51cdb324b552863d688eea93f1d043a28ea8a93b1be43a0879ea9371d1428a910aa933239c04b80db246d525e0a78d8704e200b4a425495805a451aa49c53929154d761f4935ca1972dfc8658b5b16c55246163846d206d523e886892b1f3d52360d181a52241522e3a194898f8243eaa43c8f11dc625548095269848e0b1493453c98e6e4f22a42cea720824512a41c0a928f152065c381d517093e767ce88eca8ff181c7db500599fa33fc8309004a8fb07a40ad503b91de0fac81d547b832a0664480547980ee454aa3bc093012a3a9aa24c3c711ea3aac4179448a8eb0d344805473a80e3392a38c07b285d516e34286890276515aa35c68710c644b2a34cfe9285d518e4a7915ca16f239c21d843d087210a424a849311da42dca318117111a222ca34813b22c651ac88088eb07da1a246d2815f1b9a3aaca36945b107a1e7aa37c53f0a7a3aa2a36c8f30472519aa35c53f0a7a3dc447a5469911a1254a1488eaa883444c4949114a89f49143d6915ca8a723b429f9452a8c710ec2198429092a23b485b8eb328c6508c29c88e90a7e14f421c944f2881517645e8898a8833acc75494410df2462aa20d4411b4f3bd48d3544f8a7e3acc29e8ea911ce5014a3386c30d7e513c08a88f1216b23bc1f582651e7e42d46d35463a8c6239aa17c30912aa0c1aa33c8f322b6247c8af5463892a23b475994631f32519ca2888f4a8cf42dc24a8429087210f421d888728ce2284475546791e6)) (q (ReplayFast.packedGroup 6 0x23dc2288465233147f62288455120159d683188ad0761529e36a954ca8ab37d4a2a563bac76529aac6d58d2cea47f29d3d675274d4376b3a90dcacdf59bcb1d94dc9de75634b3a8ef2a77f59d49df51c7ab1a59d48e353c3acea56349e1530bac7659bc98552d9acea4b62914d58d2451479eb37963b23ce4c328ffd58d23fd3f9eac68fe69dbb58ec76e5227ac7659bc9134f35ac7659bc79a51d1ac7659bc8e851d9ab1a59bcb1d91e723b15036b1d940ca3a758ecb3791d2a81758ecb37940a9e4b58ec7924f23ac763c8a808d66f20214736b37963b239947aeb3791ea9e2f59bc78b8b4116b13eeeb3a8fba9fbb59d47ee56b5ab1a316ab59d66f167d5ac6b378b3cad5f563462e5181a02a16148c055ef8ada046caf78ddd02b15726831919c9bc7378cae456ad91ee11442319194ad5754e447a85870faa36aab54c8f7232a251c88856a78d32136caa956a5a766068c88052d38cb24b4ab51c02f24495a8608b9162ab93464c8d090632b915a7e08f9162a5cf0ed49738e0b8762382c1da569d91de0d149594e0791ee11448ca8e0707713bdeb37958d2c76309c77b53bdacea478c9de569b96f62d1c7985699858e566ab4bcf7911e5370e42b88ef205a21646e1538d8f825a34a088f4f27195a563f390eaad27135496256919e62475e8eb8f38ad1f40942c485d4ad1b00dcb4350fd8fce43f2b45c8f7113e5452b44c95722855a1e08b968587f605628abd5f70e6e455ab40c6f32d015a0e34b860125195a063d693c9234a52f48cb567f91de1bcc827567d8226458ab3dc8ef07f6450ab3cc8f70e6e5462b3bc1e9205a49c499e567591ea352c4638d4ca3d359bc59f91e8a1972da48654fdf9fbe23c2aa2c8f70fce4492940d2812a8a3b4ab39c45911ee418c93d89b3223159c624b9176a4bf045c92f566f96664ecc59a566d91ee11641679110acd723dc16c966988da58b2b33cc3b247230f2b16c8f72c5a465a925d24b11dd59966d48eaaacc7340463f8cf11922584a88dc49722355986a398cf4acbf23dc1bd965d91ee11b48de549586a252527f5c85f1fd5596e2d890eaacab0d44b2a529b82864a6ab2cd1d5210940ee4778eab006640eab2bc23b2cad488603c82c92441595e22c83b8a3733a9c8208f4f23714d4e84394d726a55956019828eaca70c2c493830caca33de416382f6ac9f239c032835127dd59360ff813f03d2025c24a81e2ac97496cb24c11902b9591e54e8a9b0ace15944815645ac7623a454393871e49590e478836b00925906478840904ca449ab1fd521108558f6a53963b94be508453055d996a22d8caec563988da0b1c78f56378f5a58d678d91a4ac67502461954358e8250d2b18c6f10dee3aa2789cf130a3958be03c8302ac5b2594826562b8c161834754562991ea161c43a8e80a0bb23cc82e89a522e1589e47987ad201558969d9950ca73f1bd49cf56238a2e1ddab10c8750faa212293cc6f924f1587e2dc913c9b573f444cf917ea5731a8495c4da39b4636ac86251db8056476a9acc3210f124d62b0ec039006e4592b0dc8e701e257e2b0ccf3916f22e3ab0bd2f10ca558561628ea6ac27535c67056118606256c182560f91da07fc0f48f7b1f1e23ac9d98f82ac0b58148905569822e0ec26ded18d1b7a456a79dc5f10bad3ce68f38f389de7479c8f88b691de62df48fa8b9323f63cec7f39409240230cca718c49241e3174ab492d8a10b479c842560da3ce3cea8f9d1e723e5582e8f38ef2a44f479c9134ef7a3ce3bdab04c8f511765532b03c8f3114240e2b02c99722354d669ac8eaaac073e24885861511d543d6474809701ee43d26e5c24322dd37366e68dcb02bd437667688f5261233d486e921519c24b6466e90351a093c568ad915d046a3c52b00c031033651f2affc45722f957f635085870a1a4eeaafdc8e900f652c2afcc8e7006248daafbc2cb0e7623ca9c6cfd9271a52acafac30d1b6e0c0aaf9c34105860cf296ecf991d6654c28fecc19186a57c48fb8c5d23fa31c49008c8329c63254907950b25ba4b62af8cc35278d57be2b694269f0723dc39b8f82abdb23a402492f2abd723dc3a19120abd300dc9f955e78fc253fa9d3cc6d190a481ca71920f23be3eec9d38fdd23c241fc6828cf528e6542c64a92412bcb435c63c532996fa432c86c9328abc723a40248ed6abc33e847fe9430abbf40b43fb9293076157762be85ed0bb9576e7348979264957665bd8b451e61575e47a9181135a4622aeac6012851574e35085870ca957466808d03206a337491855cfa6fe522aae6ccfd19fe20c4a2455cb987630f47749362ab93046c1d855c7a48a1eb495955c58bca17a47b755c38c1e4b7aae0c0c1018a451aadfd0a922d156f604b88e8ab773b9c1f595b99ba60ee2adbc4db2a9156d603794daab671bcc3d691a49dc723c4894891b1dc556c6341868f223d56be429886f109d56b630886151d514d4e6709352ab571a0c3478680ab5330ec81e8c3cab4f161489e55a58de64f22ad1d02d07f6537c42255a18a7a3b62acfc60727215676a9c83cb1095566e47b954b2241566683184592249565e03d83630605565609e9224ab271b143c19172ab2322d432e864ca3cf2e74a818b9aa41b48348f3958f1625479e8f38b2aab1f2c7458f8943161556366298c5105961cec479544999fa) (q (ReplayFast.packedGroup 6 0x42e447783d107ae0f4ca9c8297055a0a647f680f31eb25704881923d2c5649e4add94dd08aa4c32a8bcf5929b555fe26b957ea94f1eb42d883d707a654e491d964d03d2078c2c39305118a529a91dc7ad0b6248ec305899521ca51bca5b86bf0daa50d291dd08b2476447c29e94b72a2e3aa42c18eeb227a177473386311c863d9a743c5832a5142d63d686f30f4d375e45588a712055b16ab99704aa2f1bc49a64e7f8a2654b2b82c699217e26548725227a44e3bdc91496e9a1b6303aa53d0992a4618042878e6525874b0c4ba8f66a76f23d4462858725724edc26d8617294d5c363f388b92871401e4769703200e5c3447388e907aa0f44b7488f0a637196c98d56e983563a0cb74570dae0623b480381ab07aa239cb8695c703d25c141eb8e7f1ef6545c37988f1234a0f2c1eb83d107a60f5495f8e1511ce07a416c9069212600aca3e8dd92d89545e0d58e7f07a20f2c1ea83d711e25afe0d596bf2d7a3d3a73fc3d1014241047a78e7ea00f0f54473970d2b8e23b40f497052e060f441eb83d3291e401ca5c95170de64e0aa8bc3d511ce23bc959835908a20f2c1eb88ef2a2e00dc6ec947caceb15c4402505ba39e48a29a6c6bf28895c36b86840911e15c36476970311ce0f441eb83d32e1a167c9a690632e0a23b447a88e707a20f2c1ea83d32132416c9d988eb1efe4b84456967512ea40941dc8dd31bae1bcca9088f121724e9485a829711d201c4077951c9baf54e41ea83cb07a2239c47a970311da0f4cb82934d0b3e416c0d190990b0e177447588a71156375c83188ad077237fcb3a8dd325c240944ba930503824ecc8798e151d0e161c47590992516196c4748de30ca607e42e0850b2e1e3eacb88879e9d0f3ab475e882f1d0e3b0447481f91eb25c3c72887a51182231c7ec8fbf1f8e5474478959300e242d2b86d48f03564da405090411e9e39fe83488f09d0f23d48bf8e871fa2231c73f8fc722e5416e83194b8a69b4d3420488f0ae1f0b641b18e072b054d3647688e707a64d34b8786a111d2025c9b4570fae1e416cb8188ed07ae239c1e9934d291e23ac0d581ad2e1a20f447a85870b3e0f441ea953925c217748128ec12c523dec76b80c1290a0b6c83488f09cf739fc73d900aa7431e1c8c1534d91ea5c3441b883d2e1e161c82d859f2e0a23b4b8188e707a20f541eb83d32a72426487992e1260a1774475934d1d5a17942f496291d8223a484b93a11ca2230446388b51eda3f1c3cf8e851c6e4bfa728c8f51d8223a441e85872e06239c1e883cb07aa548c6eb879f1ca25c4671b90149baf06ac3d6924511de451c01696e911e14e8616c93a124b20d241a293029d83136c80a8501274958a62c380a5012e50849c188e90f3a1ea43d787c30a9a56447df570da0b65c1447688e707a20f4ca9c934d2e1a426435088e9012e4da2b86c8f50b0e167c87993050bba3ab42f285e91d02230446388b51eda3a1c7e396c320155c3eb8288ed2e06239c1eb83d30346523c0ff81f511d25c3c47683d711ce0f4cb8181a3291e54e40fa97051b8e5c3282dc59f11da23d447383d707a64ecca47909925c2416c4758605202a136c4748097212d416e2cf953907ae239c1e993b3291e426447a85870bba17a42f2930521e63854b8288ed2e060f441e583d51b8e42e470088eb0c061814a90884f10ba17042df905b0a063ab4b1488c1116a52e47b68fbf08a211549c18ec11bae2402b87c83d2e1a1eb4b3591a4ae1b23bc1e883cb07a65374a8b845503da0d648be56c585b25ab4ac1832d06b65b144804e879d0e39ec7e8570b91ea2314a7b954cae13180c3028ea8a5f74e2497d8e84aa2f0f2c1ea88ef2a2e42e2b83c8ef068a451ab82c8f511d62284acf56d78d8e2012b81c8f511ee1f9cb81951511d55c0e47b87e72e064ecc7c188eaae07239c47681e911ee1f9c1ea83d707a6425caa080a511d2571c8d297032dae445ab81c6f90df656b44755701a88223a2a8ac8f711425452b7fcf591fd95bf65b7865f16e1375e7cf8dd7200d5bd647a86d32de95bee34d9122adf323b42d3860f22ed4d563689354adef160489e50f1a1e63ab426c90f0adeb20bc8c454a79d524054a534f5585b23d52b79c6950d015bc647685a722ed5bbe84c948eaddb503c76b56eb8df6411ab74d6b7212542ee47a93050b0e3a4491188c1266242ec7d18648adbf2c2cb6f5341984e23c44778c1121b64d02af3c5ad0b02579ab73d093232d5aae1ea83d107960f4c85085b111ea54e4b558587118a1a5498286490a1e49fab6fd40d2dbd5b9684393bcadc74cdc75596e199160c846465321a64a41dc74093210c915b7e808939b2cdd4f0661388f1183630bc9e056dd8f8a448a89bcc8b191a4cdc89b9032acfb047cb3e56db8d8640e2b6cc5f10bf23ab2b6bc8a111d55b5630388bb22314c6639886d526315b4eb6988eca6d711949b556d383ca07d488656d1822e4fcab67cc8b063a3232b66c7731f655b2e413882d1205460647a91811d515b2608d815ead8f196c32c92c2ad8b11548be56c39d1a39fc7e856c1905e3ab2b5fd6bd20d2424a76fc56b1dbd5af6477802f228a0a6486256bb9ff2318a6d1ca9b299a368c75556b9904e461ab5bcf4f20d1574647a8ced19e257428f0d1e11fb9545e98688f09bf3451c8628df92a2d4c3620393cca9bb) (ReplayFast.packedGroup 6 0x5c8e7bc9056ae4339c4421571f86c223c2a03cc3b187a501c3928902ae3b322c646933726b143f624b90fd11ed5c6e84294d7239e48a4b5d5719983630ba9acc78d26b1417e776905eae2f3cc4b2c5715988a5ad4636571398760ae461e52ffa7825ad2b14c4d90bad564e98292faa36b3854a9c91b49d4723c412282ad1f295aae58e8b1f282e3ae4b6c507198f22d9c9948b932c1a50245b18b7923f230cc5c78c491e725abc60c91ff185e471ab4dcb512d3546d67018dd9081e46d48388410a61b37549865321a64223d2b4dcb5b29522d8cb4d56eb98f231ccb874e9f98da338463f94d8a0af0c34184824520ad3efe5c78f389bf340445a88b62a61b0c34afa9080ab8f4094aa488e8a4f3091c18156bf91de00d415990c4ae1f320c903924129c6542c907947319ea4fae682907f27794a661228f94ac2f40b442550bb91ee56b47c155c19d4e5a3e123916ea2c74f84036830aa1131f548444fdb91ea1f544c388c11fb5511e9a096b49fb7215447a93f91fb622d48bf523b88c657d28e9d1d321094bee99894faa8ab02ac03b9112a5b7483ca3992db25b14b5e46092d69b5f1fec80554a7878e0f2475553ad99fa4eb467f5353988a542cb5a947318da33d463f8d0519224d4c9de56bb98de31fcaa796bb1921401e803840911e1371622891fd2ae24dc60f7815aa9ff1614a7f569d80e2539a927c043012a493a8c9d1932322540cb6456758d92215cb3a4e518ad615e4b0f5703834e497a803d0072e0623d447383d107960f541eb83d32a7216c472887ad0de655f4475969d284214e429f94b70c024dc46e2937107ae0f541e888e72e06401cb4e853911d206a40d394a711e1371634a858725c24c14b5288f1204a4de46e288e9257e101c1b590691b5e381c812940f08aa0ec41dc91950232231ca2a8f589b5f40347f48daf2776194c75388c720ca4b4c7598ffb25f537162168f4f1b8a0ec2a53d37d2d6f5adc753537187a60f5c1ea83cb07a2239c47a9703200e394437985b12a7223acb4e94210a7214fca5b88e90a7a4dc4a5390070d2a5c0ca9c83d307960f4447a90071ca223ac473969d0a7223a4b2685b12afa52441eb83d5284248ec47888e900f611b495f836b26fa511c08b83b11c16458c22a968f2b81511e7a88f4f288e4db4227829f08aa5702a53c69525c25a94a5c906308b2529c47886950f5a23d43008587263640942ee9305080e42ec474836b257e4de416c936d20d2560c0f7819701e6057cb0b900ca1771e9478284e3243a48643e4916d21763f348079626ad4b2284acf5617822e01dc753569d91ea5c0c8038e510f5a54e41e983cb11d61bcc2d888e707aa0f5c85a879f1fb20b64300969d2c2e239c47a9703200e39441e983cb07a223acb4e87ad0de61e7c16c8601216a3f649b885b12afa0f541eb846d2d4a068ca8191c3211623a484c807b01324a649f580f301865094a088e031b425c3447884072e1d585e34a858725c25bcc84585dd204a1a1c0e181cd2c2e0cf4889941d1dae3fa40618653284a196c867569d87a20f4c3d686f30f3e0b6430090b51fb216c41e583d507ae4db4b4e83d307a216c43d686f30f3e0b649b68601216a0f2c1ea83d72a7211b4b35844f0fce50e422a95af109e22dc458885b2d7e426434c88e900f6026493c88f0ad7f1a0484586832c9a5afc481569d8d2a4b84b79926321161a1c9c181e31c2a585c47481f92b064afc47856178b0e1bcc76087bd0f861534ad79616a4f323a495f8407281e536ab5fc7bd11d14dc637985b12a724dc434294b70c025bca728d0070b625c0c1e883cb07aa0f5c34a88eb0c023944b5f927911e15afe84588f1039a5afa728ce5124f223c2728c8f5200e0f54473953907a60f44b8186950b624c142c385dd11d63944b4e95c7261a23bc9598359006e50ec30083cb21720f5c931879f11e2515ca08815b0df61be4203811b1e7e065c6fc95a71d72118c75496d91eae3efa93cd0070a7a23d41ea88e72a720f4493c86950b624c142c385dd11d63944b4e95c7261a23bc9598359069a00dca1d860107960f5c2038e9f0df25484b7595a7023657bc9734e9f91ea16c434a92e1204a54e4982853f0a723c1490e87c909c241f498686010b0e17741e5884f0f4a3a6474f88f50b621a5497090252a724c1429f85391e0a48743e4853d261a180445696ab208e42ec361900a9d3f219c74f8ea31156488c98d95db2e153efe2808e849ca3180434a85b10d0a3dfc946946f296e1be442785bf26aa4b4c8d0538dab4e51ba85fc02d2449378e16c8345014a0cf293cd27911e157064748fed1dd6510293cd27911ce23bc01b83d52b8e5a7447583cb2172401c2d8970307ae0a5c15682992b821e7c37d86f92c56378c0d190bf211623a484c97109bc70a6414b846d0b621e7c3d186fb0df258ac6f1829905260acc01b85b107960f541eb86992e0a498c9cc938c9bc723a403d964d1bc65102b88c07b28815706a1085391fda57044744de3a132422a93cd27911e13bae70a940ea4f3401c475868511ce0f2c1ea90b90b625c0c47a8297053249e480388eb0a725a0a93cc8e900f6510484c81ff21ca447ca10853f296e4ecc3079278a61b20f4a6ed4b70f3d5aae47a88c50b0e23c4a9c96ab2bae185c73886d528de1e7aae0cf592b82504293cc3cb07aa))))) (q (q (q (ReplayFast.packedGroup 6 0x23acb5288ed11ee5e1c24b88ef11e20d841318de311cd4c3684296ab2e4e4752851c8ef006e0fecb0d83512146595cb3d8db9023237d47554ef3835a06ac84994ef2e555e1e47783fb193a5e1c47b88eb21b223d45a28c792a72343447888e714ea58ec01b95672e8e5ac49228351169e3bcc47788f121b6309c6088b8715f23cbc90696b3168a2d4cb1d95672d622d3c8658b932c1a50246198c492d5e47a48f8960b23ea47ec47383fb006e5d1c1a88c631fce491453a8c9d2f0e34e447b88eb21b233b447a95391a1a4c348159387161658bc543930b1e6e2de45c78f3926825ad4b69953911ea5e1c47783fb11e2239c01b9747248a23dc986902b2c5e2a1c476809706a229d464e8d39170e23ac86c8ced168a343437e90b905325b3c37c86fb2e6e5ca2b67ccdd2d9e47e2b69d76119ba4f0cb75908519fa33fc8ea882f078e5442779cef320564e1cb69962f150d3bce63188ef11e2436c6138c9d1a722e1c86c8c1111ea2be4797920d2d662d4c8f48d0d11d22a14baa96d3153a2a6c2b185611fee469464e90d919da23d468686fb2a42405430195a729fe15ac66e90331de55446b5591d0ad9f07fc781562faa92155c2a587a2a61b23dc47783fb11e2239c01b9747248a23b40f48a75193a5e1c69c8b8711d6436467688f5168a34344748a852eaa4694a9086fd1d661fac30195a72d7e42e4bb394ff02360a4c66e815923b6055c8fc8f4f261a11b4b1789652d1e52bab94c7d52e52212ab69cc1115f23cbc90691e92d662d4c8f88b872c1647d461388ef11e2436c8fd90cb17265834a048c3318925abc8ff8d3911ee23b4b378f3716f22e3c79c93412d6a31cc64192072482542c76a90dd29ae5aecbc7908523aa3cc45ad846d034658b416382dd05b6318ca578c6d2da631fc6488c8b191a4cdcb7096cf064a505c8e88b0b2eee1034202951122195ce6098803703d25ce4a4754ff8c0653fab5ec119079253a61da8965075d5e3e60888ef11e2309c86d905aaf0f23dc47697870b6e5e3c47888ef07f606ac0d68f8b29d20b6c1c0968ea9d306ac84994e92d795e3e47788eb11ee23b4bc381a3035616dc474975511ce00dc0f492a7236a3dec8208eb51dd95d7647780370dfa42e447882992eba5214b95cf4f2d1d5c6e75a9094aa8733d47889472af0f16dc47b88ed2f0e125cbc488e6a36b05a48da5787af0e16dc47b88ed11de550c47488e7006e07a404b9097254e5a1c7c78e110906380c6ec88f111de00dc1fd88f72d7a5d1c7a7834d23fa24042318f8c9b47046497351f998222be4797920d23d25acc5a991f12c1647d479195672d622d3c8658b932c1a502447788f121b647e46138c3318925abc8ff83fb18f22d6ca548b8f1e724d04b5a8c732dd6320c67e8cff240e49041e383c929c6542c6d194732cde4efc7988ce123aa5c6aaa1c8ef07f623acbaa88e7006e550c8d292452e8e23c2aa1c6f91dd95e1e2db88f711da5e1c24b978911cd5e1ebc388e9252616dcaa1960f11cd550e64e8c11170e2be4797920d2d662d145a99787150e3c8cab396b1169e432c5c9960d281223a42db8d3923d247c4b0591f511da23ac86c88ef19da34345ad94a9171e3ce460c95f1186a5abc8fb91ff11ce29d49c3966f1e62475484290832a865ad4bc6839507163374b95560f91da025cb0757878b6e23dc47697872f1e125cab288e6af1f23ac477975507f6239c01b85ad2a424694922974711e15e1e2db88f711da5e1c24b978911cd5e1e4778c11170e23ac86c8af91e5e4834b598b4516a62d6c5b38b7d17265834a0485b71a7247a48f8960b23ea23b46768d0d193a5e1cb588b4f29522e3c79c8c192be230d4b5791f723fe5e3cbc885b7072a5e34473579199ba5bac9a096b4af1f33f41c588e72f1b07a4b42578b91da410484b578991da029484b5787ac76559abc2c02b11cd5e0e6179752af035e0404c94caaf035084052908aaeff55c495356edadda23a2bbed42103aa422abbdc7ad0de61e7abbccc8b191a0c741928900ad0b00dcb42577782f22c2abbac2791d055dce808966f23622c72bb8ceed21d15dbe0fc8f8eaedb2e4cb06576b98e64e9abb4c32726b15d9e14b90b911cd5d9647780372e0d52ae37c879b29c136b66d694aaaec72c9cb585747ae8e451abb0c847135e210abafc193204d5d7605096bcaeb723b48d2879f11d250840ff8f7aae6b0b74b9a575980e20c9c1825757a19e2c7ab17c2dd2c5d5d5628093a4aea73114b5a5751806e51f2ba7c20b1e055d36a1095a4ae973aecac4574991ee22ec7d79050ae8f0a448a1574591d24cd47ac969ca87b5c1ca1e9146ae87477480857419b6a3704a17573f9fb20ccc3d2573d8df61be42db88f50d2a161c98394cf0bba4c840c988c71e7e57d416e82db1e9e52bc759946f29c14e3637d86f9299e4e34a70523ba4b648ecab856bd91de099cb5e573b807200dc897530d87620ebc218930cae7305a40ad57378a02411a9d2c60527493bee3028efaa8f7322c64696e3064a0c74a3d5141855a45029e1ccdd278e5abc6388c791906481ca718ced11ea4f049e196b51916323499b96eb0f1a5732b9ac07706055ccea538cfea2ab15fc41085710cb24552b98d1d72b195cbe8088b50ae5b43a4aefd5df108d5cae67e96eaae53200c4009038ae4f404479857258586) (ReplayFast.packedGroup 6 0x247493991f903c605a40fb947d02be560c01c811704e63b9475384d525da5b4c75e9676ae3f5ca4a9c97870b6243a2706c8f511d65a94bc38ec111ce53f437995392e5252d484485b12cb6211c8168e0d11e223d42d895390d2a423481293070fd21804b8f977711d24a4c2c386950c020b6488695091e1a47e422a8e130c9241dc7f492d32a3a3af46d15777a8de422a706c7e90b0e54b4b5390149bfb18048f6525f825e497a9edc03707f60d149ed828e9b4703cc07a8da31eb14b9e1b0846d05b223a404c807b2b2e51c46f4829f1fda03cc07a8f5902324b9c6fe940f23fa38341d94ec1a9fa23d476087e711ee125cb94977711d54766a078ef8a3db55cc8f657778c0223d43f587e90b621a54a37908a9d835ca4bc3965b11e9512647488eb19fa33fc8308831078a0f1c1e4940f2e8a539ca81891500e2512492d865b284e4682a96c5112a595ca647394fd11ea2be4797920d23d25acc5a28b5323e223ac63c95391a1a23b45c380a503d2582c53a963b2ace5ac45a790cb17265834793972925261f9c3ea88f71a72337416c84972d5a50645ad94a921b22e3c79c953d1d824ecc30295091e1a5e2496391a32cda47e480a84551c2616dc84c977718c64234b8f8587204a136c9dd88e9150e23c46138fe9270e07e46f18c33201a530c60791f7278e03c407a940f18323f9cb578dfd1c0630bc63892e7163a3114641811923b2489cb5a920724825b8cb5d8e409d8323ac47a97290fce23b4a7e88f7092e5e1c47381e9014a54e476091a3262205dc93988f09d8323d43f388ed11ee125c0528ec111d25e4484c92c7221a23c2bc8c8f50fce23b447b85872f224434478579191da23d43f388f7092e0b6494987ad28325424b36979123f2418c32892d30d8a4bf4bae900a9c83482c7888e40aebb3a348c44ec18b0e1fa435097551d82554ab94c8e729fa5e1c47595392e524eccbae88ed11ea125c9c6575daf1216dc8745729a9fa239cbc397292a7223ac476975d03d202947fe85b70de6210a939d2d124e63bcab94c8eb29fa23b4bae88e711ea4e34052972911d253ec84c92c7221a23c2a7dc8eb11ce5ca447494fd11da5d7447a938d2a7253ec88688f0ae5323aca7e88ed2eba239c47a938d014a54e435094fb2e5246d488688f0ae5323b4b9488f0a36b23b40f4813d005646d2a7dc8f50b0e53ea8dad2a7236a3e82a7dc8f52f2247e4328865b29f55e4647681e9014a5e248d185b72609443696897751de553ee47a92af29f55cde80a90e8ad9f23d42d886950b0e4c82b69d28b255e3ab2baec497222e228447b535992ee3c629c6c8f711425b528fcc8c711763c329a8c131036e4d42786c8f705b258b290fc5211dea487c7864e018e3a45928d5cfe906115ca69688ef29c833f9486e4e4b9c9639042eb57679d76572aa7ed78711ea53f4bbd94b72cb55d3eba788e89dd7215c3ea884aaee72be4bb9506d99fa33fc7fb83c9078e41b2b07d0cf254d588642b96209df73af4ac454b191da523c7bd80a1212553f647697870de61eb447a95392ef646943d29089284223a47ec94fd00f607fca588efb0f5a1bcc8d288e911da16dcb074efb908640c442387e7205a239c47b81e901e603d423693d12eb638442418139027a4b9c7a781191b4153f647a88eb2d4a23dcbc387ad0de6469447488e720564e1c5c38b45150e3c8cab396b1169e52a45c78f391a7243645ad9539211232746869612ac1f239c0f4960f2eb653f2b09caf91e5e48348f496b316a647c4b058f232ace5ac45a790cb17265834793953d184e30cc8fb93c72d5e47fc4788b0b19ba33b447a8c7914ea4c2c79891d5210a4f049e196b518c631ccb758ff9190633f467f920124820f1c41794e32a165aaca3992272c255c46b8888e8ae0704bcb8155958416444a6e4c8f705b259ac93781a91b914fae47b81a3092e58b2b95c139027a5caca575349a1ba5ad49a494d6a06b0f1c1dc53bf99ea4efc90a8ce119ba40d49f5578791ea23acb52978711e1584e9df96bb2c255e1e47788e72f0e0d1401b83fb2e8d5e1e47888ef07f65e1c473803711ea54e4ba387b12b2a3becbc388eb0c023bacaca90bd150e23a4a9c88f511de239c01b83fb2e8e1ec41a897670faa5ca4bb094ff23555d9e66e8359193a2e1453a8d3911ee43646768b451a1a1bf485c97672d7e3804149829923f211b403d83052882426470a820b03f6422c98393e1296e4e349ac973d223d3bee3cf94b710855cf6317863122d542f634b90bca3571404a9055958b625e1a9b8c17f26e143f69848cf49dd723bc47388f72f0e23d477590fd1bc623c2775c8ef11ce00dc47b88eb2f0e180447a95391dd6508429e85390ce652dc474884b108640b437e90b911e20a5c14995951de646acb9e4eeb9dd65e1c475866b0cd23bec4784eebaf0e23ac30096f30b625e1a6f1c36104c6378a74bccfd19fe20b474b89029df723bc1fd88e7006e23dc30095392e8e0d643d887a30f3e3f6437e90b91c020a4c14c93991de646acb9e8eb10a024e9477d94ef11d23fa4a5c951d28821144775573d8df60fec0f4803711ee23d4a9090151d66569c7a7811b2c5a5e340ab846d02625cf28d5c6fd11ce23bc1fd90b905324e64779829303d200dc0e981d528225a1c79f8f4f23564bb4218975cac5f045c753578791ea)) (q (ReplayFast.packedGroup 6 0x1bf48a3556788b252e2b1dc8ef11da5ea4098816f11ce07a401b92a6a9fb1f0485a570ba6625c2a88dceed1ef61454a9154f388b23d0ca844e6b9cd646228f4d631269a3aa2b54c8f708b25aa48f483b0ae9348a461d8c3d1dd24f06395906ca633404479b4fafad5640428f4c1171e855ea6b9497a923d2239c7d7931911ea1f9c45c96090ede1dd447893c122d54c6647a93190fce5d227d7c8f50fce54e447495b31f5e53cc47495b311ea22e488d54f3aaca16dc874516b8f5a1bcc3d24faf91ea3ebc2c386a10b6a421626d85d4a2371f9c476911b114223aaba4d0eb0b6a5d228f4d7a911ea5ca48f4908511ce23dc16c88ed092e4a4ca0c88eb2f4623a42c387ad22d6443447851e991ee5ea45c388ed11ea5ca457c8f2f241a5acc8f495390f5a239c0f494f325261f543f587e929fa23b40f486f30f5a327447b8b872e522be4797920d2d6647a4a9c89490f4a46949c1876511d22a1c53a963b11e24e1cb3795672d622d545a891f12196582c5c9960d1e4e5a6c23681ff2eb659747818139027a0a747a7968f233a46e48319458ad37309c5c3969b171e3ce4a9e8c3323ee4f1cb5791ff1d2e23aaa7ec8eb168a2d4c8f8960b23aa23a454393d11e462d6cab38b672d624ca45a78b93295258345c78f271e7254f447688e7012e4e1c0f486f30f5a32743d2930b184e30cc8fb93c72d5e47fc74b54f3ae525ea437987ad29e545ae47680af11ee0b64949916b1f1251e4a7e88f0a2d723b405788f7092e0b6494988c511d65424963966d20c6548c3b5916aa10b23dc47688f511ce4214ace88c52a9a23a43ba88f1278323d42c388ed014a125c88692c72a4623aa842c8f7092e068cb3551d58f824dfc3d14e978ede1dc447a858723122d6c3b987bf0f7633743798d3911ee2e1c4768ced1a1a548c9dd90d91ef61a4c2db8847168a40b442d88531e623a5c7b791d5105a42141dc93c108b25ad4631976aab3b23d4bd188eaa9e71e943b8876f2a995ea647a97a90fce5ca4a7988ea9f5f23d495c97a71f5d5ea647588f711de23b447397a91bc623c2bd4d72921ae30445c38af91e5e48348f496b32c76559cb588b5523e2582c8fa88e72f5223a49c38a75150e59bc5a890cb17265834a0488ed03d223dcace93d12d362e3c79c8c19186a47dcaf896af23fe575c6318c71240643645ad8c9d1a7234349a096b518da321464a950b1daa4374a6b8c91245a5e3c84291d5168a3cc2acec8ed11ce5ea44748097193a23bc01b959d03fe0fecbc388f0ab3b23dc6088b8715f23cbc90696b32c76559cb588b5511d24e1c53a8a872cde2d448658b932c1a5024476809723d247c4b0591f503d25ca4b4d97a7171e3ce460c95f1186a5abc8fb91ff2bae318c638959d1dda23c463188ed11ee120c70888e9012e23bc01b81e91a7233b4b948d0d2f4a33741fd9747069a4d04b5a93a7200a03cc0fc94db1ef601dcb95559d91ea161c46288ed1d621454a918f7b11e25caea57813911de3e2c1c0972aabaf23d42c388c511da025c0f495392bae23bc01b81e9012e3d241a8959d11e1575e7bd95230eea5534aeb92932145567609c85b711de5d1c7c5902d2e564a4cace57a991de239c01b88f12f521be47ee91a4af5323bc47a803711e25ca43e095392f523bb41fd97470f621e9437d9521202a36babd5c6f929f136be47a88c50a2e1a8430195d32662196cb8557a591ea54e445687d52ec2212ca90902d0b065d1cbd28dab0f6236babd4c8ef0a661e8c92283fb2e8d5e9e47a88c50daa1fa4aa657a58ece1da4aeb57a3918a145c35097a18b0e4eea9a3d3471e215e7e1cb839d2f3b057c48a815caf37559cb585797988e5ad2822c8e7006e4114bcb5799a132447abcbd14b03d2447a6f1c4971bc55e56a579102af2707a409c968ca36b14f4a9056f38b625bca973d0d916f15106bba88e8ab2f0d1414757879e060a6414e90c49fbb49141fd9746a1cf3cfc14754fd91da125ca7e56eba78e5abc4788c792dd6471cb5a96672e264c349e05773a0225dcc58f574b953a2a6cba592f69e1f3ffc7878fbb21ce3cac7ee8f3cae6b0dacb9a4ec18df61be482354fdaf124f64a7e571f91de00dc1ac83ff2e8d383636287892c4d53f698a972aa9f70ee449a83b2ad4702b4b51572991d623d4b9494fb29fa3834b8f88e71d8254e447a97872e521bcc844967711e20b6423688e92b2e01ec1b1829f288238549c692e6a9f723dc3f39514a71b4a4cb2d571f9c1a23d4bc397291d8253f447582d90de654e4a5a971eaebb140c3c693ecaf23046c0ab4e41a0c6116481c552daa5a3b646fe571f8b62596c94987e70fd25064b625349a3f63f9c5ad8b6721b22df466e8ced11ea31e45a794a9172a5834a048c3318925abc6388c83240e538c8388b8f19fa33fc79c88310792306489b8c2f192a3114a8593489c1b5e1ca7e88e72e523b0416c953911ea1bccb3b88eb0c0252d4706971f1c821fa447483632d4a4a4cb56979111e24bf64748099081a101448e940f1df23f8c84c946f21155e462d89728acef0fe422a96769c8323d4bc3965b2e515dde10181e2acef0d1c0f8917cae3f383447a88eb2d4a5e1c76088e729fa0b6437995392e5252d430086972a5a5c7c94987e9202a5ab4ab98ed924ca422c93188472f0223c48168eaf05b21bcc1b0840d080a) (q (ReplayFast.packedGroup 6 0x143c8ba577783d204c4bbb572d9e4647728dccc492d654f4e476813127a55cc66319730aa87550c682571791d62d1486c9716ace30f4cbd451d9981e49ca705c3d32f514ee603b900cae1f47a4b8756bd990a3252b18cb1d032e2c7a939d0832f2e309c8e74f0f9a023c3a720c6bf1c81589e3d6962722e725d48b951ff8f8214e43d15757aeae2c72986d30d239d3c9ea578f7a9e2b23cc1a88f14aad736446c6956aad4f387470c96a6aaef36346c79576aabb1bbc711955c9ca31fac3058e50a92f362c6c49496a3e747cc793560bac163c9a8fad1f323e93caeb0591f49f773eec7954f339f763ccab57d6af23fd47a6b578c72ad675abc6384ee19dc25aca906d20d2d6558365ca960cad632ca4b585193918e23d26e2c4551b895e5604b9794a3db47b44764dfd9bfa23b29a2d34523253c7e78f88f6aa7f54fc47b547f9c3a51fa9c7d521271d58eeb1d88ecaebb5d744794e0d9c1a23caa2ad45511d14b5e35192d6a17b42f44765705ae0a23b2b6ad6d511ed5256a4a88eeac9b068cb26543f91e23f643e0943f2025570e29c95c2a7a34f4447654c79c3a531a7a9ce191ea55d5639c9754ae070e0cb815677890259daa7fc7db29fd579e30195e6a17f025485f4dab9b5623d2aead5d511d93c168128f049e13046c78456bbad764f52a4ed01529395a8e09e96a2a93b3aa482394e90c06046cad357a9ae5254e447a97a9293a47a4939552d806203c40c0803d227d5c861e083c31eb147a637994b70a7e14f4a5a91e8a4e723ac4789273080a103448e88f52e421f9c47b87d50fd21fac94997a9293a5dec47397292a721804a96967729fa23a404c83672c625af476c90151f3a211c757902d27723dac097811702be382c0b491d8a77323a41b38e0725f954b6bd4860111e249cc202840d123a23d4b9087e711ee1f543f487eb25265274bbd88e72e5254e424b84812a5a23a404c83672c625af476c93b9108e42648168ef92d8b03cc07a940f1b4647f41e094faad7b3864b5e56318dee5af4b1856a98b6258ea939d27311d54ede30c85150d2a3ecaa30c8e901e25182bcac1e92f2949cebd485b111ea5c843f388f70faa1fa43f5929311e25274bbd88e72e5254e493990152c623abc9628847205a4edcb5497292f52239ca4e977b11e25c8494988f50faa1f9c47b85b10fd649ccb189015258a54e4423902d276e214c42d8eaf0fd2125cb629671132a4394347869b215223d4b9087e711ee5ea4a4e977b092e2654872909911e223a41b388e70132257c2408e112a72211c429885b0faa4a4cb9487ad06721e9c7b78ec5114e46e422c972d29f6045c6ff940f1fda536c14f80792a2546e645993ed1ece18948dc567191ee125c47896c511d20d9c04c84811c223e74b3893b90d061a6c85493aead535aa4990966b11d20d9c04c88f70352069c4a38f6b262a3a9c8ca87ad22de418c7b3829f04823aecb7f53218b621a6499053af8d061eb43d38f6f1d8a22cc45393af27da3d9c31491b99056460a9d7c8e908b253ec6ff940f246e3fb401c902525614ede2d888f52a724edcbd088c50c021a54846978111d23fa42879325277240941b38ead2cee444c8068ebd1c2b38546d15273af521834b948e190a2a3d4aa2fc58528bd4ede47a93b72a914c86b4993212d4e136c4ba857d1dca3d94384870522e54b1626b92c4a643136cb498ee520b21c247b354e18d2a5c2a77dca9d15363bec97b570b91ea2314b85572191ea5ea4b2d949cad7b14547a954cb814a0264a659178ad975b2c67f545f8a2e517aa6ec24122dd4f0661d8c3d1dd24f046824f9daa0607a48bb549d91e223bc47a949d07f65ea47ce88e7006e5d1c3d8834529b93e76a4e88f52f525ca447587eb296e53b4a9052c98a2a4b22b4dc133025e3a9aa7cd4f91db15cceb998cfca93b23ac478949d11ce05bc0bc817b02e65ea447780370b6254e41fd88432d3651f40ad94250dfa3e7406280bb218a0a5c77c4e71970a3efabd0c8c50d2a5e82828c2e320a14f7e34a8fb98c021a02b7dc8bf2df541467b594ef2e055276bd488f52e5254e42d8949d11ee22e43f390511f72210aa4ec8e72f5223d4b94949d296e508447a85b111de0fec01b953910864f7c37e90c511e214e437c82ad052e0a64474946f0b0636ac7388fed1eb21ff4b5e549d91e223d447783fb11ce00dcb9497470f620d143cf86fb293a4054a7688eaa93b23bc47383fb006e5d1c1a297290f621e7ca4e95392e525ea447788e7006e5d1c1a297210f621e8c3e086fd218a0a64474809703fe3c0aa4ec8ef068a1ec43cf949d29c139c62d888f5118a1a549838e71264158ee34a860121155c8647a88c52e415b3e5bc91d6a163068c0ff90b0ae4323d42d88695260e5c84b6757a991ea5ca447697a9026258ec47381e924e607f49d788ed03fa07a40989285205646e47bd53af91ee22e43f393af11da56ccba688e9291a3e42939d72924e64dd447551b991d25084bad527391ea5ca446288ed11ce07a4b1d97a9026240ac474851724e646e424b80a52f12549c9d986490b0a4e0447488f50fd24dfa9c0c6f3269a4e028dcc7ad0de64692939d63b2e52239cbd4902b11d223b4098975b092e5e24052931102ee49cc478575b8f5a1f043d15131a2ca268c89853afaaca4ff49d993aead3723bca9c884307f6) (ReplayFast.packedGroup 6 0x23c41b585870c9219447f492d32a3a3af46d188e6aee323a426d901510865dc4a4e86fd052e42e4473561391ce4e1cb09549d91ea423447890db184e409498297cf19ba31e4686858719da4d1442195372ee2231c37e949d18223a8cb5f940920da30cc62496af2e1e5e0c60c8fbf29522d3cbb196ab282e20bcafa8ef51fa1577681995dd2191380670086a12fae426447497db11e23ba647696a32cce23b4963809711cd3806bed97d711da380464e88f11bc6239a700c8f510fa5f548469025260a23ac70097c10e6e1ce4bed97d70e7623b42c388f11dd25f0447a887d11da2e1cbea97d72fb63804478908d0e6e1cb439d96a320e2136c7d75071ad4623ac86c8b5b15f23cbc9068b4516a62d9c5be8f1723de5db48f98d0d16162c4c5438f2323ba5ac45a7907111d60dacb5188f510fa423481293050b0e3bac1fd96672c5a231c23493450c92194494995091fd24b4c22a951d1d7a368c4735071982223d443e930521b234e42c38ced16b6599cb1688c7268a19443ea865b19ba3fdc8384ee991d2136c94590152f8a4bec425811b232640b47d7962d027a099c78e81b926dd599e0d596669f5f1cdc39c873b11ea3c6c80a8eb3268a464cb169667835a3e2c7794e0191da380484c86a111d25f644734e01afb60fc4476813f2f825f5c39d97d511ea21f4846902507a20f5447395e92732046cbe284db11e223a4834809721295f1639c8f1b202a5bdabedd7d72faa2e1c47688f510fa5f044778c0f2fb6125424b90e91a1a5f1464e87d50fd634e43968f1b1c0223ac86c8b5b15f23cbc9068b4516a62d9c5be976d28123c5c8f78f2b18f2337469c929319da23d45858b13211a136c4788c27150e30cc79191f723ba5ac45a794a91f7e30649e38c2f2d5e39b48c988071f8e33fc631970f27865d4cb8b96672e263eba700c8e711d62d1457c8f2f16162c4c3508a871e464774b588b4f29523efc47490d92f821cb45ad93872c25551e0f488e69cdb4c142c386490ca24c9472c8ff72b5239b29a2c8f50b0e4c14be8c6492fa21942bedd7db11e223ac47797c12fae1cecbea88ed11ea21f42c387350e72269437993450f221e6496b94ad2062211c80a885b10a63abcaa392c52e92424c8fc92c7213242343288e3125a64bc43628e00a68b3274bea88f510fa5f6c4778eeb19ba5f0439697d72f8a34e468688f1181e2e1c47590d916b62be4797920d168a2d4c5b38b7d2eda502478b91ef1e562c2c58993450d422a1c79191dd2d622d3ca548fbf183257c461a91f72d5e44da9a2cc9d2fb65f044788c0f170e2d6c57c8f2f241a3c5c47590d923de3cac5a28b532fae5f5447688f510fa161c5858b13260a17749a2963d23b94d1647a887d11de3bac66e872d2f8a34e46868c0f11d643645ad8b6716fa5db4a048b450e76161c67696b1169e52a47df8c192be230d48fb96af268a04f46138c2f2dd641b47fb8ee90cb64d243288c6323263c7c0d6962ca68b303c47590d916b62d9c5be976d28122d145a794a91f7e3064af88c3523ee5abc47a887d11de3bac66e872d2f8a34e4686858719da309c61796eb19fa41b47fb8ee90336196c28193490ca2318c8c987531f8e0e249a2574984e65a3a89bcc0f183231e447590d9168a23bc67688f516b6309c61796eb19fa33fc418882f07920f1c89b96ab24024044a719717239e5ad48f48c832482542c86e94d72e925aeabedc8f112b223b409f97c12fae1cecbea88f510fa0f44473906903d252c484c908d204a4e6484995412f1623a475984db1e355f6604b9368afaf5f0439b88f6afab5f042da85ad1e355f4e47681ad01524b1a7dac8f51176161c7da93d7260a5f4672c8e80af9f3b04bb057cd8d2a540c88f57cb9d7a4b4abe4d5cb1d7256a2aa7d54f192238bc7149032aadf4264ab792c6af8f306c8089716af8b1cfc39e888b2ee15f0e5a794a8a8ab515475357c1a00e5ea2bc1c8f1184e436cbc1530d9eca17dc85451238f7e230c35191229cdb5d4cb874e81a2fe3a047368eacae2f2d6cb8b554f9922553cb70930d24514d4e64a920f185e4d4a79ec03102ad5dce4748a852ee53eee7dd8f3caf7f1bcc42354fd8a7253f2bdec07120193fce7ac8ff2af77424cbbb57b9822e3d3abdbcf7128a13836706975d1d5959ae34a86012cd54cceb71947b2665459671f9164af6b02c48ac57b3a1b2475abd8d60d23e5565e01b9596af5f38c489757ad9cbe3a248054daf99223c42bbbc0972eed53ae04c94eaa10b1a64842556591da04fcab24fddaa7a30ca851cc931e215d9ebb395a8a38306a48e0572b83e257fab35c57b0cb259aa9d3cf4f28f15e9681f96b6af0f1a542d784db21194bd694e92f4a6831f0cab055d792f2194a730ce611cb6192c329919327664132bb5c587260a1774a898eacab3b464cace955ead6b309c4788c1b24e630bc60790db2ea5567677a86491fd20c2a74bd0072f513ce60b7929d220a056aa2cd09303d2078a8d0c60125a646829c0cf3725cd4dd60f79684a20b540c0f49104a77323a404993b89f235044755548d8a7e14f4a37928f2dff1b0ca224f218b0e3a02799cf331e414476a13911ca0e323c461390db20e145be2be9188a20b23b43008695220959ae32989791cc94c86a548fbea75f2a74ac48a9aaa2717b42f789029fdb40942ed4dff8a06)))) (q (q (ReplayFast.packedGroup 6 0x337486e971702f205bc98892a7016629d454d966e9b2b3654bd455d9af5e102447857a99b26365c99a52d998925aba9e0c8f70e6e401a914d65921b223aa86ecced11ea49cc8e791e91906481c92094e32a164374a3994d719ea5aec90a922927824b62803d0072f513c764758f3521b2596272ace550e721cd47764ef391da5e249688ef2ae7324741fd88ed2f265ce40d68f8b1de5395672a97a8ae735ce44764e55af5e102447857c1a99a5ccabd7d7af2f82180447555dfabbe210abe0cb8711d643645ad8af91e5e2d145858b1311ea21f4be097af1caa1cd477686031e3656dc5438f2323ba5ac45a794a91f7e23a478e873711ee0f4c39695d911da125c64e8d391a1a584aaecc3d31caa23d443e97cf11d53c76bd78f1d0c0223aa78ed7c12f5e395439a8eed11ea21f447586031e3656dc47488eb11ea21f4be097af1caa1cd477686031e3656dc78e952120625f0439d97af27661cdc88888f715f23cbc5858b1311ea21f472a8f1d170e23ac5a290d916b648345a98b6716fa5db478b91ef23e6343439688f1184e576422c8c6319ba34e45438f2323ba5ac45a794a91f7e54f461991f7278e3f9c70990992ade327477491369c275f0439d97af27661cdc88888f715f23cbc5858b1311ea21f472a8f1d170e23ac5a290d916b648345a98b6716fa5db478b91ef23e634343968c790e6a3bb430195211e3623c46139197118e576422c8c63150e3c8c8ee96b1169e52a47df953d18664f1cb5991f71fce320c903845519ba118c709836b1d5e34e4476858719da554c98285dd277640947f48e6f2a3a04e46d18c9d0f225d2405792d7108e3a9c96394791d3207e4a61925918f221f4131829b11de303c185885b183237ecaee8c2f200a3254ba9920b18da483c63f92d92a9e550a92cd259017e239a6d1c8ed2f5e5f044758e6f02721cec9d98737222223dc57c8f2f16162c4c47a887d1caa3c745c38b4521b22d6c9068b5316ce2df4bb68f1723de47cc686872d11e2309c8cb95d908b2318c79191dd2d622d3ca548fbf2a7a30cc8fb8fe7278e115466e8e1306d634e4676913707f6368c22a836b184e23ac86c8b45170e23b45ad829b1f160c2cbe98dfb03f240148fe96eb1c0630bc58e97c69b473a8c6d188e6abb31cd477697ce9e3b23d443e83d107ae239c78e860111d53c7672a93b30b0e23b48e2948f013a028484c87350e6e554c47b8f1d1e3623c475996b6af8b125439b88f69e3b136c78e88e8a25f38d48974f1d91da04fc737c8ed276655040f488e6afaf23d43f38fb4af5f23d4bd7887d2fae1a54be087390e6a4a7468687371a721cb457c8f2f16162c4c5ad88eb168a4364be7963d23ba5ac45a794a91cde2e148e18e011f7e23a45438c9d2c2539be73797c10e725f5c39a929d2f5e1a54473803711ea21f4be783fb211a409439b88f71e3a3844241977d03a60724bc6947d0236380cbe286fb2f0e40c447496c51dad3c76be087392fae1cd494e97af0d2a239c0f4873711ee39bc47a887d211a23c46f197cf07f64094982873b1e3a3abc37d853f2f0e599c76788e91fb2025c81895d89e3b1cdc47b88f52f8a3c747d755d991d223dc34a85872972465c22a88c708d241dc32492d31fd23af46d1900c9e3b046c78e4e6f91ea5ebc43e97d70d2a5f0439c8735253a309c4788d0d0b0e177439b8d3911ee1cb463c873b19da2be47978b0b16262d6c9068f1711de303cb2d97bf1dd64a4ca5b9015205a216c66e908b2de65e1c4758b451cde23a454390d911ce2d4c1b59387012e4c2c8f78a7516ce3c947988b7d2d6247d4aec960d23ae502460c8c332be230bc8fb96af1cda22d446088c7100e501c67f9753221a5c3c24b8c9ca21b34e447b9197238e443464e4e6d91d223ac66e887d0d2a423481293050b0e41dc3248e6d25a63fa464e8ebd2e024034b3b8e14af5f5f0439c97d70e6a4a7447a887d07aa0f5c1e588e72f5e5f6c01b8695211a40942c385dd0a7e50b4bc388f11f3a5804474941106d63a8c7ac8eab00e25472bedd7c5023657a4be69456af5f239cbeb83cb07ae0f541e883d311ea21f434a97c10e721cd494e908d204a1cdc47b89a50e7623bc379957d11d623c420384032f5e231c8cb919508aa3bcc8e1908b11d251bc1b5937d2d8a3acc9dc96b6af5f23bc34a88f5260a423483b934525a620dc80a86c52f5d3bce9cc8ef2afab1fdc8974e018f32422abebd7c12fae23b470084970e6e34e4396873911ea5f5424a8c9d1a1a2e1c43e8af91e5e2c2c5898b5b11d62d1486c97cf2fb61a844748a871e464774b588b4f29523efcb0957db91d643645ad8af91e5e48345a28b5316ce2df478b91ef170e5db48f988f510fa5f04beb88ed1c02125c39c97d5092a1cdc69c872d0e6a5f6c1fd8c9d0e762c2c589908d11e2309c86d91fb2ee223ac86c8b5b15f23cbc9068b4516a62d9c5be8f1723de2e1cbb691f311ea5f5c70088ed092a125cbe087350e7221f4bea908d184e5f6c47890db23f640942c385dd260a5f3c66e87371a721cb463c83fb193a34342418e110e7633b45858b1306d6527494987eb202a548426d8847150e3a6479191dd2d622d3ca548fbf2a7a30cc62496af2d7e22d446088c7100e3f1c8ce8cff18c65c3c9e197832e2e30648088c11163a58c442d8e030bea51948fe56bf91d6) (ReplayFast.packedGroup 6 0x1cec9da8361123a1024a9c8171026604dc0978843252639e4ba491ed28a94ed69da902d109a39e4bc853b591ce4e8447883612a724f04bd788f5081242247059547092e120430094b52ce2101448e873b1c224ed44219781252639e4ba491ed11d25b149dc95e3213205a488f94252a0600acb17815ea76b16ec78d53a1af5e05cc9d088e711de5ebc47884091c16551ca9c93c12ce21cd439c8ed9108e40b44d288f5276a52dc3d08fd90faa57643009739080a1cec708971f1f3a3ce401b96c525325d1c0ad90bd069a55c42318dc4a7435ebca9c93c11c16551cb38873b11e21024b9c8d39168a1cd439c89a52bb223d49da94b7296a3c6c3968c790faa33746138ed9108e40b43d08fd91d5e327486c8b5b15f23cbc9068b5316ce2df478b91ef19da343448e933911ce4e844748a87270e3c8c8669763169e52a4b0691f329023efcb89953d02e204bc49c8c332e023f8c8fb93c700e201dcb8b96af1d4e5ad4b47970f052257c4b995713968a5ebc99c8af92a724f04aa388f1081259c447a93a1150e3c8c8669763169e52a470595d9276a1f544d294b70f423f6439a87391db2211c81688e729023efc86c8b5b1e5e48345a98b6716fa58343008f9d184e4a646079409186630649e390d916b62be4797920d168a2d4c5b38b7d2f5e4ce4a9c93c12a8e23c4204967111ea4e845438f23219a5d8c5a794a92c1a1cb49da87d5134a382ca5b87a11fb21cd439c8ed9108e40b4b9c8d3918f2337447386011f3a4a6460794091e2e47bc8f98c27186647dcb578d9511d24e1c64e8ced1a1a2474617971309062e148458fe321325c5cb80927300e25cccb875713af5e23c447a84092a724f04b3893b50faa382caa394b70e6a1ce476c8f9d1b2a211c816927111d226943d08fd919ba1cb463c95d9193a5ce469c8ced1a1a101448e8e112d8a5c4c4748fd928925df4b995713ae1e5d4cb8995cb2efa5d12af8c03101e244faa40c8e9080a38445c2948109065b14a69577daefa01c486a5299a4e223a448e80372d1a056c0b4970100e201dc79f93351f164a626e2c03707f604c40df81d5233a37141a6914a9c0f4a4c4214fe395f229d4b375187a30e261c7e85547ace21cdc47b5671ace2382aa2fc8c528bd382ea9c93c11c16551c81683fb11de16c4bdf558d9db253fc75457918e723b64bdf53b58e6a1ce49da51c7986647dc7f38c19185e471cbc8958d187630f475d872b20655e4661991f71fce3064ac68c2f266e572c8e350e98cd2210aaecc7350e723b64818554791ce551c70597af11e223d43ea840d2bb2401c39d953927821cb439a87391db243a4bb088ef2e3e1bf437d95210f2a00dc85c94cf2b4e3e7414b82af05260ab4bc85547abb2401c39d953927825ebc47586012a8e3f8c477803711e22474206971f2e8e23d439687350e720d3476c836b1c0e1bf437d95210f2a42e475190150b0a3e7414997912c3d381e47890070e763f8c47780372e8e54e49e087391c161cd476c834d0e6e5ebc47a971f081a23ac30094b5206251bc7038f9d2ae2056caf89264af2348ecbc850e1806e0d148a54fe3aa724f0480387391c161cd476c97af2bb223ac3008fe30e5a551c1b196770de640c439d90e11c0e23d48b194b525fa23c27f1cc9d2f5e576447590d916b62be4797920d1c161bcca9c93c1200e1ce439a8ed920622d145a98b6716fa43a43968c7921c234e4aa393871e2e47bc3008cdd1a1a4ce447a8ced274252dc5438ecf1f3a3c8c7ec90cd2ec62d3ca54960d23e63f8ca9c93c1200e1ce470587351db25ebcaec88eb0c0243a447a94b7202a3abcaa388f12be2422cb3397769fc7303ca0488f1123a101420686952116499404b820314ea36549388fe31b6659bcb7197332d8a3cc422a917d06aa5cc2af8d5390d2a4f02b9cc73f0e7a3b64b9c554791d6401c79c90070e5a23a48b188f49e735ebc47780372a724f0447486970c021cd439c853924ca3ce28b1d5d9200e1cec70586f32a724f0430090e1274259dc34b97af0e6a1ce429c8ed921d25e0493192652062380480a92711c0e3abcb4988f1080a10341b09749212647e40f196d302ea07dc75e96a12b064cf4753829b22c5438639f873d1db243829d0c6970e6a1ce44d2853926821bcc76c90e90f425efc80a87bd10b6214cb4988eb25e2180434086831206229c45a86512da620249d04e0baf5e102447855d991d623dc4509539278223d4aa2c8f70c3622ecaa2564591ce29d4b224e55a7664b1a9e0d7af26722be49e0963d219a5d8c5c38ced11ea395447688eb168a2d3ca548fbf2bb2125424b8e0b0e6e1cb439a87391a7231e4aa388ed2f5e04c41fd816f2ea2239aaa3c8ef181e3064aa388e7170e4ce457c963d219a5d8c5ad8f2f241a2d545b393292eda23ac5a28b4f29523efca9e95f11e2e47c48f98c3523ee5abc87490151d5e1fac37990dd19ba327468688ed026240ac6ca88e926fe5a4c836970f184e30bcba98c3d09b6438a86ed4ff2a425d82779c11b27e55ce64458842a1c3222c87455d991ce401c3968c790e6e34e4aec8d0d170e5ebc99c8af9278258f4866976316b63cbc9068b5516ce4ca4bb688eb168a2d3ca548fbf2a7a3c5c8f891f311ea3954476813103d2438454288f1184e2474b9c8c331de623bc60791f7278e32747758c192d5e)) (q (ReplayFast.packedGroup 6 0xe7c08c839d28ce36f484054fd8e5a53f2872d0e5132a422a778cef1108d457618a915cb017215c01b88eea907018ca415107a20e03dc2af580987e25d42c03cfd906c243ea6d6cdbd1b5a456a8e0c06323814fae47b82d927d5601697886012511600e6c88d8b1e9e11b418158019fb20d8c3d057ff90ae413abfed76321f25e6abfdc385070e10fcbc557db8faa5f6abfcc6c128893dce47b860711763dcaa0acef528293b8e47788f11dc60ab485c57f790ea1f9c6e357f58c423d7abf9d1cd1f7d3b9e1188ee6afe3324ca6b518b9b4e462abf7c585286d510e3079442aa4b082cada55bb847656eaa25d44b11d55ade3de8902a16f3a9c11983b09d8f1cdc47982391d8d5f7647494771d4e010c76b57eb91d65fac47857ed91ce50447ac9236ac7701949f757eb892a23b430797eb2c7623cc24997ed0e86239c24a88ed0c1e5f7421d8429087a259c1b58f1325364f1c6c490b72d6e03bc0328e030cbe518c8ae88ef248a23d4b1788b920ee5a840d886f32a4a50843cf57eb91d216c48e154378e8650dab1dd7ed092a23d447687432e195fb647a84952fda228439b88ed2c7614fc29e97b6ac7723b42d8963aafdb239cbee843b086610f447997ed06d63c4c7d797eaafdb1254476860f11d216c48e157eba16e4f1a78ad2671e294f1e87f93c6add704d4b7557e99f324deabf3c3ed2ad1492644f924911314c7e98f88e8af7b23a407797bcafcb045c77356b7887a3c4c18a96b6afc7018c7534f1380ee55da93ed27d1e2645b2b5bd0b71d4d5f764b397dd1b22362c6c796b711e150ae44f942aafbb5f7411988f2a8571d0ca1557e191da1a0c3469178a6931a5c9dd57ddafba08c49a457df9eb24112beec4930e6e3ad424a88ed2fba51bc47588a111ea1fc4a2857ddab4a23ba9a4c43b20d223c297ac58325e941c6a819578a8cb05bc0b69126af0711b4a0a53c392ae44e27e9c8ef0d9223bc42b8fd2a6970d549a54f979f2e3bc64d88844ada30fb4b6856bf845e5afabd4d7a90e3a3bc2b5fcf8b2d1d41a61c29068a2a3239c032834b01fa4542a4ec8e706a236e2bb8c5b72fb721d442552c791da410496381ad1e4d3856a909634a05323b40f49028a21b3a9c7c593feaa0b180cb7b53ffa7fe54128afc6f30f42239c032944ea8c723cca31915e9cdb2d3c5b493289e4f23b40f48f269f5f36646c980711ef20c22be3cdb11b6e457a6ddcdc11b76457a94acea926fe4a52701c31500e203bc8cd56eb87da49c2be9d02d10be057a973c8e711de00dc6dc92a2a39b58f48f28b132ec62d448e692e711d5550e1a194eaa2171834885554f9cae396c9f657b3a3a25ecaaeed3812c195a7647480ef2d395b2eb658cfcab2b23a403a95949bf708e492d525991d22a1c9c3940c9e0f23cc39c8f06a5af0d244734da391ee3e6488b4e6f8c02499289bcfe90aa2444aa0fc8f70c36507a749c8ef0682504a980d5f705864692b32d2a728225992825c8f70e86412ab09d3b30c1e425aaf5c8f7117257aa763d54b0622519ab98cf7928cd56ae2d895af2b56240ab24cf7924ce59229a5c3f926955126a24826511d609dc47788e70dfa1eb4b9891a50f3e1a1476388f52942508430096130d7e4c042d38e93276a180447480491fb24a647f485870d2a4a243248e9d2f513ba647b87372901384e45097b6ae63512439c8735252e23ac342860127be584e29c96130a7223a4024853d28424a5ca3792991d665cc2b09c36b11d15ea6978871f1de1438e29c8fb89bd737ac89c573180ee43faa24d44911ee23ac47a87372901379e4748ef91bce3d629b1c2bf26c5599e3d6901f23494bf67ac8fe929b5458e1dd83c1281d3f7e4748f591d5601a4a6d55b9ab720ec26f3cde71fbd5df67b895a6a5334bcc94c579991d20124a6997991df1404e8098de79bce449aa24c8eb28921254aea544986f64b02939cef5224d57c647397172e013ee634b8fb8ae1f14e4b41574985ae5d227f1c2ad1fc55ad67f39200abb30d8416c95d8ae2f3f641b38ece9ed70d147b594eaa78f55ec753514f81ee453a7f1c24522515bfe3ec96fea9431bf413294a10f4936ae2c48daaae2723dc3078f82a90323dc3078dc591424462996d09926595d1e0a4849907c5546647b860f2a31427647786f521394a66bcc9112aad7045408e956aae7301dcb8055d9a56e0d1419e54ed8a7a53b2b17c7c10a7243ea8b9cf671eca45cab62c0712e014c0698088eeaf0342649575791877a3b0a8f6c7ad23d9515681f83e2a3db1bcc3d24e798a7e14f4a378f1b2a42462a9dac8e90092082c73a57658d1a447a91dc64b1332193279cc5171eca1b4c4628776ae3f11a44804e118d0a58ac8bb53a187e24282705d0cd21f25d8a848c697212137b67b89444ab6b23a407795b49bcb37946f691389dc737946f68ee29ceb23a41b59710a7830d8419e5381968a2d3c9c088eaa23344644d99116af5f45dc4bd911eace359c4475554796f25832b9bced92e6d59c647396710e72551ca9097af11e223d4a9c93c11cea3b6430087eb2b4e046c70593a10de623bc1fd872d0f2a1cec37e8e112e3e3ce401b90b91f3a0dac1578293055a48ec0ab53a1ace21cdc47b554791d6551c47783fb2742551c47888ef04c65d944735547aa724f04bd788f111ea1024aa38e0b2742125c30094b52ce2) (q (ReplayFast.packedGroup 6 0x45aa7d0d0990d2a3e8280dd19320364eeaa70c1ab2d413ece3d592f0aa1f543c47a584b91d62d14b48550faa1e23dc339866f0ce26104c2588e70a7a14fc29c88e92c9a40547d9850f10ea5382aedcfb30a1e23142c395db260a3ab493f86d31031543ec2586712a1e125429e853f1ec5543e47381e93096610433894210cde19cca87906f2fca611c1a1949311d2593443a97d6b08f41bca87837b08b20fb4c239421027e51340d596a1022e55a47d282391b9e58ec29c88e8a89b508447381e92a1e41bcbf2984b0fce0fb4c2386710cd619cc09f944d280a08cc4758ecd1d5e00ac7c2853d286d3b367a18ea721263b340f190371fd206d4bd0544d86f611641f688b9076253ec475811b2fea51340158f43301a50e43aa944aa89b50846dc94a7289a1b54a374f639ee257aabf2c45907da23bc1a8803704765f949358f62a0df612c338942b11d5543ec2586710fce57aac22c8c52689612ec2588f5308e19c4a10866f0ce604fc29c853d0a7e23a4473984507da543c47b8f7120de488477981cf11d660bc473853911d255ec478582f9d4e43dcb648eb3022e047ca379423305e3de488b9673215a55a447794053092407c8c54ef3aa1e19bc473853911d219cc338853d0a7e41bc910984b2f2a067c9e388f09f0b160c7af8f851de541be47a88f71ee23edc83788bb1f3249c4475550f91ce14e4474853f0a7a23d4c2086710cde19ccb26950f1ee221d47da550f8a7223a447384593096543cabd88f0b08b14e447488e7308a55ec47858458ce619bcc2088f5309614f429f853911d2239cc228671251e23acb269501309a0b1c8498f132a7e464c43a9344b08b6114831853d11ea14fc947867111ee445c7cc8fc511d5611629e88f50a7e4a3c4758fc5308a23d44758fc50a7223a4473984b0ce26134a87957b11e16116c2288f6aa1f0b1c24a90931e26543ac26c53f0a7a22eca119248b09754ac478584984720b94b1d569196b64364b485847a842239c0f4931d2bf1610e47b90931fc1609e44f9826b083610447a5455807a3b5a850d0ff214161061f69841092a04fc29c88e911ce5ddc0d581ad11e21024abd90ff28a95b2675390f72d4149c62c295a70c5a1942c20c8eb07da19c429e88f70a7e3dc429c88e93082239cbbb866f0ce65c4c7db88e703d223a447988f7027e57dc7cc88bb224a5664763858324e136ee0be811902c5410e1199042a4e323cc89e8f85023618b493891db267a19449898e03046636eac20c3ed0ce214f429f8539039e07240df94210ce6239c47b8f7111d23edcbe288f32c3623ac47988f71f3204fcc20817d0b065b22c20cf7911ee3e6475988e911e60b2ca4188f730823b1ca338f5930856116a11968ab08708ccbee5841a0c63dca9d4d3a91d4d5b2689e8f852d91545e47481ff2a2d60fe8b88f89229960f643a90f2b07723b4a579096aa3f22e4a8f8997224160d69d981e9306960e69d49530a6ef145c9bb5837a132080c8725835a84219c47c7506b91ee1f7483558338b625f6ac18c59f2fb5403e05a80b92319553e479900b2a9e403a9fbc2cf2a8558ee4738f592c763aaa7c9c8eb1d7a0f041d78f9302364fdc8c74e9391de09b4749526b91de09c4935582f88da4a0c7cc88f6ae3f118cb8f582d823205f4bce56979b32364caa587372d2e50baab1d563280a451ac15c02f28214ebe7168e2b270e4ebc47452b19d52136c9585829afd640da770cee1163a48347978af912822c7a8e6d02d10cd5316a5d94c49cdf1a5c7375295a03e4a52bd9d7b311d54bd670d92f49ed7098c7b555d984c657628b9d17311e55f36be688eca91b1cb4a46540ba81647329ffcd8b27fd5df670d977cafe7502cbf94ded9c4237b28d0d1a111d5532ea1094caaceb22b4b3a53dd86f64a4c9ee8fea9f5f1d0caa587371f5e23caa92d52511d15fe63ec97f8aee304fcbb84fe39fc623c2a50c2772941438687088e6aad73624ab55091a12223a29d0c26527415cae1aa972aa5931ccc96453418d3e4d02b7dc87b2df55aa6b5488eca69b1cbc9a6570d8e625c32c13c8f7224a26ac88b50e5a1ca23b28e0c2d523815fd62d597f49c07019470152ed85ba06b404e92eca69707c49a555d7abae1942834c2db20d144de84c9136a4e73f6493952e984f24ba2bd7d7af11d955ee13d957a9cff1ccc73f555d9c3a5572705ce0b2f35547ea8f88f6b04b365c6c99416b04736746cc9416a98b16ec76c85b91e3653127e5c7c310e63f2a956c86d2559368e3de8f991b461e9cc10c7ab215d607e92d979c9b933de4b295627ac4e23ca6d2c3b71b4a057ac0dc8e701de01849f755b1ab6223b2c0ed81d04ee23c2c0ed81d11de098c478581d86720cecc0e981b11da23c41398279262a4c4c9ec88e6b037607419c83353036372447b846d232e069c98a88f09b9316c4b4a88f4b03b60746c783391b0e37242d8969511e960766c78d8706720cec6e488f51b1e361c47693132d2a4af4473581ba526596c47a507591ee22ec83a5065a3264192c0cd3b3232622248cb4e1191da169c70858179c2223b275fcebf279960564788f95123a44a288cd11911ed537e47886fd2742537ac09c2291b95559647684992ac96046bf596e586f64b02ae8cced19c657446788d072dc9603e307889f224936966d29366afdb239c01b97ecb01b) (ReplayFast.packedGroup 6 0x23c491296a30b66470ac44d7e52c7a5e6ac3fc6fd252661fc1ed95aab10f2be45438f232f365a4447488e7270e29d4b375743ad3a496ab9acef52e6a23c2738c3811ce15f964768b872fca3efa738d8852c7a5e6ac42d093310a39c2afad7bd1d55528e0b594a29be737cc89395f50812505c5859742b10b49b4be1588396265d8ac40d76d2c1a5f945c254a9835a06a4a548e70ad2323ac5a293811f7e5a440d18b84b0ff23b45c38fbf2fca58f4bcd587d91e63b4ca33587b8c8619142ea583faa424054ad552a98d2a4aa2a4ac8ef04e25252805c8f320161ec4c1f51c99d66472489e8ea70236410a7a6c73b05b24692876d14b21a643b29e9c1a327a54b9e973812f02663d32c3cc27704c623bcc3bc7e72cb561d60fa820112013cf61f6819b1e7961ce8a58db92cc93d5647b849324da3d528c2c8f5230a26c48c4517991da1a5c8bc53779c3a23a4350938f0f824ddac38cb6716f95ffe37997fead13215cb44586f963a2c7c2fa85fb120561b61ae830f2ca561ae3468680b0d340fc9d0585d84ee61726e4c2c31b914ace477809d20823d8411792b29b475a4c47756a7aeaa367ca904e818de642227d6c8591f595a4e37e82652ec14f9e12396109dff1a0c77f5275848e49d2c33c11b24b93b9637a938aad13602c816968911dd547ea8f88f6a69340b41f8884aa7933ab4969850f0ca95a26b4493c8a9bb08aca6e585d8dfa098cc2e53c9a05a602c8a34dcd90de214442553018f4226a43cf50238ae6171ab40c6f310ae3bc26cfc5b929fd5b7645f869f10e65b72c13d82711ed3cb67968d9f07020e0c82088e69b3f367c47b860f11d55c961b09724ab0f464cac34d9f9b3e23a404b88e69b3f23d4796929303a206f447588e701420274a77971311e623c46cf8f2d11ce028404e90f72526596a6cfc8ef1b3e23aca1092de9b3f5a347c598649e5b3cb4474809711cd56ae2d8887510853cb647881bd2842074479695ab11de239c04e8f8b2d1a5a0c47555ab9e5a0cec47885b12b56239c47581cd03aa367c47995670c1e3cb4b4090230f7a1f0c47a86fd28424c046e6868527e1373613a90412da202e46e655ab91d2025c47353018fce183c16393011eee1eccad54d9f9e5a5a0413a90231b3e1bf40ea81d1039a50849e490d123661cd439c95f711d618048cb8697256a464c473809d20825b2475996d10b123c6c01c93490a9a3b92b40d0230f7a1f0c47a8f2d0dfa07540e694211de2214c42d9681039a0754ab3969511e95a06479974d2ef623dc8d9968111d618048c992f120ed408e47a8f2d1b3e1bf40ea81cd284243ec3d08ecf2bee491447988e7012e02744749023206e1bf476788f321f6619c9cf92dca047559c811874b1b9a3b64b4a4dcd813a23cc6cf81d1039a06f413a953107da5b24b688dcd016a00c49f35567aace23dac30c68511d540de42f9036b0cf23dca5f8ecf1fc223ca796cf2d11d2025c4734f2d9e5a23cc0ea81cd30ce23dc22c94b8b0cf23c479688f303aa07440e688e701420274c3388eb24d23a9c47a88f328425a84c3094210b621a5c30788f511761624328928b1d661f9c37994d10c564e447cc969310ea3a02c30d6a10b123acc3078fcb0fce1bccc30925f1eee16c49f888752b5e1a0c34396a71b46240ac33c8e71e5a23ccc32c8ef06a200dc92b586188b20b1cc30586387d610241f1586188da113ac2fc2332e913cb679688e6a38f4054ad355c182fa4a9ac25c22d29b9475eb378b451e6258f4705938111d65bf48eb4dcb845a372a796cf2d03aa073481688f130961cec39b87350e72444476c83a12d1e23d48208eb32a425702c25c0a51e5a5084bbd83fb11dd57061f68ef09dff1a4477f4f2d9e5a23ac47b8737290223d2796c0a5012e23a40ea81d111e206f40e680a1013a2a1479695c13096508404b88e92d0623aac25d7931de557068f2920d1e2e3274a1088ef181e56943d6977b0de653f447b8d390e761cd439c8ecf18f25a044788c2722223b643e187bd08da23ac5a2845916b623d46768b5318c65a0c34b8fb916ce47c457c979b0d061a1c53a9329169e5b2c8fa94a92c1a5024ae08159007202cc7e98a9b19ba59bcc2591c71a1a4b04970854d2035570608b83a72b815a7e08a969eb0bb4224477585b8df63b92a53c459294e40d47d2985982323aaac2bcef52c1140d611c9034b0ab23ccc29c45923514576479806522b96146755925b006251f2790cf2111e93c5678a815ab09f07b40f1553f91e6418c11d9160b09b4364b2c5501abd623d2947c32f248a46928c5d37f203e1e82afcc8e71b26365c01896652bf161266cd963ab05f0264a10879c9de753bc7538f4f289708c4b475439823615b4b4254d58d2a53529b7c14304e24dba72cc6511cb21922c0cc6533032192ac06d193117258b29adcead26b639142ed568b91ee1f5cb4556ef89b2179c7ad516f906245ba9a4d3492dde4eea6ffd2d31eca37fc756534d8fd24d3281bc6f3289950de84c8203260d3e1634294b72de53b36050802d27fd373e47685a7289a14e4c0bc6f90df6605aa26c5a71de1534630d94d0b08f424c2275401908a500476d5187a30e23d2876cdb921da4a42b90d721281d5f960d197c391d62d14be1517d83da45f2c13c7dd304d593e47380ef2c9d41be0989750ae2307fcb884f638e5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dc430d85850b724722924d46f28463ad49248ea72fce045c47882392f3a0dacba14e5d8a7a14fc7b88e1311e6186c2c398af1cba161c34a853d0a7e3dc48db88ef1c2623cc3a586ef271223c474d95570b624c1a72ed46f253a4722ac5ce1311e636346c794831176384c47991c10a7a14fc7b888eb0c361a542c390772b16508ca28862b0b62447aac5c5ab227a189c88f54ff8a7e14f429c88eb0c3650ac924889f28461614a7f856f0cce19b4ac58e5d24fa19228dbce1311e60b1c1a8853d0a7e46dc92788eb1ca601dcabb8063087e10bc7ba914928c65edc7bc94231b3e56ea729d7eb207e4e8447851b79c2623cc29e853f1ee2186c45d94211f361a542c388f1236e16c443a8e53211a4094a218e58a36f10fc1c38385236e4f1aa21cf9b1c2623cc29f853d0a720d4416388bb284223aca2198af29224a94add81b31fe5394e34a85b110ea161cac94e1391d622847098e532b3d384e475853f1c255b2694d96c8a88714f429f8f711f8a508ca214e9ba3825244a9581a7278d38f63f395ab1c7a1bf4b2d88750b62212c45d853d307e1be43ca862125ea160c44c98cb1d361ffc2df8e991cce47344359865243623cca978f08ae9f23a4024974e9bdf09146f78304b1971a542ee58c9aaf662fac63d0ed023249728d9c737236537b6474809703fe56d27d4ce231f5237b2b98c8f3058e5cc27c8c23507e23e42b73d6e711ed61ae300868330d545d6281865b0efe45d2c62c8f71db63e0ac61c6010d2e4a2aa48d7eb2921473e47882b7225152f6a5e954b11ed5e5ebcb8c27239d63061a294eaafaf23d443a97d6b17f0dac93c58bd82ae064c2ee54d59c42386470f88ed0b6251bca6a510d9d4e00bc8865623918a588ac5dd20d2c7a4792c5cc8ed299e42f2c5bcf2d278162d6132814930c562ce2c388f49c271cdc70958b191ee5c4c4d99678b15f418c22c8f731ee223dac56c499270962ae1f582652bd200dc08c90e6b1530d9c05782cf0679629e79f9654b14b5084796908ab14721b4429884eb143322c3c28c8caa3323dc3989518b13f309c47891f723f65ba4a0453e1833a4f82c4ed65d11e5626e2ab85590ba96266078803f01d9625e82093ff9d4e43fc01593feb12b3e647db56f7adee3aa2a8dd51b11dd37ce2da86fb271557deafb87371be6594a926c74d0c4649342a987a2b12704fc7fe4ee5a12612548e251a78616469c7f491930c9149a68e188eca8cb4b8447a588f961643e4c41568f9cda5db2882c3a307525c1a741d04d12ce3e32c45c34d208941ce45d86070fce3dfc83956dfadbe3cc26f9c31111e55c8e23682c72e4562162d88875109d52a637e902d079e413abb9d80324d948962d8957cad232a1c47488e7270e4c2a7dfc7d7288557fe0f5848307fe57fa83dd07b27dd520e1638ea72126520a8fbd1f7184e30ca95cc8eb25723efc5428f232f365a4447497e511ce489457c93b314ea5dccb3791dd153a2a6c58585670aca23c4a5498851b0e362c099802b008e470cb7981a3039a4434a42868711de1bf46f988f4b10b52a44788fbf150a2be4791979b2d225f9491292b914ea59bc54e88e9153615942b393b3310a363cc4586fd1f1623bc8e196f303461a1c6f988f4b1174ae47df8a8515f23c8cbcd969131165f9491288e714ea59bcbb991dd161623c4a548e83310a363c2d89105299a23a49d9968f11ea21d48e181cb1de608b447792f724b6623cbdf4df38b6221d49a08ef110a64bc46f98902b11f0464be94e839f7e2a14791979b05b66212a54cfbf150a3c8cbcd97e50a7223a295ccfbf150a3c8cbcd969115f24ae47df8a851e465e6ca5493b312925f948e188e8a5732c2c8ee8a752ee552a67df8a851e465e6c47497e5244a622c9d988f1238606b487f92c09f7f2be47df8a871e465e6cb4894a92672591480854a99f7e2a1c791979b2d22239c9c3930a9be722d483b4fbf9f7e58f4bcd93b32fca068c8e14fbfac7a5e6cbf297c31f7e2e140e681c311e24ecc47a969106d6161c47586992516239c57c85b110ea37cc9d988e72c7a5e6cb4897e5244a23ac5a28b4f295223c447a97c31f7e2e140e581bb257214e4b79868710ea4d042d886991d061bf49688f8b108e23bc81688531b2a60b4c478ecf0f424914a5f98549d074ecc473963d2f365a44bf2922511d62d145a794a911e2622c47a97c31f7e2e140e581bb257216c41b58e83310a3d3c123946524d2512c95388f311de00e4baa965b1dca40526f9cb0b25c217748ee902520222c7473890ceb11f154c3de9804a5730dac57c90ff278e0b6c123989111ea21d42d892b90d325e1c98392e1311e40946f9589180921024893588f91ea1a842c3919320365f44c46c511202949e67538f4f24f1600e1b5807b048e600ac3fd63d23b948966c48d913109622602483672e01621e1cc839f2f3939c6077807101d9517ea2f949eb11723d4c458a851e465e6cbf296911ce24a4cc43988925260decb0b5889b1121bf41ed95aab113239c6c58d87295e00aca3e8a851e462be49cc816d1616477453a9772b10f622c5428f232f36621cbf293b32385585e43a85b12c2d3a5e78d8e96a38716c48e1588b9ce2622c04a88e6b117622c7389889244a61fc949965b02864de4473588bafca58f4bcd5225808a23c2c44d8871ce24ecc477802f3112) (ReplayFast.packedGroup 6 0x4e47b557f98dde1d04bfc524b8fae3dca7bbc5390c1e3ddc9258fcb2d6d492e48191bb8f563ec280ed01d11da183ca14901d170a2be4797920d1e2e2d145a991f12c165db4736963d2f35407680e8a851e4646ec47491e5241a492c5a28b53236e47ccbb6960d170e5f0cae1979aa37723c485b8c11237640745428f2323ca483497d979b24922d54859901d150a3c8c8f2920d25f65e6c5aa924903d200dcb038351247e23a409f83f120925044b098f2d170e582cbb68b451cd9584ec4996130d3216c495450b38de642ccad588f4a1672e1cb05976d168a39b297dd0b718221bcca9a88f4ac0f42dc60886f32376407447488f30e6e1eb48d2834511e61eb43798737270600dc0f496070e0e413cab2988511e948fe85b8c110de646ec80e88e9247e407447490b718220f7c1ec92fb11e642ccaa5922111e249d49478eb3216e304480e88e925f623cc85992212a960f641ef91bb150a3c8c8f2920d24ea4104c55910d170e2c2c58997fd24922d54b05976d168a39b2947cf991d5e4e7cbc98ea6a47f413c383870b006e07a4478923f0de6413c385928f0de6413c3878df326525e4c429870b10b6100419c95971d6a42ec47a85ad2d2942ee7cc91a5066e125c2438491217656b49bf8ea911e6445c3d38eb10476226c92187c30f7a4f6c48183131d7e23c2acbc0a506a25e4c0f480370476565c1569873027a3d1a947d1a50e961d34a5688f4a47f23cc4508737247e4a3c9c192f8ac0f4be4b0350b3a16e304480e88e925f60f641ef83cd07a6125424c86f3237646943868df3216642dc60886f31d6a36e482097932a6a23d26dcd0b71822407447492fb11e60d441ec83cd092a46ec01b81e91b72181c88b90ad023262ec47850b3ab5a445c85990ad0236374c7f185ad1ebe23d27f1c8f304760d449bf88f121f63f64a9f8fe300ca629c75552fb89325f14ad9568fa3e25a3ac5dc4951f0623cc1a8826507e200dc79f823b051d62ae24a893f11d2183cae18699037e5c4cc04945711e600dc6e8835111e24aa42d785ab1f32445ca9f8065047662aa954c26507e24114873cdb91b523e44873589383d2624a8ddc7e711e9407680e87e711e9407680e91bb255262ec5c390b718224ca404b81e9027e4bec7fe960b2eda45ec8db52abb1762e1c9248b552c165db45a28e6ca55340747eb88f4a37742dc608901d265246ec44f84951ee623d2870d76d2c1546ee04b901d168a46ec85b8c11265243849d9860f238943868f590e12b862a1c79191e5241a2d4c8f892a923ca623cc2092ab0ba2371a954ce6d2f624ca434297c32c9a5c4c479950f255143868f58b8731762d4c8f8960b2eda46dc0ff97d8a377181c80e8b45237642dc6089329127e438424a8f8311e60d4493d80632a7e3dcc47a527b91e243dca98836b2a56099411d835107d600dc0f4974f022e0a3c93d95871f4a467c0b182b31f5e4d9a870cb87249e2c2cb1e8ee123ca4bec5a9988f2d1f5a3cb0553298b3e4ca28ddd01d1fae23d2994c85f0de6211280ed01d2c7a5e6a80ed01d170e2be4797920d24922d54b05976d168a39b280ed01d15f23cbc906924b16b658f4bcd932923e65f0cb06501da16e304480e8a87270e2be4797920d1e465e6c9248a752cde4e0470597b0a03b40748dd81e9012e438406c80dd068a4dbc2d8969511e946ee479860f23765934c5888f4a37716c4b4a88f4a6df4dbc24c91bb04da3d2c19e501d83d200dc04b901d248a1eb438689a10e1645348a588f301ba0364a0097ed11e1500629c904f0b6237cc3fa8edb28023e642a99602a03b14e40f48037012e4074478836b2b4a14e492685011eb9569694e95a511e648dc06c88f52d2a5fb609f83f104ca3a8cbf64e9b9e464792705cb5516a2432a85bd0b71e5e483478b8b4516a647c48fa8e6d2c7a382a8dbcb5b21b261c2ba1c0ef00ca034a8e4c517118a574a890c6011c3e16842b6977c9faf1a1430092a91fae508c30d88bb28de562c3f79120a17308dc85c52499e2e2d548f84dbb87f636ea94cc7e7283d4ca65aa8b67265142de85b8af92c7a47949068f1711d62d145a991f123ea39b4bfe86850c025bcc53a8539222723a454393871db942deb1e91e5241a3c5c5c38f2b23e22d145a95529858a49d297dcf1723e245ee5a28b52a4972d6c78b91ef23e243645a38b52a4531f9ca9b5779aa42213aa3dd47b031e0644bbc57afaa0607a4bd751d1a3a248a2b7cc6852df1429647390a5249645ea7c0cf810b06177472192faa9ff410c9e3532d8a7a51bca909444b1236244478574fafce4f1aacac8e900925652898d13111dd38863469804ab17562c29c88e89c7b40b4c16552f87da5e72ac5c7e71176239cac588f32a5e23aaac5c2c711e2562c71e80491c420dac3f3861b1176508429c853d28de5d3cb4e8ed91d661614b0f932d023653fc3f3952f11d553fea7f84591cba3aac47595292b4642dc03b9113253242649244dfb822e04bcab48dfb2f3949263138650a16f1164c16813329de42da710ce1d1c42388cac5983e9cbb39744794e13b05a3d62ac5d58b11cd3976188946ca65b14e4a10931d007a539c9968ed6ab17562cabd88f0ab1723acac58e5d1c2623cca8795d511d5397672e8135207e14fc29e85391c2623cc30d88bb284262bc1f692490a7e14f470988f3315e)) (q (ReplayFast.packedGroup 6 0x1f9c7bb98b6a83323a40228f02b19723ac47a98cb11e65064338936b31615066a0c929311ea401c0a6814f0fce3d42803d8cb11e623ac47a960d28324a4c8d9948121a2401c47585b10d0a4f7a803c3ed0fce5ac4a5c977b200e23bcc3a88e6a833239ca0c88eb2c1a632c479971326d623d40f4813f2e2616c41bd91b31e5a440c0f188e9213207f426d8f5b1c3a386470d90d1279621d447783eb21721becbbc938f0f3e00e42e187b130e5506647598cb11e65c4c1bd91b308da3d5c47a945111d65834c6588f32e264dac1bd91b308da50648cc82db05ba4fecbca88e90d42581cbca88e911d65834c6588f32e260deca0c82db05ba4fec9b591b311ea1834305962b21a2599c43a92c111de0facb5895211c2a4d543d888e727c642e47a8969f2f2640ec75c90f0ac0f239cb03977b11dd581e13283eb2d624a348039875874e57a2bcac8eb319623ccb89837b28320b6c16e979511cd4dae29c88e92c9a239ac65d50f319623a4796813f220607a447358cbb196488447358cb91d6597cb06958f11ea632c87f87e71eee62daa8ac11b23b53dde3798fcb0c1e16c49f898a30d061a1c7bb58b7b0ca239ac65c8eb2cbe570c1bf8d892a564fec475965f0c1e5834ac788f507da1f9c08b96c924be3f2c2c485b110ea4fc4c6595030d061a1c473815f2f2617ec7bb88eea17323bc15690b8ac1b5834c5688e6ac1b4facb0688f30e6e23d43f388eb316e068ca8a58b791ea583447993eb0e6e23ac3f398b705b25452c5bc8e703d204fc24c960d1e5a078c9f5827711e61cdc47a98b729020cfc1a3837b26d661d2b06d56511cd431647793cd21895a0e47782ad046e4312b91d01f26aa3aa29f1c8ef27c60a64a4b574784ee1024ba350f18d32166c87853eb91ee11b49f55465829e4082829c3ed20a5563e0d19490ad6312541bd83e2ad834ecc0d18f8311d5471e37d91c72a4148ee32785cb2475515647480f128a945be47a918922de5b02b1ed63d2ec65ac4ac7987ea16723b42d89704a16323ac86c9618a23b509488e54298c0250a27dcc4931f594776232846b27995b5e756927f2dad4c2e0199290a5f74ce4bb153bfa6124efab5bc3611b2e09146e458818f7a3f563d587a6a15f42bc7ea9124a3e74ce4b935725830205f4b924dd191e60b0c8d45809b0123744a2b55dda4b60c6418f95709c172d148e857b180921752986c77d2a264c32842c5af210962762498ece9e03012478051678d921eb48b357c39fb20d8c87d501d846e4502bfec3b712a20eca840c8ed2b16186c8455657acae56e484051c396c6551a791cf232ec65ac4ac7972ca0233a6c58996b1311e2be4b965249a19a5cbc87c8af8ad1f47acb4750e19e6e5afc8f891b721c1622ec4588e69dbb3a6c76e56b398965aca8f4cc4b23d15abe62596aea3ef31248f4553daa7a47dabcdd53d18695026a0491f6af67502461a4ee19dc22d4a958cee116a93c5e7708f16a41b48345a956bfa41a2d5279bd20d1e2d59beb378f369e6359bc79850cdacde2d42b1ed63d21994796b1e91e49e473c8c8665593ab2623d27c0cf8111e9469eb2991a6b0a304c4c284f858c023e12c22d84511e962a624b98a89b1f363cb5f54a382da528ac31c26530c53bce7c58ef2aae755cc958540ba8165eca97ace2325e9568e1f695a2b15b09dcc5651138e6e5a92afbc7432bed630613198c0a9235244b2f5889b11223a2b9ac6d52e694f4e9e988ecb01f603c47b553f914254faa25c261289551ae454946aa9c30e0ca70516fa2de23d2b88d71111d13b361338ecca03711b480d57d9afb223b2b4bc7432d2d5df630e977ca5334a6447b56f9adf223b27d4ce1d1f515816b0288f6a2eb143c8ba4e839d0623daaffc34f2bfd4d36378934cadff1cbcb7f556b828a55aa964c605259161d6a0d9874ad2358f48f2920d2d224ce48898af92f36492480891c31e5a5a448e191132ffa407447b90b718225f0c0d19255092a1bcc2d888f52cb63bc43f592930e1e37ccb1b989caf87444cb1e91e5241a5e6c5aa9249236e5f0cbd85011ac8a404470595dd23e55ff6b1e91e5241a5e6c5aa9249203a23dc94291b72f865ec2889d70f238629d4b1e91e5241a407447b90b7182223a488997fd16aa62048db964d206e23d2c40d01d11ee5a448e188e914ea58f48f2920d22265ff49248203012e04c40f490b7182247ccc4081e3092a40dc47a4f6b8f82527c3d351c394ea4e0430085b121794e065c2963d23ca48344748a8722264e1cbfe92492c161804bb68e0b2cde50a457c5691ac7a47949068b0b16265ff49249691270223c2b48cb852c165db470596910c02470a9c0d63d23ca48345858b132ffa49249c08f6b2d6e4bec542963d16164c2ca6693af2eae40448ee8af90d0a166c7dc53819c164e04bd852fbac7a47949068b0b16265ff45aa924925f6407447b96b71ed607a401b8f2d2c7a47949068b0b16265ff45aa9249216e3044b2690b121661bcc2d886991d9e155ca3250b391e6586c91b8b4501ba39b485986f30b624c043858ef111e942cebd890b32e46608c80896832c1942ceb1e91e516162c4cbfe9380a5f746dcbe197b0ac1b2be48ee56b7ac7a47949068b0b16265ff492496911c164e04bd84f6bac7a47949068b0b16265ff492485392d22382c9c097b0a1635a8c0f484972162) (ReplayFast.packedGroup 6 0x3bd4b9488f109aa563475a86971c8638fc81185390c02498c73780372d0e5762b94cecf2e5210249e157299e361f5476793c32e520eb4b4258c3b186136447392a9318642ec99488e711d25ddc47a87d51b3e5354a9095aaa65304d447783f11c8638fc81188e9006e22b430088f1265209942048ee311d2024c1b582dd28f25a747c49860b18723d447398c321764aa447795ad1b3e53b4a90948d29f21f54c34887521b956b647392a911de42ecad698c311ea23c46cf86010faa23a4bbb88ad276a5354a9094c51c6e51bc7828f1b0d864d5427194c725a6486477a964310ea4374336979525123ab472d8e5720b9531647388e92eee5aa2c34c8f111d25ddc09a9643249e61a477a8093298a3e7c87258c391ea42ec47392a9275623baac6d7552b194eae3ea8539006e409430097550d2e39bcb878d9f2d4e498c9d58ecf0f7a1f0c2a698c321e242f471c94c51dea4f0cb4283ad1d2d630e34b86010faa22b4c61928924fe4b4c32e86570d8e0fec9fc986710094eae30085390d2e498cb878e6f2eaa23c401b8de3217a3b6475a96872bb14f0e4788fd927864eaaa7cd4bb29f156b695488f13156239a85dc8e7255223ccc5588f0a04721648115597b0463bea9d4d2b727514ca692798689b9f21646e758ab91de00dc1a8823b30ca255cb3d528f91de618c4785275859e6302954d22511e9584e462851525e252ca9ded087277a362469c523b8c02143c32d923aa47f2d6c79895d515f1408e34285a7204560662869818ae473c6cb9150f183fa07a479681a303c54c6698c90b09d731624a70503baf2e31b297dcb1325f54f8e46292ae9cd74bc4aeb4e639cc639aa92ac1a31e5a4952b03c60f11ed5e56715916d1f994c2e477826305664c2a828d2e920a1466609a9862a21b5c0c88653cb8c1616e488f542b8c1e50aa6c7d0d92a8d36461638d910702363a7c6d7031de6362c88656e584ee124cb7251dda3ba3e326fbcdf729f53d6eba991e8a5d7508479691769b7f36fc7e154939a0a306467a949325d544de89b94b2a2075fd47c9c8f306a2018c7c957139fba4f12c3acc192925401eb979318b0bf0e04c2f525391e6045c8ad92531ef1362639b96a4a9275e6ca49526b91de08ec9358d88a6d70e0cab4580f91ee1f5cc0758b79ec20f8a8adc8f3047611648ad4f779f3a49727c9c8f3047611648c65589970e3cb45c252a1a9de0ee2b94d5392ada5ca2884d2930b6e0f744215283a05a0fb482756b38e6e22629e2d1b9278a5aca894c72d1ecd473e11d828eaa034a4ca8052079836309c97f8c2f18da47a464292072416325464b90d718f231fab82c8ed0a725c12ab9c3ed30594f8658e8b1f2c624f84a0b4fc98dfa3f64198879c9bbf0604020913e9b4721d49128da2a14b118c229919c9c0b46dc5a38e6ca9a73cb4a6957b398325ecabd8d0252f61618e1bd9862a7ff0c144ae830aa3973aa476c95a69f3f426434a8f9eb00f23a410195e2b0530b1c1bd98292379613e241984eb0a723cc1f6982d30a5594e96a93c8ab8706b49fd50839836420ac30d25b223954fe1a8953eb08f1164c23560d8e761cdc8cb561585925852b45c4930f3955864399560aa2f3cc4b9394cd2ead5e460c89790ab5356a447790db11e1572eae588f0ad3f5f14b57588fac7a623c57c530b868a4c2ac1cd69511e940465859010a9275accbe2cc27185d3fd6474807500923d640498ff4afeb3b3475358cb91ea632c24a97f511e65f14a4088eaafeb632c0e781c91e5a5fd4a0c94933072239aa49d8cb092a24fc0e797f511d20dac03d8f2d29260dfcb4f88f711ea239ca8b82452d1657dcb39568bb19624fc0e7837f2d3e3cb4bfa88e900f6125447b88eb11ce545c11c88f51d8e5a2cbf35493b196125447b860f11d55fd6c65849511ee5fd430788eaafeb632c79681cf2fea14e4a49960d30c24fc2a49d83911cd5836b0688ef2f26239ab06d7f52c1a14e4c65849511ee073c0df893f090a123c79688f52926570cb29980721f61ef43e191cb27fe3acc47388eb0c1e5a2cb3991191c0a632c24a88f711d6183c29c92de9c0b2274b6883ed022e5a8401c86f302be36947d285890f3e01cc0328e05214a377c07e890108ce0f14b08941f11763bd43f78fc92ae621c428892f12ba54ffec1c88e6a3970dfcc1c88e6aca723acb29860f0e961d3429c8eb31f324b7c8e55653b072239a8e5ceb3203e0fb408b8159253a472c9c555c3ac1a632c24a88f729265fd429c81cf1e5a091411c831111d6570cb29874d0e964a74473922130725b4496e80390de64e2ab29c8f70c1e54ac47a9673300e5a2cb2982c91b133a9c87b97e6afeb5fd4475546591de0facb4157f591ce632c24a97f511ee3cb413d94651b12361c29c952b037e24fcae183ed30ca4f1c9ff9379005650447bc91cf04f6239cbfa986500ca4e7429c86f32b09473e75591cf0de656128e7c239048a3af447a960d3196125447b860f316259cc29c986521f61f0c3de9493204a601c1f686992232226c44e968b037e12142478f2d22c23e241e991cf225237d4a7d9293250658447f49109246e4a84ac485631f2615f4a8986690bbd5fd647a98cb092a23dc4738eaf1f32570cbfa978502360fb49f958cb9e5a583447a88eb31964ecc0cf89450342068c87f88f7316223cca9894190a72))) (q (q (ReplayFast.packedGroup 6 0x23bc47a922524ca239c91f88f311ee0decc48813511d20b1c1f684591cba384cb54942111e223a4024836b27725a746fd90a0a47f48fc93288f731224664478523fa47e23c28ecc8f7058e3fea91fd265312223dc1bd94df026a239cab98c0f11de23a49c38af9150e3c8cb548a75219a508486c88f5170a102402493b506d65ef499094b718322d1491f965923b23eb466e86c910ae367c73c91671dea4d8a7d6c8e711d24e1c57c8a871e463eb4b548a75219a2e149da932118323cbcb5f90cb2eda5e6c920938128125a7cc4f8c9d2a163b5447a88f724ca624409a94b728420dac02497bd2ae618046768c7928e633d490a85b110ea1a54c5997cd1b2a5cccb718d05277a34046788ce129ae324463f8c6d18c60b1c7fd8f792b394d8e9b19138ac9323cc22c82c72c920d4411d81ef30aa61f4160952cb09f2be45438f23168a2d3c5c29645263143be5a29318b12323a4c48836b11e16246c4894212d516246473926507be0f4cb4e9890ad8b23a4478989100925b12c48c1352ae60fb447488f13122091c024824521de496c9dc979d022e4f1a7d6d26511ee5b944785721a0c655128c7c63f231d49a678088e8a4cb499447892692e42239c47a88f71f5a613ab90d5d524d13eb63ea88751f5951367668ef2b09f40dc4778f2d1efe5c3c474980700920dac10180ef01e203cc07a97011fd201dc766915d1de646bc0a2956b035654847ac8f3f309e51341228237205a44e420684052e4247f4950526991ea49a4478910d2f9623cc93288f708da239cc558fc72526596a878c1e911e60b1c22c8e5d2679443693488f111ce4ed4979c5b12e0940c63de87ab0f41490663c9240a5230e8c1c791949bbf23bc1fd90b9305a00dc6ef8f3f266a031494857cbaf9614e493488f124ca23dc8188f2d11ce4a1497982db05ba52f4bbd910d11dd4bce47a97cb0a721a5c30088f111ce498c737975525e643c4bc686f90df6548480a9439239543c6979926511ee40c447892692f9614e473788e721e2122c79686970c02498c01b81a303fa613c2368f8d1b76365495392ed2bba415a979d7cb2062239cbaa88ef0de64bca818d7cb0a7242cabc6cfd906c23b3abe5c8f124d24ed4473526991ea49a4be588f124ca239cbc688f3206262aabc6d2690262239cbe586012eaa5e34be588e724d25d5437992f2af1b23bc1fd978d20de046c0c290e89f9b389471695a92ece5b4c7e68315232651a2818c6f30d2e23dc2d8887525e640c4288901b1f8d43a629c86970b6221d42c396f3238e43a42f084db20294bce09886970b6221d42c3965b1de252d43f49015205a4e3c26d80390bc20614a3e581f87220e34c0f55f386c2098caf95241a4825f14641589f98f248149008c831ff2318cc3a50d39e4a47ca790c8751e415f16be291e8a4d35f2c30092689bfb386c70e85bb1bf9528e47388ef006e0feca518263068a434abe5c8f52f9623a4478836b0092627c79692f300ee080c6d994d324ca628447388f303d24d2cabf58a1a4ca23dcbe588e911e20dac024989f1e5a4bcc03b82031b66534c24181bf11ce55fe47b88f308b20b1c09880f301ea397492d8e13254e0fd4015971f1e3d5f2e93288f111d2627c1b580491e5a4bcc47b813100ee239cbe5957f11dd5f2e0f496a32d1a3bcaabfc8f111d2627c1b594d300923cb49798fe911ce46bc09886010de616c4b2d86951f2e52dc80a9289205a55fcbe58e12a0ab4154c509512b13f627c47788f50de654eac4fc8f5184e2be47978a871e465afc8db8b852eda4ce4b22972f26423f74870989f11e243645ad92651a7231e486d92d919da2d14b93965918364bfc61791e91906481492096bb0de654eab5dcd0d18f25e3cb5d8f111daa4efca6b8c9d295654eab94c2b32a5954eead594b72d515d2e7168d9d2e95544ea89953aadff09a4b8356a7826207a4b2456b780e60c54a17515d9d9a23cc1a882c71de6561eab59854a7534ba4c2f970324da4ea26efcf3f1bbe3aaab83c03707f608c4b83572586860b0cb92818102fa561c8ae96b6ab1b239c47494552c7544762d893dea4cb23d46c488f30fce239c478965b3155631e931909928a9565e5b190cd2b2e5cba9d5c8e911ce515407893aa9b7707a401b8dbaaecb1a0cbb256b7ad6e3aaa78ac8f3006e3c5293bd277254d607647388ef068a00dcc0e98c6a947239c1a2803707f65a3495b98729dff183c77f51bb8f7a46ea6d1cf9d25cd4a3e45d874b0e9a3b643f3860f2132080cc1b9081284649c49d14d9d9b3a366cae54e259c4a389cad44e2d9c5a38bcad453aba1324112721d161201e408e05b92a6a2cb018c8ab582791ee183cc13580f91ee22ecc075167a2ce23ba722ce4522c951ae3d9946ab187630c477922511e945e629c9178b187630c81188e71c865c3c9d986970a72498c737964991e60b1c1a8803707f6456c6ca96489c8723d44738e432755408e47a9023026a4894947502391e223d481188ad11e2239c474803711ea367c3ea98c3276640941b585cf0b92174c6d196172b565f3cc528fad1d4646d428094a324ca4472811d22511ce62ac479525391e60b1c1a88f93282655cc9298f60ae975d2c7984e3f858e3de4a1752dbaa1634e496d4e439c8638fc47890230a72135481286011cde367c34b958d2d4e498c78d94c72dfe) (ReplayFast.packedGroup 6 0x3c547bc91a900ca23bca33834b06860d541c893f32f3a476c061818302fe43dc036919b11e2601cb4b8e0912023b2477f58b5b01e0dec9324d89b01e49941bd88f6afeb54a4bfa580f91ea499491f980f1b1223c4c5a922511dd603e91f8d8924ca1254c0788f49b1348fc9328d89319623c277fc5b10fce3bfc8dd517d87d2117c1aa917c9b13362447a5679ab7246a26c4cd891fae59e26c4c8f524ca48fc0a488e72ae6362447981e91b2a3de4b3c88bb1f7e59e445d964924ca42bca6f923f0292239cab9984107da36243078f9b0d2e40c4aa285b10fce3f2c87890e331464bb434392f111e2194475c90a09f3748fc796967911d2080c7cd88f09f7f23bcc328fbf2f260d4411d91651ec13e6e4748f9b1e0142be85788f4ae4354ac9e350afa4ca48fc0a488e72ae6362447981e91b2a3de4b3c88bb215e4994b3c96492e4248fcbf598410de640c4aa250af91de3efcc32979306a2552c7b080631f85551630785b10fce55147e58eff314622748575721acf248fc0e48f2d11e223a47cd8f00ac9349946c4923f11ce23d447981492ae607a46ca834305865924b904d89acf2362447a5679a47e4994b3c98cb11e159e6b3c970f11ce499491f88f7092a3cb44748203241a23cc7e3956708b20b1c2318469035606b472e97dd01e603d47ac935d2b7208cc84988f10292102413d96b0afbb23ccbee823328ce0be417d94e6a41b59e4932944911e159e64739265247e23dc24a81492ae60fb4b3c923f24ca2d1457c8f2f241a46dc0a488e72ae607a46ca96e3308223dc24a91bf23d643645ad91ef0c0234e47968cdd18f25ddc34b975521a2499447b96e511e1434664e8ecf0f861ef44788c27316a4b0413a827b181e434484997bb28b247d4a5e873514ea5434ab3962d26da2a1410281f71db258f422a88f519da318c8c994c30d0261ac5a792af23f61a1c5b18efb1fce5b2caa390d3240258ccb6794e3237230646419352aeef499491f88e711ee12544749777035a0fb40d590a111e159e647990f12ace4bb40d590a111e1514e84994b8a37f1bcc47798b511e1592eb258eaa9f6f05fc0f792a6a377183c3798ed92376628c857523fa5e648fa6f0c8ef012651dc7b08de1228d48fe91f88e7276a23c291fd23f0c1e3edc34b85b1237d3ede91f88f511ce49947db945307d659e4ac596f8a8a748fc93288e711ea22ec7db94531f5a3efcaa58b8526722a1c57c8f232c8a5cbc9908c1118325f0c6128c2f11e63fe463c8e9b2d7e46dcbb68c6530ea320c64a96912a7a3f9c9008351006e0fc409a8ced21b22d6cab992531d264cec5a28d37301e3274ae5972719ba538ca8597532cb251cc9ea905b19ea535c91592152ba13efe4798351006e183c7df823b250e495c8b0826b00c649aabe1cfad28a623ccc5588e69f5b3edca298fad11ea5f0c478923f24ca239c7d688e91f6e493c47a93a100920dac87b928f2e715f0e47388f306a249941f8923f11d2493c45d860f1f7e08ec943916100c6019487b94df1bf65854be19298a8a748fc88988f49f6f48fc47a8fb70c1e514c839923f11ea3edcac596f89f6f48fc47a8fb711e65634163954b253156367db88e724ca04d4ab988ef11ea56347db923f0c1e239c474926511de23d4ac5974507da04d447984591cba384c47a958b2ae616c48408f9d1b2a4cd47bc807122be435402488f0ab1b563494c88f324ca239c09a957307da23a491f95450b624a3c8318e5d1c26422ca1095e311e1422e307906321163e746ca93351ef201c48af8ecb21a9563647388e911e623d491f80990686551494c928f20c63b1cac657c391d2239c93283ed026a23cc22c8e5d1c260dec91f958b0c1e3efcbe195852c92614c99d9263007a37ec84c93b928a95d1647984591cba04d4ab988e906c602641a19745318e614a7dbd23f1b1223d27d6cfad247e183c34b85b1237d3eb67d6923f11ea4994bf5860f28a641cab3cd1210d0a22ec307967928a623cc7cc83510476507c88c92871f6e458494990ad0a7a3e24b01811b231e4a7a7d6c8f524ca48fcbf5980f11ce3eb4474924f07da22ec307967911e608ec9c091772a9655a4b0a517791ce48fc30788f511764994bf5967911e60d4499d803711d2493c09a957322ee540c8389687266a018c7538f61302545de473923f0c1e23d445d92652fd659e44798351026a55cc8bb94210a7a14fcc578fb723521d2c76c93aaa2ef48fc30785b122ed55a694395689f5b23d4932923f2fd63eb4aa592989f5b23bc91f88f524ca5fac7d693632a063dc4c005363a47e183c9b190990b62447a9b1d26511ce48fc30797eb11ea22ecb3c88f326c60fb409a88e92d8a508429e853f1f6e62bc7cc8ec71d66384c71d88f0ad8b48fc30785b122ed600693288e7247e5fac09a95730c1e22ecb3c8d9511d255141ef85b10de6418cc1b91a9248a6004b624f719176183c33386650a7a14fc7db8f711f3249c47b9572191e60d0cb908dd0a7030f64932536391e654ac4784fad87a649928cccc11267d48feaea923eac9304d46ca9852ae570fbcb95523fa5e648fac48c6010d2e498a721cf7927fd515647982c711d204d41f6957308b2397470997dd04665cc46ca818128aa02ec72155d1a45e574291fd23f11e623dc932989111ce04d4474957326960b1c7fd84692c92)) (q (ReplayFast.packedGroup 6 0x23ccc55813507da1bcc6c488f5118a23a4024923b2e5655cc22c86011eb2592c29f853d284252dc9c48d9330925f1cc55813507da1bcc6c99849069601941b8907b0e82527c8e58eb3023653fc7d2979d076201a4ab882e71c1e466abe3d00d2f8e01a416982e52e9d592e81b88e911ee23c480196e511e662ac3798d892e561164980924527de364cc248093058e36da9c4c8f51b12231430090371d56496c75b8031284e472c3a093892c965e047564db791e601941f6813511d201246de8fc3046636dc1958329278e045cbce957106e2083cb8053ef826a55cc1f698512d515f1ea5b9421118a3be480690991fd25f1c9dd94050b0a4cb2801c8f311e223dc22c9003206e23cc47898ab0de64fbc47a982d205a16c47785003a006365c11c9730a00723ccc5586f311d2012447a8d891eb25e84a9d8fe91e5a400a9f7c8f311e262ac37988f5026254eaa36c8f3047251b26dfc8f300ca36fc9f758499b326122881cecd11e63d0c8815037a06e3f5c47a5037ae1e40da7fdc2bb22b140de47b88f3058e18044748685206e426410185a7223d40de81b88f71ff61254aea5357a9b233849d3d3a726ae41fc8f08fff1f753fee6c488e911e2012481b88f31ff623a41b583012e013ee699c9882aec747847dd5275a3be49d2828d1e11e6540de47a903711e262ac479514380660acc8a1502398fe3894b8a4edda6723b72c0bc79b302d609e6709826a5b7480497794e325b5373e8ef8d0524eb49d479954a5a3be542ca528f32a50b34147dd9275a0fe4782a52d4a523c1609e66e93a726ae41fc8f08f331fff3ffc97acced2425484667093a69fcb32447f25231a462340a984d30924214dde9848cf6a8e751cc90853a7a8e633da8f8cc85192d48166419204a3df320c64b4f179e2e47ba79bcf3723e1388678b91f0a3bf34e48ef51e39a72478a8f0cd3923c13a3e3ce8e8f0f3d5fd67c597f49d433a8471051cba02a472a6c3cd87274d4f2e9e588eca61b1de49865073a0e623dabb2c6012ec936ee0988dbaa14b0b1c852550186f6540270cce191c364dda70fce1f25e945f6242917cae5711fcb9552f3a5e623b2bc8c3f52f2159be866966eaa530984a9454e182725382766cd871d995df670f977cae275c4c47850cdac7a4332a14d42929354636343885b2259592e47480f1007a3b5ac07ca752199607e11c981ea8db37dca364f53846649b2aa1cd892a863d4cc07964b11ea463447886f32e1a1bf4c139275250a373c81190509ea73624c0788f5231a23c4aa1927511d2082cc44879b0df21bec7f4962b1ea63f14a904edd9dba5d8aaa1d80f1b12609c93a92852a863ee4a1090b29f733ee442b980f10b240b4c0588f30686463437e88392a864b9cbd7860b0c1a54827dcd64b11ea1f5443a85b11095550ec078d892c96609c47982cf068623c48c686fd11ea1f5447480990de6550c43a879b0df21bec4778fb92c5600dcc19902d1072368a828c8ef04c600dc1a290512cee0fec8a388ef04c600dc1a2913325d25c1c882981d072649b40f791dca04723bcb819707256d4636b2588f50faa56aaa6ec09f25d223cc16783432e061164a7792b7262a5374119900f1b7a463492d90229b3f08bcb445275a4ea23d46cf8d893152592c47a87d52b5562a6a769520a4eb23d46cf8601301e362447992750d2e145c94498a90a721bcc3cb9521312223bc9d280370c52532c7a258a99b1249d447a964b301e23cc6cf87d5304e62a4c6184971bfa180428b869725125b743e0853922f23daca2f86870c52189c88592f123963a5436a9622b18723d46c4964b304e630c478980f0f8253ac84858a98faa2144436884ca4eb603c6c4982711e60d0c47492750dfa23c4c5494aaa4eb592c47a87d52b5553aec1382cf0686367c30087d529d649d4c2e88ef255a21ccb4097f928d616eca378ed9293e584c3dd8fd4aaf33f9c90151cf87f6473aa4dcaf92c79592ec07964b11e1546647b88bd2a315bc634296f0b01f603c91288f49cd718047355255892a4952acac40926021e94a108fd92b2a43fc6f355b58a725084ada4de79fb2379ac07c5b111ea367c47780370c023624c079521236a53b4a4d8f9d11e63e247a295791e5a42f4474580f91ea603c43a9760b01f603c47a532d8a7e527c996580f91de23c413284091b1204d401b83f1301e01246cf942b2a06509483888f30e5a53b4a908ee3291a496c3ce93010f8249148618db129f260dcaf8542b9b1223c4a15945111de00dc132835128255146a2888f2a8573624a1588f711e2367cc07911d11de18049278265287608bcbdd8695223d447647994ed2a42523488e50718d0a540c477835120e201949515451a9da53e2bddc4952f7562763e085391cfe5484c4e580f9b1250ac47b88e90f8262d43009091217a1254c6158b58a721f042dc88410b76527c3ce509191d214e4848564b9b125b94c135657acae456ab41c8ef07f65a0cb2551c396b643648e14d899b1262d447988a111ea603c949873728a15256477823b292962d647a8d89316a4484c07926506f648fc79686850c1e4a4ca0f874d0e963e64a119297256a3abca68909921ee23a403b8f0111e162d691f88e703d223d46c4860f316a62c49329841301e4a4c0a48f731176507c831889d2d321d343a58e5d1e5a258cab98d95266a) (q (ReplayFast.packedGroup 6 0x3a6c8158a84a17b15342aa8652b16b4c549c2589d9a1a41fab72c4970f823d8ab58cd05210d5286a10937f2a4e16149dd504b91da125cbc45143a28623ba923c537248d4a562e99294a0a3421c82852c1a1fe4b02ba5d37f21f54bfe97f97532e965962828d1e320a15cde6c4902b11d1546647681450356523a896c7af0d1644b2a52c85f0de63e5a74fd50b1d3d3f767ee8c19313e30bca719753241e4904a52546d99da598274fce9f274d4826a8594d9241243f49078dceb04f3374c134d899b1251b4a8c973728da23c41f68d8920961f0439694a1081204d41bd96b12dca4b04c4e98b50c1642f29d3ccdd274d412e474973728da362447a904b2a86082c73788f1026a5124024957307da5c0cabd95b511d20124105872d0f5a1bccaca55b591de099401b8ddf217203bc03795b51fea445493090c11e8139beb9b8d8911ea412cb7288f0aa875cdcaa18d8911ea412c1bd88e928da1cb43008e6f1cfe04d41f6982d11e2102402495a111d223c402497370812550ca3688f51cde39fc1f681351b122314a76860120960dec3968037274209949b8847f092a1224b9494212ef660bc30086f90df62104a9091cb1f3a50e2c17d82f2e2e50f49809273287e590413e87af05620abc9e68de123fa3b1408b8e8f28b65ff443693e52d715ca6b9b8d8911ea412ca3688f106f64e847378e7f07da04d401b826511d25ca4204982d2e7e3b8cb418f592d1623a4aa1973728da23d473f83ed026a60b4478826508125cfc7718f591b12412c1bd93a1091200dc9b8972929da180437c86fb108254848e58eb3023650e4a13950303065e64a80835f1fbe47f477393c6ad175a2c7ec94e71fd25e82b45c3ed0e5a5a2c3d294b70f624304ac0981b280a4f1c759932cab4323bc379934d1ec65deca3795a11fb21eec3df9421296e1614ad398a3023637947ac97990d0e19947354de59bca467c6f594e8ae7f23c4b9b826528da362447a904b06f64e844748049081239bc73f83ed026a60b4300872d0f5a1bcc9a68f632ef65cfcad08de7287e404c84c827f2fbd39fea2488f09cdf23d46c4904b2e6e5b944785737a8da3624b9b87c10a7239bc76786f90df658ac3968e7f29761bf48ff87b129fa23bcbd7946d2e6e39bc6c487c10a723b3c37c86fb2c564b7abd7c3fb006e5ebc92e811921da3cb4c5c4e6fa8da3624b9b94fd11de14e4300970f0d2e39bc93196ff294623c2b9bcd8928da1cb447497371b32366c4788049276a3b64a928ded00de082c7fa9421012a5c04bbd97171e823f2447786f90df61ec4b158e1107f600dc8a382311d4e5a6cb46950322013b669da8c9d11d223c402496fd150e3a6c9c38d0d1b1251b486b954319ba2d6c300933911ea5c3476c88ef182262acb4890db18c65a74a108f2d2b125bc4a148c2715f2613cb5f91fb2c8a603c5a29447183246dc7f39727238631b4bcd96592e265af4bc792072a1648b49ab569dae6e5a74474836b11e14ed6474973711e202641b3969cae6f5cdc9da88f0a39b30f471286ff22e541f6270907d23995cde6c4946d11ea23a430094ed11e20124b9b8ed911de0fec01b930b2976400c8e3811b24ba540c89b92eb2a0249a2985c8e911ea23c4024973726163f6489b9701040654ea985d46d1d9e52dcad551379b1223d47f497a09db32314a7686010e5a1bcc9a68f632ef63b647ec87bb0f7e5084a5b946f1de2628c2c2885b25e244dc735573791ea23c4a368d8929da1804b9b88ef26160fec01b826321723aac08c8dbb306e1e6ca5d98171eed60de47a88f12e6e23bc98583fb04c642e47558dbb2a755cde6c488c528da53b430088e90de64d3476c8ef110b6214cb9b87bb0f7e1e4c978983730d662246eb90a912063fa48c195911012202c42157378de651b46c494ed269a3b64778885310b6231430088e90e5a42d429f946f2e6e472c2c288731df24264b0395009df351b43d688e906ce026402486011b12622477c8fe901ee52cc32b97a92b7e4bc2b03c6272bad540684c8203223d400e37d86f929da53c2a36cd8928da400ca80837b2c0d400e47a88f328da23c4c5592932cb551b647a8d89209651b447888f3315636248018f6f24aa5b94b1787450e824a74b82546d9b12400c3e0853911e623c4c5588f50de6412c22c94bf28da457c9d4946d11e6400c29c8d890f8240dc47898ab0de623d482594bf1ede0d0ca6e8dbea2bf0c548af53a99ede362447a904b28da23cc80185390f8223c4c5586f3297e11649d481332e0623cc22c83431b7a08cc93692b726c25a6a9d4c31522bd51b6aa1903711e6362447a904b08b2400c29c87c111e262ac37994bf28da4ea4b1787450e823b64778902d30a2400c09892f2b0a360b4c2892f2a75323cc6c488f5209623c49d48f6ea0073dbc9da88f0a927524c83f504b91ee183c8254f6f91ea3624bd18f6ea97f0b3ca5f4f6f9ede40dc47888f32a8662ac1f686f311d255ec47a90030c0236243a1967325321f9c9c8958b2dca6044b958dfb113a226c1b593ef2b0a09d47478d93309221b404994771b6e045c2208fa52d92209c6d54f6f91ea23cc47898ab20061f9cb2d4e8f8c0236243ce8e8f1ede3a84bf08fe91e5a57b2801d03711e223a4aa188f720060fb4abd923b1bf723cc22c8d9b28da37ec7a1523b91ee550c81b88f12006) (ReplayFast.packedGroup 6 0x4a2c6138c2f302a327483c845508b21084a618c6325225d4c8dc8c6d19ba4e2c8f8950b19da528283ccd892b6a23c4b56986311da04c484b87ad302a327461393b32e6e07a49e99527205223d494581ab035a4b04686820525762e1caa18af920562a1479190e12d7e46dcbb69285181e50245a28b4f26423064bcd969f232a464c67692af20f236245c395b511da07a49e98af920562a147918b4f2642550cb5f91b72eda303c60c979b27665cdc94592af2b52309c617975323ee618c3d6820521c25024b4f81311b2a22b436488571fe24eb43ea96d722ce5cecb8e96d3254e046c81e935124063af40b3925b24ba521c1fc92d12ae2454464e8c63241141e6ad48cdd1e462d3c9908c192f3630bcba991f719da41e467681e9269662d4bad8fdd20c25734802939501fa48d283ccc6318da4e2c8f8950b294160564769029040a04c484b92bb03d24b4497483612b0642540c19749048e4a9ca02981520f25872a50d66124ea4cdc86b95cd1fb95d6e396975b269a145ca5052918d924a4442b83ab2b0d49d690194d929c633849098cf11a0e49d2942c8f11b1223b476695b5250a0274b5352859b1223b4098944d212d5a9ebc98ef2b0c723ccc3186fd0de66192c31cd8911da56d4c3196a711dd4dde7918b4f26423064617975318da5af49c5950b29b251cc67091df26ee4a126e7d6611a1a373ac31d8631b1223b47e180a1013a53ba7e1cd8911da3f0cc3184250906122c47895b502624aec78a88f3058e07a4098988730fa607c1c6900e9f87618c6c488ed1f86028404e94ee9f873624ada88ed03d223c4c318131257640a48d18205035a10ac78a88f3058e4d2cc4394ef30fa00ac1c6839124b9403e1c892ed23b653bac31d863201e10cc2148d8911da125c241848b11e60b1cada81e902625cdc6ca96a711e23f0cc438e17062661f411997e328424104a45956b022e43c4c2a974101724d3c1cc925cafc7362447698630916120cada813103d2125424b900f08525a9c47a88f3058e23c4c438fc31c2e61f4a0283130fce4ab421997372052181c84c81fd2a0e22ecbf185330a6e50bcbf78f86a85f50bc7f494a12aa21d2c32b939130424692bf1cd8911da501418982c72b6a07a4b9b9031291650bc7f495510cbe4bc49a7885b0f660e641cf9587ae764972807cd8911da23cc7e38d8911da23cc85298632b6a107c4788fc391da23cc16381e902623654b5398871f864aec0bf900f254e08cc05c958720813f0e47982c71cba04c40f48d950906122cc3e93951da608cc93b98551f8600acab597e2b10f365447982c7080a0fd40c1982d310e4a9cc2a97311d8600e4922940520f244c2c31cd8911da56d4c3195c1014223cc16381e902621164c238233201d57066c495b511da57040988437291e618c21188f3058e07a40988d95201e08cc820956b29c261540b280b9254d403e6ca88f3058e403aae0cd8911da618cada95c0a743480ca71920f1e462d3c99092db25de3434a8593a12cc2303c6828c1920a230bc680975319e231b4670938b29b1618e47a97371b1223b4ada81e923464ecc9e981312a4e4a2cc3193652b5223cc47887e718ca2e1caa18af920562a1479196bf236e5db487092b92a7a3f9c7fc81ad03565fd46079875183262d464e9029040a4aec67682c725823434bff8cdd184e30bcba98c6d2d7a4e2ca85930919fa33fc1e29702b0c7362447688f3214a31945c395432b6a2be48158a851e465afc0f493d3236e5db487091a3257254f47f38ff9035a23c40d597f5181e61d49018c19316a327447a9737276604c4a93928b2052081495d8ced058e4b049a597031a1a530c6139209985e5d4c63696bd27164822ae0c0a111e60b1c0f481311b2a1164ab390930466403e80795c12e614e2e63f97a318f1621e6ca98872e613c3e82090949e2b23cc16381e9026257fc78a828107ee61f2984d6611a0a41fc90194d929c633849848cf11e1d56d6ada88f52226362447a8f7f2b6a5cdc47688f12716052424a98632eaa23bc3d6974726ba387470a535d9b1223c49c5973711ea56d447684950292618c4779755273e53c2ba3c37b11da12540a480a505b209dcba392bb2d5a4d74234820523594e2e47a95b52e6e5d547bf952127161fa443a956ca71723d4ada97372eaa3dfca90909b29e23bc4350858710ea4e2c26d85c30bc13ce63e0872d1e7160c642c9830ab6b362447688f12b6a0e0c1c0910311de1bcc9ee55b591ea56d43f388f3058e362447688f122ba56d4bfb88f4a2bb23bc7c9915d06a208ec8a194a9226956d66c488ed2b6a120c24588f111e60b1c22c915b1b1223b4ada849511ea167ca52515b91de3e4c8ae83510476010415980332286456c1f9928130fa040489f5359ab524d647e655078d4e1f0cab055b59b1223cc47688f111ea5cdcab38fc7035606b4a2688ef2b6a541c05095311fd5541e6c488ed11e6559c0d588f1035a5134b9b88f51f8e23bcada86f310be11a422c90a5058e541c6c4813111d9541e95d8feb21fe45f4a98941b2a0e5c7cc3e8ed3272a00e41ae94051f8644ac05e8ffa9fd71bcc3508feb273e623480d5703ae0623caadac87511e95c0e83095cd272a4ceaab9d66f2c314136241845720995126396975aa6bb0f949ae835b2b0539be3969172a89b06b40d5944caa87))))) (q (q (q (ReplayFast.packedGroup 6 0x5fd69e988f72a9623cc1a8823b2fea09941f5965520d55fd69e988f711e61f9cbfa8eb32a6e3e62b2ac2b32ca941ae47988f70fce181c45d906b2b3259e2c03c8e9012e3d64c0355b591d22a1c9c3966eafeb4f4c47b8d8911da23c4bfa80632a7e181c9d1551f91ee1d0c3f3951ea7a74f4cada8d890dfa23b43798ecd11e14f4e6c493d311da0e0c1c09041205205acc315031a0624bc2b9bc3890716476ac31cd8911da56d49e9986311ea0dec09881e92e6e5d546ef88ef0f5a4a4caa181ad2096469439a94acaa874a9c01594ee9e1f0e141c38f0e9bbf3624ada88ed026200dc9e981e907060e04953904102d640a29e9cd8911da56d49e986fd0de623c4766c8ef1d9a04c46ef92ed2d4d4f4e6c488ed27a6125c64e84951a1a120c245894930c6550cada8af920562a1479196bf1e6e07a409893392e6e2e1c6ca88f11b7623bc60796e50f5a3cac63c8f4d234a1cdc95d80a1013a5084bc6958730c6362447693d3092e36ec47787ad092a5cdc95d9421184e23c4bc681c7234a1cdc7a696e52a8656d457c902b150a3c8cb5f8f37170e303c795813103d2365447a8c9d1a1a120c245841f08c611b467691b72eda5024b19947b007202e40598fd314ea2a6c66e90cd26423064b4f989f29c63e5c816982d266605fc0c1957102aa0ec4a0293e929825872999c1e926662be4be98117168a4104ba982472986572c89d8db51b820c2aa3dcdbb181e618c6c488ed27a6125c47787ad092a5cdc6138b872a8656d457c902b150a3c8cb5f846d236e5db4b198f371e56502467684632326469439b96e518f204c40f48d9511ea3274686848309164a9c0bf818528f6530c96c920126ee23bc3d691a50e6a22b43ea885722aa546c7f896811c6a58dcb8485850ade4ec4b6b537799ba538c5a28a752ea5561e8de919d18c6561c5a28cdd1cda2d3cbb694091fce4ddc90094e325fe497c8209279048e01cc18697332bba33b4953920f0166477c53a8a9b1f763c948f090ef29254bfe6c488ed092e327466e95432b6a2be48158a851e465afc79b8b871e5639b4bb694091fce4804a718b4f184e1254686973716b64c8486c8c1930ea30bc97792ff1d3d4dde6458c8d26661e343a78ebb305a40b474452bbb0c65cdc6c488ed27a6125c6dd88ef0f5a469439b8f4d092a5b94aa195b515f240ac5428f232d7e3cdc5c38c0f1e5623d464e8d0d0906122c4a481e902624aec81481fd236e5db4a0493771b1223b49e98497193a618c24a8dbb11de1eb4ba880391fa63374b9b96e518f2122cada81312576120c23194c32a862be48158a851e465afc79b8b87181e3cac81481fd236e5db4a0488f5184e58cc96c81e9234a3e5c816982d26664804a718ced0e6e36546868b4514ea5d4a9bbd1bd233a318cac384511fce2d1466e94c3169e4c84c4f987529c605acbcf8cfd184e4ddc7cb8e3d26655306a609158aea7337486c8b5b18f23c8c5a79321183230bcba992412a164e9cb308ce1242653648ef8c7f1f7631bc8f0905b20fe596468297c11e613e5e39c87351dda3e5aba8cd8911da56d4098902903d205ac9534dbb91e2362447695b5026207a49e98483091636ec1fd97511d9a5a9c04e92ed20524cf479f95dd02d2059c122823722820f04ab8835d22714f4e6c488ed30c604c4b9b93d30de623bcbaa952111e23acc7668f4f28963c3e78788eca7a74f4c4778d8911da56d40f4979311e2513476691a3013a3bca9e9d86327a6444c47a53d39b122e1caa195b515f240ac5428f2311da07a49e990e12d7e46dcbb69285181e502484b82c718c63f9c09882db296207dc102986305b21eb464e97371b2a2d145a7932130ea4b6c8209421038255aca709449297223c461396e311ea33b40b28c7908aa561c228979f2986337467e93a0a5b73624ada88ed03d2425c09882db29624254015816b254d425e4788d89170e550cada8af920562a1479188ed03d24f4c87096bf236e5db49428c0f281243645ad986302625cdc6ca8b45169e4c8460c979b2d3e425c052809d193a1eb4a10944918f2627c96d845918c64b046868c27185e561c66e94e325fe4904636950b18fe609ca6c93372e3a5ccc7128ced1fb94bfe57c8a7525fd561e364885707560e8cac352c191da04c41f692c12a32538408b81652f394b6e6c488ed2b6a618c4789285181e2e1c0f493d315f240ac5428f23168a2d3c9908c192a865afc8db976d2f364384a04969f212e5cdc0529421289231e447a8c9d013a0284b5681311b2a43645ad94b9232a4ecc0d59093232611a467692c11a1a309c61792db181e36245c395b511da07a49e98af920562a147918b4f2642306461795432d7e46dcbb690e128125e6cb4f9737014a618ca109449313e1eb464e81311b2a1b2442b8ff1275a459cb9d971d254e3edc0c1817d030a4554be4975323ee4824631934b0466499c9ca94c12ae259441ae97b4a5b7337496d8c2f278a5f1463197532bfa4d6296dd2db1916323499b878d2e66549a96dcced25de4b6ca85973320da5984a668e2524ea5d4c63f8c6f20b6596453a8f30aa4f5d9c7ee50979b122e1caa195b515f240ac5428f2311da07a49e990e12d7e46dcbb69285181e50245a28b4f26423064bcd969f2d5a23c4c3181312e6e4aec81490972a4e08149d981ab035a1eb49608d0d11ea) (ReplayFast.packedGroup 6 0x579666e989ca8970e0416d944aacd3542cc4e56c191ee5b04b3450cba1965794b5750a3a146598487992132ae23f92918cced246149a6474807b24d23fb47814daf99ba36bca3991df1e664784a369204aca723142c393b3213250dcb29515798fe455a9fec1ab035a3bca96ecc7f2a16455ea6c989da4224bd48ef989d1f7555c66458c8d266e477c3c68f3323cf57348f34fb19096211c37d9014b0db3f3c80d962cabef4924421856b2a414926a82963e9b0f15aca8256fdadfa552299dc6a1251657f49d991f8a1e7484497a91df1e6662768f0989d19da4cba7e8c8750faa5f6c3fe8fd0a0cf419c4b990f2a9933d6cb8a94c926765d8a8e5cff92195558e9698ead0af619528f4d40b2e294bee6809086a9933fe4abc4dcf98fe483c6d78dceaec7538ca8597629f734cec7dc50fda1fa484c8ef8fbb23c253249024fb9aa163ee47dd5763acc251cc90092052ec53ee6b3091e7a40a4782a05d40b23a2306c8f34f399c5238bc79c51e5a3ca3ee4c474e9ba0223a6c97d51e39a0e478ac4ecd073139421e6839086a40334148f152059a0a6272919cce124655e6e60d979aa3bf34348ef56afad5e48127f3cfe724094b6696c9200a4074b6490150cbad5e480a866d0cd21955cbeb9790caaf2f5e5c8f45319af2e31ba913d22711e13b7676e9318a9171804a4553eda7da558a787c9671e1d533ea6791caaedf5dbc476556f8d2a55bab3fc3ed2cfd413682688f6a3e747ccb6f4d8d9b1a361a896c85d22595d96bb288eca14b429447b4edd9dba4922891c87922453d0e11d845907f64dacb518f42aedf0794bb756db91e622b4b6d51719e7e473a6d6cdad239d558eab191709d8f5aac78e4edd9dba623aa0cd41911d13aa647a858711821a8cbe84edf9dda405476f8ea8afd3579cbf4533582323692b75cc791ff24bba9ced09903f23b4c8d356bf8d2a23d43ea85b1268958f68f2963d2d7e4334865976d30ea46e49ce97f2b12b625447b4d9591ee48a445d96950fce16b47cc9604a13743345b156d38c0e23d445d8f212da5492e47b889f24954d1647a887526893c8679088f4aae7406c78656fd8a9e406a98cd31921f25bf457c9572a967143c32d94b2a91723142c3869527914d1e63c8ff9268d54cec659694aceb2084b3a577faafa16d4bf4533b9ff25af2993d769264d4d0643d93409be30fd41d883b71be20ef47554e4d9c9a44c2b4bccfd19fe4184b9983c501f25a5aa0cc0ad28314b9680a90eaa94b167ca524fa78d4223d42c38fa709b25f42b14c5f92c515a5e07d8900b12f4264bd84efd9dda56dab3fc3fb205a59fa82ad03320aa3bf2bdfc5b110a621bcbdf539d9b3a38b4b554f83a82e474a79dc57d1e75566e42c8faaafab1fe4bea588fa3ca623ab59c7d72d654f4e9e988f72b361f9c47a559ba7a623dcacd873711423ca2acdd3d311ee566c3f388f4ab3723c4acd8d8911da3e0c6f688f3315607f40f4813127a623dc9108073273a3e3c05098972a965a5c972933b08de119c1a5835501725dfac4bc8f527a623dc45d9604a73b566c7c188f311e262ac6c488ed1bda488447a86f327a623dc0cf939d312e1d343a594ac9f074f4c47b8f830fce23d27c1cf8311e223ccc5586f31b1223b4acd81e902624f4c47b9533012e028404e942111d2522c47a909b0e9a1d2c9728d952dd652b26cacd952a965084c5593351ef2091411c8ec72bee61b422e845f1fb20da47d89571248a4a9c05a9156a1374f4c47b88f511765812972c74b0e9a1bcc42f92e521364b74427553391e223ccc5586f31b1223b4acd81fd03d204c49e988f71f1e067c0d088f5312e54cc3a6874b295954ce6c488ed27a6566c0f4813103fa3e3ca9988f4b12f54acc4b4f83a7a623dc30388f50fce3e0c6c488ed2b3607f40f4813127fa23c49749313048e0d849e988f711ea1f9cab2860711e662acbfb86f32a3e3654b928dc902325852a9fceed2d29566e9e988f711ea22ec3f388f10c0e362447681e92d664494b02959b11e6418cc55874b0de654fc99e8065062a4ceca279467280a08cc84e929501724104759811720ea4974816912f2b454a569e988f511e223dc3f396b311e662ac94a933d00ca181c45d959b224a418c18a944f1b1223b472e8d99300e58143a5874d2a6a1024b9d931107be5824350816d1dda49cc938918aa62336240b59310ae770fb447893d311ea23dc3f396b311e662ac94a953f267a019430388bb2b3644948318315289e519ca02909d1b1223b472e8d99300e541c37996050e961d3444e81e902624a9cbce80392c3a5cec08d97a910765df483a937f2316616c2e690bcaa6b4f4c47a88f111ee1f9cb5988f3315622ec37996050e961d34a56509d90be4274839533d91e24f4c47b88f50fce5acc47998ab0de6181c45d959b224a418c72e8d8911da07a4098933d11e24f4c47b88f50fce5acc47998ab0de654d299ed33d250660b2a9fc8f127a623dc47a87e72d6623ccc5586f3117658143a5874d0c0e566c89290631cba362447681e9026200dc1a8953f24ee018cbfa92e521ee3abc8395295a7a623dc47a87e711765acc47888f32c0a362447698ad0f2e1d343a594aca863197ca184e1b9dc246da9cec8f300ca4e4c9ce933aac2b5f4c827539da73a5852b59c8a10c0e22ecb5952dd8e961d3496e8e1b2529)) (q (ReplayFast.packedGroup 6 0x40c2701c8e906d6380cb0d9701219e3aac0e281192f393eae47786f31f56025c1b5972b1ff2181c47a88750b0e5fdc3f388bb30ae5824941917f2d3207a4be8860711ea22ec3f3959922265a6472e81e927a6161c43a836b012e54ac09f957b1dca4f5cb0294310e9a62547da90991f420f646d28119022e3d6471d57d19b2a5a542db8f7b2132548c8d397d12aea0c5475b8435294d3fe6b958cdd1f560dac04b8c0f27a62c2c86c8b5b1e2e2e1c79588ef0de63fe463c8c9d11ee23d467688752efe39cc54390111d363814bb69409259e2be40f495cd252644241c183812506520c022973700565ef467e94112b962d1496696192f664b64a71920f23be3eec8f092052cc2542cb758f5b2106596453a9516ab9b4f4c5858e73150e23bc37988f5259e2be4b9681e9181e43645ad8f17170e3cac74d90111c0a5db4a0488f708b2337404b93871ff231e464e95cd213250747bd85b7027204f47789483205a08cc1d895b9168a0544ae592cd163a5864b9397b32cb24b6484194e3309a5bac9a3931914ea3bdaae6c8f71f8e11a48c990a527a62c2c7398a8711de1bcc47a92cf15f25cb460790d916b63c5c5c38f2b1d364044702976d2812161c43a8ced08b20b1c66e80971ff231e464e901b1fd257349d986051e2644442418df11d6a1fa4a57955f25063c848bf976f1dea40d4a61955b27fe309cb5583bf2c6637e4a7d92d92c320ba463295e49be323d443a84592aa63bb48128ef1201a5ef481680f1281e529c6f8918902323bd472155cd96162a1cb9690d916b63c5c7958e9b20223814bb694090b0e4e1c7fc8c79193a4abca188e592b525d5cae68df92c325ecc96c94e3241e477c7dd91e1240a5984a8596eb1eb6420c53a8f1c9ce74f4c47a887511ee025c47786f303d239cc7e3910907060e047bd948300565262739c6a111ea161c43a9193203614442a4854f0aa6554c73990faaeff23dc16384952af63e9ab95c8ef2e565dfc47a572b91de3eac1b5809711ee0b1c47a88750b0e55f474085b7092a4714b95957b26d24ecc0d581ad1e1e425410390ff048e55649ce577fabce5dfa9ebc60710ea1f9c45d93d720124e8cb0298950c5a1d2cadb96f69f5723a447786f311ea21d47d5924b2bce1f54abe90891b8e16d4bf49637058e116472e98729f574f4c47a858710ea23a435088ef0de63eacbfb91130c0e1f9c45d90092fae5b4c9419699312a16dc2d685b51d6e58a47cc979d27260464c2a4fab91d223d49e98b8716162a1474d90111c0a5db447790d916b6303c64e88f7058e11647d592f727a623bc0f488f70de61eb4baa91a50e6a3bf477692e5202a125409f92e8a5ef319472e8cdd1ff23c5c5c38f2b281231e4b5a94e3150a2be4b968ced11ea29d4791961930ea5baca859661242661cc9a391df2d5e3eec8f0920519fa33fc1e4882f25ee3b1ac39c1e911ee0b1ca95849506f604fc1f698432962476485280a1005609ec234923730e64afc6ed93949f5723dc22c82c70b0e21d4379939f0b3e217c7d593dd108e40547e3962523264d0a9cdca8720222c2c92c909ba1364e6c6fc56d180725b44a98551796165cb4b6f93af2a2d3c8e791930f1bf150c670194312839386e9e98b0b1c355bb601f96ecaff323bc47986c90f5a22b442b86f32c4259d42d695638b6a558abb8c85703d21f54bb897f8af235e44a0757f9a7a621d43ea85872f465fe446288e9012e550488d8fa12766576ab3ac7d52ce956f65429010b033161c75692d326fa6064ade55e18af63994af086a12b79559e47b93dd2ace45f4a9595c2aac73c6cbd64e279c5e38ac71386a12ac55e5e0f4813f238a3e8496a51298f5a44a29a1c6a12685386e5c3976d168a386a7f7c03f1fdd419e2cf887520cd5b067a796c0b09b6134bcb5897af7a625ca0e511b8b6e446a84fcb872c322d149664e418b0e23bc42f8f7f26b53956bd188e9118a161c28794b32a463952afec50311ee1eb435095b72bfa4a2c8c993b32e12583472058bfaeaa56dc80a58198d4260629bec65b316604fc0f491c51f424ecc0d681ab0ca6396494590ff1fd2464c474937d317d390672094b8a0d3501436290691d5a52c484c9304a5d323dc1bd845923b20b1ca95962523264ba4a58535b91de1bcc3d6935b0d8a427c78d951ca6b73ab49ad92caaa3b23bc74496269f4f54acc21583da7a607a4c1e90672b7a3e828bec8f706f64f4c8be845923b20b1c852952b3086464cb1280a104f63e9ca0d951c9f831a4c7e0551d88d223a41b58045281e3fbca8e8fe92035578632c81e92bc15c96afe9592ab2f6134b57566791ee371430a9666a7af1a849eb4f23950a3c8cacb88e89b8b23dc39b8dc4a10f025c9e7819f278d48c68f09231210d41ce839859f10ea56dac4ac5ad0b6a6252ab2d4171ded598eb3196b0a00322dc80052e9a1324d12a36d67d1d5538867708e209e674ac471051e5a3ca4ac274dce9b256157967fc8c79267e5c4caf250b1a00e42c277ec8751df943f6a8590fcadf71efcb7d4e879d0e60fa90bd21709c143f676a90fc9e0707fca0c55e5add65c54af24feda4525fa27f2d2ef22af483ca85966123be48148f08fbaa68f33747fc8c79268e455aab8d2930fce23dc0d1965ca1e71f9c3a5874d0f2e52b2af2d50b18fe3b54a6c90fda1fa5792b57d0832075) (q (ReplayFast.packedGroup 6 0x3ab4834811b02b2587473e8e8b230d361e77688751dfa62fc6c38e14aa3b23d447786f3027e07a424a947f249623cc3d69383234a47147d088e9276606ac0d6951d1f9e4abc7f49193319223c2a8ec49511de492c47987ad0de64e0c8d288e926d245ac7ec88f528fe21d4a8e883b106e214c42d943711e212549e981e9027e3e842c385dd238a06b40d593b311e64df4abd93c7048e41a47a78ea92c4e40bc8d3551d91de23cc3d686f3270623c424a91c5035a06ac47788f30f5a4df4abd97a5280a5472b3ac8ef0de623cc3d6957d115a1b2442b95e72cea558ac1ed3d310ea161c09f849511e623bc2cf885f28663dfcc1e98bf26b623a404b937d11e151fe47a951f11ea23bc92588f3184e23c439690d7170e1eb46318c0f193a4f4c585947f1f561bcc7b18cdd259e623c9c191a50f761efc57c92b11e6623a454381e91e564e1c7058ded03fe3dec2db96951de229d4866976d2c665024b1e957929c64734715930f2ece5fca8e6c85b11e6435c6318b0b239a5934bf94e0b91de492c47987ad0e5a51fc37991a511d24e1c6078b8727a62c2cc478f331e5623d496781e9150e4ac457c8f630f7e1eec9c18fab19ba4d3461390d718c632745ad8e0521b2161c46296a52eda446cb1994091de2216c53a963d273655e4b0c94e31c164c3cc374e0ba1b223cc3d6872d0de6469454390d718c6327478e96af2d7a542cc4e94d9245a2d1477b57f3afe64cfcb8a96bd2a166274a6c922d1c16416ab26c8f330df4cacc3788a71ecd51fe24a924b11e61cb4477947f2c9a5224c49547f892a23d4477924b11e623c439693d32f46161c46288e9012e07a409f957b26d247147d0952328fe21d428a872d1ec65decaa9876d1c6e4602783c8ef0de623cc3d68f072ffe215cbea8e3329c9492e477924b2f7e1d0cbcb860f27be23d445c98772bd644643f887ef28de23c4c6593b720ee1a5494e862b0d014f7ebcb88ef24965efc47a98770e8622e42d8958f2b16183c83b93df0c56567abcbd24b11ea547c47a924b2f7e1d0c47797972d2a1bcc3f385ad209e524488488e92b9e46943818fa8a9235e5c47797bf11ea07a4b4a924b11725e8c2c388e9012e5e9c88d5797af2e068ca485797a49623d4477979711e15efe47a97bf23964e3447757bf91de492c8e588f50de6231430090772df616c4bdf93d3249623d48e5966b0d2a16c4983948b2f42143ca7b887511de1bcc462860120ee195c2c396fb2a1e5bcc98091890d0e1eac80b57bfaf7e596c77894b710b63ecc980574b9f0a50ca8e5cc0f170e4f4c58588ef249623dc47a91cb2e961bcca869109150a40447998f2b11d22be4b9687c114ea3a6cb97976d28123d8c63288751d0233740f481a3193a231428b8e1919da5e9cb848e272392196cad495df2f66309c99f94c919fa4884b2e97372c71577e585972d2022577ca669757168a42c2aefcb0b2e5a2d1476e510990ea3a040f486f308b2025c0ff91c127a23dec793848b090616dc884823329f6577c08c8153246e458c7ac550d91ee068c22c849506f65934a86989311d250843e094beae971bcc47b81a308b24b3c9ee9433092a54343f487eb297a0b4c16a974b27f623a40ff948ea39723c447a93d310ea23bc3798c0f170e2c2c86c8b5b1e2e3cac92597a3150e3a6c8088e052eda50244748097270e23142c388f7193a07a4bcb8e81259e337457c8ced2f4e29d4b0d911b27363bc47039619205a214c42d91cb181e420cb2c8b452dbd472e1b591cb22465e8c4748097118a161c3dd87730ede4bc47689185283a529a8e5cf6318ca472c8369733286e50728e5d7b3161661d4a6491cb1b3a38b4a7196ab241e3cd48ef95971f715e5e0f493d310ea5e8c4748097118a161c22c84952af65f641f691c52f2e5dc4bd38ee521324ecc0d6911b04664c1c9e496f525415d2e3e0974aa81b623c585940d2135441e883914aa9135084a4488e89f5721d4740524b91ea492c4778fab271a61dcc6588f0a71b23dc0d1958f271a5972925c8f124963eac47481ff11ea488447794192c72421c1b5807b08da584445d8ef52ae25532843d2212c720dac03d81ff012e55c40f490872d2a48a42db85ad1f323e3cb02931323264f9a843c1ff244254ac8435639ac7223da925d24b11ea23bc6ca88f11f5623d4ab888ef0de6492c47b97f725064884b6881e91d6616b43088583227a5454a9856d191ea23bc92588f72fee3eac91096d12ae23e6445d9604ada33abcb688df2a49723c4163924b08b23eacac788ef11ea55c487585ad0de654dcb1b8e5d259e07a4827885b205a16dc956846d03464884b5b8f1f1f3246943d588752002413c816953708b2181c45d92f130ae574c7f485112c2252b47ec8eb52aaa60ecafc8439266a38fa78fc2c708b239740f4846d0346488478f91bd2c5a41346c580a10056476c2458f27254e50441c881f51d560664c3e524b91ea492c47788f50de621d4844958f1f555cbeb9790cd30464c3c77d4fab9f5623c27e3ca7527353eae47786f327a63eac2d886950c023cb447a88750b0e4c1497085dd204a3f1c9e98fab0b621a5447a92e1204a3cb430097d711ee0b1c24a8fe11f4e072c13d978522893f1ead598771b2a4b3cbdf8ef11c0e52dc816885b1f8e07a48c9901b20ee39647f4865f25a63af470186f32a0e) (ReplayFast.packedGroup 6 0x436c9c193d318c62e1c58588f519da529460890b7267e47ecb8a921330ea5db4c4792b1168a39b2909cc7f18c623cc64e8fe723e2538ca8590fd2cc253649098c8b191a4cdc8ef878d23ce3eea8abd4e322ad4e0e47b837b270552561f5949530ca09ac7725383ac1a4e0c70288f7058e23c4a9488f7092a0faca4a98429c0b23c447b88f31c0a04fca584e05827e5834132849507e20f8c9e9953911ea04fc132944b2f2641047028ee511d23abca4b90bf053221042d68e772c6952c647a88f12c1a23dc9e988750b3e52c285fd0bf2b8e525aa58d8b328960fac24a81e9006e52c484c908d0bba40942f5949702c64ff408b978a9cdf39bc47953838de658349c1965511e223cc47b837b04ca0fc409f803728fa23dcaff81e906a212541f192bf2a52429420394b11bb24f347698901051e0d749fa80fd1b523e42b2ad38311e65954ac788f6acab23c49c188f311ee125447a88752caa1f54ab3565586f6583413283eb11e608ecb2a84592b765cc2c0cc49527a607a409f981929ea52c29c1d38311e25b3cb0693d307d623d443a87390e6a3bf447a939f29e13bf6af4811b1dfa3bb4c5f8f1b2e12569ab67d60d11ee512c47480971c094e0e3d69383234a23c4b0688f711d2512c702577b846259c2702d6a31dc95836b068e0511de5decb0696cf319623c2bbdd87711e9492e36287832c4d5b3e9e9960d0d2a381430785b12fad381647a88f111ee38149e9960d2d9e23bc379924b11e61eb4ad594b70fd25dec98094bd0e724672702c8f5181e4f4c58590d916b63c5cb67960d14ea4794c478e0523ea1a543008f2d0b6223bc379924b11e61eb46318c9d1f564b3cad5930710ea52dc77892e119ba2be4c5f93011d9e216c8128c2730fe23a45438c791fb25ef49c3909b2a8e502473296b529c62d148eb9875267e4bbc7c192dc9ccb415481988c11cc95b3e47896cf31965832b67c8ef0de623d460793d3161643645ad8f17249623ccb67872d168a3b848db91f52c1a23dc478917314ea623c966954728120fb409f8af9316631e439a8739253a52f41bd8f2d0d2a180424a8c6311de3274912930725c221d466e90250bba5804836971d2d6a538cbc686950a7214fc33588e9299e0dac08d97bd2f3a433c72c906521bd5e363408ecf2f1a51ccbc390bd0c4e533aa39cc27168a1cb463c8c9d11d22a1cbde938723ae61d499f92ef2a1651cc7c18c7f29b248449008fbb23c25ac46808ced265d3e0eb8a903b1b3a3e0a8b9d60d11de5d2c47a56cf91de1bccb6788f49c9323bc7249172ad9f4f4cb06869511de492c47987ad0f4a1e7c33988f1184e161c6078b0b21b22d6c78b8a7523ca623c70291f5234a496454388e9270e426caa394090cd614fc7ec8f2d0c02318c64e8b4523e65b3cc3a97b3267e432cb668c79244a5d2ca5b930725c221d466e98852cfe3c14c4b85dd29c604fc42d921d1cce58043e492ef2e66542ca398875260e31e46768ea9268a598491188b524023a947dd940723c25c54b314e679916323481987891cce4682b06d24b11e6583447b87372ec623bcad9924b11e6583447b87372ec623bc3d688f51b8a4ecc30886152cce407c474938303fe4f3aad9d77b2b6623a40ff88f511ee5a546e285b730695836bb1924b11e623bcb06947f0e6e5d34ad988e903fe07a47bd85b7307151fe9e9976328fe45aca5e88f111de5834379924b11e61cd439c88f5233b11b40d1962d0906122c776887525ca381c77e919d11d2114404b81ff00f60dacbc18e7529b6368414a829f2f2145ae477960d0de65d8ca3f846d0346492c47987ad22d64e0c8d28fd911d257ec0ff807b11e2600c0f48f271ef63ac416e8d8d0b6e23d46d080bd10ea3ec408c902d2ebe161c934560daec6492c47988ef092a5834ba69892ac1b0dec0d1846d092a58343d6962d05b60b749fd948f03fe23a437991a4aec7492c479976311ee181c6e288f4b12f625c4745763a4965d8cc1e88ef1e0e33747d588f49e0f492cc1e8f0711e61ce439a902315f22d1447a8c0f170e4f4c58590d916b63c5c7958ee1236e5db4a048eed11de1bcca3f8c792496318c4798c9d10ea52b4c5f88e9150e4e1c80892cd2c3261d47f394e314ea6272bb1c8f30e6e5a9447a51ef98c661d48f78fe72ec5408e47786f3259e23d28f7cc6330ea4cfc63188f325de47bc81190329e0f4f4c925983d11de23ccbbd8f0719ba3274631947f18f2303c5c38b0b21b22d6c78b8f2b0f5a1bcc8d28a871d364044702976d281223a4b70909f30ea3f9ca718af9270e2d1453a989cadc34b3c47a589d96165b7cb2c96af18fe47c4a85989d29b25fc499b96e12aca48aac1ed24b11e660f439b96a511e960f69e988f528fe23bc92588f30f5a60f4a8e87350e7259d46c388e911e23aec9e98eed07da21d42c3813f03d2125404b954106d655ec7d081ab035a3b7c77297a50bba5ec477e822d2c0257d2b3ac8f127a6492c479951d0e721cd477688f52cea33741f6837b28fe60f443a88ef0de604fc0f484950f5a318c6078c9d2bfa4f4c7768b87161643645ad8f171e56125409f8e1b281207a463c80972fb255049be9437257256a47fb8ced206661d4bd9920325de538ca85920f2cc248047dd91e12d62340499794d918fe5c54613933eabfb23a477e98bf0d423854afe93072a0a)))) (q (q (ReplayFast.packedGroup 6 0x23a404b966930ca59ec37e8e0729f656e4b0d8df52c7559a637992cea3e331fca6c91f0ab6b23dc23681a32c5a0b6cada51f198fe33747f391f129c659a2adad0412b694f469e888f31cda4e0cbd5975511ee477c8ea8e19208e3ad4b06911b2f26410288dc8f31cda4e0cbd588f727a247540f4960d006e5d5470c9047115a446a8eac8f303d2583401b872d2eaa025c8ea90a701b63dec2db95392f9d429e47990a722964914b6d51d58a2e1f0435095e723aa4dfc9c79047248a38c488357abaf5623d288dc8f30e5a1be4a6386c30ece402abd5c8e9012e23cc736872d27064f4c89193d1115a583401b81e911ee21d42c388c50faa5eac88d97db2692373442a97cf2ec2140496486fd0f1e4fb4742877f0ef21df485486932ed539b69e9938327a223cc73695e72d1e23c49c193d111e639b4baa8ec12bce07a42db85b529ca38546e19245075a5a22b47d63f11e95c6e2db971b1dd939b65a28b8727a62c2c5438e9b202239b4bb6968f2c1a477cbc988e927a243649c188f711ea161c87e88f5012e07a423681ff1ef616dc09e8fd11e9e505447850fd96b64b3487e93d3150e23a49c38a752dbd43f6b0c96592a7a4f449c188f510ea33b463c8c63193a3a0460898752d5e3f9c63f91f121fa5fc4bc7922aa7a34f4498788f31e7223d2987c8f521b22e1c987961923be392c58e93d1163e46c4b06979315f223c4b3788f728965bf4b51836b1d4e4bb403b90c7282d59be5428b4514ea59ba987d30f11e9455e64e91fb2e26455a987cb452c1a477c47b93d327064f4447988f10b0e21d4725930f265640cc3508c63170e2c2c7708e21184e582cbb691b71cda37a4ade560b98f2337464e960b2a7a5c4cb5a94e33049392e4798e4b27a223d479cc7c10e5a5d549e986a127063ce492390152e12388c37c86d5288a38543ab9622ae134054462858710ea3bb4b8493072bee4f22725d3d31616477c57c8e4b168a3cbcc418b8730fe42c2725c8f327a25d549e991df2c1a43649c18b4511ea23c486d858710ea33b463c8b0b15f23cbcc4192b10d4233745c388f71cda5a3cbb6953d1c962a146f48b5b2f365964c3f9726af37318cbcd91b924265c5461397189c972c2c57c8f2f31064ac4b478e6d2eda54f447a88f121b6161c6768c790d42337463188f31c962d6c7a68c1130ea484cb8a8c27267d392e585972d1e5e620c958968f1cda5db4a9e887518f2337463188f3193a5c9c725940a9e9b23c447b86f30f5a46947a68735233937a62369793289641041fd803703d25a8c1b581ff00f63d3c7798de91ef662649768eab0b6e0464c5e4e4bacb22a7454d93af2f36392c0818ff723725c748abcfe725de455aadac8f7034611b4c1d82dd2c595bf69e988750d4223dc04b96a327fa3d3c95e96fd2c5944a689488f2a7a3477c57c90d9170e2d149e8961914ea56d29e8c8f727a225249e98b872c1a477c4748b452556025c1fd9793006e07a457c88f3270623d4bd388750b0e231488d88f121b65a8c1b58f4f1de6625c75880771b1a3e24abc93d30b0e21d4474809706d6625c0f488f703fe11b4934971121ea4094bd8917530f6190486781570236471c8c88e072b9155e6abc97570a1e45d4a9190f4aaf333b45858a871d364044b478e6d2eda54f447990d72e5a23a49c390d918c62d6cb9396592f3646e4abc8a75244d4f468ef92ab11ee07a447493d1012e58341fd9793006e4f4c47a97a710ea161c4628e55223623c4b51836b28964ff47a78ef3312e4b1cb1690992a4650dc17f82fd0bba5ec43ba916f219e4ee480e815701e26162955d60d11ee477c4748b4518f24f4c5439011270e0fecbc9803715f243649c18b8711ea33b42c392ab11e2436cb51836b1e9e3bcc75892ed00ee36845ad92cd218e5864a0b940aa5574f4c47a8587270621d46768c791616477c57c8a872e5a3a6c80888e9012e4e1cb06979319ba07a486c8c6311e62e1c47b8c9d27a24aac5ad91b7213e5db4a9e8b4511e2436cb51836b28964ff477992c7257a01dc84c94372f624034078906d2e3a29d4b5a91f329c65964bcd91b9306260948f450c79e9e08dc1228de9218e0c2c2188df69b4321d4474809703d207fc23697111ef6368481285b70232176cbaf8fb0a8172c2c74d90112d1e39b4bb6953d2e5a337463197272cb25e6c8dc92132e2a29d4a05582599da23d463c8cdd193a6094c11932b20da5b8c7f251dfa7a6477c47488f3270623d42cf88750b0e62fc80c85c5109560c664e95792d7a455a833c59f1efe58fa8efc8f527a623cc8ef906710ea60c489188f1225a167c7e0506790ea167c3508f3920ce5524b7785451bfd3f069e985871f8223140ff872d012e0dac73a807b24d25ec487a85e70bc64c343238dff0da63da4ae28776b0632d6c47991df21ae4e1c9c193d321b2318c5c38b0b11ea33b4bd194a530622a1c60892b114ea503485b91b72c32363ca9e98752af243e4b2c8b452dbd43e664e8c1111e6435c63196af2d7a43f4a6c978f2459489e47990d718c63274a0597152d7a43f4a6c922d184e489a8efd0d9170e477cb0c88f311ea4e0c9e9859f21f22c2c7bf98312c7e479c5a29006ac7f21d4baa98bf2c7d479e53a9258b063161c43a859f20222a1cc5f90190b8a212a8efd38323be60c447a51df99ba23c46138c792c1a) (ReplayFast.packedGroup 6 0x409c778585fab6a583405281e9221e4264bc4813d27b24f4c95e91ab11e2617c47a948310ea53cc8fc85872e4a23a2adad60d014a4f648e292bd235623c4ada8de311de5a5447a58ada7a6583405291ab257a07a48879099315a55bc47988f11bc623bc16c872d0f5a23d443a91131caa603498385870bba564cab995090ed61dd48318e632a9d55beab786072fad62b6b0680a527b247148d588f11bc623bcc5695b4aca731fc85153f7918a58348d588f125a24fdc3d6872d276602949e996270ef21df43bd965322463aec97e8f18a247448c3798e491cde214c42d93070d26240aab7d56f2cda23d494988751caa5c2ac56c0a503464af4b4a88f49b8b2d1477051ab91ee181c8d588f31b8a23d28d5d60d11e246acc568d9511e946ae47b88f12c1a029447783452356552caf988f311425b5447a55f3ac1a029447895f311dd46ae4778263278139a68c990599d76416473490251fd24c7abafc1192ebd373e841903b25de482c6e752898cb639649cb9289232646aab06d60d27063fb447a85b10fce21d44788f2d1fae444c479934930ee0d4401b81e9027e60248735877b0ee62aa7f6d38311ea3fb437e86f330ca23cc39b96a49fdb23d49c18fed0e6e5a927f6cfed2c1a0fec9c188f52a5623cc22c823b26d65fdc6c888f0afef21d43f397f72ada0d4495994949fdb4e0c47a8fed28ba23c49c188f50fce54acb068495027e5fec9bd959b2c1a54ac24a88f13126027405096a6a6f7181c9bd96b311765fa4790954b11e657842da9529303151769c188f5113e1f9c3a1945cab374e0c47a88750fce566c37d97e8aa574e0c478952b11ea473c6ca98aaa39f23cc39b96a4aa575834478952b11d24e0c47a87e710ea473c47988a10e6e3ca28e7c13f04ca00dc0f4809706a262ac8e797431b8e602479f552ba70654ac3f388f4aa574e0ca95873711423ca2a95d3832a561f9c47a552baa564e0c47888f331561bccb06904f0e1646943a6874b2a7e23d2a95d3832a56452c39b88a11e5154aeb0683eb11e223cc1a8952b2f264f4c83988f4af275e4caf481e9006e04fc820811921cd452e3f388f4a1cf056c13290e7229538a64798e2f1c5240cc7168c6325de5af463c9715225246629c1d60d270642349af970f11ee23c4bc9949ca6bf23c484688e926be4f4c9c185b111ea025cb06908d06a223dc3008695292e4a340f480372d46593cb0d90451e9260cc7c28f4304761164a7783fb2cad60ce34a85b106a260cc6cf94aea92f525c47b8495058e3e9aa4bc045292d3a1e29f853d296e3a1a846d08d313223a447997552c1a3dfcbc993d327064234c4c88e90d32632c47a88750b62381c37c92932a6e58ac37e81e925be23cc47b952120be387c81294392732074cb60508db1960dec47b58cbac1a3dfcbc993d32706632cc4c88e90d3207a447a88750b6223dc96f81a311e618042c3908d2c7e62fc81294b52c3e1bf4a1c939903a63d42c4cd2df03fe4e0c9e9960d11e623d44788f2d006e21d42d8836b00f662642c395e70a721a64842901931365ec42ea8ecf1ce2153c37e86f9235e3a8cb1598bf238e3ec4755934902365d7aaf3c1ff10ea16c434a8e74b1974e0c96f98cb11e13dfe47a8f7f251a4e0a73ace750b0e5ec27bfd2df11e2632c9c1528d8d2a1804946853d0a7e3dfcc1f52dfa70658349e9803725be579c9e993832c1a5a4496f96bf11d22a1447890db21b22d6c5858a7523ca61c4b878af9311e61fc791954719ba180429c93f10d0e5c3c57c88f3184e5d5453a85b10d2a2d6c63188f519da161c43a93071f625e8cc5f9341251617747fb8c79268a415474c9157116a591c8eb53ed8c564fb2b5fd3d327064b7cb0680372bce4b7c7c288f2abcf23c4af388f3115a16c430088f52d7e1f5443a9833118222d4ad596172a6e3734be79693236a3c6c8d78e4f30d642ac9f68e911fb53e169e993830b621a54300960d11ea161c43a85dd1f0a23c49fe94ed22466114aeb8fb1296e20cc32b865d1d323db498053fdad465e4c9e985b10d2a4b8481283fb012e00dc0f488f706d65a9c03b92ed27fa074c0e490c72cca03b29fec8f72d465a9c97680772f263d3c9fe836b27a616c434a92e1204a21d42c385dd006e07a430096fd2c5a5c048c981c51cb2583a96fc8f706f604fcb0683f1092a00dc9c1860111e64f4c96f88f3209223d296fc8e90a724b7c2d888f104ca512c1f188f52a7259c485f9452a09323dc1bd93831e5a04fcb0683f1092a00dc0f493d30d2a18042c385b110ea4b842ee9025292e3e148249793211e065c7a796ad2ef6078ca5c820708aa47f4a07988aaef70dec24a81ad21265decc5b4f8590ea16c434a8601251a3dfc7c285c50a7a5de2b38d671074e4fca9c1d38327a2419c74088f0a95f52bc01b81e910ea1f5477592e12d264d24812925129093a0647a887511ea3a04c555067ac1a4f4447b906711e252946c8c3fb006e07a4bc9845904760d441638d911f2652bc7c592a7282236b2a52d38311e24f4447a94a5315547c6b8a91f0a6bf23a447b82c703464d7c7819638a0cf23dcb0683fb27a2116411d936b20ce23c4a4ecd9120820fec01b81e906a252747a496a71f1652bcc159170a0cf4f4447a88f708b24e0c83353fdad464ff2833d3d30b3e21d4b0683fb006e07a411d835120ce)) (q (ReplayFast.packedGroup 6 0x58344788de311dd4266c2f85b1235623c4b0690990de623d443a8459270a09dc96898791c0e444284cd60d11e246ac6f188eea5af1a54c2fd1ab11e2583405293d31bc60b64477985f2766068c0d692d1270a4f0447992d711ea21d42c390991cf622ac9dd8e7b27a6583405291ab11e20d846f188ef30be4b449c282d927824b5c47a909925aa068c479911310ea06b40d593b30de607a4c3692af1fd2464c832927927ba00ac09e9379254e409479d53bba7761e4439c87350ea255847769553204a4e64a7790651cb21944ac997a9202a38c489853bb9cf6418c84c91ab30be068cb0688f125a24e1447980a511ea444c9e9858710ea0b649e092d71bc623bc37993bb2882589c7308e89106a5b0c7568e450bae391c72653bb9cf64f4cb0680a5235623c41b08de311de617c968938505b24f0496b88f521324b540d1858711e606b49d992e1260e40949cc909329de091cba49065280a4eec72c96271fd23ab43c493fe9cf74f4cb0680a5235623c41b08de311de617c968938505b24f0496b88f521324b540d188f32226161c43a81ad03564ecc73d87390e6a554c812939925c646acc2f81a327a6583405288f106c2378c47792d1270a0b649e092d711ea426496a8587276606b44798e7b0e7221d439a9553204a4e64a7790932e925014944984b048e3bb4abe8cdd0bba4c1c63c8ced2226303c5c38b0b21b22d6c78b8f2b168a3b848db976d2812318c0f48e411d5a40cc57c92b92d6a61d4977920b2eae23c48d5985f035a5834968938511e6029439c93d311ea161c84c88750e6a554c812939929de424cba4940522260b64b5682471dda4f0496b8de311de1bcc1b095b7317e3e5489392e51e3659fc91c8403080e04fc7be961d2bde560ababc8e9150e625c9c391a72e5a5d5c86787892e4e417453a96591f123bdcb579403245631fc75590a3023204fca974e7ba13246acc2f81a311ea161cb0680a511e20b6496893c125ae4e1447993b31bc623bc3798361263639ec2db85b50b5a40e447988ef1d0a4c0c28088352e4540e6a209627207240849e98e7b0b6e167c84c91ab30be23d42c388752c1a029447882d925a24f0496b938511e6378c47786f303d240e472285010bae5c6c2fc9322a04314047568eed2e364054957955d2042464c9935441ac1a23c48d5985f25a24e1447981ad1bc623bc35f94411dda5d54a775441ac1a23c48d5985f25a24e1447981ad0356378c47794050d7e5d247768ea72eab5d54a204e7ba356617c0d193d311ea161c84c960d014a23c416c92d127824b5c9c293b326360d846f188ef25aa23cc8898875035a06ac9709307204a4e6484994ef048e5d24a02962725c63ab47068e7b1d1a0c348c99188a5c761b49578fe9232649e296ac1a30b0e23cc9d9872d118a4d34aeb92d525c625d4b635099a356617c478960d25a206b416c8361014a42643508f27283a23a41c0984b1d76583447891ab30be4b449c28c631bc6303c5c393d31616068c86c8b5b1e2e3cac5a28ee1236e5db4a0481ad014a4264793838105b2612c47988ef0d4223a447a81e91f4216dcba4940527ee31e454390112fca61d47f393692ff233741b0941d282e444cb5686930d46161c43a93c125ae59dc379939720c622ac453919508d24b3ca0288ef1d6e4c5c7228eef1d5640b42ed961d2ebd4b3e81992ef24164b3c57c972d2e4e36ba9cbd60d11e246acc2f92d1270a318c6f18c0f170e4f4c58581a321b22d6c78b8f2b168a3b848db976d281206b405290991e4e0e0416c984b11e623bc35088e911ea07a47d085b72e9250149fb8c79150e4044bf298751fce4da4bfc8cdd06c25074a0b91132d5a4e1c12386930d4633b49e092d7276659dc379939708d25eb43cc87391de24b3c972885310b62be496290c92e5a4bbcb93920b1b5d5eb6bfc8cdd280a23cc889858710ea318c86c8c0f1616397cbd68e4114ea322c57c91d31dee4bbcb57922b2416594a9cbd3d30b0e21d447988ef03d25834052830d06064e5cbd68fe90f221e6439c95911de24b94429885b258a240c75687850e3a41748b4961d1f12453a6d7d6592d5e31fc6d790612dda41b296ac8f303464ecc39688c5269a4b549718f669d773aec7ac8fef1d555eb647988ef1c1a5eb4b138e4510a6216c81785dab0bf617c47995b5315a583405281e9221e42649e992bd11ea21d48fc8587277617747868e2b1c5e4abc9988e630c0a62fc3f4921f22d93c368d5960d2b6a617c47993d311e2378c16c80a5257a07a4887909911ea444c786846908c647e42c393bb1fd221d42ee92e1204a4c1cb3b83612f124bb48a98ebd2c1a02940f4910f21324f4c95e95b511e246ac6f188ef0de64714c56985f11ea4c1c479903318f2318c6078b87161643645ad8f171e565e246e291b72eda5024b5a91f90b0e4eec7f48b4525da444c786846925c24094b108cdd19da59dc1b093af267623a4543900d20225a5c9668a752c325b7cc3a96591b9d3af6ac98e411d5a433cc5f8ebd11d240347ac940f017a04641fa8156af135834ada93d311e246ac6f188ef05b21bcc05292bd238a07a48879099315a617c47a91f90b0e4eec7f488750bba4b8481288f322261eb4bc4813d27b20d84c1d931529de091cba493c129724ffca0283a1074e418c9cb9593317e625c80690cf0186) (q (ReplayFast.packedGroup 6 0x5f9cb3e85891bde3aaabc1c8f30f5a1a1c37988f5296e56bcac5887508da5e0ca388e831dea418caae975d28de3e042c08e511c3e3a742ee902f2e793d5eb0688ed1b126314b90954b21ca14f429f83ed11e2632447987ad2af65dcc47a94b72b1621d41bd846d1eae3d44759813b022e5a84a3797232f3a162435f85dd1cbe5b62abed57d11e947061bd960d08da552c47991c1058e1164c148e5d2766447c91e950307da3d646cc81191b4a410c94d4f3d99fa41b41ce8f3ca8db0c84a3658c9ae42470403d846d2a9655ecc01836b31925dcc81f929b2cfa38fcb82d60d21ca5c14a1094609eb33d644795721ac1a23b42d8972111e61cb4c6287ad2a96583447688f52df61bcc8c6934d21ca51bca5b860b2b5e387c88f95b121525cf2b90d1c108da60a40d3972111e13d667ac93b308b25834872911f2842540cb0d92372e6200ac7a9554bac1a1a544765713984e5c4ac62d60d11da631447888f52a9658344768d8911ea21d434a85b10b0e177497093050c024bccaea942d29aa447c34397cf2c1a23b42d888ef2baa180434a911f2a064bcc47488f1318a55ec16e82db1e9e4a6cb4657cfaf9e3ec474c907d1e09552e47b954b290262ac4794eabb12e3aaa900d20125f658c2c62c8f12c1a23b4300942d29aa6314b0688ed1b125354300942d0d2a16c4872911f25e623d443a930725c252dc7b2983f2c1a23b46c48b0b182243ccaea8af9170a526c95891b72eda43649798b5b0c0216c453a88e9270e4e6cb0c97b3150e23d443a8f6518c658f447988ef0d2a4394a5b934921024c1c2c396912812447c34394d5285a5f3447898a5006e0994c6093e3193a31e41b58e651fce625c977950b1daa519447985870d2a18047e288ad1d82411c78d94c70d86429c77a900b263a5da48d3546599ba5194a0b8f1d210640ec9158b451ded60fec1f92492f9e56ac7118f050c5e18c43ca878f242e3c2ac62d8c5315623ca7b2d8ab11e14f8e9f1872d2bae3d9431493ecac7b2e1453a963ca1e743ccb0688ed11ea3ba4b0688ed2a3e4bcc47485b111ea3754478836b27c25834b54960d11da23bcb4888f121b643cc47a951f1baa309c8fd90d72e1a362497988e906d62c2c5438e9b270e21d42d88c6318222e14a108e870a7a14fca5b946115f260fc53a95ab1f8a160c866879b19ba625cbb697332c6649648dc933f2e2a33b4c1853e198f233b49f088ef21b658344768d8916164bcc5438e9b11d24e1c631969118222e14a108e872b1614f429f94b728c22be4613983f14ea56ac8fd91f11f8a3944866879b266e3374bb68c9d2e6649648f753e1a7c243928f8d60d11da23bcb4890db23f6362458592f3150e3a6c474938718222e14743853d0a7e52dc57c983f14ea56ac7e290cd0f365db464e963324b246e499f91f0aa3f23d4879960d11da3ba447783eb2a3e583447692f311d223d443a85b121e611b41bd88f104ca512cbc18ef51dba00dcabd977327c2439473a958b296e08340fd926f1d060f8423f8451218a50141d38e7928ae540c9e5551f91ea547c23688f52a3e58b423f848907c258344768d8925e623a447888ef006e43ccc608a75193a0fac13290b921b6435cb868b0b150e3a6c9c38dd518c65a446088b8530ea5834aea587595f2433492c8b452eda61d4bd98ef32812480c741906308a2309cb968e2911de00dc1d483ab26ea4312714ccdd1c52538ca85982323a25e3c91694d924224bd4676932f23c63eec8f092fb19fa0e6c1ce979f218a3774b42562dac1a23b487988f52a3e5c34779846d2c593bce47788f12c1a4bcc47a951f11d255ec0d381a91de548ae63f94d924224bd4915922f2466478c9188fbaa7c3583434a88ecac6347847dd582386d62c7458f98232c624f840ce8f5928e93b76b0688ed0c0246ac91e572dae5a3b7499f9596a4b358344768d89161649644749387150e2e145a28edcb183124cc605597ae2a565c6ce8e2c9c534cfc6318e292d7a5c54acb8d9d2a2138b671695109bab62ac47850f391e262ac47951abac1a1a54476560dac1a46ac24b849911ee23d43f388bb21e658127d2c1191f4a3754be95719ae325abcb749714a35758348d582d9213223cc96b93d330be16c48d588f103d2583405288f510ea4e1437987ad2f42378c1b095330c024b84983858722265d2c81285dd2a0e1e6439c986b2eea426447995070e6a1ce49e9985f0b6223d443a92d72c1a23c49c285870bba5d2c889836123560294bc398bf25ca533cb3f8277027e0deca0d83e302365ab4203979d032e560abbac8e9312e5dd4a8491972326406c83b8e5922da4b4c867851d0d8a4dcc7de93250bf9465e4b280a5232e5b9c96881c30396372cba493c11dae0e840619664aa0f23d484c88f327a65834478985f0b624e14bd0953322264b5c983860106c221d48d580a52a0e23a4bba950920c6383473492ae9c1b23cc889858706c21eb4706931b234e3ab477a82470d8a424cb13957323f23e8c8c2550991d216c497090250b0e0d84a8481ad0386424ca779701048e465417d91a6aa1347e4a849344aa0f16c497086f310ea541c29c90e3317e620485a86872b5e1534c025533aa664faabd0d09911e64e143d688f525ae4f4cc2f85b10e5a5e8484c88f330be583447a970d27d55e86b3597a1260e143c9615385a356) (ReplayFast.packedGroup 5 0xb9098c511d55c86473972111ed6316c6288e6ae435c84476960d11d55c8634a861b2e4223ac47398c52c1a50b4a6a9605224a1d2c3a68f99253a5414318911ea9ab50b4a6a8edaae4322ec47a58c5b18a583447686012e4216c4a6a942d25ca23d2b90d72121b22d6cb0688ed1b122e14912961920224e1c9798fc6a0235c8486c960d170a4894b0c88ed1b122d6c5429011168a4b32912d60d244a4bcc4745225a44a3374c6293b711e61eb4631966b18f258344768d892e42575457c8f2f0d2a180486c8b5b16162e149c388f1316616c4979949b231a5f345438a7525624384866976d2a7a23d443a93072226177473296b519da405424983e1193a538c953906d2e2659645a29516ae273274b8992ef2a16598497a9201265e536463f8c272e314056b0688ed318a4edc47987ad231a5c8447a8d890b621804a6a942d202a1a549a288b50de656bcbb28875260e3aa448191932cd6399447898a525e662cc1b598970bba444c5c293872baa2be4585949b256229d454390cd2eda5f34abd922519ba31e486c8b5b2102464c1bd98c5276e23cc3d6966b2c1a23b46c497210d2a180416c8e0120b2419498d924b1d594206840837b2e663cf401890532f724652840d0812cb22d14a8b5081abaa2be47978b8529364384a9e8c632d6a3274a7188f319da444cb8992ef2a16598497a9201265e536463f8c272e314a9e018819b254d4896b0688ed318a489447a53b7ac1a4edc97988e8a76f58344768d892e4223d447893b721020fb41bd966b06d61804a168587058e1a54c6285b10de64bcca6a88752f9a6294c4b90152c366214a539345230e464c6d391d91ef20f847d2508191da1a542d89080a76f583447688f5244a6312b35d60d11da3624b9086950c026314b3588f50b0e23149db95d7296623b434a86010b624c1ca7b911f285a522c3139015299e1aeca1a5721ac1a23b4b9085b1318a23d4b2d94b723564392b90d60d2e424bcc4745721ac1a23b42d8972100f611b4aa598c52c1a23b4872853f11e2600c1b597052afa0dec47a958b296e50848e094332766182cb15965f1e361afcaae957b1eae589c77a973507c20c14bac946d1d4d5086b0688ed2a96439447897211b1214f429f88f5296e21d41bd836b28424bcc03d846d247a6324abd88f32ee60fb47aa94bd0e6a3c6c8d9905f0b06387c1f090250bba046c98f81932f393d56b9088f12c1a23b46c4954b247a55ecc0198c521ca55f41bd88f52b163d54bb998c911e6447c43a836b2e0a5084979807b08da47b47ab83e12f060b742138f4f2d92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008004000008080001000000000000060008000000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008004000008080001000000000000060008000000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008004000008080001000000000000060008000000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 87, 101, 102, 156, 175, 183, 206, 219, 235, 250] 0x400080008004000008080001000000000000060008000000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)

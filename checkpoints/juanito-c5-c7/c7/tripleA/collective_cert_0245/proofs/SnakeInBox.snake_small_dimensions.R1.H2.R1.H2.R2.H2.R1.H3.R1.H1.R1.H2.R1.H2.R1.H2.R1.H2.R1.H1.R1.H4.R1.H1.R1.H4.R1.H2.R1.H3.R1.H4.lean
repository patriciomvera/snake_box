import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1c237c4f85f)) (.fork (leaf 0xfe1e43b837) (leaf 0x133836))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x11a884)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1fe3dc778df)) (.fork (leaf 0x12223c46889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdf5b736c)) (leaf 0x1ae32463887)))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x10e1ed)) (.fork (leaf 0x1021f430841) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce12423807) (leaf 0x121812)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62744d88b) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xf55e33c4)) (leaf 0x1ba35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021f43a85d) (leaf 0x115623444))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbe57523a)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x60040)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x14685c))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0xeadce252)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x19226444885) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x124818)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1021f43886d)) (.fork (leaf 0x1822844e891) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0xff5f725e)) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(pinD h 1 1 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 19 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 4 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(filled h 31 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 22 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0xfa1ec3583b) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xb956b2d4)) (leaf 0x2e0580a914c29044028))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023fc708c1)) (.fork (leaf 0x13225449885) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1288a0)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x114a27)) (.fork (leaf 0x3105209411021441004) (leaf 0x127e48276))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xd259d338)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x820fc1c837)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xfa5ed25c)) (leaf 0x1b235c64899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x138840))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc4581300)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x10a20c02803)) (.fork (leaf 0x1b22644b895) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd219431845) (leaf 0xf0dda256)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23d4748d9)) (.fork (leaf 0x15626c4788b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xdb5af24a)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1c2364688c9)) (.fork (leaf 0x16a2a452885) (leaf 0x2b5))) (.fork (.fork (leaf 0x1e220438869) (leaf 0x105e04262)) (leaf 0x1fa3846e89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(prev h 2 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 2 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 12 3 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 120] (by decide)),(inc h 24 4 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1c237468861)) (.fork (leaf 0xf21d42c839) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb6d662ca)) (leaf 0x1d22c4548a5))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1a626c4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12789e)) (leaf 0x3a06c0d019231844048)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe3c47786f)) (.fork (leaf 0x12621441803) (leaf 0x124e42482))) (.fork (.fork (leaf 0x19216424845) (leaf 0x122814)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1422741081d)) (.fork (leaf 0x1422744d88d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x10c169) (leaf 0xf7de825a)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104109) (leaf 0x1f23a464869)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x13783e))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x11e88c)) (leaf 0x1e2304588af))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1ae2644b817) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xeddd4254)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1141f7)) (.fork (leaf 0x1922a444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xd8daa352)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c62cc538a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x108a0f) (leaf 0x102dfe260)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 1 7 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 100] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(bitC h 51 0 5 (by decide)),(inc h 20 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 1 (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(prev h 11 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 23 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1ea394718a5)) (.fork (leaf 0x10817b) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xbbd702de)) (leaf 0x1d62b45582b))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x2023c4708c1)) (.fork (leaf 0x13a2644a815) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xe7dc8250)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x18e23c43883) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xd4da2246)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x19a32c2684b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xfc5f13e0)) (leaf 0x1c236464899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021fc3c871) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xca13422805) (leaf 0x120810)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x11e22c0780b)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x14b866))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xf35df258)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x10ea1b)) (.fork (leaf 0x19a2744888d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xdd5b324a)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x820e414819) (leaf 0xb0559232)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10960b264)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 6 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 19 2 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 12] (by decide)),(inc h 0 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1c237c6c8a1)) (.fork (leaf 0xf21dc3a869) (leaf 0x10c611420))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb4d622c2)) (leaf 0x1d22c4548a7))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1a625c4a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc216424819) (leaf 0xe05b9370)) (leaf 0x1ae31c43847)))) (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x10e21441803) (leaf 0x13a844))) (.fork (.fork (leaf 0xd212423845) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x14226410819)) (.fork (leaf 0x17626c4981b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x12d8aa)) (leaf 0x1ee3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1d2394648a9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xc057923a)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x6604c)) (.fork (leaf 0x13225c49817) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xec5d1254)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1922a448889) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd7da834e)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x19231444885)) (.fork (leaf 0x1c230450899) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x1308b0)) (leaf 0x1be36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 1 3 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 4 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 17 2 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 11 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1ce38c51863)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x13583a))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x11c888)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023e4788e1)) (.fork (leaf 0x16a25449885) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe65c5250)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1e23b458871)) (.fork (leaf 0x14e23c44887) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x123896)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xa213424845)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x152874))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0xfb5ef3dc)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x11de34466))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xc6d8630a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x5a09406805)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x14a864))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf1ddc256)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fe3ec758db)) (.fork (leaf 0x19a2744688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xba15429845) (leaf 0xdc5b124a)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023fc708df)) (.fork (leaf 0x15229c51887) (leaf 0x2bd))) (.fork (.fork (leaf 0x1e220438831) (leaf 0x132834)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(prev h 21 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 6 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 12 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 56 [64, 24, 120] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x400708de1b834050060)) (.fork (leaf 0xfe1f43d86b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb7d68236)) (leaf 0x3a05c0b015229044028))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1a62cc4d893) (leaf 0x142854))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe35bf24e)) (leaf 0x3a06c0d019231862088)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x18a25444885) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0xd159b244)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xf8dea25a)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x18210418821) (leaf 0xc357f2fc)) (leaf 0x1822c454891))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x148860))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12b8a6)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x13623c4688b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xd9dac356)) (leaf 0x2023045f841))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23a4588a9)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x158900))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x1318b2)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 2 2 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 14 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 20 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(prev h 11 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1de39c718a7)) (.fork (leaf 0x1021f43d85d) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbd5732e4)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x4e01c)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1458da))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xe8dca252)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23d45a875)) (.fork (leaf 0x15226444887) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd5da4246)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b634c2d853)) (.fork (leaf 0x1c23045089f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12f8ae)) (leaf 0x1f236464899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021f43c841) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xca58d240)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x19e23c2780f)) (.fork (leaf 0x13a26c4988b) (leaf 0x14c868))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf45e13c0)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x19a2b446885) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xde5b524c)) (leaf 0x3883906a0cc18a30842044))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xb255d2b8)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x10a60d264)) (leaf 0x1fe3846f8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 16 2 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 19 4 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 13 2 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1c237c6e8d1)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10be10266))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb4561234)) (leaf 0x1d22a4538a5))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x16224447889) (leaf 0x140850))) (.fork (.fork (leaf 0xb215424819) (leaf 0xdfdb836e)) (leaf 0x1ce32463847)))) (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x12621c42883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xccd92242)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x13225c0c817)) (.fork (leaf 0x1762744d81b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21c434849) (leaf 0xf5de43c6)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1d239c648a9)) (.fork (leaf 0x1fa1f42e83d) (leaf 0x11662526c))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0xbf57723a)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xc3)) (.fork (leaf 0x13225c49887) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x12a824)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x15222442809) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd75a7248)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1021fc3e87b)) (.fork (leaf 0x1822844e821) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x1005f925e)) (leaf 0x1be36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 8 2 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(prev h 19 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 11 2 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 22 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1ca38c51863)) (.fork (leaf 0x1f61f43d83b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xba56d2d8)) (leaf 0x15a2ac5188b))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023f47c8c1)) (.fork (leaf 0x13a25449885) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xe5dc4250)) (leaf 0x1b63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1e23bc74871)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x128649490))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd2d9e33a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xfadee3da)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x11d633270))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xc5d84306)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x11221404805)) (.fork (leaf 0x1b22844c895) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xea19431825) (leaf 0xf15db256)) (leaf 0x1e2384688cd)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x19a23445885) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xdbdb024a)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023e4708d9)) (.fork (leaf 0x16a2a452825) (leaf 0x2b9))) (.fork (.fork (leaf 0x1021c428831) (leaf 0x106e06262)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 2 7 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 6 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 12 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x1f22043c839) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11b886)) (leaf 0x1622a444829))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1a62cc4b893) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xe25bd24e)) (leaf 0x360680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x18a22442883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19216428849) (leaf 0xd0599244)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x15229c14827)) (.fork (leaf 0x1ba2744d895) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xf85e925a)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1de3b4758e3)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x1821041c821) (leaf 0xc257d23c)) (leaf 0x1622b454891))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xeedd63aa)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e410819) (leaf 0x2023e47b8f5)) (.fork (leaf 0x10e189) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe218428849) (leaf 0xd95ab354)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c236450899)) (.fork (leaf 0x1c62ac51883) (leaf 0x18c711620))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x103e00260)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 60 [64, 28, 124] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 14 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 66 [65, 68, 98] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(inc h 9 2 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 20 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(inc h 5 2 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 44] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(bitC h 3 1 0 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(prev h 11 6 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1021f43d875) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xbc5712e0)) (leaf 0x1762ac5188b))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x42004)) (.fork (leaf 0x1aa2644a885) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x129822)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1f23d4728b5)) (.fork (leaf 0x18e29c47887) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x10c14b) (leaf 0xd55a3246)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1c22844f89d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xfcdf23e2)) (leaf 0x1f23846c899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021fc38841) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc958b240)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x13e23c0f80f)) (.fork (leaf 0x17627c4e89b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xf3de03be)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x19a27446885) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x12681c)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0xf21041c819) (leaf 0xb155b2b4)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x109e0c264)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 7 2 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 19 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 25 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1c237c688a1)) (.fork (leaf 0x1f22043c877) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb5d642c6)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1a625449883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xe0dba372)) (leaf 0x1131c7)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x14622c42883) (leaf 0x124641274))) (.fork (.fork (leaf 0x19212423809) (leaf 0xced96242)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0xf75e725a)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23a4648a9)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1821041e821) (leaf 0xc157b2f4)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xf3)) (.fork (leaf 0x1ae2644b887) (leaf 0x1478de))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xecdd23a2)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1f23dc5b877)) (.fork (leaf 0x15226444809) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd85a9350)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x19a31446885)) (.fork (leaf 0x1c230450891) (leaf 0x15787e))) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x101dfc260)) (leaf 0x1f636c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 1 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 4, 100] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 20 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(prev h 17 3 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 11 4 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x10317b) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xbb56f238)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023e4708c1)) (.fork (leaf 0x16a2744c895) (leaf 0x144858))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe75c7250)) (leaf 0x1da344668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e234458871)) (.fork (leaf 0x12e23c43883) (leaf 0x12964b494))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd45a1246)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xc216428849)) (.fork (leaf 0x14227c4b88f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0xfbdf03de)) (leaf 0x1b235464899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021fc3e861) (leaf 0x11e635468))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xc7d8830e)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x11e21c07807)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xf25dd3b8)) (leaf 0x1c234464851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x19a24446885) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xdcdb224a)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x720dc14819) (leaf 0x119802)) (.fork (leaf 0x16e2bc548a7) (leaf 0x63e))) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x108e0a264)) (leaf 0x1fe3846f8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 3 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(prev h 21 5 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 18 7 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 12] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(finish h)⟩⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 25 3 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1f43d83b) (leaf 0x10f617268))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb85692d0)) (leaf 0x3a05c0a914c29044028))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe45c124e)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x3105209411822042804) (leaf 0x13b846))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xd1d9c336)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xfa1b41e82d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xf95eb3d4)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1f63bc758e3)) (.fork (leaf 0xfe1ec3783f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xc3d802fe)) (leaf 0x1822c454831))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1201c02803)) (.fork (leaf 0x1422644b895) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xf05d9256)) (leaf 0x1e2384688cf)))) (.fork (.fork (.fork (.fork (leaf 0x1321641c819) (leaf 0x2023e47a8e9)) (.fork (leaf 0x19623c4688b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x10c151) (leaf 0x12589a)) (leaf 0x20230458841))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x2023fc608bf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1e21c437831) (leaf 0x105603262)) (leaf 0x1fa3846e8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 2 3 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 20 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [28, 44, 76] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(inc h 24 3 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfa1ec3685d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11d80a)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x5b036)) (.fork (leaf 0x13a25442815) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xe9dcc252)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15224444885) (leaf 0x12be5049e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd65a5246)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ce38c33863)) (.fork (leaf 0x1c22844e899) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0xfe1c437867) (leaf 0xfe5f525e)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1da3945686d)) (.fork (leaf 0x1021f438841) (leaf 0x120e3a272))) (.fork (.fork (leaf 0xae12423807) (leaf 0xcb58f240)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x420740c815)) (.fork (leaf 0x13a26c4981b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf21c434865) (leaf 0xf4de23c2)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xdedb636a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb355f2bc)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x10ae0e264)) (leaf 0x1fe3846f89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 10 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 22 3 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(prev h 19 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 13 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x116a2b)) (.fork (leaf 0xfe1dc33837) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xb3d60234)) (leaf 0x1622a4538a5))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1622444788d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdfdb824c)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1161ed)) (.fork (leaf 0x1021e438861) (leaf 0x12263d272))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x121892)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x720dc0c817)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xf5de4258)) (leaf 0x1ea354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1fa1f43685d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0xbed7623a)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x43)) (.fork (leaf 0x115195) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21742c851) (leaf 0xeb5cf252)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1922a444885) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x124898)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1021fc3886f)) (.fork (leaf 0x1c23045089d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0xffdf825e)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 1 1 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 7 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(inc h 4 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(forced h 32 0 (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 22 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1ce39471863)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xb9d6c2d6)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023f47c8e1)) (.fork (leaf 0x16a2644a893) (leaf 0x143856))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe55c3250)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1e23bc748d1)) (.fork (leaf 0x3105208c11021441004) (leaf 0x128649276))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xd2d9e244)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1021e420839)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x151872))) (.fork (.fork (leaf 0xfa1c436865) (leaf 0xfadee25c)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1388c0))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xc4d82302)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x9211404805)) (.fork (leaf 0x1422644a889) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xd219431825) (leaf 0xf0dda3b2)) (leaf 0x1a233464891)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f23d46c879)) (.fork (leaf 0x13a23445885) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xdb5af35c)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c2374688cd)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21a428831) (leaf 0x106605262)) (leaf 0x1c23744e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(prev h 2 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 15 2 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 9 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 21 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 18 4 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 12 3 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(inc h 24 5 (by decide))⟩,(up h 110 [112, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1c2364688a1)) (.fork (leaf 0x1f21e43a839) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11b806)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1a625c49883) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xe1dbc24e)) (leaf 0x3a06c0c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14621441803) (leaf 0x125643274))) (.fork (.fork (leaf 0x1921a424845) (leaf 0x122894)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1c628c31823)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xf7de83ce)) (leaf 0x1ee35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x1f23a454869)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc1d7c23c)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x670ae13c24045086)) (.fork (leaf 0x16e25c49817) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xee5d5254)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1181f7)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd95ab248)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x1422744c895)) (.fork (leaf 0x1c629c51883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x1035ff260)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 14 2 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 100] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 20 4 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 5 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x10a17b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xbc571238)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x20238460881)) (.fork (leaf 0x16a2644a885) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xe7dc838e)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x14e25c47887) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0xd4da2342)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xfcdf225c)) (leaf 0x1c236464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1021fc38861) (leaf 0x11f637270))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x120890)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x12223c0880f)) (.fork (leaf 0x13e2744d893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xf3de0258)) (leaf 0x1aa34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x15a27446885) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xdd5b3364)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0xb0d5a2b2)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x10960b414)) (leaf 0x1fe3846f8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 3 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(prev h 10 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 25 4 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1c237c6c861)) (.fork (leaf 0xf21dc3a839) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb55632c4)) (leaf 0x1622a453829))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a626c4a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xe0dba24c)) (leaf 0x38c3986b0ce18e30843046)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1e23bc7386f)) (.fork (leaf 0x12622c42883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xa212423809) (leaf 0xce595242)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21a424829) (leaf 0xf6de625a)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1f23c4748a9)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1821041e839) (leaf 0xc0d7a2f2)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x73)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14785e))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0xecdd2254)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1922a44c889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xd85a9248)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x13a25446885)) (.fork (leaf 0x1822844c821) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0x1015fb260)) (leaf 0x1b634c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 1 4 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 13 7 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 20 2 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 11 4 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(inc h 23 2 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1d638c51863)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x1358ba))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xbad6e238)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023e4788c1)) (.fork (leaf 0x13a2644a885) (leaf 0x146685286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe6dc6250)) (leaf 0x19a32c4584b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1e23a468871)) (.fork (leaf 0x18e23c44887) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xd3da0246)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x19231c24847)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0xfbdf025c)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021fc3e871) (leaf 0x11e635270))) (.fork (.fork (leaf 0xca12422805) (leaf 0xc758730c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x9a11406805)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xf1ddc3b6)) (leaf 0x1e2384688c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba15429815) (leaf 0xdc5b1360)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x2023fc788ef)) (.fork (leaf 0x15229c51827) (leaf 0x2bf))) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x108609264)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 3 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 10 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(inc h 21 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 18 6 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 25 2 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x400708de1b836050060)) (.fork (leaf 0xfe1f43d85b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb8569236)) (leaf 0x3a05c0b015229844028))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1a62cc49883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xe3dc024e)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x18a2944a885) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xd1d9c244)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xe21b41882d)) (.fork (leaf 0x1422744a81d) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0xf8dea3d2)) (leaf 0x1f23846c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1da3ac718ab)) (.fork (leaf 0xfe1ec3785f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18220420821) (leaf 0xc3d8023c)) (leaf 0x1e2304588a9))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x114197) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xefdd8256)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c809) (leaf 0x1f23dc7a879)) (.fork (leaf 0x15623c4688b) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x12581a)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x104e02262)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 2 3 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(prev h 20 6 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 5 5 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 18 2 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 76] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 24 2 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1ee39c718c7)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbdd742e6)) (leaf 0x1762ac4582b))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x5a034)) (.fork (leaf 0x16a2744a885) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xe95cb252)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1922a444887) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd5da4346)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ca38c32863)) (.fork (leaf 0x1822844e899) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0xfddf425e)) (leaf 0x1f236464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1da394668ad)) (.fork (leaf 0x1021f438861) (leaf 0x139842))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xcad8e240)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a624c29813)) (.fork (leaf 0x1762744d893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xf4de2258)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdedb624c)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb2d5e2ba)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x10a60d418)) (leaf 0x1c237c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 22 2 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xb45612c0)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x340580a012223044010) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xe05b924c)) (leaf 0x19231c43847)))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23bc7586f)) (.fork (leaf 0x14621c42883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xcd593242)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x820e410819)) (.fork (leaf 0x1b62744d81b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21c434829) (leaf 0x12d82a)) (leaf 0x1be3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xbfd7823a)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x64048)) (.fork (leaf 0x16e2644b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc217428821) (leaf 0x12a8a4)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b815) (leaf 0x1fe3e47b877)) (.fork (leaf 0x15226448889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xd7da8248)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844e821) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x130830)) (leaf 0x1f637c6d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 1 2 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 4 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 28] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1ec3583b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11c808)) (leaf 0x15a2ac5182b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023f4708c1)) (.fork (leaf 0x16a2744a893) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xe5dc4386)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1e23bc68871)) (.fork (leaf 0x12e23c44887) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x123816)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1021fc2083f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xfb5ef25c)) (leaf 0x1f23846c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d638c658ab)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x11de34270))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc6585308)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x3a05406805)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf15db3b4)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3ec758db)) (.fork (leaf 0x15a2744688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb215429845) (leaf 0xdbdb035e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1c237c6e8db)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2bb))) (.fork (.fork (leaf 0x1e220438851) (leaf 0x107607262)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 15 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 4 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 6 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 18 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 12 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 56 [64, 40, 120] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1f21e434839) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xb7567236)) (leaf 0x1d22c454829))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1a626c49883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe2dbe24e)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x12a23444885) (leaf 0x126645274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd0d9a244)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xf85e93d0)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f63b4758e3)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x18220420839) (leaf 0xc2d7e23c)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x1c619431823) (leaf 0x12b826)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x113189) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xe214424811) (leaf 0xd9dac248)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1622b4548a5)) (.fork (leaf 0x1c62cc51883) (leaf 0x158880))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x131832)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(inc h 2 1 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 14 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 20 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1de39c718c7)) (.fork (leaf 0x1021f43d86d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbcd722e2)) (leaf 0x1762ac5182b))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x4c018)) (.fork (leaf 0x13225442815) (leaf 0x14585a))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x1298a2)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15222443885) (leaf 0x13c848))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xd55a3344)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1c22844f899) (leaf 0x154878))) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x12f82e)) (leaf 0x1f23846c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021f43c871) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc9d8c240)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x15e23c1780f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xf45e1258)) (leaf 0x1ae34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x13a2344280d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12689c)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0xf20e414819) (leaf 0xb1d5c2b6)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x109e0c416)) (leaf 0x1c237c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 10 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 7 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [20, 12, 60] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 25 5 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1c237c50861)) (.fork (leaf 0xf21dc34839) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb65652c8)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1a62cc4a893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x12781e)) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1fe3c4778af)) (.fork (leaf 0x11621441803) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd216424845) (leaf 0xcf597242)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0xc21741081d)) (.fork (leaf 0x1422744d895) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xf75e73cc)) (leaf 0x1ee37c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004004806) (leaf 0x1f23a4648a9)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820e418821) (leaf 0x11e80c)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x7f07e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1c218428821) (leaf 0xed5d3254)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c815) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x19226444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd8daa248)) (leaf 0x1171bf))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d232454889)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0x10416f) (leaf 0x1025fd260)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 60 [59, 52, 28] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 1 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(prev h 20 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 8, 12, 20, 36, 68] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 76] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(inc h 23 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1ea394718c5)) (.fork (leaf 0x104a07) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xbbd70238)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x2023e470881)) (.fork (leaf 0x1aa2744c895) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe75c738c)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x14e23c43883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd45a1340)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xe21a428849)) (.fork (leaf 0x17e27c4d88f) (leaf 0x153876))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xfc5f125c)) (leaf 0x1f23846c8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021fc3e841) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xc8589310)) (leaf 0x16a2cc51893))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1322240c809)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x12c828)) (leaf 0x1e238468891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x15a2744888d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdcdb2362)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x119882)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x108e0a412)) (leaf 0x1c237c6d85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 3 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 10 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 21 6 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 25 3 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb8d6a2d2)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023fc788e1)) (.fork (leaf 0x13a2644a893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x128820)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x10d1ef)) (.fork (leaf 0x3105209411821441004) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xd259d244)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12e8ac)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc458123c)) (leaf 0x1e22c454891))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x2a04c02803)) (.fork (leaf 0x13225c4a889) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xf05d93b0)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x2023e47a879)) (.fork (leaf 0x19623c45883) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdadae24a)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1a2334648c5)) (.fork (leaf 0x15a2a452885) (leaf 0x2b3))) (.fork (.fork (leaf 0x1021c434831) (leaf 0x105603404)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 2 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 9 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 5 6 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 18 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 12 2 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 24 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfa1ec2e83d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x11d88a)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x5d03a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x10aa13) (leaf 0xea5cd252)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15226444885) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd65a5348)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d638c35863)) (.fork (leaf 0x1422744c821) (leaf 0x15587a))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xfedf625e)) (leaf 0x1ba36c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x2022043e871) (leaf 0x12163b272))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xcbd90240)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1322540c815)) (.fork (leaf 0x1762744d88b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xf55e3258)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x11718d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdf5b724c)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x11a804)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x10ae0e41a)) (leaf 0x1fe3846f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 62 [61, 46, 30] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 4 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 7 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 19 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(prev h 25 7 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bd4548898115253e4e7c78f9315413e3e7c78f8515153e3e7c78dfd14f53e3e7c58f8f14d53e567c38f949f173e1c7c58a589f0f3e1c7ac8a449f0f3e1c7c88f83145e28c45138a29143228144ff896514013e567ca8f8b1f1e3e4c7c28dfd15e637e45698af115ba2b6c52c8a6b14f62a2c5508abb15362a745488a93151229e45348a57149e29440818593127137e67c98f871eb23e2c7c78dfd1f0a3e246fc8f8d153e28bc55c8a4515aa296455a8a6b153629ec5454f939f263e145464f939f2637f453e4f939f1e3e4c5364f8f9f163e3c52e4f8b9f163d645234f8b9f0e3e2c51a4f879f223e1c50d4f9194263d5c50a4f8d95863e345604f959f2a3e146fe8f931f1e3d647c58ad715b22b045618f89157237e454f8a8d14fa29b452e8a4714663e36513896f145137e65618ac1152225fc5494f8995862b04553898515513e567ca8f8f1f263e146fe8f591f0e2af455f8aa715523e245238a5d14da29f45468a9f15422a445498a8b14f629ac52c8a451bf2286c5178a27145203142af89369bf3284c6fc8a149f133e2c7c38a33146a28a450d8e8914293e567ca8f851bfa3e4c7c78f591f163e1c7c18aa3154a2a445468a7d14da296c52e8a4f148e28cc51a8a27143a00644ff8a049f1f3d647c78a489eb328f47ac8a3e9f2b3e147ca8a8e9f0b2a047b18a829f2b37f47ca8a7e9bfb29c47ad8a729f2b3e4c7ca8a6e9f273e4c7c78a5f14c2293c5248a3d1bfa28fa7cacf951f26298a7cacf951f0a29327cacf951f1228ea7cacf951f1a28927cacf951f2228427cacdeb1bd227f27c9cf851f1e292a7c2cf891f0a28e27c4cf8d1f12288a7c6cf911f1a283a7c8cde91bce27ea7c7cf851f1628da7c2cf891f0a28827c4cf8d1f1228327c6cde71bca27e27c5cf851f0e287a7c2cf891f0a282a7c4cde51bc627da7c3cf851f0628227c2cde31bc227d27c1cde11bbe27ca7bfcf7f1b4d3e066d28f7f9296368a7b9cf73190d3df67b98c849ef73dcc6414f799ee632027bbcf7318fd3dd663e8f73928631ea7b8c009137e002a7b7c009137a002a7b6c0091376002a7b5c0051372001a7b4c005136e001a7b3c005136a001a7b2c0091326002a7b1c00512f6001a7b0c00112f2000a7afc00112ee000a7aec00112ea000a7adc00112e6000a7acc00112e2000a7abc00112da000a7aac94d128a256a7a9c94b128625627a8c945129a255a7a7c943129625527a6c86700153d2e432800a9e93218c0054f4790c2002a7a2c85f00153d0e42e800a9e83216c0054f3f90b2002a79ec85700153cee42a800a9e7320fc0054f37907a002a79ac83b00153cce41c800a9e6320dc0054f2f906a002a796c83300153cae418800a9e5320bc0054f27905a002a792c00b10560022791c00b10520022790c00b104e002278fc00b104a002278ec00b1046002278dc7cd000d3c663e580069e2f1f240034f158f8e001a789c7c5000d3c463e180069e1f1f040034f0d8f7e001a785c7bd000d3c263cb80069e0f1e540034f058f26001a781c791000d3c063c780069dff1e340034efd8f16001a77dc789000d3be63c380069def1e140034ef58f06001a779c781000d3bc63bf80069ddf1df40034eed8ef6001a775c0070ef20012774c0070eee0012773c0070eea0012772c0070ee60012771c0070ee20012770c75700053b7e3aa80029dbb1d4c0014edb8ea2000a76cc74f00053b5e3a680029dab192c0014ed38c92000a768c64700053b3e32280029d9b175c0054ecb8baa002a764c5d300153b1e2e8800a9d8b173c0054ec38b66000a760c5b100053afe2d780029d7b16b40014ebb8a36001a75cc519000d3ade28b80069d6b14540034eb38a26001a758c511000d3abe28780069d5b14340034eab8a16001a754c509000d3a9e28280029d4b140c0014ea38a02000a750c4e100053a7e26f80029d3b13740014e9b89b6000a74cc4d900053a5e25a80029d2b12cc0014e938962000a748c4af00053a3e25680029d1b12ac0014e8b8952000a744c4a700053a1e1cc80089d0b0e5c0044e83872a0022740c393001139fe1ba80089cfb0dcc0044e7b86e2002273cc36f001139de1b680089ceb0dac0044e7386ce0022738c365001139be1b180089cdb0d840044e6b86be0022734c00906ba002a733c00906b6002a732c00906b2002a731c00906ae002a730c00906aa002a72fc00906a6002a72ec3190009396e18b80049cb30c540024e578626001272ac3110009394e17b80049ca30bd40024e4f85e60012726c2f10009392e17680049c930bac0024e4785d20012722c2e70009390e00282e5000d390600282e3000d38fe00282e1000d38f600282df000d38ee16380009c730b140004e378586000271ac1c3000138ce0a980089c6305440044e2f829e0022716c14d001138ae0a580089c5305240044e27828e0022712c0930009388e04880049c43023c0024e1f811a001270ec08b0009386e04480009c33021c0004e17800202140014e158002020c0014e13800202040014e11800201fc0014e0f800201f40014e0d800201ec0014e0b800201e40014e09800201dc0014e0780be0002702c05d0001380e02d80009c0301640004dff80ae00026fec055000137ee01a80009bf300cc0004df7806200026fac02f000137ce01680009be300ac0004def8052) (ReplayFast.packedGroup 6 0x1aec489512184460c9c223511f82b2447603590daa2372524166911984c60ae288bc7a50f323d4288ac9390b4a272c2d15113823224e2888c3af0369443e04f80971e9d443649e86610d8a1a3a885c29b128d442649c85a513a216a2883c889110a3d52882c815102e1f6c3f98f50a207225444b8f54a20324fc49c857f0b463a6c35250ff8aea15fc4a950fd927242847a8857b0b49410e2f39042a1f7139c2778952a1f31dac3b683eaa1ef20544f4881ca1eb24d427a86ed093943ce2378217083a43c622789b3089942be49690aea1df222c4438f54a1db0c6c20d846d216243ae4ce844ca1d30b3c1f550e7927a24fc33090450c561aaa872c1cb075611f41f550e3846a08a48518661127d438685383f2a1b3436483e90812116251a822c93d208a1a3a86fc29505320faa86ec53b0bc219da86dc22103960eac0da50d98f76435e1878946a1ab246c7d950d3804224d2868c9470dda130c427875f0e1d433e49c87df0b86167a862d0c51a4d430e8618d74a19b431469450cba18a34aa864d0c31aed431e49c87d30b06168a862cd231ed23492861cd711ede35ca860d0a11ea2199433b50658c56419285fc22d127a08b41148235127e198434650bd927a1ac4330858321423bf477d868ca0e741cc69d50bba0e634f285cd0731a7d42de6a583391a9942d66c883c71b2542ce49c859f0b463bdc7558f50a1630c6c236841b08a142be4a0891b129e072c114825ca15b3ecc4a750ab9eda0da2854c3ab088d429e1de83b71ea5429635b86e4a1471aa449f50a18a4e14fc7a8509f8fd20cc44a4509d9ece0fec177506f929e118483783bd1ea5426e2c280f5127d423e4278853211e251a84cc9410b761b7a84bcf69080a0cdc17c509588fa424e45988b9088d42464a085c3125a1b7a847c2cf211b0a844a3508b8b8624b43ef90898ebe2052843c5890b1a3d42842c947053e26bc1515083853e251a840c30505fa3d3a83fc6b10dc941f618082fb1e9d41ee4a0891d20f31aec3725077916622e422450758be605ac49e50739a6e3dac69c50718b921b7a80cc637203141be2308e8108c941b63ef87e307520ae2835c7f71ea141a63eb87e51ea1419e488894ea0cb188c7aa4fbb8cc224fc1148fbaa0c73e9c299852d20c3046482fc06b126941764a7890d1e2a244a82dce7f1ea541663d5879f1ea1415e02184c51269415627185a8a0a704f42df8938a0a33c0c827cea91ea1413649e868f0d121994825cf031ea141263f68f50a08f3d4433285470d19411680990438be23d52820c843108e3d5281fc22704763f0281ec3ab03920faa81dc6250c5e3d5281cc7ed0fa6206a81bc8cd118e24f4203894ea06b0ccc197881520671d7c4a45031870e0e24817c4cb0c3140b619887e1088d40ae1938325127240a627d8948a04f05840da5025813a0462811c41f11de253a810c1bd203f05f40c28f52a03b24dc2a385230ad9406e233894ea03318f40c08f551ede3d4a80bc5330acd4056232894ea02724f42f386630d1d3f0e4a08fc30dbd404636f8940a01f0a944a3500d917224ea805cddd1bd940266ed8dec9ec33d8468150079ec23402802cf6119fd400e7b08cfc9ebf3d7c5e250019ebe2f0a7ffcf5f17813ff67af8bbe9ff73d7c5de4ff99ebe2eea7cacf9516a93e6e7cd8b409fef3e6c59f4ff59f362cf27f9cf9b16753fc67cd8b389f2f3e5c58d4fef9f2e2c627f6cf97162d3fae7cb8b149fd33e5c5894f939f262c227f3cf93160d3e3e7c78aea9fcb3e3c5744f8b9f162aca7f1cf8b15613ea67d48a969fc33ea454a4f859f0a2a1a7efcf85150937f66fe8a769fbb37f453a4f879f0e299a7d1cfa314a93f6e7d18a529eb33d645214fd99eb229027c8cf9114313f5e7c88a169f073e0c5034fd59f0628127e9cddf13e13f464a688ce9f9f25143854fcd929610aa7e5c94305653f2677987d11ea13f1e40a88171de6279c7a84fc5926a00744ae801e9f87172c09b89369f831b944a04fbf897e13347dec02712693eee49f841d02fa07741084fb9870a3ede16a83ab03960faa7dacf5308420e6c2274fb3918a23927d8c945126a252413986f89f5f17ac2fc8f549f5b098c14d4fab838e06d26fcc3bb07823d4a7b0ccf91ec233ea7afcbb71ebe2ee27c9cf8f15de3e4c6fc4fa5817602f449e8f4f0aae3d9c7a84f8f9f163e3c7d24f939f1e3e4c55d4f8b9f523e2c54c4f8f9f163e3c54e4fa995222a4c7d3cfa7127214c429e8937014a24d27d3c0a9014224d429b89369f4b2adc5678ad11f122ac27c5cf8b1f0a2a227c5cf8b1bfa29e27c5cf871f1629a27c3cfa31f0e295a7d1ca4f14a23e7603a893909ee01c449a4f959f363e545a14f9b966a3d9459b4f959f2a3e4c7c78b31163e2c847d08f9b15a62ae455d8aa715522a6c5488a930186157449b4f9b9f2e3e547c38f8b1bfa3e3c7c28b311f422ccc58d8f9f160e2bb47cd8a5714d23e7453c8a8915393e865908b1f158226245614f9f96422c7c57a899115ed3e767c38f8b1bfa3e145908b1f15da2bbc56d8add159e2adc7cd8a5714d229e45448a9915222a4c07e858f12713e6e56e8adb16422c7c5278a5101fe164449c4f959f2e3e5458e4f97961e3d745884f959f2a3e3c7c98b0b161a2bd457b8f9715362aec6fc8aed1f332b6c4c68adc9bf337e45694f9795ee)) (q (ReplayFast.packedGroup 6 0x44f689e9023127d4aa642488451ea94a9e05680b91e9d3eb616780411f594a96446888f12a54a8e44d889912a548b6799922ca473410c30f4eed8b3e451c7768f1124714a8631588710c853e467c88a2ca41348245e5529fa4122f3294ed209179d4a6e60d8c1ea533306c61052979836307294acc43188d4a4e6218c48a523310c6225207a40e315a947d20718b14a369038c54a40b481468e5203a4063512900d2011ad947fe8ff8d7ca3fb47f46c251c7a38e36aa8fcd1f91b6547ee8fd8dc2a51748245e85289a4122f4a943cc1b18454a1660d8c24a507306c61352819886312a93fcc43189949f66218c4ea4f7481c62d5279a40e317293bd2051a3d49d69028d20a4e7480c6a35271a4063522937d2011add49b68ff8d7ea4d747f46c35269a4122f52933d20718bd49968fd8dc49f373e6c5a95263a38e36b2930d1f91b693e567ca8b6ca4bf18c43138f54a4bb0b441a8525b883a0eac235844ea4b312342438952a4af01cc1da81b4a4ab45ac107525392720c8c076811ea4a317842ee893500d6409a927c5e112693bee4a78ef91df62442926c1330f6224da925d179126949262f285e120be436a923c84b248b196c30c5243916624ea920c4c70972254a91fc8c5129d48f67ce80730b3d48ee7998ec91ea948e675c8f50a46f206491ac59f0b463c5c85052339096214c1f55231844e08ac4a7893d118a2442917c6190c42210c916cec51ea948ae4708618a45324ec33285230ced489e2f085dd0bca24d403581b6a44b06e40da815f2031488e49d867721ba17748138934a443198c33b521f9e8e3d5290ec94f083a24fa90dd03708b2245290cceaf2145485e7588eb5214548563308676a42715ec2c18f50a423178c2ed9106a41f128449a511b9f3a13cc27d911b1269483611786c91279482e459893a9fcf0aa415689509f2704f42e389389fab106c2324f838cee24ea7d0c935003a257c0114f97926e16f42b3915b0a5e46727acc7690eca43927d1c0f11e9d3e7e821868e9f1b3e345654f959f2a3e6e7cd8f9f1f163ea47c28dfd1f0e3e8c7ac8f91145a28a45138f97099a24da7cbcf9f1f163ea47c28dfd1f0e3e8c7ac8f91145a289c7cb8b2d163e3f8c0648aa69f3f3e7c7c78f97165a3e845654f9f9f2e2cbc7f78b2d1f3e2c0a7c6cf8d1f123f8c5664f8d9f1a3e445168f591f463e1c6fe8f851f523e245564f919f223e0c7e989ef13da3f544ff896114013e5e7cb8f931fca2b7456d8fe715ea263457b5209978e46545e45207a40e24fc904894118a608ac6285207a40e253c62986c718a14826629916318a1481e629915d18a1481668c8f671a35480e90189391a820ccc6a152039a86427c6a052019ad23db46b551ff9af646c46bc51fd9b023dc46c151fba3f624fc6e090231b7d47ee6e0913d1b7d47e66d790371b6147de4279184a3eb23947828712a3e714847a8501ba14e406a8e0c0732381478680691e0a3e3130c2f08618a3df32243778c8aa3db327464f87070dfe254a8f5c0b1016625428f4c5dd0c3141664a38f5120b223947828710a153086c85450318bba40c28f3c68d1279479649f85890cd6428a8f1c4c31269478647b8446a3bf09744a051dd92723e7427c911323b7027449a51c9927e1ac48e451d9a31e473a8ebcf6b1ea147567838f50a3a7199c0ec893ca3a3055c0af90a6a39f0eac8bc51cd8cee24ea8cfc9390432467c08e51cb9b9e374a8e4c6612145471e8068da8a38b084449f51c38ad624da8e0c3b5037146fe1408950a37b0ec47a95183909e460a8ddc1cb23730eac0de51aba356253a8dbc3ef1cea0faa8dacb570be62d628d9c5ef12a545e68bc81bca33f01cc8cf51b1871a21444a351af893a24d28d6c229044e08ac4a7893d235723148d251a9853a258c80751a79eb23e8a8d2c913129d468e64486f71915468664e8c9f04f20a144a8519f92923e7403587470dda24d270fc939127e45ac08f820d0426108c70f8f4ea32346448c5519d8a8e153c7a8519b836e266c0df51999f3a01cc8c55197922a253a8cac1cd0cba2502899c221044a44cc4a0519383a20eac0dc5191929227343a5518f8c7a061c49f518d929e243c4ed8914a3171d144a45189921e253a8adc569126d458e8b1915aa30f16ec49c51858bbe460e2618618a3030fbc1f58e811cea3d4a8bfc93122fb1dac40a517b92920af44b582bea2f325a40dc517790a6212c1f95175916624ea8b9c06b02ae06d28b8c1e9126d45be3fc8818a2db132c4278618a0630e148188946a2d7039c0768f4ea2d305940b18f52a2cf076433b51658e3a1c9c4a9516384761ae449f516192923c2c789874aa2bf1f443f78818a2bb08d411f894122b71af449e515980e604628abc6fd0e0243fa8aac7a10f5a3d4284dc0f321363d3a8a9c8191df220528a8c6b70dc5453e49c811b12fa04728a6c93900da046a8a5c2b9129145260b98f52a28f16a449c5145926e132c3dc8566a287132c3dc8570a2833e74035806f219e252289fc09901463d3a89ed13b0852253a89dc8ef084a24fa89cc2bb129144de0918938a26b15bc49b4e23926a38747118fbd1f7e010c49b51338b8624e2898c6610cce44be107893e9f5705647d5512d82b206d2895c94904de0ae2894c333064e0cbc40a91278eca2522892c4bf0c31448e4a7891d118a) (ReplayFast.packedGroup 6 0x3e448ff526d9f2249b27f9cf911fe547f67c891fca38f3e448e351a79f22469a931cf9124c53e367c88f8ca6d71b4446953698da21bea9b3c8030a854d96450870ca6c7228430053619142135a9afc24105694d7612082dca6b709041c85359867e03e29abc3d103214d56217842ca6a710bc0c7535191e2227a7c7c8f10d993e2e7c58f8ea69f3e2c5724fe39fc64d3a8d3d1a715c1498e9318ae09f0f3e1c570534f9f0e2b9a7c6cf871f1949969328dca9fb73f6c6e54f7f9b323dfa9a6cd971efd37f66cc8dfca673365c6fe526fa4de363a7efcfdf1b1d49d693a9338a69749d46aa4f859f0a35527b0cce31ec13f866718fe0a69333847f05347996a332a9a2ccb319954d0e65a8ccc9ee73dcc64d527d9ee63262944d28919314a0e941927ca18b431493e528fa5064a3a9a0d0c5251d4cfe5f38bfca4d72f9c5ff4f5f973a3d7a901cb9d24053e567ca8b849fdf3e545c14fe59fca3fba7c7cf8f24d5469e8d38ac69f0f3e1c56352639f0e498a99ecdcd1ba53f5e4ff8fd6a67728047eb526193fe49827ecca0124c148069008d8ca4ef49dc7ec5339a4ee355a7e9d2771aa148169028d4e9fb348146a94f879f0e2ab27c5cf871f15469e7c391a6a4cb36f49324fdb9b7649928fdcdb923f53dfe6d08f7e9bfb367c7bf4f819b3a3e02937cd6324dd3f7e6b0926ea4eb344493a4f859a1e49d27b0ccf71ec13f8667a8f60a00f33cc8034fa999e2401a802ccef20093fe66769004a00733ac801529f99d2400a94ed29d19794a2e9458ca4a53b4a2c6504fdd9fba3242945cfdd19193dce63c8f72a51331dc7b94f7d98ea3df2934cc731ef93dee6388f7aa52331bc7bd4f7998da3de27bbcc6b1ef1481e9038f769eeb319c7bb4fdd9fba3dd2903cfdd18d149f6620927ca51f30fc93e527f987a49fa93dcc3b24fd4a0661c9280a4f330dc9405293986a4a4a94acc332525499e9339294a51b30bc94a4fdd9fba4a32933cfdd18614a0e60c9282a18b305c9415285982a4a12866cc1325094a1e6089286a197303c9435299981a4a6294dcc0b253141ce839929aa52f301c94d4fdd9fba4a5a839cc091fbb3f745f550bb97de3f767ee8bdaa1733f745ef4f5f97663d7a901cbb51ebd40065d89000a4e72ebc8004fff975a3ffa938cbab1ffd3ff65d48ffc9ff72e9c7fe50c3a1863fea904cba31ff53f767ee9208a1872e947eecfdd171543265c78fdd9fba2dc28ffcb751fbb3f745ad526d96be3f767ee8b489fe73f745a64ff796563fda7facb291fe947f68fe8ff29fe32c947f94fdd9fba3fc28fecfdd164d3fbe5828feea4d72c0c7f74fed96023fb27f5caff1fd9471e8e38fea9fd32bec7f54fdd9fba3fa28e3cafd1fbb3f7456f4f8d9fba2b8a7c5cf8b1f193f8e7f18f8c9fbb3f74562526395923f767ee8aaaa34f3f745574f919f22469a804cdd7201147e66ec90089faf27b47eb526193de3f5a7bfcf7f24c13e067c091f89eff3dfc9314f819f02471a937d26f24d5480690091fca4df49bc9365201a40247fa937d26f2191480690090c2a4df359c93752019aca480293ad27524e149de93b9272a40b48149015275a4ea42e293bd277217548169029072a4eb49d469a5277a4ee34ca902d2051a6149d693a90caa4ef49dc8665205a40a431293acd1724e949de68a9276a40b344c9024f7598ca3dd293ed27d24cd49fe93f9278a5034a0493d5293a5264a3a94ad295240d4a369468c2d25214a5e60292969ebf3d7c9345001a0024a227ffcfff25153ff67fe929c9ff73fec94f5209a4122e847fc4ff196463fc27f4caf91fd13e1e7c38fa89fbb3f747f04f879f0e3e127eecfdd1fbd3e1e7c38dfc9fbb3f745328fdb14563f627ebcfd71fa6280a99bc30b0f66251a805cdd5201637446e78dcd201237644e38dd6a46f48dc49c50c1a18224ea882d03922093eee1108fbaa06b0c9c81a51dd89f64772924c5dd249148c61149230a2a345444a050dda1ba24ea99ad07f128141c68388940a15f24bc85753339f3a13f2998cfa70a81486e8d8838e9f6f12047db4fb988f23ee289dd13b24354cbe3728940a65b3d8c04a532b9eae00da994c213127d4c9e106893ea64b082449f532383ca24f2990c461129d4c7e356893ea63b1b8c4a0531b8dce250298cc6e112814c5e351893ea62b1a9449f53138d4e24fa988c29d128d4c3e486894ea61b242c4a7530b8b4a24e2984c02312694c1e00f8934a60b1a2449e53038d5624fa980c69112794bfe347893ca5fb1a2c49e52fb8b4224e297cc74912914bde7b587cea5eb1d0c4a452f39ee221a2978cf650bb14bbe7b1851c9f4b02bc7d252ed8e26251a7aecf5d024d4bae7b482f8a5d3118c4a752e7841624fa972c469129d4b8e3a38948a5c31d2c4a452df8e2e251a96ec49f12693f4681b8fd0a5b7168c49c52d98b3e24e296bc5a712714b562528934a5a7128c49a52d1823a24e2967c0df126d4b362b38936a597047c49c52c9824224e2963c2bd12913d9e7b382eea58b046c49c52c38ada24da960c02512694afe00e89349eb73d6c28352bd8e2a251a95dc711128d4ae63878946a45b3d1c91650198316406295bc1cb074e06d295ac93f1d8a3b1c35552b3837206d40c2817d1cde3d4a958c941125a4ab2957c939065e453a956c9410b861b8a955c47b05a20faa811c7411291))) (q (q (ReplayFast.packedGroup 6 0x342c66d8ff8a98b22cc49d54c395ba161456d54c197c22fc2a5fcb5928fe2d5aa5ecb8920322e1aa5dcd4b1a9a52e619e833b1e9d52de55380bb155152d65f8929aa96733444d88ccea9631ff42da8818a95f412440c54ada4c212447eb54ab99121bc46455083a62226a48415117a092445c40f54a999a2333c15882ab12a1529e8c48f2f20cd52965ac8faf16ad528e7ae8950a943327c13f8c9ca91b52348b592d0a93f48e4821949d939e1882a4dd2b51ea9526694a8d0b1eee3fe46498cdb194e32fa7d2c5531f49525e93084931fad39d673a94959d0a3d4aa49d113131a0492a48c62113b21872a47c06301d644daa46c32106563d3aa45c229129d38e62f185db1ea9391e0578f4e9bef02d46fb8f4f1c8e4212a20c0492881512e4a382c907e2512c71c8e73201d493e82b8041249e1862a41c7af2905522678987ef19a2352c9c85487954e154c554547d97e251f284dc587213552168408946a8c325243af9460a907213c86a5481a1a22522a3fcfaf1ee24522a3ed29b252a3dda9c7cf79198a337c7d48f751982336c9c7525fa4be4c9a84dd09b0afa51ee7b48f50a8f30e2c874547780ca01a44a854759a961ffc6a65473817a3d3aa38c84311c951be8249066a8db410c46492fea8d7213c4a3520da41a253aa31c5fd28c551a60b7932aa8cf1bc495c536b8d9e4dac7e8545f929e15eca2f9212a8cb517c7a8534b995a330c66f8fa91a1a4d2c7ef8d5d1fa6342c7fc8cd919b633446678cbf055e329c7a78c9f050e3272825cf172095518e2fd8f54a8c31bb481154558a4e14fca2a90a0a8bf41244619066a8bb1d7c3d78814a8b7501c3cd8f509fcf2524963914b04be3f9aa2cc79b0f4e484aa2bcf5128ab1e6ca004fe7816602c47f392a6a8a714ec49a545192723d449098525228d513e114893ea89b1ebc8be544b877e0ee47a954498f362394780881aa88f3ae4985544589ea4b5aa21c5870afa3d42a20c03d12a150aea158940a0c314a4830543f82fa4712a1ec3af129150be2b9942ea8774c1475a92fea8730de48df9310a86f15dc2c08952a86b12dc4a954339912099464554319712061c5c3542f8af2254aa16c98723bd50ae0e5847523bd50a6131806f257d509e42793a6a8473abca1154259e2e3d428d9c5ed2365508e75491e6a84346c487c9232a83f17b42f790fea83b24e48b592caa0c7418ca0dc52d127150668538df92245505e31e86371ea950562f2893aa8270b441699104a82312fc26589352816251aa07c25f1ecd50363da9128a35346a44a3540b92920b3c9e5540986f20b3c1f85407a0924f029c9c32706660cbc4a487b5206a44a440a89470ed24e4aa02c75d1029500e7ce810d20be24e484f92d8a803412440d508da11a393488553ff929e457499053fd9e063f1a9fdd15d129d4fe64a382cf22154fde1c58946a7eb096480853f39272484c8a353f19272484c88453ef88f60e2c16a903ca7db1d949bb505f8a5a14cc82f8938a7d72f5c8e98bd8a7d30eac9f3c47b05aa46da9f2cd931bf236429f1ccd1199e4f1438f8952a43b1ad4360921ca7c32d640b38b56a7bf24fc0be81d526514f7649a8f9d00e646bc37b8948a7b70ff413390aaa7430ff49d051bf84ee46fa725c9472622442c13d8e4aa0931fcc82453d9927a035c99193d7a5864f5606080bf1e9d452683a9148a7a7253c7a983cd27a33d9488153cf9cf63d4a9e6c84f274e48ca9e5c94900de44629e4c84311ca3cdc30f53c795ba03bc56d53c599a21cac66753c3993e0a0c64e53c19036278c40b5119a23225229dfce2722914ef62b88eb3241d412e758904aa41f24d490789cd25a94eee46291e6a7073e749c153b9928e130437692b8a3e714d48f953b7a71a3f029dac9471082239479a92baa76713949d8c6f725b94ebe1bb837d1ea54eb64358f54a757364c8818d90a6ab0f3c9aa8fcca7533e74039806b235e1bb44a453a785aa251a9d2cd93112236429d1c27121554e861338f66a73f09ac885539d84d642aa710c45508ba4c8a712ce251c424c8a9cdcf5712a14dfe49f913d271a4dfa9ccc93f20324c0a9cbc5451ea14e566688725199d4e466588cad26924e429c9c38b07d54e466638cc319ba33647d4938f9ff23434685934b1fa635747ef538d8d621aec90e538b89ca254a9c4c41908424e1e4a793858d6e24fa725ce4b1e9d4e0e32081b4a7031afc359921ca6ff1984981537d9cfa3d4a9bdc41d129e441c8d253798136029c7a74f3fa5f23cfc8115377902e3c047e350f9a1f24dd616c8946a6e724dc265915aa6e313c44a9529da53a335a9b7ccbb19ad4db665d8cd29eeb323c6514fdd9fba32a27bccc8f19514a369468f78a4cf499c7ba5297a51a3dd294ccbed253142ee85d92969f0f2fb494b50c3a1862f72904d20917b947fe8ff8b8ca38f2dcc5c651fda3fe2e4a936cb73172542e65a58b5c9fe32d2c5b14f8d9f1a3fc27f4cfe91fe14a7694e928ba5163f767ee9207a40e499e9339073a0e642ee85d90b92187430c864d0c923ff47fc7f9cff324d948de8a992369fe73fcc8fe8f8d9f1a471a7c8cf911f0d3f8e7c88fe29f173e447c5534f9f224d3a94ecf9125394a2e7c8928a9fbb3e447ee52079f22481a933cf9124cd41ce7c89072a1773e4485d50b99f2242e2861cf91218543267c890c8a3ff) (ReplayFast.packedGroup 6 0x4d6c49a554ba772552c71b892d1282246c4a78923044211d41d581cb26e64834114893f215e24d449d8661201a235445a953b25fe3c348214e2599a21ca46674f0da606439c8ec50afa6e624b44a081cb1236253c23a892912460eac11089e5201a54429b9c92d1282072c48d894f08ea24a449183ab2a1e251c8bb954b2772505411089e523be04ec7c98133228a24dc9b984cb0c3a403477b867b0cfe111ca9d925b215e428a71bd415075624b44a082211236253c23a81cb13ca24a411691df03d224ec7c98937202e24d40af8157214e543c8bb894709964dcc342861caa974ee4a0a892d1282246c4a789230442552c1d5847503962794494893d045a477c0f4893b02763e4c49b9017126a01ac0af8157214e0fcca8783ef22ee251c3b684cb228a4aec8ad92b90c3a3e9c29685390a463c1c7a88f6b1cee38dc3f7881d06663f247868f1108964b144a4841d0832115c13993bf1c4a44e47028fcb01ee4d7c07d4e77929e4c849748e772a9b10647a9535d9e264be270cc92d1282246c4a782212a960f141e1893500d60eac0e581c108ea11748ef81391c3204ec20e89e5125210ec197894926ba55347de535d92920f0c1e283b7075638cc6ff90a7031a4e74736819321ca3d649ae82da9c334c1c7e28dff12a155367df8963128e213c3af954ca773246c4a7892d1282248c11084750756072c49489e512764ee449a8e19202e04cca15900d2a21386649a892d1282246c4a789230442279423a83ab039624a47c9942b201a54429adc92d1282248c49d83ab0442246c4a7847503962794494935b126e405c8298e1928554d6e496894112460eac110891b129e11d40e589e5125204cca158e19a01a54429dcd00d2771395e7818ec11ea21fac4a953b992460eac49689410442072c49d93b91236253c23a89e5089e11748ef8f930266405c72b539d86fe4e7280bc937097e405a72bc8dd116a22dc49689410396248c110891b129e11d49dc83ab089e11748ef8133126e111c0858f9300d6496ca9289492a7644840e0924913ca395c33992cd228a54244a34e57926e0cb41998e5703960eac110806b036a07044cc9303262a38649ad89471f32132c40e904b22b54d6e49e8937075608840e581c12a1218748ad904b27aa20747ac837f214e51fc7188e209c3324dc85789472a12187433f915aaa13011c7df92bf1c6609ac85350af86663e649b9904b10394ee649183ab125a2504110891b129e11d40e589e512524ee449b8133215e50ac49f81e9241a24ec49e86612a1224d403581b50382266470bd00d2a764c0aa84d00d2a214ee649689410396246c4a784751252248c1d5950f22ee08844f293b9126a54244a4900d2a494ee649689411236253c23a8923075608849dc900d2a494ee6496894103960eac110806b036a07044cc891b129e11d4494950f13ca251c1f7876d22ee132c95d92b907e625249dc86eb0dde385c857942b127e105c4d08231127a38647d3893b0cc249247c14e19928e132c98392bf1f8a38cc6ff8e1901b6013c029805126b64d4c0c68e611cca486a70bc949129e04ec09c8f9302664b348ad8fa71d523c1c98392bf1f8a3d447e48e331bfe013c40e805300a21fbc9ae935305b6385c12292e91d0e10740c6554d8dde4ae2aa5c12b046650aaaa4c15502b63d4a7f2d29f20064db6a59936c9f330cbc8194f9588fa0ea48f0541b8446506c49d540ba096206aa1ed43d28153fbe7cd8fef16de3e545ab899516b13e2ea558f8b15ee2bd47cc8fe4a9673394a598ce6aa8f34b43db8d2eaa8b362c1d68d889f373e6caa1cb45282a2d1aa55ca292956251c2688a26a95728a4a558937009a289aa55ca29099a289a7cacb691f293f969a78fe4a86750cca558946aa83132c96654bda86252f449f553f91862392a9ecaa727aa2aa2a9dd13d089d54d643c887b2a6954e64a4832f2a570b3ca95553790de21c4a9ad525129154aea958948aa6732241368c8aaa633a0c7a9552f928e133425f93f904c624d292ad255127d54b6853894eaa5701b488c55298ffe4baaa93c2d505b22052a92c32f088d548e906845d2355548635886e8a037406c4a7551f891e3f5aa8ec263257d3ebe7d7861eaa37172440a5519888e17248945393888e17249c955178b925432a4ad1b7292a0fbaa8ac3852a270b541f55511888e113c197845d12924344a87c3ef135e0fcaa86d0f907d5542e56e858915b53ade75b8ebb214554264a3875f2771541e4a7943b28dd54168ce91c2a9cb4b34a72915aaa073d9485354ffa9fe24faa80c073038153fe8329302a9fb0cbc4a454fb91ca241440d54f980c6060c0dc54f7859e48ca906d15d241953d626192b8a9e709944a354f186460cb495354eda36253b28acc32f22b153be4749066a9db48cc9e690f9a1f22052a75c8c911c953a63ad87f9103d539e1d08185037153967548ef72801413678a88fb11fe4132a71c39d1ea5538640c89e11035537e8db92b2a93b527430f54dda5b23aac96d4efd9dde3bf490954db8cc24112a1fc93f03aa50fa807d1bf201d536646d92fea9af46fc8d454d5859e0ebc1f550c19dde4302874c38521d1534e99c94d19b264f446c854cf9a0e1db468253d1a7a237e2a27c18523894436886944ea99b327c4d58c9ca99732241398c8aa993176c8e654c7997e)) (q (ReplayFast.packedGroup 6 0x24ec0d481b108d6088411295e52bc224d40af815723a20fcc73b915d2561533e6558ca7198632fc66f94cea0d71fbc83555e58442250449895e38cb64042af0c53b09ea4b62aefc159126947bea6591ef129157762dd852d25b1576e90993f125b61f5c85055d9909e251ca1382cf05b22524aebc5c30fbe2052aeacce70e763392ae9c9390b7a4b62ae8c9410b92573e4a086b1263957369028d5eab971adc4a755c99282172480855c78b924b32ae2c937099655a2ae1c9412b831aec98e506da0da1f7c4a4504f80de06eaadfd5bf07d556b6ad6904f260156fe4e183f0a5934b2449c55bd996e53347ba54cf99b6401cadb94cea5db4bb44ef92baab770e0485554cfaaf2533c6859584a4333aac90c4fa381d23e8aadcd0072b0a342cadbcff9200a52cc66a55b584d63d4a964d2c91316444aad9c9990c854eee9dd893cab633e7496a55af96ee2de45b793e1217156b697f8f09260156ae0f88936ab4724e42e195a2ab531ed449b55a79272444c89b832d22d53dc67b88f52ab4b24dc3d885c927f9568e3f092d8a4eb4d2466e8fa91a1a33647fc8d0b24ea335494f8d0924ee49bc6ae8d5f1ab242dc90255a19f02567e6ad959da4023652acdcaa7015e2aa2acccff52ab9531e65394c72b09565e1398934ab2b2e243168b86ab0b343493a8fd32b09562eac58c9ea1d343a44a355938a5e3d42ac8c03b001a4c22ac7d4b71f21563630d89d70c39562e3828c9cab1319a47c154338f361e9c7a854cba99650cc49a5587a4ea49dcac2cd5d1fbd518e5ac946316ad560e824894ea7fb4b349fe915a9d534b34754915aa7d72f5c5ec93eb0cda24fa90fc93d2602276c97e54a7a94e487c8c455618ebe5582ac0c3b5088d55fe6ae8dfd1ab64802abec5ed0bde4594821557b843e4942abccd9b216a4ce2abbcc9f0e063272abac7d52ae71c8497b5571927a1984980556f9db24c32ab6d14916ad559eab388b3127555ae0ab817d038155a649b852d0b7a4b32ab3c47d1f32088c80683ab088d4f4e8e1867323cd4d569aa93d2aac724dc2e49562a3af15248eb53a980d624d42f093a8aacb410c30e5563849624ec12a8937228a14b48318f99127155861d48948a3af15448eb93d4aabf1ac435b893d0802253a8dec39f23793fde2958938aaa7554c96c4f5f80de24d2aa9d553228d4a2e83492daa7fb3aa49fe8816a0b738bc82d521ba5b6537490d54aba14e4ffa955c3a925554d769ae881ea71f01049675547a2ba08b498e50eba1d61142aa2d5452a8e4e3a9c8d5452a8e4e42a44d5472a8a52229a5d5472a8a4d2a93bd54724ed550eaa194ab2515481eaa194ab240d41ceaa194ab20e54326a55954321913fceaa194ab1fe53fbe7f78f5ea4073fbc9014f91a9563e427f1d4ab1fc5469ea5591a6a4c752ac93151fda956550c8fe4ff1aa863fc27c6d4ab1f193e2e7c58ff6a69f52ac9a7529daa8652ac94e4fddaa8652ac7ee5275aa8e49d2937d54524dd42e6aa190b89fbf55147ef5201aa8a48027c2d5471f093f4eaa38fd2a40b551c90251ffa956550c8ff50bbaa8652ac85d5267a956550c93350c3a956550c861555daa862d3aaadd54316a13e6e7cd8b6aaab3011c30c55578f5e4342aaac5e1248d554e7588f111ea142263ee9088aaa30e6c9c4844eaa9f40dc20688e4a43720548a988190f4e50929a9d15d129e1aec35b893d207e24fa9e7ce81279d4d7e80688f5227a11327e5d0491ea223b48335139927a231480954f5928e1bb4a7a50afa0ae00fc30d53739272484c9854e378ebe20729ecc06d065e444aa7ecf9d09f253f48894fbba36222aca8651af8e461c6c4a951f3926a1fb43f991f325aa46bc2b886f31d664122a84c65b0dd14c5ea9d93169f27253c462930ea31f229c6fc950ea8cf251c2619466a0b73a1482d4f0d9e1a24ea9dcd0a72a1d3c36786892d1282246c4a793b9045a24f4114893f241a248c1d5822108ea072c330900d11aa22d4a9d904521ce4c0c8c781b8a04f17748134f0da01a24b44a0891b129e4ee449183ab044211d40e589e51252111c227953b08ba543c1f782b71292434449a892d1282246c4a7822d127a08a449f920d127622d433088d51e1a41129dcd3b91272248c1d5892d1282088448d894f08ea072c8ef8f93201a111c84f95091f3a4b649dc8939125a25040e582211236253c23a91df130e24dc296893a9c93543c9ce90a6aa134ee449c892d1282072c110891b129e11d48ef8987126e5424296893aaa1327949dc8939125a25040e589230442246c4a7847523be3e4c4c3935b126a40341d5844f0836111c49b8929259a45144a3950f08aa47440e0939d2a12429c911893b1c9238c47178fbb27b14d6e49b852b26b55426a848934a6b712fc9664e199f3a13ec0da53f78ebe4fdc7ac5511877a0dec1f9511fa33a3d4446590beaa9709b43778946a77324ec496894127720eac0e5891b129e11d4494817907e6403449689412772248caa58935223e544409989370756056411081cb00d607044cc891b129e11d4223844f0216386270bd20d045208b449f893d0cc2385aa88c923075624b44a082211236253c23a81cb125250ac0bc83f3201a1174227554b925a250449183ab0442246c4a7847503962794494954b28564034a88554b9f2604cc80b53b99236253c9dc954b23a2) (ReplayFast.packedGroup 6 0x467e7a48f45234955d60fa81eb127a24dc26592291346237cb4c8ef12ace4ff40e59575064e560e49b95a50f62560aabac1f503d624f40f98937099648a48aa92211346237cb4c900d2ace4ff449d90a911765a3443687210756114c20e894f2aea57148cf557581de4124aba4ef1926e24f4914900d0996559c9fe893b213e3bc483191cd22aa19843ea90a9127d560e8ef881f0452560ab4cc1f51276571449c52219276176c91050f5926a178487a5697927e198490990a2ad2b088c09d832720c55a4e99d80151fb15a466a5906b1a9955ee1d7957aad1f163449f4f2d927a24fc33093030c56419487390431e5a1872b46d2a92ac95a2e7ff9689a8622e429b4ccb1198e332465b94cd195554165fa90caa2ab24dc8aa9504aaf7072cabd559f9fa648146ae959ea7fb57d49fe4fb19e2a4c52999c73d26663ec49b484fea49b57d4926915aa9030ed4a9250898f6242229fec13b249a4ff2ae2c9370f625712b00d02b2c11565e3789596a9cb341c9ba8d04ad0f251c3d78f0d039622cc806847d0756111c84f9687126e5714a728939129e559c81a951b2bea50aab43c9470f5e22cc23e83ab109e3c34806953b089e239445b88b503965a1c4a7841d127e261c8ef81e92cfe24f4a758661271a4dfc8e49601282e484c8bc81b9127224d40399480ad0f1ebc42790d503d224f2a72c93709965394afa85c923bd5a1630f8ec723995a0e42590d4ad03196c37455fd89ea57f2830c9391f4e4182a07c3050656503ab3fc1e9119624f2b3ed2d91de2554ab3dc1e703e63ecc49e5679a0ae133c49b5677994e3fe46628cd8aceb08842275673883a085c22750d78f66435a886c22d221958fe49c87df2c7d59c649f893d0cc25844b2b511f845a447c49e5611927a3c84b085657927e4194b2b94fea2330b3c88c5601a27a5802b37d5f5125259b63b28814acd704cc3da8936acd3246ca03523f844e08a491f893caccf3e7427d90daaccb3d1c7a193029c5f416c7175663a7e257e4a1e4e69929e39a420c901aabdb3d2c98f4e2f87e638bcaf656619f7a258c983565fabc224d2b2ec47b2799596e9ae8f50acb30b244a856579e364c7a8dcd1950ca646e2b04d09f064e57729fdc3ab2a1d4fd6afa919527e95926b23964927f557ee95395fb2c1159568ca9318aca708ec8ae893d0d92253a9ebd2a727ad594648293c0ac9f1774a35564d82663f0ab25c297051e4afaa81d1b12082540c1fa5649849257d448e91512c8e24fc364823b12794d4e123919526a63f02b23d5f504924c72ad1cf9d00e601bc49c94532b45571e49b87b52b8d3fde7ce80731fee4b627b9cc031f162d947cd8b7b173649cc5f28bf9219a49ec7f7933f268249a47b98c97269e3facacc8b6116ee2e5c9388be317ea432c93c9291192a32c49a18f911fd242e49368ffb17c22fc494d92951eee324c6568cc91fc23fd2b22c8cb11c9590e9768946ac83194c7e0563f89f64b629bac76d26e958f60399110ac770c1c1868947099624da9b8c4e926e158e609d8350ac6f072c8885635929e419c4f5930c9e7b3cec79e930ca13f427c1998938a57b4af44e792deac6724dc8ce92c2ac6341a496c562f888e58b67ce962caac32054ab0950cac5b427c08b92d8ac57427cb14d02b064e4b62b13ccb9299a32dab12c3a92a49588e0399112ac430eb4479953aac3f0ed4b0ec325088d586e9af89b32a75586682494a6ac2f44dc10281b8a0a71bdc49a55f5abea414c49b5615a26e24e4ad38f4f01d2428ab09c41d235558464649044ac1f253c49e93bb118a412c83353878836108c9c3560d8986491ab05cf4320cd58267a792a7017a4eeab03c93906464b2c72e9076ac0b44f483b54fd89e653f2b01c3a92129580620e94feabff235c30492fea243120489055fd876a2522afdc0af277551ae020946b007e415c30c55f99272427c9b94f7f926e1e8c2a792c2aa9b4c8497484032a99538e85383ed2a1e0de4a714e179c2e24ea7ddcfbb102948069008f7e9bfb48046fe4f9b9f362e02aadcf9b16fd3e2e7c5955a9f4b2a9c55494b71f4a24f2afbc7f10fea254aafac137127217140a18940a0a7172c8298940a3eb1e7c8fa4fcb9f96253a6fbc0ab1bed5236a468938a77311bc9dc54fda9fa24e2776ceed127157ce90a893aabc3578449c55ddabba24e2ac8d59112694f669ec89389f2b0cc47ca552f899654baa9bc8732a6d54d643e9534a49f012c9275159844a45629eec06b27b955d64739574abe3079c4a05383a82a4e0aa4bd49712694ee60e583ab277157be8d8884b1f6d57b673c8f529d271d7c7498946a75b21d49d64e93870a3d6273bce77116e24ea73bc93b282a39dc29391cd0cd6086c49f4e77a26639da88bc75f222d3a367468e93241d57ae64f8709193956f665f8cc12b7a32e2a4ccdb71166371c7ed555da3a20fca7fad34f1fd63fd4aae893d180652dc8658f9124f23fa49488ff12b5e32545c88cab1ff6330c5f08cdf17e23ea494d94992b0957964a0891d22a1536ea6d893ca1eb24d429d84c321e9380670089509cef39dc110892d128139de73b89490fbe57944a3875f0f5e2082af2c221043657944a09387256154562419514abc7578c4a055e989ea16aaaf2c7df127606a40d882252bca578449a95e788d64744a874e77a0d641244a789490fbe)))) (q (q (q (ReplayFast.packedGroup 6 0x5396a7293eb2a6647bc7b955bda3de56f2accd5332b313fd69f5953323de53947fa5275a9ca49d2aa2d1ef29ca5512a44d4e529114d2ea72934aaa874faca9991ef2a85481e9f59533240d41ce9f5953320e54326a9990c89fe754cc7f951fdaa6647f27c6d5331f193fa6a998fe8a4fb47bc93e529da3de4faca99929c9eeb47bc7ba4fdda7d654cc7ee4f79a3de3de27c2d4e51f0947fea9991fea17754cc9f590baa4cf4faca999266a51347bc94450c3aa664fac8615209a7d64822901d20327d64cfa935d3eb240649aab54d3eb17c15a9e8f78c92a4bf53946844f9b9f362e627c5cf8b16cd560e7cd8b9aa3b34fac5f150efa7d62f92794d1ef192945868f78c96a5fb539468556a1a9ca3432838cf8b16c95a8e82f96a320e224a429185390a5a5a6c4a789c52d4257d42e491df03962502b50c7b51252148c9f6884b11c95a6e3b28fa72d365a8484f95f5222541c682f9070a263330c653955b99be556a838c5230a723e9c2969071222657d489896a32486253c4e2900d0756111a898c91f2d414276181909ca0e324a48384fbf82ae07047198fbea0e3427cb519071127a44c44a08ea52d46427c29185390eca5a6c4a79071127a50ac898c5c9271a196c374507183d6250432d9070ad4724a4b51568f95ba4f1cb47537787f20e0c13583b102be42aab51d6a312824ddc09d832720c54ddeb51937720be1ed43b289410a5a14e42918fa7226257d4889909f2d36207c4a7906b08de405481b884b11c944c63b28fa7102a427c3ee9113201a094c2265377a0be5a8c4a089a30eca14b429c852326ee57d4b50913125fa457c8358f510f3a205a97ed01508160eac22951318a4614e4299852d2d4625044d181eb127a4ddcafa96a1049e1d9449a909f065e0404894881922a65a74898856120d63d4480a92e91e2640dc97e85e70be24eb48b08f290be2179c82190ef25e64764ac1925ea13b09a484e53778eca3e9c8ef9113213e5a6c9bb8565103e41ac1ee92e8a6ef1d94b4d881920d60f7497456a3ad464ddcb4a892b0b92578a9bbc92b0a461d942e487b526ee212c47256a392625a8cb4a85c92bc55a8eb51852d0a72148c7d387650b925a84b5396a904aa07ac49e905f2b4e444c49f909f065a0c8c35886612d3a5852b54c5c92bc55a9e4a78f6907fe3d448af9014ad431d94b5094aead4b1e747e456a39262268c2e495e2ad433f243ce9406ad3f2a9c7c8569d9032454c78a8f50ad374124a578e9d8aca207a752c13b2cd659bab3bc3f9089d4e467148e2b238952be48f94aea76f4edc4a05585a9ca32c46568cc919ba3ea47b095852722342cb139676a77f251c8409441210545a6a0a9169277e196c30f502fa0ba3d42a4fd16326313bd66ac94752b7155b6ab68b58a553329caadccbf2b735394adc5589ab1224eaa4dc5c312621ba279ccf3929353f969b78fe49fdf3e2ca9993eb23de53945b28b7b172a49c45f18bf521963f8c7f5959916c22ddc5c88ffb17c22fc494d92812522325449f8c2b278e4a547c88f771fd2324c85c8cad238e330c9048cdf1f0e3d8494b8f79197e56e666d95b89d53203c7549048a99724fc073912e9f3f3e7c49e5083a106251a901cf9b2406532c49f8fef2b2a2e7aa65cf9b2862480a7cdcf8b1f362d94a65893d2ab6468e9f08b6ea9973e2c7cd91b516c94fae9f5893aa3df47bc4a394cb23462522901cb9924055a367928f1f208652428aac1b5037238a4a4a4f8b9f1654ce59095f5163d5306a72893b27d62fa45c88fff17c62fd48659279252232549c88c931eee4a548e3929b1ffa53028d1d1a32a6624d2a63d4e51972251c0ab815f1ea64f949e194c7267150a6a1489349e6b53946588cc71fc224ec9f58be9272233746498fa91eee561494a8d0b25363fe45f88cd917c2330c7fd8cab1722327c5c48b871e6a505a910cb95172e2e245bb863d294a2d82abad1b110965352b1bc06f2c6d55ee4b392ca9de34034459844ea7fb57d42e191deaacf55e47ed5699927607d4b4c95c512715a6610f88df03ea24dc265893b03d624f4b4c956727fa3bc44a4957b2aea24fc33091cd1f4e14b429993d9126955d60f981f5134607ac49e88df2d3224ec8068ef11292589445e88bb126e55ec91487b90996559c9fe9575244247348e192cd22aa5a3433e867b0cf2239ca4e91950db6477c1149506aaeb24dc7d3852d0a664f6449a4ef1ad3224ec92481f303ea268c0f5893d11be5a64ab3893b1de255d449f8661239a4aa478f8f251dea527a8cfd20d0d62477a77ad195127a24dc49f866109964ff482f8ef50c4618dc8c952a9926e14cc49a852d1f4e132c9fe893d2552467c0359112a55324fc330893709964ff4793968d1e82072c77a519fa01a24dc265893d0396467cb4692a911763ca4817861d2c4a408c97083271d4a3a743d89035103e16dc76e91b2a33f24dc2998935127a24fc33084cb27fa560c77ad00d126e5a541d595a523be48349818eef91ea54eaac1c62b23b155d60fa81eb1346237cb4c8ef1126e24f491484cb2ace4ff449d95751f4e14b429c8533126a01ac88983270396560aabac1f303ea07ac4d188df2d323bc449e900d126e132cab393fd127648848e695751dde22f477a88bf23864b34b12968d0cfa19ec33c85c9293a46548ef8229233e4b84b108f3b2349) (ReplayFast.packedGroup 6 0x25247d385330a5a3e8c4a78941123a0cbc49a806d075208942e49113229a40448a893f5127e194c0dc820320ed3e8eb668949044a0cbc23583a9212551ee2c6947b1f45418e8ca865b23bd54aea958948a62f250449895e2acaf2a9c8eb8aa8a23f2e240c08b86ace325241d98271229540c6b1d952ead2b480c9a78feb2b323e2c5bd958324e643bc5fc928f251232c49a18f911fd23fc45bb90b924da3fecb548bf125364a547bb96a7195a56146648cd1199e5b1c15592971fb23e1c8649208ad9b14cc49a852d0a72148c7d396cd044611f4b4a95f50aba40c49068243134224f4b38894f223e08a485f893f0cc2595c88e806b0756057c89b9179116a1634806901911664c5ab2bc93f0cc2232490688b52cad59c633993baa0635b3411196952bea172423e81cb23bd417e6ae92072a863f746fe95bd1fca356c92f9204ad2b5b340e59694aa4324fca909254ad2b148c29c96951d3a253c3da905f2d9a11f41118533126a40c41229671223a418c78691d1206a4fec4a35671ad9a148c29c969520623a744a782291342447c90688b52ce140c6b66903104460eac84a533ba38e3ddc90496a71f0e32b494b933aa063417c29185392d2a40c474e894f2d9a11f429989351e5a22cc1118fa724925b2c21e9393021a55c423e89352d0e4fec8e893b92cc238cc0e055719f4e14cc291853920be5b34b4a9031126a3a744a78f2d2ae211f445996cb087a088c92493931f7e04cc20e843b227a427c972916d109e132c71b86730c9a1954926958d20963a5498a86291cad4b9649a894706fe55749ce4fbfa13e1ed423e81791e1a54329c9c43b087a427c3da91df125a194ca8b9393206a546c7dd8619128e4dd41bf918100d63efab65d6cd08fa088c1d58ef0a72724b49c956d1ad4e32b499d5571ad9a148c29c96951d3a253c49f8223201a22cc92d4f2d844644740ab815f27725a1a74ec7b52cd1490eb54947da8fa5a9a818d6cd206211f4111900d24860eac223552183ae3d3ab51d425267140c6b6681cb20615aae66d8cd51ff24a7c9e9d2fd2d4b497cabfcfd3240a55fa818d6cd2062148c82f847d2d2a427cafa9699128e0e141d583eb26ea237c8a987b51f8d42264909406a0635b3411190312d3207ac23e91df03ea42241d596cd0446417c23e89472a1e5a949e9894ead4b1174806844ea7a7148cb4a8539127a5b3490687b512362314a0385630aba4f4a818d0892d2a417cb66847d044614cc49a85390a46172481883ab1d265a944a796ab2d4540c6b6686530b9207ac49e9031127e24b4a905031ad9a417c23e96952062422429c852307560fac9ba96a5129e4034b3956a58b922484b525089a13e5a5482f96cd08fa088c29989350a72148c221908923be07ccb4c81eb241a251c924838507d64dd474e894f045223d445d96a3127a24fc33094ff1e5a157cab84e9d922e5a948248e9ca113110c84f969520be5b3423e85c9124e42244a383850f6a545ab4ad6952d9b14e429189412d9a11ecb6856cdad9a46c44a0905f0a6624d429196cb0b92089449692e500d60eac97689af06fe45548ca9010a5db251c3d884cb0ebe4f049768eff1f8d4b964a0892d0b92194c80856ab870a251c1be894f2d5645cc225844f214e427c20492e520d638dab65c8b3064e08941d5900d088d5b560ab817d23355b36291853920be2504b6696d1044a1724299893507565b5480891952d960fac4a793752d495b564968940ada73ddcb538cad2d8d5b462e4846b1266253c3da9406ad4b4124a0396a5103138de3d88e36ad9f5aa47fe9431238d5b36459832708f60eac112900d088d5b2e8ca86532d455b26035912ca6773324b634fd9926a3f6499d800f00262542b63cf79198a56f4adcccdf2b715a4eb498934ab733d84adc56c593ba4c6ab61d3ab26715a3e56d955b2d1e51eaad0cd5d2b415b06b478f50ad633db47a956a380d65a8cb58512d839244b2b5fd29f24bd55c68f38f372ae1559eab391caad7b432c9438c0317e246d4b5490b924da3feab5dd2911e514aa65c49417170d47b64a38cb723da4aa2aadcadd1f462b6a954ccc3255154ce7bb9532aa8b55147bc9627198a556ab5ccffb2d515ade7bb8cbf2d4e329ab5acf911fd15ace553855115515ac68b990e0ad5f4a54b56cf772d4d5aae8bc91731d0e4ebaaaec1b32ab940c63299030a67f4cfc89b5615a03e3dcc0ab919aa67f263c9624f73a03e3d4c1ce81b8aa675a9cac253eb81c644daa12cbe91fc63facacc8f8b16f6560c5b08b77172e40048778bf9240643349419289127e30ac9e3943124f63e449348fe922c242e49a391eea7db5a3c56d50e3a4da3fecb548bf125364a049488f292b0a5a9c7bb8f15a52a4a4c6148f8728625a768e39208acc3598449a56a382be06d279acf352671417e112905f2d2a417cb518941064e24ac4a091632c8e418ab4dcd932671417e494905f2d3553063e8881f1e26462ab4dc7652d4614b429c85231f4e5a6c4a7915d298208a4116893f127a1984b4e95f50aca1574889913723ce427c40f8f011ea2163478a90e2ad3b08a449f822d127a19848ae87650a72148cb4e8fc90f3a153c9f6569d845a24f4b4e881922a6509487154c19282172498e53eda7da479ab51c9292d460c9cb4a90631282196c7e151efa3de530279ad1ef1e69)) (q (ReplayFast.packedGroup 6 0x588c32d86530da6366c5cf846b08f63fec99e8d592c1a5aa47ed894719722fc4663929b1fc24a547bb96a7195a330c66f96e92d425a94ad3806b126a14a48449433272a561466c93391ff2364c6c893ab25fa2254a4b8fd3294a417ab52cc03219649e49488f29269e3facacc8ac3126e52dc7c88fe91fe256bc5c88ffb2d522fc494d92951eee5a9c6568cc319be5ba4b5082fd294256847fa8ca700824ce465f8d931b224eac66d95b7112a525c97e94a52a865a92b11cc612dda11fcb7894311f364f1c9a78af71fd656647c58ac3126e52dc7c88fe91fe22df4ad78b97200243bcb4591d917f62fa49018bf5250a4a0c94489410d6e30ac93d926922c21aec60190cb24f24a447948cb126861afc36096531b8e07b45b78b911f4e45644a483ab28ea22d433a8ef719ca36dc10e91f92022186430f96230b9a415c7458d9b2b424f8c235847b21ae4cf46ac88e527923f6c461890311fa364c99c95852d4e3ddc94a929b17e25aa47fd8ffd173e471c85c8b57294a077c438916525e618fc0c3903b238a254c21c875920c253047a84ef39d5a4ce2b06d45d0f5e427c8309088ac475bb423f96f1043a3e9c92989371096491c82b95a121ae2394482962308724b2c88980e700d64204b068934ac4741dcb11912724995bc6b7888b312755bc6b78847d12815bc649f96ed0d6e5bc4235847d08f611dc4e08c611f824c74779893a9d9724d439887350eb249649694ef39f4e24fc35b89372dba166c8ac8ce512922bdc32d8d9b0b72196432791951b6e371c8fc933d1fb635645cf822518522b0c9288ef317d23b2c8068ef72c0e19cc45a946f227a23b447590772bf63e94a52832d1e5a41c493b95991f222d847f48b7d2172560c5bc9273172e43bc9388bf923b22fd4942927b24d24584b7a91fb2362213c42186170c12410446b894719724aa45b78b91238e5af47fd920924f25aa45f9929925224a547948f7719625a9c6638cad2dee330c66f96e92d42480c8388f2d2b322d845be958324e643bc5fc928f25123e447f490b916f22e5c93891d917ea4a1493d926922c24d1c7f08b911ff65aa48e3920917e64a6494a8f772d4e3d946cd94751ab241247a8881f261e4dd43ac83f11bf25bcc49a949724b241cc97892970c6a3de4aa28953197e57ac66d96d7ab6e3dd497e96a59fca5a928fdc93f11da166c7d39607227a57ecb7a9077116a3bdc57b8ac323f624dab7ac9371f4e5bd28fdc93f065a49dc4768fa528ea30a447290d51182230c47c88fb127a4aa47a88d932b1a07b47b19339128e32e45b791fb1e9d51be49f86b72432465477b8673116a51bc82493032146529c46b88c32c1e4ad431b8f51232645e478c8f9d126a4bd4b6b96ee9de7427c77990611f92230cb02946e9d9708948ca92511f4e24fc35b89372dba166c8ac8ce51292196c6cd85b90cb2193c6db8dc723f24cf47ed8b9f1d9623ac793884f1086211c3099041128e21fc89c88831102260c8068ef72c0e238446b936726a24cc4b7bcf630a5242049c78934a6633d949989049103e4c3c39887350eb2227492c8df925a65bce0af939c9e4f24fc47589372dba3c9ca529071127e23b489e8be924062bdc6148ac3126e3e9c77b960720ee57ec7d2832d1e5a49dcacc8f9116c23fa45be90b92b062de49398b9721de49c45fc91d9251e2fd4944928524f649a48b096f32deb435c3d79433259e251c294804112695bcea3a8d59185224fc47290d5118223e447d893d18064aa46c9958d103e07b499c8cb90e5a2dbc9a38cd123dd3b2e32c864f232a24fc35b89490b7222d490c893f1dee19cca3790492606428c46c88c12312505ca538ecb1d42207c76d917912a61cc439a8935096e4b4ab78c47d12821adcb2053eb82524faab77c49b09321872756cc2b24063e6c93990ef17f24a3c944934f1fd656647c58b7b172a49c48ec8bf5250a49ec9349161219649e49488f2919624d0c5b08b7717223fecb548bf125364a547bb96a7195a33246618cdf1ec25ba47f795871d5a5a42b06c84b128e1dacb0684c309364ae2ab8cfe92ae1596e29484970932596a9b5d36b0d955bb6235894eadd70b3c8a556e99f52401ca598cd8adcf1d6440f56e5859e0ebc1f85587ad42550c7ee8cc119b656dc7f292fd24be561aa8ec0412a39568649b8983259d49dea85968eaab742e4a50955b1fd1402e4a48ce72952561295dcfeb2b314b7e96f89c925753cb67f18f2ca4eb49d466a9579253e3f6c92f900b239649dc6e494752b413abe7558eaf263d5a1e8e396872d8d3ab67569260a3f75284a72546f929e4864a37555baab63e42ad0d2052b4247eab5ad6b521715b8e94d96e197225ae45f85687ad0e4a5aa2ac59d0b3640e4a2a544f8842513ab6fc8c311c95b76afa81332639470611291c0adb70874ad356d98aaa1a4ab6bc1ed126d57eeb6689370ce641dc19695fa9dff250435d931ca5db108c83b4e579fde4ce2ac6cf99249b427c193881e9c6f149c29f859d25cb4124a705623865e588aa3bd47712a203ac8a754bba9763d8cb484e699cc239a27dfc10725cd5a8e57b96a2a77301acb6a5393a7264a5ab43d2091f0d55c685c9393ad3a3e1ab65d5991e5b3fac7f68af7229b530c7c856039ff24bf2a0dcfe921713e8e0f78936ad9b5b344a48fa328360cbcb014fa3ad9a) (ReplayFast.packedGroup 6 0x5bb4b66893aa2b73a548ad56bda68e438aa9fc7a32a7d4ad698192b5294d4cee49f8c2925524a5499d50bb8912254aa1cc3d907a606d2b4fd34f1fd656645b08ff116ae3fa40f1969ea1af206c9e0909f2a555b8eb7192949c6f3394a2ace252b095b968d8884f2dca251aad7d0570986442a7b3cf67283953be9ba881eac470864075818326515bb623e8415127622ccb76893aade3204c8c856b7a52a5adab76c9412dda11fcb78821d126e588cafa8135026204a4a7795af0b3a043c29d85270a7e4044a2a8e3727ea24d4824865321ae251c02088191382464c9ba81b5030605ec0af9439203d53be77f893cab5f3184b76847f2c4657d48a896f1126e371c4a096dd1f864fd4af18eff0ca6366c601846b138256bab45d19301fe4ca2ad7cc2b278e4d3c57b8feb2b323e2c5618937296e3e447f48ff116fa560cad78b97200243bc935968b23b22fec9479289219a49ec9349161173e50c45c88ffb2d522fdc865927925223ca465893431b6e47e499e8fdb026a51d46ac95f5043a403477b88b517d22fc494d92951eee5a9c6568cc929de252467290bb27825af4484884f0c12185c6c98cb916b22dbc72b50bb996232b46648fe1267a3f6c49b813528ea35643d7879b128e32e46618cdf2dd242ec9ca8f510a5224d40359179036a0614a6350bb996232b46648cc319be5ba4b508b9f278e4d3c7f59599158624dca5b8f911fd23fc4ad7943117223fecb548bf125364cf47ed813528ea3564ac293391b265344b7990bb03da2dbab5ed65111c953be10e832f00e64abc8e09423840641dab11d6ed08fe24dc7d396230b3614ec77f8935127a11eca2a8e3721ae251caffc0412b41588e45a867312825bb423f9623127a1aec83d88c51dfe57fc82288e528462024a19846b29dd588eb76847f12823e9c8ac8949075619d43398ef719ca5bc4a188dc71b6e08748fc8937130607b4b1191b11096213c47088d7128e11ac99e8fdb2d7a59047e0931d232a193c32c86090b724cb4ad08041126a14a48249067261e44f47a19077208249349ba875907e249641e483cb25e2061c350919300c6041ca208239264d4cb6235884f128e5bb423f96f1043a3e9c9298937060a0bf4840941d22d6569c7b181d7265a10e40359049126a419c9878f432082124c97881870d424b9ab5ec47b109e251c4708ef712825bb423f96f1126e3e9cb2986b72d7a568491780410da624d42949088a45f24dc7d396ed08fe5bc442789472ca6250435b96bd2b42415c6308f9b278e4d3c57b8feb2b323e2c56194b71f223fa47f88b7d2b5e2e5c80090ef2d1647645fd8be924062fd49429283251232e4615927b24d245849a386bb1806432c93c92911e5232c46638fe10d7e1b04425847b1ab211ac6cd88d711c22dbca3a88b50cea3bdc10e925320221734a358621126a14a4824922f29fa2e7cb528ef3274210e41969520a7434e84a0e4ef3a9a252fc77954fd926a53f47658642a45f1884917922d1e96465a765c87120823b2c764881f0e724b4ab5ec21d24a60c1417e941d08725482b11c9371b8e07b45b78983116a19d46db89412dda11fc8fc8fa72c4659047e0931d232a196c32786591b3611ac23d933d1fb65af446290d521ae2024ad090671f26415c7a19564ad7b3184b76847f2de250c47cd93c7269e2bdc7f595991f162b0c49b94b71f223fa47f88b7d2b5e2e5c80090ef2d1647645fd8be917ea4a145cf96bd24fe49a48b08d5917223fecb548bf1128216e47d3915912920eaca3a88b51dee339410e8c0325364a049488f29196258349ae8cb9198e585c86b88d910125bd4ad0930f20ce4e5402088ed1e863374a528fa91d5a5a8485d5617a8623e6c9e3934f15ee3facacc8f8b158624dca5b8f911fd23fc45be95af172e4004877968b23b22fec5f4920317ea4a149419289173e5af493f926922c22e447fd96a917e2300c94d928125223ca465893431f4e45646728cc71fc208744a488b51ab25834a3a8ef711ca230cb0b8c2b252a5a947bb95a72d4e01ac6568935198614a466f96e91ea25a849ca8fc9ab0a4ce485d8d92ac2f50c47cd93c7269e2bdc7f595991f163e447f48ff116fa2e5c80090ef2d1647645fd8bf5250a2e7cb5e927f24d245845c88ffb2d522fc494d928125223ca46588cc724064a0c94493431ab251d47d3961700d624d429490491ea23f244769395103e462466e87591f525a8485d90e321723fcc5ac8b5724c217dca8f8952a1774ce46c893ab112a525ca5290bb24ce4a4c7bb96a7195a3de46618cbf2d554d767d391592dda11fcb78821d126e1ebcaa788e511864d74ad392c905fa5634ad087ff051a4baa9aec9490ebe3e7403589350a521bb47a88fc926b95836a188f9b278e4d3c57b8feb2b323e2c7c88fe91fe22df4ad78b97200243bcb4591d917f6480c5fa928525064a245cf96bd24fe49a48b08b911ff65aa45f8929b25024a447948cb1268651d44a38cb70ebe4da43d794f5126a01acb0b81b502be5344a5f8e56ac4724dc6e381ed16de3184b76847f2de250c47cd93c7269e2bdc7f595991f162b0ca5b8f911fd23fc45be95af172e4004877968b23b22fec5f4920317ea4a149419289172251d445a8ef71f4e456467289491b6e250410e91f90d6e1aec6158c0324f6432c934927922c24a447948cb12686))) (q (q (ReplayFast.packedGroup 6 0x480c9a0927d2d7632c49a18fe916ee2e44b5c8bf125364a54b568cad2b0a3324b638e25252e518cab84f2784323e1299fd2d1267e0c749bc563b8ce2180c97f54c98cd2532299bd3372c764b32aa2c64f2a89523610c948d013e0cac9644f85836a0e9c7c2548da91a45ac04b9136ac0b055c0af8f52addf1944aa2c6b31f815bde07692d0a08f411c49e52e7933e4b9a8fdc5c310414b7e96f8946a9eb251c426807300d62524a7a8934ab9346540e595c89e5b474c49f55fb916624eaa37ceb51ea1581e17e95a0a983212c9275061a71a4c6282fcf4d26055aae4a393691fc232dc656958519864f1466f91ec9d5b399475654f58ec253d2948cfe31f223fb45b08b7717225ae45f8929b252a5ab46538cbf19aa4dbc9ca8f751ea24a5ca569290a4cf5aecb569134ad0f4ce485c9686aa3f4d7c833500980225982b5ed59f2d79557e81b955f11c9559eab390089ff33fe480451cba396402299ed33d20113e961f68fa507d53ab61ce9020ac2f0fd44cd83ec9f4b0e9c85352919f0e42e4b4e51f9833e0654a4a500f86f2403ab58d6b1282d4ba6974893ea013402423f91f8a4d32e54ac14f7796c23e2a898ccaf24f24a5466396bb2d5a3f846559130a8db24f4790946cab4b1edcad2552b92920ea4a955537a13e1f742235535aa6a54dc7aa5473a8fe4c8aaadd071172a560c5fc90cd24f6567c7ff8bf5219649e4b5d8cb1198e3374a599203251e4a249a393492b0a3f7cb568d5d252a3f4c94d960317e233647fe8cc3238e556c655559b954e2aa4acd9472ad5325042e1931caac34e3c4a352e9a82e063280ad0151cf64ba2accd09f065e462a8ecc3412a9943be0e99121088e427c81a894707165432794c653202145867bc95bca5fb196c8085567aace253a8f9d1f327815a8625e935ca4e7251c65c94a11eea4dba74fce9f2315400630688aea93f089ca4f500386fe251aa75c84329d54db6b5f936d200557364a48ce527c65732ad2d375069a20527c0d29f1f0152e6a5c8f6320d5558e49b84cb2ac6569292fd6f3126949be853926f1ea555d64279575128d5456a8a950ca71724d49c585212cd149be1bc83ec9f0b407c8cd551daa3a24d2ae6d60319aa3f4cb5f95cd1f0a49ba7efcf851fbd400e801925eab07560c8004f9b9f3649cab53d58324e53e2e7c58b7c9fe33e2c5bd5071a0e22dea7c6cf8d1fe13fa67f48ff0a1733e3485c528da51a5a9a803d0072d41401680292fc9efb3df48b04f7b9ef63ca2800d00121dd49ce93990ee9fff3ffc8ec5271a4e247627f6cfed2b3151dea3b89389c2f269c70b517da2fa5582aa6d54d129d5bd63da96f4aabb06acaae5675890259d26fbcdef1bed5596ab28940a5a74b4c49b4ffba42a24eab52c4f32d494fae9f58938adcb212cb7256119e3a5842b20d641128159ce2379672aab30114aac5403abea500a8e1d1c3126d5bce1d396f2ac47588c49f533fa67e24e2a07c09f281d4af695e8946ac8f458cb23561ba01a586aaa7c47f2a9d45668ac8938a3c3427c8f05621a01a58827f5cc2b127e4f1c9a78feb2b322d845bb8b911ff65aa45f8929b252a3ddcb53907116f6560c5ca900121de2fe4866927b24d2458493891d917ea432c93c92911e5232c4663920326824a249a38fa4a6bb13b47ad55879712062c5c356e998563e6c93990ef17f224fc9e3934f1fd656647c58b6116fa2e5493891d917ea4a1493d926922c22ddc5c88ffb2d522fc4943927925223ca46588cc725364a547bb96a7195a330c66f96e924064a3c94493471fc23fbcac394ad2d2158364a38cb9294244c27a1cbf116ee3d0a921ce7d203d3bd69018f9b24e643bc5fc928f25123e2c5bd8b9524e247645fa928524f649a48b090cb24f24a447948cb12686331c7f08e65278655b46558b6119862ddc66f8ef5172232fc7fd9243194d3f266588cc7195a330c66f96e92d423f229c5c7b527155bae4a48073075e5baa7b8cf71208154ce94a9532aacb16ec98e538b926a15c490793c11d1e1ff43fc938b23e54b4e3da92cca4eb24dc8e192cd0f5246727d4ccc726d232e27fecffd2d513a46748861ca98f57d409993189c8f391c49b82fd298d3fe666c8ff925fa33747d496a1216a366c93a4f4b8f5e2392b05c94f118a582c7c9522da6c617fa765ce7b26455486afa8133259951c64609470a8ab4eac7aa9455267152ce7d496a0ab3f49a48b05135995a329c6578cc9198656e665f95b8a95b52b449a51c3a386275489a4fe599b656deadb8fe52b3d3d866a58d4d10021fec4a956b3954e2aa4b5985491ea1498eafa813325855b0635d86e8aa172b6ca8596c0acaf30ac7cd927321de2fe449f93c7269e3facacc8f8b16c22df45ca927123b22fd4942927b24d24584865927925223ca46588cc724064a3c9449347013a029c56096571fdd3e26a0d91c6a34f469c7c49262a357253c475894f0d8646aa7f0cfe11ec252cc66e53a18ff21d6c40b4ef39f3a452ab52cf9d09f24abc4a45487a90e3d44a7ecaa70aae2aa283cd079128148be134910a9e872e44b5c529f9ef256f46628cdb19aa56dc94f959fa5fa497cacf53d3add2336c7f296a11ff24f4a996d07912815b466588f7726865b42a63c0bd259d3e967f79585272a3e9292ac93f043a458c7a7938724a94e5e2a693969caf1f443ec8f50addb) (ReplayFast.packedGroup 6 0x59dab9ed0492e77582c7aa573991861e7c4725737a206226492c50fb927243ec96c571d98524a54b568cad2d8e4a5c7c39209238e2e1c7f095bf292a3db41bf971ca77724b44a04e2fa64639a471755fdabfa5cd2a32d465129d3a5697f8e9527755cd67ce84f303695cce56e944315b55c76b8e933aace301bcb38573184de028c95f514d9fc64aec5b08b77172249b4a18941b229a24fab70d279250230a494d94312dc156e66578ca7198e56e282ac9390af24152b97d41b19aa4e4c8b0572d932e06eab95ccc51986589c6535729a2122522a27c21b289d5c9e49c930b0fb65c7ab0ec8ed21455c9619297252c3940b684f902d2e4b269422856b3843624fa90bc31f08a53ade49f8eb7242e484cb595723abbe38627dfcfbf0371577e27a95dea04713ec8114fd5866a3f52b90c31f08a15c7e49c8f510fa64dcab8ec947196e562ca6756b5a69e4aec7f88b9524e22d845bb8b912d722fdc865928718022fcc90494b72d695c6e1bf901eae3356fc1bf837920415c5ea0d9392ada7061c8bc5393927e30aca189392a5274a5c94996d2ae2b0eac223536b8eca575ab87c949059a5c3aaced6bf240a48066ad8dfd9bfa48046cd93a52b393cbeab68f6d2949559635b95649dab3b54797936aa58b24e4a1b92c4ab27147cac957139dc2327ab88c4fb205625241d48446ad832474b60528ba51624e2919d5d92465513ea27893eae1f252419293caa517484c9454e55926e3dfcaee893aa2f754c48bd4e599cb23954228570da52a3c54615914d283550667829642aa6f432c9968c02a1df04fc0968950a58b4dc496d565792723b94774851f26e5438623890e09eb71964264876309e23d6aa9cc2cb07860fba7d4ccb11f513fde03789350b763fda992d12f132e4c92a98d1b72a620fbab5ed2892d793be677c8f511e164dca77ccef91e064b0a9dbc3ab1efe07bc49e8415082624b449d82252bf6113c9c693b7263a54e4b2091950cb216e41f983eb26ea595c20e9613129e44e445a9102acaf3dfc49d95fb03de24f42098415089e4e34a928949088e427c49f937f0cc222d446d94d92c223e7cabe94171e8246640dc5709a2c61aec35b943f12795a8e2e4931cad6719ac97755398cb63f0286bc94f2ace52ecb63511d9f5e4c8a753c921214957468a7820303715076887941c9eff3dfc23e893b126e5b34ae395d10c2a24ec49b96cd2b8e17243da92c31d1257447538c61223a57ec7bf822508fe2b046e38b6f2a82196c32786070c26405c4a38cb91b362d6449a847b08ee270423590d72a7235646db88e5129e4cf43fe87ed116e41dc4628905120251d48a88fdb27c65acc1978c032562364c67296a2aba33dfc23e89370b923dfc23f9010ae17041c0dc511d9efe11f449d89372d9a571c88e8615232a57ec6e38f7f138a4cf4b8584771b6e3f6c49b87b512765b34ae3847b1ab2366c23f894f0b92454449f943118c251d421b8435087208945b795411e52574425f86070c26251c65c8b9f127a300c49a8b5900d65c249dc96f322f222dc95893e517d2080c57b93392cae4b1288ecf7f126e11fc2e49010ae173dfc23f89370b9224ecb6695410cb6251c98c95c70f6a212c25f89352e1327144a7843708fe11ec23b90d7215b24144725061897e011c49a4f7f9efe24ec11283ab1de15746ae89061127e184c20e90ac9eff3dfc1d5893b126e5b34ae384bf126a1724aa089472bf65c24a9c92492e1624b411284c70f6a4b0c744806b0396543c740911d201a194c89090ef2a6e5bcc37493c92a36545ca93921d27021d641bc918112a658147b284eb038254d4ad9511dae1224ec49b96cd0b9255044a381cb2b8e12fc49a892d044a1ed488e917302be46048f095269eff24b449b85c91e520eac80689370b9224b4112893b2d9a571c25f89352e1201acaa089472a721ed4a9b96f32a4e57248aa570b926e1724496970912765b34ae384bf126a55044a387b52e163dfc80e941903960eac1c295391cae5452a0cd70b126e172449682252e1224ecb6695c7097e24d4aa08947227a5744830893f232a194c9dc937728324feab85c93d03d60eac209893b126e5b34ae384bf126a1724aa089472e1254e41c2892d044a1ed4a9b9515232a4042b84c93b126e17244968225281a0eac8495701864e5c02b83d3ad115d5c163589680ae07153c72b5701a13e0cbc8938818adff39f48d4502f929e198c3329107205d5bf68b391c4ad8b5b148085613a27a584ab7dc183037d5ad6b5a91c6adf32e44a0d8b78a13b029c84e50618b9241829d4c5c9271a1ba2adac3ab044a111ab43d071172a49c45fa90cb1fc63e447f68b6116ee2e44b5c8bf125364a04b5d92952d5a32b4a3a89092092364ca569686acb30b5cb2c548d80e65232793d5491e4d38ce71995b5257d58560af9614a3c724ec03591e327514cc675a91cca6a34b0c75a9400a6cf1d6440c5541926e1ec4aa055719e9a3d5299fd01322054b2e8b592cb12ce4cfa7c4d057241d416e82d85fea5334a6c94c8c03241246d47c453d5927a4f542ac53a382ba4e8a9b4d20318564d0449f93c7269e3e447f68ff12d4e2fe4866927b24fa567c9a38fe916ee2e5c9388bf5219649e4b5d93691fdd4e8e1d293a2a9fb4d3c7f194fd2a15518e7cd8bf9219a49ec7f88b9524e22fd486592791efa)) (q (ReplayFast.packedGroup 6 0x3bdcbbc893b127a24fc330936d129e246436188c5227246ac8225481844a52029b6d36d127a24fcbbb97791dee53f4112893b0cc2583c831915d2c224194a0b8ecf128205d48dd4ecfa2ba3dfc32d81f11f81418e8ef90631efe07c483f560f92525de29b6d779125224ec49e893f2ef23bdc425936d2ede5ddca7e82250cc2583c767865b20c625049069611282e47044a48f4d1eaa3e7c82186352d1a1d949808ea09c8f391c4a353018cbe24f449d893f0cc24c04744909f044a2364894924d1d7a254c76e88a92332464a750d7712eee4034ada4f4da9fa24ec425936d23822524112960f1e823d343b283ab232647848cc560f9276212c9b692391e8218f47a391c1115e1d944a454fda32a24a40e5907ea6db18ac9b64ef7916a24eabbcc93d2ef2250449f93bb12761ac495697712ede5dd47d38fc11efe5da4329915907562e7c57b91950b721734b668ac3044a3184bbb8dc70cc230a477b91e11dde3bc48498be929fa486498190a32c1e0c9c196832325765a3cb488ecf1d4251ec20c8d592b363e4489b806b126a518ca889549037a5844b585463980224f47bb96a717f2433493d959f24064d0494488b519ca25243308b6f236a5844a0d92a9238e5ad47a19463241249e494a8f872d765ab494b8cb11f525cac7bc95bd26863fe46db88db29b23e7c8d9957d1e821d648c84ff9927a559c7fc88c51d2a4f8abbcc3ab12765de4b66893703e22dbc49e91b520e207d445a8db7180230a45f4920326825dc41119777201a589477b8ac31b8e5dbc49f866123c23bbc8908447089e356419683232b3649dcb658f9116c22ddc5cb958317f2433493d927d25ea46548cf961124324c0c85194ff2552505cb488597173e06e48bc8af71e1a3e7449a941b2d6a3d0cb0791c724f24a549048f7d1ef63e1c6588fa9251a4d0c65694611eaa44e4a4b920721ad518667289491e823894a309585128e559c22f950ea5eb22d449e893f0cc2072c8cf9611260653fca0b81b922f23e7449a977b1e823d348c892f52842126430c577b916a24f491c88d720895de6bb7893b127a24fc33091ccaeef5dbc49f893d2dda5dd690a893a9ff75b347fd5773928247340fa976aaee322cc49d576f927a24fcbb6c22524920eac9dd9251232a41fabb5d6cd126d56ae3da95aaaed34eecae7576796ae41d45ac4f1f9e3e3c94a5257659e3a3c84a52572b995a5caab3cd67900824ae28d5c94f220e46aabb1d5f52cd64b32723ce47259d449e1979126aa330894a8c4eb78a4e3ada816c7e120595596ab289409d4f3a9c4a057618ca64262852d0a512815d7e90a893aa91f523c49c575da7764c729f6cee327d95d6e4a085c920215d664a086b1265d5d5e2e18939230e0274afa93d8aeab24fcb2986ca9f0b24dc82b84d29deb397c77a5519abf65462ba9c06b2ea5391e72389369d6f3b9475b541da83a24e2a81c84b2a05576eaed8938ab4f569c49c573791365cda76ac9031da95856b0a8f849d53202c75451f5a3ea251ab7bd6f712715706ae08940ae7f5cfc4a04ead83da24da7eacfd5129d5cc6b988934a993532449d56dbadb624e2a46d48d12713a9e3298ea6a66f0c3499b4e619cc23ab2852c6532149572678695c8addf5bbc4a0546d9e3a51b28fcce2923f1523e10c948eaa4359aca9052219fe24882a3dc58928f53d6e2e08f5aa89f513c49f5325a64a24fa794cf2912814e8e1c093a2ad8b5b144a04eefa01a3bba928d25112754926924893aa44f489c49d4fc3a7763f0ab65cfe32d954fb677393eca0ff41fc4a051db83d225027bbd1b51eed5a96b5291daadef0c8cb7b56b183165ac2abfc8b312754fb69f697331271564e7f192bb1fda564c57b571d8bc25c729b6c6570bba48e2b66c52d2d994de67ce806b12721f84ae956cdad9a24e2b7cd0cb250e300c5f891b52df25ae2a57d4af21ed402e7cd926b1fd23e2c5ca927117f64a3c9448b7717225ae45fb928524f6567c9a38f4317e24a5494396ad24f25aec656900b2e56382c8d095b8ab4f569c053937922d60c8c96854af8f5252ba95bc15f256d45f63d7917cada330ac49f94311f362fe49a792bb1fe22e549388bf5250a49ecacf8ac3126e49ac9479289127a300ca5b956d21963e4493c8f4328365aec94a93932da14ec69d890aaa6cf1fe49b3571d897e52427a1cfe91e864a62ac9d7331f2145be3ae916e9f034e4c7c04f97926e49d47cb879d2b2539ae4a483b5279559c6b388948adf70184b7d558798524a54b568cad2e56337c7f0893f129e42dc8e595671fb65b1c94b8f872412471c5c48b872b0e447c319863b23da0b549378fa51cd65c72802d36f200a4db4abf56b183025ac2af6d5ed21455d4e7ce806f25162522b17c3ab044258bc86d569d927a300ca5b8f871fe65a72ba8d1e125b15d3e7bf8939126e24ec29685bb2e9e194c49690912c7e1ba40f3824b129224f41d4938d1de13bce8a391091de55d3eba7974d126d5d3e23e846b129e11fc329932d03da24f2ba6c47f0ca6172423e9010a23344644a4574ba0724282ba4cfff17ea432c93f959f195e331c66e94b31fbe35747e9960319b2330c65596bb24f2496c6145747a01a22cc2285745927213ecba1c9390fbe486aba0c9211dfd5cfe48e8efeac6324e427d9630a30f24dc7bf9186a4b7086c92d56778746) (ReplayFast.packedGroup 6 0x72c9fd56359276179c341867f117e4dea8c6d18d1146187c341867f2c695606ac08948a6d724c49b5566d8f6a59b2949cf9b269e4aec7c88fe91f162e549388bfb1fe62de45c896b917ee4a1493d959f24d64a3c94491c724122fcc94392792d7632c49a18fa91e864a4c839cff3238e48247c39073236a300ab23d5f527ea591c82e93af2e9e24ecaf180cb01a203548088653263a3184806906f1c3656d409a89392b8e0fbca4391f91c4e38acb2f83252e4a5d1c49f8e212b9556d649d88b72c8e4fd4afa95b512724e14aba88e50f5e1e6c4a382cf290e055c49a853b21ba3bb47ce9155043624fc335971ea70b24e480689491cee597c3ef9551270a113aadad00d2bea0894a9295b5021a4784aa8844f129206e49c2d45d1c52251c7a9950f1cf639fc8539323129e07fc9c24e1ba0ba035406880cb20de24ec45b88b5201a371c601893d1b3605d45b78be9240636dc55380d7158650545cf93f52bea398c739815f1cde521c49a83f326ea386c78591e11dde111c2279411068e23846ac917d103251244a38cb927f2564c4a48ce51fe25784b53811102520404086832d17f22bdc56d81b9219a3e44b4f8e3525062ddc9448b9724e22fd4865927f2dc2567cb5d93471f523f84b57893f185650c492d8183129e4cf48d0947512123f6c7fa969aad5f2fa47f896a717f2480c866928325122e5c9388bf5219649fcacf93472dc25aec49d86b7040e253cab38c2929765abc8e685291ea24e5478b96bd262a506cbb29416ad5f2fa449d86950cd62e247a88f432d5e5222785d5f5044a066cb2f957527f21ebc472506f927622dcb2393f52bea40dc46c88d728de521c9ba9411043608940cd906f127e24e4b2f8e7302be39bcae382cf27f224d478590dd098619ac82c5411a6ea4034afa91e1088e0d1c40a506fa6ea24ec45b94152c8e57d410d8225127e24e435b95c720de205c83585270cd64732a43c3eb07de39bc8539181129e3bc435b96b2a8df389c7159322acbf24e44a48e7722f24784b2f55c7868e0b4473b9092a177498485d8fd6ae9f4c743588eff127e253cba7900d24b55d3e459893aa75f4c740f7893d2bc61ac477f893f129e57ec92d938d04360fe49c8894f08e2438420793af084e406a998c8b31275554eaa98f5127064cc282ec93712765b347bf89392bea4174ba7847d08d611ec808894f2b8e1ed43078613258640e48e6953f116e51baba7d5f5126e4174ba783ab290e088410d931d202224fc3da893712765b347bf92cd2586183c30988b7239a239434b8f09221257e4a08505dae9e24ec49b96cd20ba473423b8f7f07564fd4afa948721d311dc49b96cd1272088410d931d127e1a5c88490e91291417623b893712765b34afa905d0442404430787b52599417649d85dd290f0eac49b893b2d9a4fd47bf89392bea45d4806914526b6251c49a96f323c2424ca93962d22aa0954af151758f6a24daba7c93712765b347bf89392bea5d3cbb08653049a096c37483ab22ea17748068ef123c248749c092d90f6a5c42862c9411242454276ccf09258543a6ae2931721d158a684f96289e5b19b4796537ba27a4dea8add10f2db5511e49c85c3288e5002b00d6010756111ab88c4ef09ce5c448ad881b1db220528adc93712a649048ad8620ad4759cc4a75703845a08a4bb7552b92920cbca95507b9282194c83d543b88fa24f4235894f20f611f44a08653173e465449e846b129e1aec1d584772ede0864b76847f12762fa48da913924a25dd4a1d8b6f116a520c65c97032d462b0ab81c47d18c23004bb79431127a4f1c9a7893b128257ecb81846b129e1aec9588af725763ddc5ca927117ea432c61592792d762d845bb8b912d722fc494d92952d5a5cac9348bfb219a49fcacf926b218a4a2465893431f5211dc45b9475118a371c99e8db71fb6366c23d8d5908fe4eac99c8fef2b72521c64f87ed20ba3cc4b9d543b927a11f4b7691952ede08644a083ab24a25dd4235894f0d7624ec89c865308ee22dc4628f7f08fe182c30b950728764bfc98290d5227a4134a1991d30f6a1ebc45a90772c163dac7df89471eaa5d04b6e818500963dbc4098f270226391abbbc8b51ea95c0eb81846b129d4b26035809d25914f4e65f93d2a0bf336c8024ef7843201acad3570388d624f4b81884b08ee4352b81c47d2e0624f44a086bb08fe202432d9318ae0724ec45a847d128224f435d88c508fe4c3c89c91069e1f253c49e91e70a8e4674824905d20ce228c787881ea4c724ec09989372d9a04ecafa9263203a5c0c40a576faede24ec49e8ef7127e57d4bb481331ff624da785c8151e16205a814cf9d024a44dc1979028a13b0cb484e4f499e92417abbccfa723993bde77b893d12765de4bbb97712ede24fc330900d116e0894a40894923561ac4495937f26064c7c3b2844d1e36467c8f388cb1ea23aac90a519fa0963ac4a19924ca3575dc449e976f2eee5de477b900d290225244a0893f044a24ec45b88b50cc247347fd8fa7126e46ac849935f26064c548cf81ad292546ae49d893f044a46ac425894112525dcc8ca966524715dce4a0893f0cc25dcc8cf9303263e3abc78d8f51286659fc472566590d6089449d893f0cc2449c49481cb115e467cb3251aba6da3fec49b4e47865a49343db87af1c8d4db60f889409def))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c2a38ac320e652b404e938ead930cbc6728cb9128e0c8c1968f631e9e52847cd934f25763ddc5ca927117f62fd4942927b2b3e32bc6638cc319be52cc935928f25124d147f0893b0cca25241938d592c1a5ab494a8fdf1aba3f4cb018cd91c4a410c349854715863ab47c88b6f1e855d3e1128b772e9e2dbc8d396c929595d668168f0d127624f4bb78f152eb2394c20e9613129e2314a419139116a4dec4a3910327f646547e04e5392760eac1128ef09bef251c17e92cf291e37dc729965926215d6649e902d12820eac49d8225271a3bc278ac3ab1276089478a8ef0acab2504193909f0f6a1724a0696552a2d3c5681683ab18c25dbca18893d127638ac20e894f20f62e7c7cd93c7269e44d41938f0d12824e349568af725763ddc5ca927117f649ac60090cd25064a248da8b61227a231483387f30fda51d489c933d22460cb41918f7f2b360cbc67289491ab2371c45a88b717d24eac88191072a0e411c5fa8d9b20862b0c8658e251f2249fca0d974f2b3e2e44b7096b92d762fc47d48cb1253633749a194b303ee105c5b783f321c63c548ca93392d5a5d649328cad1f0140b6816976f03960eac49d8225280658cc8ef94af129e107477854afaede0eac49d8225295e107477854af927a24eca4189470d7623148098f0d116a5dbc35d88c5044a24ec7778ef1295e448ab19d76f127a3c341d5893b044a4834b81894f118a44e4a4188b5128e3bbc77891ad295f4dec88193aea05b072c11281e91efe26848ef501da56e455299fc7b52a355d8e86891032a1d43de49d86612ef144d61129134adaf251c65c94a12dad548e11291359c564034b8a4e0d9f3649ac9a792bb1fe22e549388bfb251e4a247c88fe916ee2e44b5c8bf7250a49ecacf934725263d0cb7c8fd9252a49e470696ad2d76468489a56698f6e42047b19668a3e724d43da84bf23e5591e9fa9647036937e66cd93a52b6e4d329bbd339200a364c6c88f7507964682763d2470c3218846cd88471d8e5b0aa69d6d129a53ee60359614abe73b1c30f5525832e489a814cce70e7e3392b52d6a52051586e0c29178a807500c0fa81eb127a24dcb4c894708f2586ca9289492be612fc49a8e2b1f72088cbb78f7f03960eac9d78e9326ee01acab58df90826246c3da844f2a76498ca9191de9f7307d449b9525129224e43ef85bd2c365a644a394031f723a4c3da90f6abe738acb0d9699128e500c23c95f30446072c1d593af03ea3dfc0f5976f127624dcb66893d0826231448d97632a7622d48ef91ad241a4cfa818cffb1275470eb029020abe707d449b893b2d9a24e42de92d2aa4b586cb4c8947070a0b3c872561bad32251c1c29403127607d449b96cd03e607ac49e84792afe247cb0d83a91ebe549449c85bd2be624fc10b91c32a5e40c43db8411203a40e4961902d089e52bcb1988ab115a58d430f51c392763d7c49b96cd2be624fc10b85bd0752247c8e194911f2e151c87987d30fda4034a57953b2ce622b48c65525875211e4abf8223201a5492b0dd403123e5a644a3893b03ea24dcb6681eb127a25243b2961b2cae52c449c924924ea427c3e887d9233a470c25f8935213a569c9148e56ab4f24e410b8f690f3a569c8b592632af549d649d893712921d9448f927513aa207c77288b72091400630390009dcb1fb43f98765123e24dcb66893d1dca19942a391c3243e181c30685e70be24eb445789091202411a93ac765123e24dc3da8814a96325243b2891f126e5b3449e85bd0fbe52c4a5793671dd619942a39275243e12e426385ed0bce17c48d9942f26e24eb474f92eeacaf1d9449f976f127216f43ef9657295d586ea019699128e07ac49e961b127e5dbc7958938ac375a644a382d5060e25243b2838503ea24dc23c961b097e418449a910b262209ac134826d248621dcb1c87df204558e610b8939064e04ecb1c8e4f2595490e10b81cb075645e492183f6ac37085cb4c894705aa0c1c23c8385280624ec0f981f5126e07ac49e961b2e3a524449a94150bba072c8d491bb1cc2436c0be81a526ee3d4c73e83f6ac371d9448f893b0bce17c49d6961b2422180c30288aeac3724ec49b96cd238619ec8e650f3927624dcb6691c3201a1a0c33f8217123e43cc878961b2c6a3aa483355a79272085c7b4879d24c6569aa01c1eb127a07d449b893b2d9a11e4a01893f2ede24e42de95f3282a17742f0900d126a58bc9bc90daa807253c806957f24b55c3e4a483b52e1d3cae23c893b03ea24dc7fd85dd2afe088433090dd126a4ddca0a8f2b201a1b0c0e583ab237654ec22394032731417e49b901d2d9a153cb8f4f5fa82a17742f08f5f21b5481e903954320bd38ae459893aa9533fc4901893f1856588c9e3943101c64d048d08f91172a49a494493451fd22fe45bb90cd17225a2493d8bf52b3e432c6579279198e5aec7f08cab1986337cadc94b32d5a3f7c94a8d5d25363f4c5f896032d9e3364a0d94a91c4f2d640b88b56ad135a247ff5487897e186290bc4230752485aae3c8c3232d56d681b840111c95d86bb089409c3749c47ff8b9f2b2a2e42b96d72d0369395692d894f0f6a3ecaa01c44f213e06f40da81f91f3a500c72a91dea807500c49d505fa2c2417aa22c9390fbe5112b85c2032e1541be77a9338ae9f2de48da941aaa8324dcb669540a75f) (ReplayFast.packedGroup 6 0xf248c45425927644d41978949064e24d445b85e1127e108481689411e1a427ca12951b0b9212fcbb187670c9e4e2aa12c93b226a0c9c7869471116a0cbc4a489352aae22dc2f0893f278e4d3ca188c2b28ea5d641968323205a25047bf959b18c233946ac909f15863ab47c88b6f17d23fb49018ff126822e54934928917f2433493d959f284a207caeb904915ee3d8ca5685291fd23d3c7f98b77294249b4b679689195e2fdc5f8934321964a6c93c92952d765ab4a478b9f2dae4a7432d8f251b365152a47d471116a59048e689050cde2394a2a8f899096366aa12d759226a0c8c7568b6f158624fc1939475065a40b44a08f7f2b3631841d5832f19ca25246ac822526ea449c7cc83eb236e366c65c837f2ada53447a993391eca3d54712942515ee045c84886532565434689a8327065e252449f956b126a555c49d88b70bc21084601902d12823dfcbac94f11e1a427c8ca81c9038a42445b790d1116a51c4bb196d7173e06bc8fb96411f1249349ba9127291e3e9c082903ea91f089449d948f2db64fac17e95a1249e51048d882752c2e38ec1e4913b25d53e260e28935127e3dfc1978949065a0c8c49d9049120a3d8c29488e51e9e40fc8e691b1020a038c75d8f891bed5b5e193832f129224d4aab8be9065a0c8c4a08f7f2b3624fc9e38ac31f2250c49a7893b21222bdc95d8ff124d22e5445b8c2b28ea31847868ce51ab2427c9388bfb219a49ecacf8f2f1e862fd494a90cb2d5a49e4b5d8fa92e56337ca599207103e41247b194ad1e9e42047f992932b424e4c92794c122c2213c6cd8cdb2dad481e1978ce518c230ac49f93c7269e4aec7f89269172a49c45fd90cd24f6567c5fa90cb24f25aec7d4972b19be52cc9359341251232c49a1832728ea0cb419189411efe566c4a48d59224e3e646cd8cb928aa3c7ca4b8feb240d5d8e49a89412a36172425f876726324e049c54f2f98c230ac49f9431278e4d3c193909115ee4aec7f88b9524e225047bf8be917ea432c93c96bb24d22fec866927b2b3e49ac9a09289065e252449a95570646443ca508caf268651d4196959b1e1a33946ac8f911e864a54b56929d1e4a51546cd884b224e48068839706a53b30ac49f9431269e4aec7f89269172a49c45fd90cd24f6567c5fa90cb24f25aec7d48f911e864a54b56972b19be52cca528f552836525c9c9929322c2336c94e96032d7e3f4c9028d5d240143466308c2b180624fca188b6f278e4d3c193893b232a424457b92bb1fe249a4935934125122e541978949126a555c45b85e128ea0cb419189411efe566c7868ce51ab21ebc3da879b19722b0c7c88be91fd22fe45bb90cd2d1249ec5fa959f21964d1c93c96bb1f523f848688fa7020a443ca508cab1986337ca59903f173e3d0c7fa92952d5a329c948ccbf19b6580c7e98d5d1bfa356c90296bf19aa4a447128f2ea07f465449f82251276066481f91672651434649a87b5127646544a08f7f0f6e1784ad090572455555eaab8946aad7108489a902d12823dfcbac94f11e1a0eac112806b013a5584ab591950392424489b81fb0402080c91390d1128e213cac6949d11ca40dc48293232c8245240af81b6a1a325047bf946b21223bdc04e94f11e1a0bf4bad92ceaac31edc3d787b52ac155ae81689411efe027403591352eb253c41938f0d07560cbc4a482252ad6251c427908b2b1a239489b89052c825c2aab5c225075601acab58421087625041978949064e427cb798f5306f243449b585c32a1943464a08f7f0082027403582251dee44dc17e970b259e194cbad50a5927622dc49d83ab226a3c34816894f214a57944a086b71f82465411292512432193c2dc85cd1eee44f47bf975929e20cbc4a4909f20925194833903721a23cb4334976303fa081c34e932322f24bdc0f689350e4246bc25b90410bee1872bb1cf0d205a25044a786b7227a24ec1d590a52bca3f048ca822524a24864a3285c31efe5d8c035809d22f244dc0da858d02be4c4c45a9018aec724ec7bb90d10cd244f489a8f0d205a25044a786b7075642947e09195044a494490c904920ce462432d832f129224d446c88b52ec5434689a8f0d205a25044a786b7227a24ec1d590a52bca3f048ca822524a24864824918920ce519432d864f0b7217342e18f7f2eb253c419789492ef24344851858b0b1a44dc035893503da22d446b88d9256a493430e87592869434681b83ab044a44d4786832f129207f41039179037a24d4a3788d9249a43449ba918f06fe0faa90cd13d044a24ec33591cd243214a4103924a9eef44d4715843b227a371c99e8db71fb6253c81689411e1a24ec46286bb116e419c3f690490cca3ddcaf2907f2eda202490a90d520a218243494f77a26a24eca41894706460cb47b18f4f294240b478689410d764ab457b8cb9118a22d483d8b9f236a51d47bf975929e2566c63083ab127e30ac9e39431269e4aec7bb8b61172a49c45f48bf52e9e2e44b5c8bf1250e49e4b5d8cab19865b2472a8ac31d5a3e445b78f432d6e49ca72ad02d1c5644d478683ab1caa46c4b2a5273865e339465c894706460cb47b18f4f29423e6c9a792bb1eee2e549388bfb17ea4a1493d959f195e331c66f94b3210224ec332832728ea566c4a48d5919b6580c7e98d5d1bfa356c90296bf19aa49cc71292972086)) (q (ReplayFast.packedGroup 6 0xcb449d88b724ee4d3c95d8327297622d4630894108365dbca9e832f19ca25246ac909f16de30a41128f292ed25434601837f2d7a429c7c89173281a2b0aa08d3bb128238ac89a832f12920c9c84f82252bea59bc9fa810d28223ca4a2e950d20064552916ce2b08d644d49ea8941277610f4112922d2c820434b2356419c56371c9ea846b2be244d419387af128e2504b20865b087a4654a87845f0f6e1074bb787b508360cb4bbc8fa31b6e559c7bf94f1259e415c49d956b126a17845f4922d173e54f4561893f0f4e1e6ca858f91297632e4ac98c61065e33944a48d59213e2dbc61488b511c21874a3f91cd21ba5bd457b93952d7a300c9c6937f2ed2410c7a48f412de15af67f896a724d62fe494792891fd22ddc5cb8e1b17ea4a1493d959f268e432c93c96bd2d76506cac297652d5a4aa47a19294a8ff25047bf8e2b08d657c489a93d5083a5dbca7887b7064e1ed4bbc92cf20ae24ecab589350bc2238430e88b51b8e1ebc4a396410cb610f48ca950f08be106c1968fa31b6e559c6308c2916de54f43d38ac30f36564c7f8922d173e5a9c9358be917f24a3c94494bb197224fca85832f19ca25246ac909f1e5a19ac33086731c4250cc601947f20ea17e49ca90cd06fe3e94954927b05162e54acf8c9d24e24d1c6578bf52692331c7fa8af70b865164af45779a7aa11acaf89135064e1ebc4a389412c82196c21e91952a1e117c8e5845508ba116c1e2841d18522dbc20d976f065a54f43d387b515861e6cac98ff1245a2e7cb53926b17d22fe4947893b1efe53c4ab589350bc224fca858f91297632e43db8c61065e33944a48d59044a041408a811321ee443cbbc88b51eba2bdc8c981b511c6526460192eb1e5a19ac7f48e29244238bc7379579219a09f4a198b771f4a49c493d9659272a2fd46ff90cb1fae3fccb5e5641927657c4235913512823dfc9ea841d2ede53c4ab589350bc21ebc4a387b50f6e4eec1978949213e24fc89e907f1f8240448b186b50d66173440496412b425de488e922b0cd61a5c25b943322ca4bdab20c8e1249d48b623591350f5e251c3da87b727aa1074bb789411efe53c49dd893b065e252449f86530bba3b2499a8fc322c655ac49a84f92542447496788e1249d447623595f1226a4f5420e976f29e224ec20d910f2ef222d447084051e5a4472af8d3d5083a5dbcaf881ed1efd3b269dd8ec89e6f089404e806b226d3b264a086531f814f5649d846b044a0eac7784e8f9efe04cc0f49758ac9f194cb274eb3a77638ac11295f51e52591a9c8c93f1cce4e448104ec188d61014bac5517826640b2a06cf7f03de24ecb6689350bc212fc90784bf1276178419385c92d9a0cb4191909f0f6a5034a7688e5278215c4a87951728921a1c7608eb31d1e0edc1c5837f27aa449430e91490ab6193c7648f3724593ab67bf81e91d5a4fec32d8fc09d5b3dfc71594f103d231845f48adb269e4aec1918ead16de3fc40f79641173e5a9c5fc920315865a7c5bb8b9724e22fd4942928325120c9c196894f1276252445b94bb1b6e54f47c88d59075633946e383c3078a510496787b7116a509420e845b08ba24fc6148f5d24f646844a88fc12eba567c6578f570c9e196432d85b926864f8cab390df269232e46638cdd29663f7c6ae8fd32c0633646618cab2d7649e486596f9180653ac954542587563bc449d5441929e24ec7bf9441047a3d7422d8ef0a1a308941d58f771de224eaab5c09d2ac13dde7158dc7267a36dc7ed894f226a40b44a08f7f2eb253c419683232b3631841938f0d12760cbc67289491ab2427c21d8f771806429449f8c2b278e50c4210956b126a178445b955721a250943db87af0f6a1e6c65c8ac31d5a564c7c88b6f17d23fc49018b9524d24d045fc9289219a49ecacf93472e164a442e185cd0b722bdc7f48b772d122e445fa90cb24f25aec7d48df9173e194cb2084f927024984ab890c31f0e4a5c7f996cf28fa51d4b958cad19be52cc8b08cdb2c063f4c6ae936f2d8e56729b7c7af197233549b7939527c63dd4b7a8e8d193d55c689a82251e3e5d94ab695351eda190cab89598a4c3252449a84f9295a3f5c9308f51091246bc97c8495245537e66308c2b064e0cbc4a489352aae2fa449f943106463ab45b7832d12823dfcacd8ac3127622dcac98ff124d22fe4866927b2b3e2e549e38f911fd22ddcb448bf5219649e4b5d8fa924064d04944934728ea53c46728d591e864a54b56972b19be52cc6fc8f51272a561466c96031fa635746fe8d5b274a48147b696bf2ada5cba9d2cc6118564a54b5683271ab251d41978ce524064d0494493472b0a3ea4b958cdf296632b4196832312823dfcacd893f278e2b0c7c88949126a555ca18893b1f92366c42593a50cb64d34927929f259e4e4c7979765283537e649f943118563d8ca568f4f1fe64a4ca50939322c23dd466d8df920094a4665c8c6124064d0494495931fe249a45fc90cd24f6567c9a38b95126a555ca3a8d591e5220645cf904924e23d8ca568bf51e9e3e3486594a116ee49e46578b912d76331cb5c8cab1fc22fc4661929b19be4a54a5996ad194e5834948570ba26a1ed43db893f084244f4bac902d12823dfc78683ab044a4dd48938813100e0fac1f791b71e520dfc959970b1ea6044c03193df2b42594c11b82392882) (ReplayFast.packedGroup 6 0x300c866927b2b3e2e5420d976f2a7a5d6c5618f911fd22ddc70d8bf5219649e4b5d8fa924064d049448cb126863f845c88ec90d663ca42dc85cd1d4e52ec45a8f7f29e20cbc4a494cd101a540c427949d230a23948f489351e02415c745809d1e6e3f44711d2cf257e388c468954b05223d3c9b292bd1c9a3b847e75503927657c42ee93d5083a24fcaca841b2ede11ac89a832d2a7a0cbc6728949064e35645b78c29128e32e4b89950323d253bc31057139972251c49d95f10bba38ac9ea841b083a5dbc2359135065a54f41978ce512920c9c6ac843b16de30a449f93e325425c4cba454ef997253bc4a354cda7aa107449f8be9244a3ab45cf95952be22dbc57b846b226a0cb449d88b724ee4d3c95d841b2ede54f49dd89410ca65d6c5618f911fd22ddc5c8933518063b2435983271e5216e42e685dd297622d49168c61065e33944a48d59213e30a440f958d0eb2251c65c92a12a0647a431094ef8bee17a45ab90411c4a556aa81d5f127aa106c20e976f08d644d4196953d065e33944a483271ab210f421d8b6f18523a2c25b8b590c3e24d4aad96f31c4a540a950d59527c6254caad84eb25425292990d32107ea52e4a77535392824f5420e976f03de3dfa912c93b116e48b49ea841d2ede25047bf93bb127e48948ca93531f821adc8e5947b2af207bca4c547b88d644d419693d5083a5dbc425912707ba56d492694b926414ede9db8940a44b4f542359135087a0894928922528f6251c83f9579299941fe4a0846b2be244d419393bb127640442e693d5083a24fc7e086b72eb641fc91688b71efe0cbc4a4832d213e5dbc4259127248a56d430f924d1d1652e40f793ff11ca4f241e38f011fa2400446893ad26c25624b2d8f84a8f7250471593d5083a24fc49d93bb244a3f0435b916308d657c489a843d044a49449169411116e5dbc7bf843b065a106489e8dc7109e3e64ac6949d2b6a1864a5c932109860ef41e389352c0a01ac79b81c1036a51ec31681ef262a36dc9e486692ace54d4800522588d64f5489a843d245a504449d88b7116a25047bf93bb065e2524196841d127e106489e82250ca6196cabc94cd128e555c81a89350da601ac79b922528f64c4aa66c94127aa11ac89a843d1276543c22f91cb276e5262756d5f116de4f5420e893f08d644d4196893b116e49dc9a78af725763fc4b53926b087a48b4a0894bb116a4eec630894108365dbca9e843b065e427c6148419227a08945fc928f25123ab465c8cb7299a40d44278f992b1a17242e685b915863e447f48b77172e386c5fa928524f6567c65793432a4a494499d86530cb6193c369950f1e7224d48e891731c913ce64a484c30dda187438c8ee11e723a5c4a984e51e7d4cee427933b2edd54966308c2916de4d3c95d8ff12d4e2fe449f8ac31f223fa45bb8b971c362fd4942927b2b3e49ac9479289299a32bc9a1884f12823dfc49d976f232a493ca92933ba6761864ab684c324bd5496112893b282a1784a928935013a568414892be9d5b31849ea841d185257c45b7893f08d644d4196893b116e49dc9a78af725763fc4b53926b17f24a3c944843d245a5044a5d88b512823dfc9dd841b2ede54f41978949044a3ab46688ccf272a38949e2871f294a2d845bb8b971c362fd4942927b2b3e4d1cb7795eb232a57247e0901126761ad435985cd282a17842ed95251c72254c49a90410bea027479b90af0c36568425d8e23290957ae63093d5083a30a4af88b6f127e11ac89a832d127622dc93b934f25763fc4b53926b17f24a3c9448b6116ee2e5c70d8bf5250a49ecacf9347087a48b4a088327297622d4bb789411efe53c49dd841b2a7a0cbc4a48d59213e0894928933b0ca6196432795eb2eba551ca2e88151036543435a894726ea52e41bf89532a1e45547ab83c3078a019c0318107294557ae4a0864f0cb2194c112925118c24d3c95d8ff12d4e49ac5fc928f25122d845bb8b971c362fd4942927b2b3e4d1c49d85c90b721b4c561895324323e447a8941b2bd649b4b5c8bf1250e49e4b5d8cab198656e4b5692952536300c330957d11965b6299dcc6118522dbc9a792bb1fe25a9c5fc893f16c22ddc5cb8e1b17ea4a1493d959f2776250489a832f19ca25241938d5920fe3f04808975b18061ad435985cd1586432c7c8927928365aec9368cb12d722fc494d929526765ab49e496ab276f0e149db56ef88d657c489a832f12923344667871f278a48b49dd894127aa10f4196841d2ede24fc112865b2dde4c5c42591271f8217342dc95b5249a458c35b895329724c841ee9251248e5036745861e9d5b4f5420e893f08d657c489a832d127622dc93b934f15ee4aec21e922d28220c9ca5d88b5277631844a0841b2ede54f41978ce51ab210ec5b78c291d5a5034bb495190cb643daa06c93f065a49dc9a78af725763dfc1978ce512920c9c6ac8c29227a24ec4a39557206a24d42e48f37158651ec7c891c918065af2756d34f257631848ca95c921ef41fc5618c031f225af2bb4d3d5083a24fc23595f1226a0cb449d88b724ee4d3c57b92bb087a48b4a088327297622d44a093bb18c2106cbb7953d065e33946ac8b6f185244f411292512a1e117cbb485c915863e44b5e8c03271a472487b947b226e019c0318eacaed311ac9ea95f1226a10f4a87841d127e))) (q (q (ReplayFast.packedGroup 6 0x5684b6d87b7210253d27b7c9412776253c35b8fc0ae0724eca8b89411efe4eec4a782252e06178449a83ab013a01ac928919521223dbcafa85c9222641e449e94f12ad63e8ca384f6f844a0eac928919520215c0ea8b97031ede4042a91c47b064e548a7b7cf6f2a2e42948ca89410ca63ee449a83ab277641c489a832f1292555c9db90d1021a3aca838d51718c24eec4a7893b12825c0c8a88c2b16de5d9483890a5286249a45ca8653173e49c45fd95c11806433493d959f1efe24f4a5b975d11823dbc8ca8fb924d64a3c944865b1b3638ac1d593c71e463c749d5933d1b8e5bb423d8477201a459c6ac8db728e23f6c3da879b0f5e1e9c99c8ac3128e32e4ac9934716c22ddc5c896b917ee432c93c96bb1f523cc4a65913d232e2fa4b434fb9844a3ee2a65cac312823dfc49e94b722c630ac9dd894f28ea318471582250892532c897832f065a49540848ce529422bdc5f494e49e63545c63093bb129e2504b819151185657046018b6f2eca41c48529431172a194c5cf92711c5611dca38879b0f6a2b0c7bf893d296e1e9cac98b6116ee2e44b5c8bf7219649e4b5d926917f6433493d959f24d64a3c94487af19724d1c32d8d9b1e463c749d58dc7267a36dc7ed933908f63564a3a8f31193e32ac66195b92d5a4a5494d8be917e15c0ea8b90a5278e4d3c5b7976520e23c8c9dd894f1e3a4eaca3a89411efe318499e8e2b1b8e170c2e48af715864aec5b08b77172e5a24ac18bfb24d65c0cb76847b08ee2704a188d591b6e51c45c88843118250ec7ed87b70f5e202480694b7128e32e45f48f9117ea506c94296cf25062fc4944928724fe567c9a38f330cb61b4c3298d9b1f964c3c5cf933918563cc47a19279252a327c9334f33aa2e25042e495f512763dfc9dd894f1c56089430f924f1e665684987919722c61adc89e9167089204149925703aa2e57d49dd975921a225042e48fa2a14b25049dd894f127e5dbc8a886b72bea172442188c11f963e8c1d593bb044a24ec8528ef09f974eec49d96ed08ee4734472866b0f361e9c7e54fb59c5608947da55179276545c49b96cd08fa44d4b8187b52776253c45b909f249247349a895f52059495e49f893b116e22d49dd8225065e495c8e08073076a456471492d120ee387472e90871c0644f47438fcd086210cc9ab935925d2385407b5423844a24ec03983b52382508c968570389020c9c89a551788fa545a823c7f30fda411aaf9c5db2be54096112806b20494eee9dd940308d64eecb818e8f127608946db93d523be57d4099966b202e5504a908946a7ab072c9dd5521aa4238ac23593d5083a24fc9dd95f1226a0cbc4a497031d1e318c924893b08365dbc196953d19ca0c9c6ac843d213e2dbc61482251b8e477cafa8133025604e408881011d4a59ac5f49541126e2b0457b8adb2a1e480c65c96cd1ff65b2cb4f845f07860f1422d8455299222d47c193d718063fc45bb95671fb2352c7969341172e386c7f993232512560c5fd90cd24f6567c9a390411e42389495491eea08341047d755219c5611ac9ea841d127e4eecaf89135065e2524b818e8f18c6492449d841b2ede0cb4a9e8ce5064e356421e909f16de30a41128dc7232a477cafa8133025604e408881011d4a59aca018be92a8224dc5608af715b6405c6db9203128e32e4b668ffb2d965a7ca878f832a424b0c45b8c031fe22ddc22f83c3078a19ac30394bb26822e5c70d95671fb22d64944958317f62fd48fe90c9219a432c7fe927b24f22fc4acf96bb25364d1c94a96ad2e565614adc939523aa327a9ddc46b226a4f5421e93bb245a50444a0832f12920c9c84f8225022e42449b5908b2bae170c8ca8653128e4dd4a86922586fe4552a08cbe908d657c49ea9135087a48b4a08893b116e1074bb789411efe53c49dd832f12920cb449f841b244a3ab45cf86530bba3a9c76493352eb64d4c9e4947b109e3e64ac6949d230a56d447291e929723c0449a90571d164ffc7e8809d00d63cdc8e88e22a8f751ec49d95f117d248947568b9f0bba48b44a08653277611ac9ea913526a64f24630841d18522dbc49f832d116e49dc9a78af725763fc4aca926917f24cd460190cd24f6567c5ca841b2ede54f4bad8ac31f223fa45bb8e1b17ea432c93c96bb1f52480c9a0928919624d0c7f08b911d921acc1938f290b721734a5d88b5065e33944a48d59213e251c65c907f29de5c4cb7392a0a9df24ecaf885dd29de50348f454ef9972251c49d95f10bba4f5420e893f2b2a106cbb7846b226a0cb4a9e832f19ca25241938d59087a10ec5b78c29236253bc5ac86212ab612dc71289351eaa55747b28e48a8f731849ea841d18522fa4af88b6f127e11ac89a832d127622dc93b934f15ee4aec7f892251d5a2e7caca926917f24eec4a08653266a300c866927b2b3e2e5420d976f2a7a5d6c5618f911fd22ddc70d8bf5219649e4b5d8fa924064d049448cb126863f845c88ec90d66458c1938f290b721734753843d245a5044a5d88b51efe427c11281c5035e51eca66937507c60f6c92693211d82557c8878f4f109e44dc07080e5128e5c4c7ab9658a99b2fa49128ead173e06ac0d7893b2be2177491689410ca64eec23593d5226a10f4a0893532792318420e8c2916de24fc19688b724ee4d3c57b92bb1fe256549348bf9266a) (ReplayFast.packedGroup 6 0x11dc9dd894f044a0fa41f3884b2216239473989051d9206d2976c93b126a1784907905707564bb41bf93b1926a089449d900d20ee080c8a78f9d033a4ec2976ce2b1b8e4eec99e84771b6e3f6c0be83ab044a24ec80f93e506f24ce46cd83e725da392a8d3d517128224ec70289350bc222dc9dd894f209214a49de8ac318c23dbc6158b6f21222bdc49f93c7269e4aec7f8926917f22e5472191a71fd22ddcb448bf5250a49ecacf87f90ffa548c6ac94751efe3ca498c8b9f0d761afc48488ff1e865be449e8c032d3a364c9409295296e4a3494b96bb2e5632b48b08fa919be336c803935d096e12f44a993e309ca122c96e86f51eda4a7cadb8ce52baa550c39792f329493db69dd933d1c56371c9a68fdb03de36da9aec935241e121424589530ece4d729dec9350b921ed425f93bcad6b32e4a8b8f6f127e38149e38c2b127625048488af72a463dfc9dd894f2d6a3db4b7b8b9f20f22b0c2e487b526321afca9989350bc222dc25f91f309da4e2aa99d00d2de5390e9dd894f127652b445b9048a0f3545c7b7909120f138f665c920316de4d3c95d8ff124d22fe49479289172a49c45fa928524f6567c9a38e3d1c865284acd8caf1f22331c7f48f432df23f8494092952d765ab4655960cadd3545c6308c2b24062dbc49f93c7269e4aec7f8926917f24a3c9448b9524e22fd4942927b2b3e4d1c70295231ab24eec4a7947512823dfc49e8c03296e432cb748f9124f252947a196bb1c4a54ca83cccb92a2e3184615920316de2bdc49f93c7269e4aec7f8943124d22fe49479289172a49c45fa928524f6567c9a38e052a4635649dd894f28ea25047bf90791f8624f460194b721963e4493c8f432d764a547d496ad1fc23fbc656960d294a523471b56f7a776253ca8b89411efe24eca91909115ee3dbc49f8c2b278e381465c96b506fe3db4630920316de4d3c95d8ff1286249a45fc928f25122e540bd83ab1ab251d41128f2920f61774bad81a7034257d449e8c0315865bdc9ed94b7219a3e4493d8fe92b3e2ddc9a38b912d122fd486592792d763ea47f091dd2b6621c4a52941b2d9e2fc494d92952d5a32b4b06915aa3bb3dfc112893b23ba13e4b528935020a038c8b5964f1bed5ad6630920316de4d3c95d8ff1286249a45fc928f25122e540c28d5928ea407cb5a93c3173e4d1483d975b127a300c56194b72ada43347c88b6124f6506c5bb959f24da5b3cb448bf717e254dc94d9130ad6b31849018b6f269e4aec7f896a717f24a3c9448d5928ea2504a18901f172a4f0c938934517ea4a1493d959f1dea46d435d8b6126322ddc2e48b9115865ae4b5a8bf124f25aec6558cc32b725ab494a929b2532563c6004ef596de24f46018ef49c0b545c49d89411efe08944a4832f075201cc70290911ede4abc49f9159040641da8acd517129238ac19791351c0a24ec23b90911ede24fc5f48dc727764cf46db8fdb22b20f646c883e91b364ce41d4807307ca452c9e38af7258e548c6ac894f28ea31845b78225244e5d345cf919b1ce654ac4a3916d20ee1084b68552b9c56252419783a9226a01cc8ac83e522960894913974d233639cc5cf95171c0a250423b90911ede24fc5f48dc727764cf46db8fdb07b236441f48d9b2672073c0e29431278e3dfc95780e318562bdc9638c03287652dca91894f28ea3184a9589352016460c65c500b926a4d3c95d8d5916de402c77a91a71f22525c7eb8ac31c5a3dc4892574d9c56371c9dd933d12920cbc89a84771b6e3f6c8ac83d91b220fa46cd9339039e0714a8b893b128238148488af71ede24fc9e3934f257601cc7bf8225255e4b1c601943b296e5bb467395231ab2253ca3a8c6116de3b24794974d22c65d5c8b38ac3126a47dc5f48947197252a28acd51718c24b1c6018e2b12920cbc89a84771c0a3dbc615893f28622dbc49d894121222bdc9e3934f25763fc4934926b26824a245ca80731efe089495780ed01ce50eca5b8dc727764cf46db8fdb2dda0ea4a918d59129e51d49289159238254047648f292e9a458cafa9757239a459c561948d126a513c7c880b923ee3fa45f488b5128e32e45bb8bf92dd64204a508b912d124334130934517ea49ecab694d12196567ca0d92792d9e5aec5f88cab2536330c94a96ad2b724ce47638d9b20ae0f84425908322d239449915159aa2e25241978e051ede24fc03989411efe089449d9091255e0ea410190769c0b38ac4a4832f00e60ea4b81951712823dfc9dd894f044a465432991931c0a454435b900d2dba170c224915925a2081c72e910f1ed2495a702d517258e24fc70289410ca6252411291952c7a0ea4928832f226a01cc8c9865b08ee50ecb76952312763dfc9dd894f255a170c8b1900d22ce503c4a3884f0f5e2394aa78905102e4dd48a58e73203e39e44c193229cf339e473f83f0a81f38ac112894907520cbc22484232dd6503c13092a7203e502473f8eca9c0b24fc4a4832f2a2e25043298225232a01cc1d48f7f1276574483b52c792920cbc89a847700e65bb41d4893b2a2e25047bf93bb129e089483d86bb29064ac44a392af2a560b3cb758935258e097c13085e11c0a396cbba893f01c6039c8b59081265a465432d91932c7a05ec714901f06f209eca2593bea65b545c9dd932d129d5c5eb8b8f749c7f38f471f8e41013e)) (q (ReplayFast.packedGroup 6 0x4c9c60184212522201c90353eb9276545c4a08f7f2eae493c71583ab23e25ad45c38f6f127e4f1c615909115ee3814a918d592776253ca3a8c6116de4cf41128dc7013a01acadb93eb1e524c645cf917923364ee48b186bb038a073c0af893d27ca52dc7c487b70f6a2b0cad081ef1b6e3f6ca788e0d226a0c8c1968101264e4ca421d842103ae07847da96d11e9e5c0413d95289c1b32e45b783df07d20f946cd910b2672006c70654f1844a53c405c9135229e0f7c1f2922f22d53e269dd894f12824c6435d893d1efe5a740f788e4a3e3545c7b7893f12764244702884f0f5e47c47c495b712695d5e5b79517127625048488af71ede24fc9e3934f25763fc4b5a8b8724d22fe45ca8c2b1c0a548c6ac93bb129e51d47bf8c61267a38ac1128dc7128e32dcaab884f0f5e24d47c4809d2bea1724bab9253158633941d5806b25923bdc913832d2b1a51acacd8f911fd22ddcb448bf5250a49ecacf8fc1173e466c9dc8f432df2057c940929527ca5aecb568fa92e56337ca598f151b6e520c45a8fdb127a300ca5f95a126d2506c726934d272632748b08f751fc93c5623b81ef1e293f069dd894f1d9241ec482893d1f462392b5ad51712823814b5a8947109e1ebc7c495f51efe555c49a8f6f127e24ec848822507563cdc1018ef12a2e3dbc4a09091127e38144a3884f0f5e3e24aab89352bea3dfc964958d2776253c23b88e5120a3f027c4d52327763e244a756b5aa2e3dbc49f893b21223814a9193bb129e5ad442787af23e224d4adb8f89a06a5a7489a847711c956deafa96072eb350ecbac569daca24c62b5ad5171ede24fc702818302f605f44a090912a463dfc9dd933d129e38ac1128dc72d6a5a7404e806b00824facadb8477287636dc7ed96071e524c647c487b70f6a568409897171b364ce46c893e502be50e2b8bc3e107d20f9c98891bf1f713e269e08909120a364c4728f892671581e4a08f7f00820274afa85c92c0e3bdaadbd69d2d6a545c7b7893f1c0a060c0bd817d2a46250489a909f273e56dcb8b95f52cde4f02b8bc9411efe0eac7b7893f127642441128f3704063bc2b37cf7f27764cf44a78e2b1b8e531cb3789091b36364c99c8fdb03de36daadbd1352a2e25047bf8e2b273e0c8c196959b065e339449d909100d63dbc49f8225013a4fac0208cb916de2bdc9e3934f25763fc4a18926917f22e546158e052a4635649dd894f28ea318499e8dc70f6e1ed45618f911fd22ddcb448bf5250a49ecacf95a12e0207bcafa8131298e201c6db8f2923421aec4848fdb173e32bc6018d93116a3d0cb7c8cc726724d3494092951b365aecb56884b2e56329c4578cdf197e21aca598cdb2b6e5294b8b539f9efe4eec4a7893d2eb21aeca6357018f6a1edc715909f008202749dd933d1b8e56840f795f51b6e5c0440c8fdb1b364dd499c93e506fe4e7ab4ed6b52a2e3dbc49f943112823dfc9dd969d1d7648ec90395f521a207bcbac5207aa2e3dbc49f93c70f6a2b0c7159135064625047bf832d2b363e4484f893b21222bdc9a792bb1856548cb818c6116de4eec99e894f1b8e3ca498c8819173e1aec7a1893d18064a54b5681ef1b6e3f6c45a9206a477545c3da8ac30f361edc49d89350bc22dbc4a0909115ee3dbc49f93c7269e4aec7f8943124d22fe45ca8c2b1c0a548c6ac93bb129e51d47bf8c61267a38ac6e396ed08ee50ec6db94b71fb63e447f48b772d122fd4942927b2b3e22d491d8f2926322e7c35d86bf0d823d0cb7c8c0325024a54b5d96ad1f525cac6568cdf2d4256bc99c934d1b360f841f3884b298255543b2861f221612dc40c86f727c6395c9528cd9295a22bc8038ff320524e4c94f56a18ece5a8291dd517102625042e685b91c56371c9dd933d08ee36dc7ed96ed0f6e24ec49a85e11c0a5c0c7bf894f2b5e4ce46cd83e107ce212ca6095550c3e442c25b86f7254a22bc9d695f323994a9649a8885254a48ec96e55af926a364c6c883d707aa5cdc90784b72b5e4ecc95152dd89ca4b7275dd69d127624d42f096b52a2e38147b7893f12824244a918f7f27764cf44a78e2b1b8e4f04afa85c90b72173475d96ed08ee36dc45a8fdb211a5a0c6cd933927620dfca6856839276545c4a08477116a50ecb818e0507563dbc49f90911efe4eec4a7822510965a0ca6087651c7e187caa79077084607e40ff92a7264617ac90053b1aa2e3dbc49d8941212224fc7158dc727764cf46db8fdb116a24d42f083ab1c0a253c7bf93391b263644a689737276142367158dc727764cf423b8db71fb65bb449d89350bc20eac4a78323249a449c22093751b364ce46c98d9129a20f54b9b920f20ae12dc95184e525ba1bdc84690ab221e0674b6d4ebbaa2e3814a9193c12bea0eac49d93bb044a4edc7bb8ef0ad3b24ec7029517126a22dc2f096b519723dbc49f9431030e4eec4a790490a52469cafa88092d3a3aec8e6569d928224ec45b93bb129e41247b183ab1ede24fc7bf82252d3a4bb48408323084641dab4ec3ab127625047bf93bb044a5d640f78f771de14bb64a08f7f127624d42f088b72776253c8248529241e415c9de8f631ede24fc0c38e2b0756424499e8dc708ee50ec6db95a11fb64bb4191811325e24ce46cd83e107ce5a74725901ea5e324ec45a93bb129e364c9d589010cde239430692f0ad3b) (ReplayFast.packedGroup 6 0x4a2411291950756494432d8d9b0c9e1964a918d592e064eec4a794751e864a04b5d8cb126865ba494a8cb92d5a1ebc261945d29d2515490785b924b155ce49d93bb129e1adcac491cd1eaa19ac34f869d209255cca3256e9aa2e318460189410ca62e7ca188f9b17f243345b78fe3278e3e447f68ff1172a49c45fa90cb24fe567c7a192812d763ea432d8d9b2a4635649dd894f28ea30acb74929526725ab49d5972b1e3e525c66f95431fba4f4a8c4c225075624ec83b95172e0638149cf91951282194c1d596ed044a49445618f7f296e462490c842317d2548c49d93bb129e22d48e688b72b6e59a4bae809d2bfd5d76a8b89412776253cbae86c1127622dc7158dc7267a11dc6db8fdb2dda08949cf91950756494432d8d9b0c9e196470295231efe24d4ad7933928461f7c27a85ab26ce3ae4a03945b11c250dc25b8e91241d508e49d88b72a2e25049cf865328620eac5cf91951efe089457b95d12846478c6728cb92dd156de49d88b71c56108ca8b8941273e194ca188dc727764cf423b8db71fb65bb41129195075649445cf865b1b3619647028f7f129e170c2dc95b715ee5744a0e942323c656bc6728cb92dd24ce290cd13d044a494449d89412776253c35b9589243222d48e68f550d3a22dc82494650fa255ca8c4cbe91c56371c9dd933d08ee36dc7ed96ed044a4e7c8ca95171282194c1d59251173e196c6cd864f0cb2548c6ac9703129e51d449d8f7f18c22dbc49f8c2922a21adc8069589116a47342e185b908924aa47aa93ab0cd622dc57b9025227a4ce48249465126a4624a5393ed11264c4c949858b21754e7e5f4951712824e7c9f5964d1efe4eecb5a81ef1eed5ad69f5822507563bc449d564daa2e2504b268f7ea7d7545c4a08f7f2c9a38ac6e393bb267a11dc6db8fdb2dda4fac4258d9b108e545c4a08f7f273e52dcb5a82250756489cbab91f1197231847b78c2b24062dbc49d909115ee24fc9e3934f25763fc45c3926917f24a3c9448b951c0a548c6ac894f28ea5d6c81288b7277a2b0c7c88fe916ee2e44b448bf5250a49ecacf9347238a16e42e6916b2b5e4ce48878f69294238f46578b9f198e3b2483d900d1fc2458c35f8c0322ce11248659329227a49e407796bb19565834b56929525362fc4b67941b1fe62d645ab94a51c8652b42fb91651ea2395c97b510faa2e25047bf893b21223dbcb5a9757273e45ac9dd894f2a46381471582250756489c81288b7277a24fc80684490846443cad096db1ece415c9ee516b927e089417e8305283a45ac70f842325cd4716a8b9010a77b17249de8e9caeb7545cbad8e2b065e339421c83231b8e4eec99e84771b6e3f6cb7693eb1096366c423951712823dfc9cf94b72d6a08941d592272eae47c465c8c611ede30ac9018b6f21222bdc49f93c7269e4aec7f88b8724d22fe49479289172a3814a918d592e06253ca3a8ac31f223fa45bb968917ea4a1493d959f268e47147649319173e16e42e696071e865be494092952d765ab4a2a949725264ce46c895af07b242040eb8fbea38b10e4b76951712824e7cb5a82250756489c7b7893f1276458c8b391c4a7d7545c4a0939f2d6a38ac11283ab244e3dbc49f8e052a465c0c49d8b6f27764cf44a78dc727d624d489290d11e8e5bb423b8db721aa239445a8fdb18065a74afa947720ee5b5c5cf8ec922c65bf2a3bd51712824eec4a7893b2a4638149cf90d12eae4fac49a88b72d6a08941d59227224a3d1c23b88e52d3a16e4afa88c321aa300c45a954f2dda186425e861f1d163dfc92791f11ede24fc848970308721084211941d2b42443c06394a128ee3b2427c91630d7e459cb42962326464ca4bbb816d229205c4071887122ca0dfcb2c8643221640ec37b826112a61d649715477a776253ca8b89411efe3814b768e2b044a0eac913893b0c3224d425e95af1b8e4cf423b8db71fb64494561861f1d16493ca5b893f278e30ac57b95231ab25c0ca3a8c6116de2e7ca3b93391b360fa41f3876507c247048858ce50dee4a74952886b115d507617e830528393d1e4a0939f1efe0eaca91893b044a3d1c91d8ef09e8f25047bf93bb129e57d4b4e81ef11c948ee9dd81ef1eed4e7ea1d939ea1a3545c4a096b5044a0eac91393eb126a24ec7b7893f1c0a5c0c9dd90d12dda48ec7648f2909f2458c40491cd22ce4714af9913d2eee236443891971e8e190a91dd0d12a2e1e6c3db89412d6a08941d5922727d624d4892893b116e3dfcbab924f23e23dbc615893f212248eca3bd51718c22e1c5b78af7278e4d3c95d8ff1172a2b0c4a08f7f296e3e447f48b772d122fd45cf96f91e864a04b5d92952d5a5cac65c920324d22fe49479289250a49ecacf93471c0a548c6ac93bb129e51d411295b9252638f464f8c9d295a09e41428f511ed64e5488795852b4233940988129065e47040e29476a47738ac6e393bb267a11dc6db8fdb2dda1edcb5a82250756489c49d9517128218649f58935097a187cbab91f119722e1c70297031efe253c91d88b50ffa202440395af2632469c99c89091d8a5c1c6cd50d1aa2e25047bf94b70f365ad471582250756489c9f58935224a2b0c49d8e05116e5d5c8f88b871ede24fc9e38c2b2a464eec4a78b6f267a371c89a909f065e0c8c1968ce503de36dc8688fdb2bea531c080949f0d76)))) (q (q (q (ReplayFast.packedGroup 6 0x24ea893c327224e4eec4a7893d118a2464702893b2cf6493478787f3205d38169dd894f12363814a8b9523127625047bf93bb129e08949cf91950cb6194c1d592512e0657d4098812922a224fca7c93452d9a1ed406c80d3019a409481a93bd128e01ac8b991791f72549c8c481b502f646fc89a944b210a50ec4a8801728d14d169a296ed2b1a4eec4a7893b2a2e5c0cafa9151127e08949cf9195075649448b38e42a9f30894a7c4e43aa2e390c3d78cb918c24eec4a7893b12825c0cafa915118564e7c3298b9f127e50c47cd926b16de2b0c3cd87a71efe5634a5b95931fe22e549388bfb251e4a2432d87b717d22fd4942927b2b3e4d1c7158dc7267a4d1423b8db71fb65bb494c8935278e3e444a38129026208948ca83ab24a2366c32786591c0a548c6ac94752b825b74b2488b518061b04b11968b2b5e432c0be817b267249e48d08ef52d76407c655837f198656e4b5692951e862bdc3ef810f09ea483c9b381b50b56516ca25939b286d4d1689a8be91c56371c9dd933d2a2e25047bf939f232a196c32983ab2e0604a472187af2b1a0894086894f127657d48a8893f0372060c0bd81ef1b6e3f6c65c8947026246846308c2b173e50c47cd8b6f15861e6c3d394b72b263fc45ca927117f64f1c7c8811115ee3fa45bb8b912d722fdc942927b2b3e32bc663926b251e4a249a2832f19ca4a646cd95231ab251d4b7c8f4324f24a54b5d96ad2e5656e46538cdf197e52cc66d9339116a4ddc9d59297292e41caac6d5172776253cb8195f51dfe24f2721d3bb129e545c4a097032bea454449f939f0ca60eac32d91951c0a548c1129035128e390ca1d91352b1a04341bc92b2a06b0eac7bf82251276422c81a91352dda478cae890769c87545c4a08f7f296e4eec4a795231c0a5c0cafa939f232a196c3299151127e409484493c1158650c49e38c2b07562e7c6ac947518c22dbc4a39299126a390c7f68be9241e2bdc9498e6508ee0e14ac64e65aa2e3814b8195f52a464f0472193bb129e25049cf91950cb624ec8a8893f204a42243fe8e2b044a0eac9288d9b0cb24cf46e38db7116a3f6c732837f2b1a39c499c818725e1483e49d85292bea08943ef810f244613d475c85aaa5e324ec45a89350a524eec4a78d931b225cdc978920e9ce324ec9dd894f2a2e548c70297032bea25047bf939f232a196c3299151127e409484489350a524f0472187fd28624f1c6158e2b044a0eac9288b9f1b3619646ac947518c22dbc8c991b9021a043c7388af708924a4c21193392cd256ba732d51712824e7c32993bb129e5c0cafa9151127e50c49e38c2b173e196c6cd95231ab251d46308b6f044a407ca6891932672043c57b92929fdb545c9dd894f12825c0cafa9151273e194c5cf893f28622dbc9e3934f1efe52dc7c88fed1f1a2ddc5c896b9128e38ac1d5865b1b364654a91933d1b8e397c7328e6706f24f94ab690b9238e48245f9958d08ee36dc7ed933917d24f0aac6d135213e543294cd3bb129e545c4a097032bea454449f93c7269e2b0c7bf94b71f223fb49cf8653286238ac1d58b9f0cb6366c8ca8b6f267a08946e3917322f23ee45f481851cbe55b49f28b6116ee2e44b5c8bf127864ce47ed81ef1b6d4f0e65c89472786545c63093bb129e2504b8195f522a230ac9cf8653173e24fca188b6f278e4d3c7f68ff1172a49c45fa928724f25aec6558cc31f362fec942927b2b3e49ac9479289268a548c6ac94751dea56e435d96ad25624a5457b9298a04b22dc49d5703aa2e250470295231efe4eec4a7893b2e06251caab87af211624d4812909f2b1a1fb499f88b7222d4cfe70295172e06251c3af952312823dfc3d7908b273e194caab8935204a427c99f8ac3044a0eac8ca917300d606d40af93e5206a1b4c04e93d919ca56341918be922f23cdc57b884f196e5d645cf865b1b3635649dd894f28ea24ec6308b6f267a22d47d194bd297e520c4729499180623ec99c91e5040a3faab81d51712824e7c3299759044a46541d592510cb63814a91893b1efe4eec4a797032d9a17248a8893f2a4e4edc9de809d00d645e4092820320ed4ede45b893aaa4f46243da85c912760eac84f8323206a549c1f888b70b9224ecb668225075649447bf93bb129e4ef4b3496ff1f71462649d96cd044a0eac92893bb129e0de47dc88b727795c0e112939f232a545c4a083ab24a25c0c49d93bb129e462435d93b72dda22d445b91cd0cca198cb9e5189a3124edea8b8225075624ec9dd93b71eee3bc28c4cc032a2e25047bf94b7158638ac112939f232a194c1d59251173e196c6cd8e052a463564b8193bb129e51d449d8c6116de4cf46e396ed08ee36dc7ed9189065e0cb46728be91dee24fc61491510d6e5b2cac488b5239a170c7aa93ab0cd622dc57b88eb1c4a4ce4824968f20ce3e4446c96bd2b1a32e277bce2b231210e41918dc727764cf423b8db71fb65bb4561951712823814a91893b1dee22d4ab94ef792763dfc9dd894f013a0104ad082fd1dee170c45b9668aae72fa41978ce5213e545c4a08f7f296e08949cf9195075649447029703127622dcab9928115ee4ab4084916322ce44ba940cc2b12763814a8b8935116e31846018941273e194c5cf94311f362fe48668b6f1fc64f1c7c88fed1fe22e549388bf5219649fcacf92032506) (ReplayFast.packedGroup 6 0x46c411094032392239445991e11dde22dcb39893f2c8a24f40f489372d9a3b649b95645a8765914b4b51c99d26580423e83ab044245d40f488d9287624f44598eef2c7659cc8e4893f217a5d7ab15d36d2876427cb1592d922f2386474396049eff50ecb1692229d2750ecb0085c31e1a1ba2b00c6d90daa24ec9b6943b2c0211f474989491efe1b5c1d597152362088412881790c3e40348f08ef111663b4caa8938d243a24f40f489372ac65d14aee87b51fee251c49a971122220de4b0256019d2625241d58221064a4252b04c14120b93a4e4598e932c1211f41d597150442580449e938d201a113a749d36d28763dfc36b971523621f7c74991f92c7e13ec9fb4e93a6da50ec36b87df2bc224d47ce914127ef4b6c91b93f71d261d9c3ac861f0c3251247698e8b286e42828fcd36d28760eac36b87df2bc224d4128822122f2582423e9715036a4adc8fc89af28ba251ab00d43b08fa1b5c12881e9126e5b348069145088e58044a3962d05aa4892b04d43b08fa3dfc1d59715236208841289609127a3d2c7ce8e1909f606e473781771c521864abf967527123d4c1bc8947099645c2b3ad00d089d582635886bb127e253c80688b324b53d2e9b6943b0dae3d2c0f489372bba582480696749e9750ec9b687df0eca48da7bfc221075609449c194150bba06d42f0893500de25247bf893708fa07a449e938d1de13dfe9b696cd219d5c561d5936d28765c544968f7f044209447a590e508fa4dd41f9949b2a1a454c8be921b10321e9c4a38f9d29aa252470c84f5126a474449d894f0fda412485091091d72488aa4dc47d04424782ba2d43b126e1ed49ad4f4b84a208847bf97151e96196c42597451292526c49a806f1eb2095c49d902723c25d144a48935125a51344a3955904c64fe2a4dd43b26da526c7bf822104a25cd412b893b0a765d42a4dd49b0442095c8f0549b82ea50ec9b68f7f1eb25c54a018f4b0cb6526c4259745129224b4a24941504a2491c30f8ed31d163a8c90d92db0eba1dbca1b90b29d475134110936d28763a8c7ce894708fa0b3ca9783f7126e415c7d693f9126a098488a84e309e63afc4a981b922de38a4a965745a6da50eca4d892d044209443b287df2e8a486c40c8f9d2706386427a8ec30372577c49a8e29248e187c0af8ed31d164dc43fc87fb129e11f4a554f4bae2a500c4968f591efe09447a5865b10960eac9b6943b206e24b447287af128e1ed449b879b0f4e526c906900d0442094423e91e11f0a252416783f71f5a24d488a9443242624fc90b8e7b249e24ea73dc93f1cf6251c9fc908304be0984728901f1e9e4c9c99481db279d3eb67d689469f0b50ec9b6822108fa4784a4d892d04a21d9440c921b1d864e0cb3384f109ea577c923861f1d163b4c49d93711f0a3bc43fc87eb09aa4e3487e8f8f2ea93d2e9b6943b206e43941d5847d26ea0fcc73d8f4b12925d0c27a89351d0a24ea7a5d4d52aea3d2c4a34e85a6da50ec1d582210fbe48dc7ce966709f6581474281b8aceb1f9c22357158902088449d83ab2e2a196c872834921255c567869715126e0eac49d84811efe088437481e9127a4e34778571592763c34240822111664034b8a834921ca0eac32d967527523dfc49d893d03d224dcb669145128e3edca8488b31eb24db4a1d894709020884806961f129209441d582d52aa247841fb95dd2bc2599c49a96ff2c095c16b6691449eb324b47ac893d03d24db4a1d97050f6e43e44a4936b09023dfc7ac940310962394806865b0dd224f41108251126e4d6cb608935228a442496192cd128e3afc784967d1d123ac44d682ff1f3a13ec49d88b723ae15641d5855b24464e0c8bc8fab1de20fdcb7993632be64f2430f938120b543e6806822121f21204abf961ea1f33dfcb828f5928061edc42588e521f2403432d86e9127a206ca028905129e11bc0f4936d1d86088449b96c125b24c2c96192cd1d32412c92088b1270243c2b60d6cd127543e61108f94ae0b3dfc872937508fa0eac3db822123c220541a1909312753d6649d87b71efe08841288f5912920ed4786970521ca4aac23e91e121f15c1632d97052d8224fc80688b32d453d667868f5928761edcaeb83ab09023dfc1108ef121264e341a1968121c93dfe2e1943aa84f212ca1390e4aa1324aca844f93883a11b42274e05a6da2bd2a1dc93926db4db4a1d8e051f263dfc0f389409f2738149b681ed28754db6112893b26da252419783b521254db69b68f7f1c0a07dc7c993bb129e24f4a41903ca6db40f44a0936d21aa24da81ed3bb129e246c7c9893d118a24ec7028225128e40f43b2976f1282071c9b688b7116a24dc3da926323be483482391272a3d5dbe4a3903d12763e4c45a93bb129e24f435d891b118a5dbc11283ab1de244e49bd503da776253c48d8f93127a231449d8e05044a0eac0e4838b2a1e40f445b9375116a3bbcad586bb2246541c44a9042ab5738140e493bb129e246c7c9893d044a25049b695ab24c624dc0f99230a6db4db47024f939f2607b47024f939c0a3dfc0f38940a1ab381423e94032b56079c49e81d32776253c112875f1236435493191b12463477c9dd894f1c0a079c49e88c52ede48340e9847d044a24ec48d88b721aa22d482392311f264d7c77788a5249a0e8c9ba93d107d9411e9dd894f208e)) (q (ReplayFast.packedGroup 6 0x52fc49e4ffda13e0c94af08948aaaf5454b0097612562555c34b8949064a3bca936d26d1ff93b7eb00931d2b9e4e3449f821b089153ee335971ea46750ec91994faa23736dc46f939ca05759744a4902b0752446aa16d42d12814cde465879b11c95dae186976b266d3b6e76d918b1dbe3b749864edb9db655bab90d3872e4159dea8a8934a73b450c49b939d03de24f29ced6012ec2578c23b83ab263a458ca23943b273a573c77f938d127e253c10d925b2cee4e4480d539d916624ea8ded605237a5cb28b3d31d0d2e4c2a870c697228d48debb09236a037253c80d840921c150ee8ca8251202157de7ec9292a817251c7ad875f0f32502cafb91faa817251c25d87012c85570eae1940aac3b24fcafd961ca88f25043299010a9a71204b36d2a32cd9381670294d2a5273814949536da6da511ab18d36d2c61417e9b6905ea88b4db4a2252b1a56250ea7a1ce051e855d2eba5943a9de74db477950fba6da43ea8ced36d2c615d0e9b69742a1234244a1d5055a6da41527adcf5b28754b169b692c4ae4f4db4b934eb79d6e50ea945d36d25155c36a1d8e052e194536a1d8e0522995c7e9b6971e9df34db477c5733ae6650ea8fdd1fb28755aa6b54943aa1134244a1d541b9c0a506a7f4ce051fd14aee70292ba9f9338147e4569f9c0a5a7ab4ace052d294ff69fe943aab8b5714a1d50f5a1ea50eab4bd6972875599eb33943aac7f4db4b1f5371a6e250eab16d62d2875574e9b695d2abbb4db4aee55d9abb250ea73bce7728753fd67028ff4abb74db4aed55e1a6da578290dd36d243555a6ab4943a9c333864a1d5373a6da4dca9add35b28753bf677e943aa987530ca1d54dda6da537284dd09b287551469b69450a827504ca1d545fa8be50ea9f9d36d27e54fc69b693f0a83f507ca1d5459a8b250ea864ce0521913fce7028ff2a3ff38148ff4eeda6da3bb275ad2b128754ab6956943aa46f4db491b511ba23650ea911d2232875484e909943aa47b48f4a1d5157a2ae50ea88ad36d2229437686e943aa2134db488450fda6da43f287fd0ff2875436686c943aa2034db488050cfa6da433a863d36d218d554e848943aa1434284a1d508ba11650ea9cbc4e328754c2e9b6930aa0d341a4a1d52fba6da4beab2ec4fb287540e681c943aa89f1f4ca1d52a38fbe50ea80cc4f528754afe29f943aabf316f4a1d57618b8650eaab2c5c1287559f62dd943aae53274ca1d52d58a4e50eaa8ac53b287543a62bf943aa59b164ca1d55c38b3250ea84cc595287557ee2c1943aa28f4db48a352dba6da4b6a96cd36d25b14b5e9b692d6a0db41b4a1d5581a876427c3f087df2b0148d69b6923528753ff6b5c8ffd173e56548e35143a28624eab31d36d2cc54416a1d936d102e44143fc905512a5450ea1d85bb2c024c748069143127a1aecae7894f127e57ec92d5143a8764db42dd91430f6a580484c95e30756570cb6681ef259a132c3078947239a0e148749514a2871ed4a1d936d22860eacae196cd0b7622d491988e525aa036c06797290ae23c24b3e8f9d26da50ecab2894f116e22cc80691430756570cb6685bb2c02496cbb0893f242657e49f89747129244f4b8f866b239a437498a9415126a06ec95f827120315ca6a1d936d25aa033c06d95c3228655944a788b3201a5b342dd84cb097e251c49a960124b6426498e95e3127e183c9fd8f8323a21a5ca149728a5ab50ec9b695c30756450c91988e52aca253c45b88b3201a5b342dd935b228a4b0c49a89471e12496cb3e893f1f3a57e49f89118a46748cca1d514388d6253cab2d5c307565592ae1d43b232a094484c5565a8765804ab2893f043616ec98e91632b86426432c95e32ec24034b6688b3116e496c8a192d5128e4a8c3da944f2362235cb2e95d90c220fc481c939728764db481c88b7116a580498e86c11f06554c75a94471e06422484f943d20ee24d489e9737232d513ea1d900d116e16ecb0097612b86578cab2893f263a458c8a192d52546251c10d96cd259a513c9f490392339513ea1d96cd201a22dc2dd96012ec2570caf19565127e4c748b1914325aa4a8c9668947043624f484c944f1e5a459c86e9415126a4e74810544fa876261449f821b2d9a513cafe901f20423d4c8c9946f2c5a553c84955fda6da50ec4a3900d06fe5bcc49a95152a7e59f427a95fd01ba036c4a48e7327f1545623b91e12a294b56a1d88b7116a086c49e96cd109e45143dc84cb130a4b540da81b9282a459ca3996152566407c49a90f51ce643744a48eb52556504c8369400a8e724f472f81ef03da239430e903728e54b56a1d936d1f3a58b4b3e909308ee5ce28a1d43b2d9a16ec8a1943b116e16ec80696cd25461ed42b852a3a6da50ec4a396012aca24fc10d85bb2bc64264bb096cd097e183c49a91792de6407c9f487b51f06511c84f87df28794676a1d936d233a24f4b6685bb03de54fcaa95737a8765cdc95184e325a95c8eb91943aac03580449d5453a6da50ec95990211f3a25a4a2992d8ac0350ec9b6960108fa0eac1108eef23c247244a78e930cb61b7436d86532e2a46c41289403212622dc77d88e5118a24f40f4893726b65b3449a962d228a3dfca2392b7274e455277dd43b129e1b7477d88d922ea419c0f4893d2c761fb486051c9a01a4db474986dd0db6580423e83ab2e2a) (ReplayFast.packedGroup 6 0x22dca4c8dc72af211aca0d926d21161ebc4a48ce7252a56d4b568df126463cb486e89352d2a00e403794bb2d225cc496a94151f0537c6a2c936d196e251c7ab8df31bf637c464e94cf1a963534a5d8f612d221fdc96a905527e63e74960526d927e49b4a5a9586a0674e84794894ea7433ef449e9143126e07a4bb0931d26da251c0f795e5127e4e84b0fc84f0f5e22cc472900d120a0eac10d847b23c2587c8198820a4b74034459949924b64cf29d0cfbd127a450c49b81ed03d25d84af2893f286230ac0f7936d128e213cb9c931d0d82511c5cf90110cb2193c8b18b6f18c22fa48478ac328b2366c7ab8e131c1e38247088d5928ea1ebc47293a120725d2c45b89071daa254c7a89733267a364c82a94992bee4ce2b69d61d0d5e086cb694fff9fc64aec5b0914d16ee2e5cb708fff2a094cce99992b89f7b3ef4b0097612e7e573c4a7893f201a496a845c7af21153ef6459893aa58324d4051826f25815166495865b2ec25804808536daec2580449d936d12923d5ca2c893f04363ef44a7891d2d8a4c74a1d8ed10d824bf432c83ab26e246e470c971b1d865d0c95190cf0f361d6496290a0ae370eac23d93e92e36544a9b8d36d12924a8cb008fbd129e247449d943b2e7e4bf41d59371127a260ca239459127e086c01e936d12923d5c7078e0b1c123844af0893522f2057c80f816f237e4f9c995945d1d86005c3db90849f7b580449d936d12924a8c49695e1287624d47de92fd0756579a7decfbd28b224fc49d892d2876560c9b68949254648dc7f9558384364db44a483ab1c313fce496943b2c02511ca2c893f25fa5c6610d83ab2e313e3610d91bd02fa06fa7ded601125a50eca239459127e086cb0092fd07560b54b8c5459a01a24ec4598dc71e1a580463094c3269e4aec49d937128b22dbc7f8908f1c26383c7088e091f7a54547ec96cd15863e347f98b79172e560c70d8bfb24da2fdc9428be917e24a1c93f959f24064a0c9448e0b234232bc9a192fd126a5bcc96a92bf2d223e9c1d595e5129e11ac01e936d19ca25247ab939d2022511c98e943b2b9e55146db8659173e1ad49fd893d1806559c9f191d1214e260c871800d02d23564869932b0512544a7ded60126da25248848fbd0d2e3ad2a2cd60103da24f43588eb49f7b4db44a49109127622dc9098f6911664734a0a96011eae579486e894f1f7a51647614fbdac024bf41d5846b126a4dc401e90ed227e24b48a0943b1f7a00347245371926e3c348a14ec3a54624b4bb088150eb21d9c9e092b12aa63b0c32792c526e2433ca6e92db257e516c87f894f127e3ca680688b324b5423e55380b7155148de9ba9236a6db3c349b64ef3a616427c7794def9bde37c4991536dac024db2a14cfa72a2a24d48e89428a6db0b3c1d7936d18c24e746db9143158624dc7058e091c1e38448d08f57211e5d8449d8be91e52404498e943b24062e7c327865928f20fac8db950f16de0dfc82e8d5927ea427c18f83292b363f8c95d8ff12d4e2fe491990a72ece447c8a68b952d723ffc5f88bf7250e4a1493f928324fa567c65793432d665c2449f8c292986573c93c8f9118065aeca0d8f431f5232ac8e3929524125ab47c39297264a371cad1844522a94c96ab396c721ae3d8495f90e926155c2649d821b28a55aceaf2845f2d665c22919d3f5213e41749b69761263a458c808939d1e52423c1d7894f2e8257943609233127a24fc3db9324a7eb0ebc167908f26da450c49b976128760fac1bf950f1276384c7058e091c224fd4a1e893521ba4034ba38f2d271a42a48c0893d127e05a48f595e51c414176192905ca71b24ec98e938d2e8d423e32d9552a6db5d849b6893d1dfe11ac4a7536da5fa4c748b19447202211ec235894f2bca1b0449f936d2e824c929b6c21b129e0b3c1d7943b273a450c49b803d1eae383c7058e091c221edc9b6893504c601bc882906d237e206c84790aca6db4db486e510580de58529b6c93b0f6e22d44a790390d821964327943b228624dca8a85e1116e4db4882909f0e66201483b8e6b227a4e1c8408f63232e3d42992c21b129e382c7088e091c26450c49b91eb059e0ebc32c943b12764e7401e8f57264a24d486e95150bc222d445b8f2d1d96464c7ce923d2c5a451c78890771d7250cc89e8f512092465e46188e5232e184cb9b96e4a327086c8c9972d1c524acc7b98e7320da442c3d7936c9d9705bc7659408a64b0b3c7078e0b1c123844131806f2c2a0de48df82a6a137426c992505d9e1a11ec49d905d075e0b547098e11228624dc184925d2ec250ec9fa9601262e4ab48db950f2a260dfc8069747116a5c9472c913d2712116c9aa53f5916624ea82ec47b127657d41d782d51c26382c7048e111e1a41749fa96092bc60faca87837f287a24d486e94c5201a5d1c79697251dbe460449f893d22a247ac0b48e219c42253aa1ec3af07d60dfca8791b7287a098c03792a30582578474195312c0a56427e2c46b2a1d4bf649592fca60f0b049838fc51c015d96a61934f25763fc465b8947240624f460194b726823e449448fe916ee2e5c70d958317f62fd486690cb24f649e4acf96bb268e3ea47f09765252a5ab4656972b19be56e48f6958b0c723d52bb2d4c3269e4aec7f48b7725362fc4936941b2eca4aa48328b9f1e8539d67188e74a97f))) (q (q (ReplayFast.packedGroup 6 0x72c23e94db03d257d4a45c9372d9a4dca98fd6010d6e4ac2bbdd0192a2a4beaa36c9191dce3bac8348ee30eca41243da8820a2135d84862894eacfb59f48845729ae5251b44a0572992763b9c77597292bf64194afa96312d9a07a449b5065ac0224fc10b847d0396536ab94d65d1dce3bac83492db25f65ca4bb0893703d225027a1cb6f1e854f865bb8b7916de4f84a0d52bfacba3b9c77590691dc64afc829532f973e4cbca36c6532c0224b4986532f973e24ecb2e8ee71dd641a44a081e9126e5b34ae952bfae524beaa6bc37929ad5656aca92bf12764cbc4d0920d127a1984a3688b520ca5dec98f948b1f3d5deebbd86551342483449d893d0cc222d490588b7201a17748e695fb259a426490995ad2cfe410ca0f91e71e06439c1d5953aa1cf483487381fd045243c479e8edaaef7268490681f1127624f4330946d116a419445b920b0bba4734bbd948b259a484c321967f075a588479d8e172349522e90686af263e23aca45532fab2a250432991631e1a4cba95fc9372b2a4afc32989d712822684818893ca57f5654aa989a1127a4afc49d5595a9864d3c95d95951f262504631942d23be24dc56095f52e7224f460181eb2d3e079c7c5893b17d22dbc9348b952d9a480c5fc85dd16ee451499890cd1f06403445b8b911c36251c65c92831e5a19ac5fa92891df2432c93f959f26865874a7d87b525a658fc96189491e121544783854b21e2327c6578cc71fc23e54a7b884b12522392a7bc93d075653dc16783eb07de187ca9f837f1d0245247104f95ac7e339c4a484b90f6a3564b488dc7201a36dc32b864d0c2654fc7ca894f2ace207487d97491dae3342b0ed6cd2c520eac84957399f2650b495f893aa9ef0ea4a7b52bf926e17748184f939e1a194cb00930ca1c343848e656998ca65804aa9542788fe11f44a09761288d521e2f094869e233c448a3553f923657e4a9f971ea9b726848ef55ed927a1984af694daa2135b3488451879e9e088424083ab068a424a7a7c3ab1e9e11b48c3893f0436107477851879e9e25048c3942711665a64b6689370612251c1d5900d0ce63e4c95f891d0d6e5ce4b0e90a0a57f2504aa9865b0c9e196495f8941284e461c3db88b32d325b3449b8309128e0eac7a7900d1f2642c433988b508da5dac87a83012a2a24d495883452ec20d3478691630d6a1ac434c869b07de2394aaf893d23a24a9c8bd92a30ebe47ec88092db1e023e7485081bb0fd6505c4a984bb27694afea1387b7128222ccb4c96cd126e0c241d58f4f201a3e4ca8a8301216219cc236976b21ea4afc49a92b1068a0d3478691630d625d1caaf893d227a4a9c98a917b213243a4a0592129f27086c7c94f4fa1ea25048c3942711665a64b6689370612251c1d592bf2a2a24d44a7891d0ce65ce48508f4f0d6e484c476976b2da53d3e806893f08f60d1485450f59282194c844569992825d844a09187284e22ccb4c89370612251c1d5830105f64bf423d976b201a22dc87a894905a20c94b9283ef2e8e24fcaf2894f216224b422e84551e9e511cae78f63127a5c7c953917b126a130c86e95572b2e47d28bdc94f07de2524037967123a206ec8bd8e311c5d43d6806894111664bf423d976b2d3224dc1848947075643d47ad821b21523bc41a1962ba36e58aa7adc94122125a6449b8309128e3d6c45b94270f6e24fc9f8931b22ae589cb21531ba6362502b13d1092c4e47343079552ac4f24fc34b92b0ad3325044969142a84f213c4a38309126e509c4a088dd2285509e8d89426a30f0c1c8c389472d3225029a3d72d1cee58529a1d343268e589c65754f383965daaacbd59729e54a2e39b928aa0a75974945554baa96414a9bec937008244fcad0576ba32a42427fec93b2ec23ff2a33d4671269461e18691872ed54c464a3910b262209849be4f9fa41a48fc1138f9ea61b2504bb09010a34b253c8d289e9261946d68da94be9c4f24dcafc92d29f7b24b47de531b8d66193c98d52cf9f4e5b349674fbd92763ef449e8e271c1638447048e13228624dc8f58c031586423c7f192bb28b24db465b89471eae07bc0f481ed17d231845b79203109e3fc4bb0943b263a4044a2391630c9e19645cf96a717f2433494192892742253c8e5914d2d722fc494d90331ffe5c346ac96bb2d5a42dc23987af2e5656d4a4c8f291faa39a4abc893f18520eaca6186b524f6567c9a38fa91fc2337c7078def264637cc6fd816902de32747a98ca7197e336c80395cd05a24aac7378e6d2612555c86e5309926a01bc9844e0fa2862b0c49b908f1fc64aec7f88be91f7a300c5cf893d1c4e3ffcb5d914d2d722fc494d970d2d5a5cacb538bf9219a49ecacf8fa919be4db465b920325064a249a38fe128b20eac23990b71c1638447048e1323d63d5c7078f2d21ba24d47ec8039219248247c3929722c2336c80395cd05a24aac03791b707de58140dd97311cea09c47d0930920fa3d3c6fa9096a0673ef46019143126e2fa449e81e92ec2511c5cf8ac303da2dbc8478e27229a5ae45f8929b2742472c4a78c611fc64aec7f896a717f2480c86692832512404432c864f263a458ca1d936d128e213c0f78db71c1638447048e1323d6516465b8e0f206624fc61494c30d6a49ec7c8969f2b3e2ddc9a38b9724e22fd486592792d763ea46588fe11166) (ReplayFast.packedGroup 6 0x578449a908b128e010410d961b1e2e20649e093750eca1edc1d5970907e246a48858e7d04d6470ab84c37906fe5c229fed3fd12825d844969446a7fb24ec9fe893f257e07a449b53fd8396580423e8ee71dd6089c10b942d27fa24dcb66919cad335a644a08ee71dd641a48b8965d29164becb1895f520c94beeafd92faa9175a644a081e9126e5b3449d5699ad3245c68b8948b1282579449a9547123a3bd44928dc72236559aaf2c93b1dce3bac83497612bc1551ea458941273a45c4aa3893f2ec25792b61c8b52d865262af2c93b1dea57944a791cb2af25262aa3d48b12825d848b894f30756086c8bc971b128e522c4a0893b263a086c9ce91712c3e551a8b8d48b12824bf4a4597611281522e49d948b127e072c7738eeb20d208840f4893722e25434afa96cd228a251c9f49187028a04bc8c895eeac370e7cb0d5191928e3b9c775906907560b5445688a9232224d48bc817b03064b8478c92d71f3a535c9a352e1928e4b848c5954b1f3a403c9a351919dce3bac834901923223c6496d53e9927e08849f48fb707560dfca2955efa91624fc0e581e72a1a57d411081e9126e5b348a289472bde521c49a977b2e36473abbdd48b2a1a57d40f489372ef651b44a7577b9e5224faa86d601090208840e594daa9170884b0084811dce3bac834948b0396536aa45cee31dce57d40a0948aa2e311ec8b8894112765434afd977b2cfa3a7449a550d92760ed4192893f0436424a80ec1cb203945c649d9171127e089c0f4950d126d45c67738eeb20d245c4b6695f924f93bd677a97291282458c958572993423bd677a972928563b9c77590691dc6477c4a0893b28ba5d84af0893522aa24fc86293f12516414c7d3893b1dce3bac83497612bc224d449b908b125a251c7e380410f6e4fee9fd95a0a2ab25040379761076a5dac10d892d261a511c32d972d2116057c4a382cf22a951768ef8941127650ac77a97291dce3bac8348e9d126a5d84af04e9d864a24ec1da8e9d127e086c8494e9d928224b4192893b076a5dac7718ee71dd65dec74e92ab28ba46c4aed93f125161cf47d3976b05a20fbc4a0806f1f7a24dca239151129e54e41e291d1209e54744a393071e9e59e2983c2d100de04b409f90ef260e05fc1389494acf324dcad087af2cf15176bb089409d3b2504bb089411256578a8efd72903d224da77ad729126e07a423f942b1dce3bac83493ed269e4aec4a08c61076a24ec5f4846b08f6509c4a7908b173e5d84862894719725784bb58eff127e30ac49a9431043601bc882912d1de95ca6b94893aa57f57ec95f57299dce3bac83496cd2e5257e493e5729a8565436a86894108fa54344a081cb127e3bacb94894f2a1a250410a8ee323be57d474e83b5064a424aa86c92d22855ca6b94892d22855ca64a0846f127e085c20e83b51de150ae49d8ee71dd641a4a1595f52e52578449a57299dce3bac8349729285657d4a86945d263e253c7cf893b2e0a05044a0976b1f7a4bf41d595392ea6086c8bc817b030643baba9d42b2bea24eca8697051dce3bac834972928ba05044a092fd263e253cbb58f9f075654e47de8ee3127e57ecba9927d069e0d2caa383ef0ce65d1c73b83c5227a06ec877818926295176786945c9f3f11fc236945cae0b5c1449b550d9276251ca868041008e24dcb668e26acdb24a4b36550daa1a4c7c4a7893b1dce3bac8348f9f1e5224faa86c94728564c7cb94893b2a1a3c349fdd5f52c025dac4a78ee71dd641a4af08fbd1dc6450c49b92fd27f60eac1de83c3076e47441e296632df624fcba981bb1c665982b7dc3ab2bea086cb7d97191c3243bc9ba921aacc75804bb58fa72cc5543698f846b129d543eb0083ab08d6543c1de83b723a23d3c1d587b71dce3c34b31950d10363e9cb25542ba63e253c49d97291dce3bac834942b2c024cbc1d5846b2ed65c9c84597611e1a251caf0914327f624d449b83bd076e474402089832cc63e9c96795612a1a206cb25d64b1f3a48d2b31d7611dc63b9cb3191411f1a24fab93d42b263e4cbcb94893b2e4e551eb00894f2ed63b9c77590692ec23c34aa395e1126a431c794893ea18f0eac8bc894f08d63b8c7738eeb218e5d4c70c815f1c5247448ec9154ae4f24ec8c3942b2c025dacb9483ab1dce3bac8348ee3043639dc49f95fb2ef659f449a89372ec23c34b93939d2ea63e9c0dd95a10082415c4a387af0ebe19cc45a93b51042505c7d8532fa856580449597612bc550ae98f894f12820884116942aa63f4c7c997894104425a7c49b891929a64e54afa81cb29b54e56a368936a9a757e4a69527d9dc63b9c9b9569fa65e07a44a0577b9dce3bac83495fb2ef54cbe98f96012ec24bf298fd31f15822b0c0f48941123a450a98fd729263e24fc10d83ab12763bac771932f1282072c23e94db03d257d449b96cd1d3a45144a3971b22f25d1449a532fa63e30acb94893b17d2480c997893f28623e6c5fc928f27da4d3c95d969f1f162e549388bf5250a49ec93e821b075633949ca8ee71dd641a477196912c023184acf93432bba2dbc5bb8b912d722fc494392792d76482ca5b81ef1f223d0c48e92952d5a56146ac9761255a5dacaf0961f126a251cb8d9178a41724dc48e9142abbb07b40e497232bba24da98fc93b1dce3bac834931f1f3f3b8c77389410442)) (q (ReplayFast.packedGroup 6 0x3e2cb5393e1172e386c5fd90cd24f6567c5f48bf5219649e4b5d8fa924064d049449343116e22d488d8dc7297a46d45c8941b2d722fc494d92952d5a32b486b92971f0e48248e395c716dd3ad6459893aa5634ac449d54e386fe538a958d60125623ad4aca96a928064c341d588b3129240349f693cd11ca44cc35d86b7127a24fc788821b21523bc47fe89352ec25b7c1a4962aa26722dc4a78f29127e1ac449e8f112ec24a8c89953ed9d6a5654a0188b727da2dbc4a4930d21165d8495189471972578449a96f3129e3ca449f86b1127a3c447dd91338f3643f2b79c8b5201a5bcca5e960122662e7ca2383ab1b362fa48a18ac3126e1aec35b94d1127a300c49f8c2b296e086c92d8fe320de45e275ad4032c02511c4598dc7261a0eac45a8db727da2dbc4a48d9b17d240348a18ac3126e11ec2359109284e422c4a7933d127e30ac5cf976125463ad44a38cb90d763f6ca18821b2ed6578449e8c03126a52dc8bc96f31fc65344837d01f257641bab54d60112922364b54847b08d6253cbb096511d695aa6b0091332b2a500c46c930d075622cc80696a904363ca485491e1129e4fbc482971b2ec2206ab8dcf29129e086c1d58ffd126a45e4b8d89472ec2587a9f7d60125615aa649f96a90d6e4fbab54c8d92d5224f4788893f1f764c34aca9037075622dc4598949129e5c8ca9c91631cd243b27ddd59528060eac45b89492ec24a8c7dd90fca1db253c49f893d1e2256548069143126e3ef48c390ed2ec24a8caf090fd126a3da4780913f10424dd43af83eb236e0fbc4a3837f2c0a0f149be926f21de01848045565aaca19648085723ac024ac29f7d60125615aa6b0088c5129e3ca449f86b12d515b8e49f8c2b28625b8a9f6d40312924fb40e49601075624ec9f786b7127e086cb9193ed0d7624f47889091219e185cb6f53ef927622dcb00894927da4c344a78f29127e1ac449e8f112ec24a8c84890fd0c2e18543cd944911ca4fbca0c53edac025d8498e530d8cb65804986509b927e250498e930b22c6426a7ddcfbb28914b661c083a507d53ade7748eb6ab8f07b449e5109ac0211ac88450a3927e517c851535b926e1ed4afc935aa8073c349ce94031281511e630960118c55656128976aaba75b34ae952fd9e1a4bf4aca51339282194c9865595a84e56541109133288d41264a78f512092571ab6fd2d5214250ccb6f52fd83965daa88cc3a922314e0e0f485dd0442178449a94150756072cb1b9383129224dcb6692a32ba53c467888f0d273a07ac4a04f119e222504bb092fd12764b647868f111282450c49b94b727da4d3c95d8ac31f223fa49f095532bc631844a08be9173e4fb49a792bb22862b0c7c88fe91f165a9c5fc9203172e49c45fa928525064a2449b8949076a339c7758ee32d22366c16797612ed659dca27970f1ab23b9c49f8c2b043650c4b84972d24f606e4a738b912b7e0fc4acf8e292d72253c99e934317e25d049729039250e300c65c87b724f24a6c7d693112d764a5449a804b2d5a44545b788b51e3252646688fc89dcf513c4a09143126e5d84bb583b51dc63b9c77595fb22a25c7c88a894f126a3f140209428ae1f2524b8792ab126a24fcafd9114aaa7251c49d8f1112823c3496c92fd1292554cbb091952cee472c49f865b25564b94794894ea557086c1da92ab05a211eca6f51cba5fa252449d92d91e222504bb096771d6a554c8ca89470f5e513c6308be9173e4fb49a792bb1e1a450c49b94b715863e447f48f8b2d4e2fe490193e1172e49c45fa928525064a2467395fb22a21ac488a894f2396300c49a90cb2dc249fc7be96bb268645fc98b894f08da4bf44a483250d62458c7869143126e4b641da8f6b25560b448d8912b2abe4a9c8bd517f928e1ebcbb0944f196e3bac77196911ab245fca708d9b1e2642d4668884f11ca22d4794949918523cd2788cf110396513c96c82211e1a4bf44a48ee31dd64dcc49f822703d224dcb4c95f90f6a253cba2881b08de107449a906b287e01bcb0d901523794dce49d93732d9a07a449b5373a89e0884b008ee31dce4dccafa847d29b53c4611092fd12920ed449d8481064a424ab3bcf9d00de59dc788511fa23e5a4c94952e59dc63baca2792e4a5b34b64afd893b289e41a449b81e91282194c84452d9a5b225043299088a5b307a449d893725b2251c2659568a5b324ec49b96cd2bf23c4496c893b126e5b3449f821725fa2524771944f20565a64afc9069129e4b0cae1841d08de248c80690f0a5b31ed449b4f119e224b62ab4c9370f7255a2834d6cd2bf24c2ab4cc7b52bf2246c81c52fd9e1a4bf411096012d323b9c775906908fa072ca6d95f524fa4b6cafd8f17127e4f04113942d2b5149f697e927d08fa4ff411096010396536cafa83ab2d323b9c77590691f3a4064b33893502ae4adc80e937522be20643f6894f045a4744aa6527da5fa5a6493e81e92cda24da93ed2fd2bf207a449b52fd92825d847738eeb20d224ecbb592fd2bf649f4862967d1f4e543c49895e2aa1f24dc4a796992ec23b9c77590691276578449a93fd08d6422c49689470082543c9fd52fd92825d8497e89411dce3bac83496992ec24ff449d976b127e24b48d492db1f3a4e7410d95e1126a3bd46cd96152daa397c9f2933924b546a68a189372ec23b9c77590691276) (q (ReplayFast.packedGroup 6 0x24f2b66c221228557e68a1847d126e57e4b6687b525865724849909f2ba64c2c45b95c2ab93480c8a1847d2b92536c1a590949f67450c23e89372bf21ed448d8fb3256247840e594eca56308848a1535ba28624dcafc96cd128e500c3da92c326b624d423792b1127e22cc45b905f127a4c347c1866b29f63be478482212126113c8a187b508de5b34afc909f2c5a10fc75a88dd1096206c16a962920393ad63da8f0d11c94ac68a1846f04361074778530da706450e4a09203925a2fa4901900d22862b0c49b930d1b364ac41d78eb5288e58049ce893b116a22dc884893f185650c410d8f29129e4cf4aca847b284e35645cf976128ea3e6ca1d8eff17f224f460190cd251e3c44a5b927b25123f8cacf92bb2686426c224913d25aa50cc7748f632e663e447f493e11f162e5cb4496e317ea5ab486592792d763ea47f0925b0f5e251c65c82cf255a24d486e8eb90cde3bb4a228ef32d863e74673826104be06e49a5901ea55b4e74986959508f6496c3d78cb9128e5d84a1d893b2c024ab4a139109127e3ca44a7821b25620ebc037912d16de5bca92dd44717d2480c8848c2b127e50c49869595284e2e7c7cd8bf9251e4a2449d939d1e52253cb00847b2ec23bfc60190cd24f6567c9a19143158624dc49e94b71fc64aec45b94331dd25ccc7c88fe91f164f845cb968917ea432c93c96bb1f523f84b7196ad195a3d8c84d943b28ea4ab46ac925b04364ac41d78d9b2122239448189051b264f0440b933919ce4dd4b6392971f0e48248ff94ad00de44148959119196e4d2a8ffd1ff23464a4a848ceb5273a24ec45b94331dd25ccc98692b1116a442449f8f292b2a11ecbb0943b129e580477f893d1e22426c80683af0436112489e92d5084251d48489427173e356492d94471b362fa48a1884f0c2e1844aec894716de3e0c7028eb904c23bcaa19d2b11d6a4e7449d88b5116e442449f8f292b2a11ecbb0943b129e580477f893d1e22426c80683af0436112489e92d5212250cca2d8f512826412446188e5109e5b943088613128e440c9e88f832796098476695b122954b564a792d52a2a5b7ca19945b2826412449a96e52ce24f4284dc93b221224fc794894f2c02565423d97611dfe24f478888b7213e426c96a9456a137565421c92b10652427c49d9109127e3ca44a796012ec23bfc49e943b043622dc1d7962d2136076491155959d6a4e7449d9109127e3ca44a7821b116e580495883af201a5654aba97612e4a42a48f08eff289224f478896df1ea258b49118eb9261544269ce893b116e580495891092b2a55d4bb0931d2b9e24f478890fd236e454487050fda13e0c94a2490fca2a34c3475a893b2c024ac49ce91092ec245444a79595075e40441f783c3078a0facb90931d297a511c5f492032b9e300c7948c2926824a2497e8b9f29864d3c95d9143158624dc49e94b71f223fa47c596a727c22e5c70d8bfb219a49ecacf934317ea432c93c96bb1f523f8488d8dc72ace1ad48b195752a8a559445b900d1f7a43ac22a845b1a9646dca8a90dd20324e5c34a94fb22ce339c8a58b890f3639b447291811e0a327cb5c8d5924ba43bc408813f02fe4b7c7f3946f03755ae660190cb24f25aec9a792bb127a52dc7c88fe927c22e44b5c8bf125364a54b56972b19be32ac8f68ff5052632e28dbd30d1d6a24ec884959525620ebc80883ef2c025d848a8894f201a43ac22d8d4b07860f141db83eb236e5c8498e94bd1e5230a48a189372b9e24f4a5b911b1b8e559c97e8b9f2986511c5f48ac31f7a24d48e8904f1c0e43bc6ac8f53223e571c5b74f53ab2a3d4ca7196712116251a877d0ef24b9381e0bf8e071ea609c416050119d6a4e7449d960125624424bb09151129e3ca4ae7893d1e224044aca957525fa559445b88b5201a4dd416882cf128e1ebc4728815102e427c78090eb2426428489e9146ae434ac475a939d12764424bb09601263a52f48a8894f1e52573c49e8f11201a0ebcb9090112b2a55d497e9565116e22d48a189370f6e461c47294bb1c820ca41828e4521b243ac89e914b26ea205c78092132142451ea7d914721ba473498a860f1d364ccaa5ec93b1f3a01bc49a90e1aa2a178487054bb9d6a4c3449d91871ab24ac49ce91092b2a55d43db88e5288e2fa490196012ec2573c6019151129e3ca4614934125124bf45cf94c3269e4aec8a18ac3126e24f4a5b8f911fd23e2cb5393e1172e386c5fd90cd24f6567c9a18bf5219649e4b5d8fa91fc23c4488d8dc72ace22dc1d7900d297652f4731955f07d6538c7368947196e422c67393f31cd2206c84f958120da59c47ce81a3126a51445c395771fe939a6780880521f94fcea5e930d25620ebc9ce893b22125654aaf83eb1cda461caba87b711ca5804bb095cf127a3c4445b8815102e41b47808f9d21424fcaaafd00d261a4ac475a939d12764424aca95750f6e5804bb0931d22c64544aaf8e69297a397c5b79187116e253ca5d8d5911ca3ca461495cf127a3c4488d8dc72ace1ad4aa29565116a511c5f49143158624dc9ba95a5059e205c84f8f0121d6484c850913d29f65324bb293149cbf397c1d7954925b251e49d195bb26ea519aa5ed30d1d6a24ecb00976122a2461c6ac9447129e3ca461495cf18064bf45cf94c3269e4aec8a18ac3126e24f4a5b8f911fd2) (ReplayFast.packedGroup 4 0x1276500c90191431de2253c91f83ab08fa53cc7868221201a22cc45a88b71dde5714a16920d28be4ebc1139483128d517e4a7893f28be428c75b93130cd25862778d20322860eac23e94f31e1a088480688b71dde3bc479495c5285a4834116845d127a45dc99b9696a47f48fc49e83ab240640348ed95c4a47f48fc4a793832406450c3da893708de088445a88d9217e072ca1650bfa28648341168229217e24fc77e95eca7073c344259337270648fc4a788e511660eac9019143116e403423782211dde5714b399697241a1a04a169195038e187a9c1d14327063d7c4a45383a286480c786884b247e253c9c1893d266e178449a85dd282a11bc11094f32c6e599c95194eb0be223243da910d285a24da951d20322861d949519383127a176c237884b1c724eb48c587211e8a4284457860f1c4e50b49068229127e19847a4523fa28611f41d5923ea907520c49e523fa01a48fcae2d5c526b548fe8a18f0d04424034425923f127a4cdc45b88b31dde54ec49f86c32d2d48fe0f49142aa77480c8a1847d29e654eca16920d044e48fc8d69013116a441a9d7d203228611f4a79953b275e50b49068227247e46b480988b522054d6e9ad894f28065b3448d95f91f66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x220000200000000110002000000000020020000000000000210200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x220000200000000110002000000000020020000000000000210200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x220000200000000110002000000000020020000000000000210200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 57, 113, 125, 169, 184, 188, 225, 245, 249] 0x220000200000000110002000000000020020000000000000210200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 122 ≠ false
    have hv : Q7.OrbitH7.ext p d 122 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee3cc59873)) (.fork (leaf 0xfa1d439855) (leaf 0x144858))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12789e)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x17a2ec568ab)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x13583a)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x640a813024043084)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xfcdf225c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x11f88e)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12fe5827a)) (leaf 0x1ee39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x12622c41803) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xeddd4254)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xb5563234)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x139842)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x20230440841)) (.fork (leaf 0x17e27c4b88f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1328b4)) (leaf 0x1b23544a855))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xd4da2246)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13b66f280)) (leaf 0x3e8770ec1d6388650aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 36 4 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 39 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14685c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe6dc638a)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c678cb)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11862926c)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xba1540e815)) (.fork (leaf 0x1722644b889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x102dfe260)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x13666527e)) (leaf 0x1f23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x85)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xf55e3258)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x11d80a)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13b8c6)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xf61cc35863)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10d613424)) (leaf 0x1ee35c4b857))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xdbdb035e)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x14167b4f4)) (leaf 0x1de3ac738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(prev h 41 4 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1dc39837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe45c124e)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ba354668c5)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11562326a)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1322240c809)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe615429813) (leaf 0xffdf825e)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x120890)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13365f4bc)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19224444809) (leaf 0x14a864))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf15db256)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb956b236)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x13a8c4)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10ae0e264)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x13de744e6)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 28 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 37 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 40 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3545a875)) (.fork (leaf 0xfe1ec3986b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xe9dcc252)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xb155b2b4)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11c63126e)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x15a29416825)) (.fork (leaf 0x17627c4d88b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xba15422815) (leaf 0x105603262)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x17a1041e82d) (leaf 0xd159b244)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x1386694d0)) (leaf 0x1d638c6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x6604c)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf95eb25a)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x11e88c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x12be50278)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x110619268)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x10c145) (leaf 0xdedb624c)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x144e82286)) (leaf 0x2023c4768e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 94] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 38 7 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 35 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 5 (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21dc39857) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe35bf24e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x17a2ec5a8b3)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11462126a)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xae15429813) (leaf 0xfedf625e)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0xc758730c)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x13e84c)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x18624c41803) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x12b826)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11b806)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12263d272)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xee19c2b847)) (.fork (leaf 0x14227c4c821) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x109e0c264)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xd65a5348)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x141852)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(prev h 6 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe7dc838e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3ac728e3)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x11a62d26e)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xee15c1b817)) (.fork (leaf 0x1b22e44c889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x103e00260)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xcf597242)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1376674cc)) (leaf 0x1da3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x4f01e)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xf75e725a)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xc05792f0)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x129e4c276)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10e615428)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xdcdb2362)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x14267d4f8)) (leaf 0x1de39c678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 38 5 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 34 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe5dc4250)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1de39c678c7)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x116e2626c)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1308b0)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xcb58f240)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x1346614c0)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023e46c8b9)) (.fork (leaf 0x11e23445883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12c8a8)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbc5712e0)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x125e44274)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x10c611266)) (leaf 0x1ae34c63857))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12581a)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x142854)) (leaf 0x1e23bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(prev h 37 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x102a03) (leaf 0x148860))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12a824)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb355f2bc)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11e635270)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1622b41882d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x106e06262)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd2d9e33a)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13a66d280)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x79072)) (.fork (leaf 0x1a224446889) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xc3d802fe)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x12de54278)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da394568a5)) (.fork (leaf 0x1622a453889) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x11161b268)) (leaf 0x1be3746d89b))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xe05b924c)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x145e84286)) (leaf 0x1ee3d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 39 4 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e638c59873)) (.fork (leaf 0x10c175) (leaf 0x148689288))) (.fork (.fork (leaf 0x101147) (leaf 0xe2dbe24e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de3ac578ab)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x113e2026a)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44a893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xae15429843) (leaf 0x12f82e)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xc6d8623e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x130e5a27a)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x18622c41803) (leaf 0x149862))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xee5d53a8)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12163b272)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xbe15c27847)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xd5da4246)) (leaf 0x17e2f45d89b)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13be70280)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 6 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 36 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1021e43a869) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe75c738c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x10615d) (leaf 0x13783e)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722644a889) (leaf 0x150870))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1035ff260)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xce595242)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x136e664ca)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x87)) (.fork (leaf 0x19e2444788b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12d82a)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xbf57723a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x128e4a276)) (leaf 0x1ea3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023e440879)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15787e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10de14426)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xdc5b1360)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x141e7c4f6)) (leaf 0x1fe3bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(bitC h 45 0 2 (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(prev h 41 5 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23d4798e5)) (.fork (leaf 0xee1cc33837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x128820)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ea3946a8c5)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13683c)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19222424809)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1005f93f0)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xca58d240)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x133e604be)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x19226444809) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf25dd256)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xba56d236)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x125643274)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0xea1cc2a853)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x133836)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1021c428831) (leaf 0x13ee76282)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 37 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(inc h 40 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xeadce252)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb255d2b8)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1388c0)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x620bc1682b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x105e04406)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xd1d9c336)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1408d0)) (leaf 0x1d632c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x72064)) (.fork (leaf 0x16224447889) (leaf 0x14c868))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfadee25c)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xc357f23c)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12ce52278)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x110e1a268)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xdf5b736c)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x145683286)) (leaf 0x2023c4688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 35 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 13 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc2b837) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe3dc024e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x17e2ec5b8b3)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x114e2226a)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2644b893) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xff5f725e)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xc8589310)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x132e5e27c)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ee39c6b877)) (.fork (leaf 0x13224444809) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xf05d9256)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xb8569236)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12363f272)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xba16c2684b)) (.fork (leaf 0x1c629c51883) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10a60d264)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x124898)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13d673282)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 28 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(prev h 6 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 37 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 40 3 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14785e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1298a2)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee3cc738e3)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x11b62f26e)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17627c4d893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x131832)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x10b139) (leaf 0x122894)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x137e684ce)) (leaf 0x1de3ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x5b036)) (.fork (leaf 0x19e2bc4788b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf85e925a)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc157b2f4)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13c848)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1348b8)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x105145) (leaf 0xdd5b3364)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x142e7e4fa)) (leaf 0x1fe3bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 5 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 38 6 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 2 (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xee19c2b837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe65c5388)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c668cb)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11762744c)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x13225c4a889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1025fd260)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x121812)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x134e624c2)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13623c45883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xf45e1258)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xbd5732e4)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x126e46274)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xde1ac33863)) (.fork (leaf 0x1ca2d452825) (leaf 0x15687c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10ce12422)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x140e7a284)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 41 3 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021fc3783f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xecdd2254)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xb4561234)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11f637270)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xee1cc1b833)) (.fork (leaf 0x14227c4d897) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x10760740c)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x123896)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13ae6e280)) (leaf 0x3e8770ec1d63885506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x610a212422843084)) (.fork (leaf 0x16625c49883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe214426811) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xc4d82302)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x13d8ca)) (leaf 0x1ee3bc73867)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1622a452889) (leaf 0x63e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x111e1c268)) (leaf 0x1ba36c6985b))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xe0dba24c)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x146685286)) (leaf 0x1ee3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 24 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(finish h)⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 42 7 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e638c69873)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x1448d8))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xe25bd24e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x17e2ec578ab)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11361f26a)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2644a893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xfcdf23e2)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0xc658523e)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x13065927a)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14622c41803) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xee5d5254)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb5d64234)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1398c2)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xba15426845)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153876))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x108e0a264)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd55a3246)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13b66f4dc)) (leaf 0x1e23b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 36 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 39 6 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x106a0b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe75c7250)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba36c6a8d3)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x118e2a26c)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b22644b889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x102dfe3fa)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xcdd94242)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x136e6627e)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x7)) (.fork (leaf 0x19a2444688b) (leaf 0x14b866))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xf5de4258)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x11d88a)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x128649276)) (leaf 0x1da3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10de14266)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xdc5b124a)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x141e7c284)) (leaf 0x1fe3bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 34 3 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 41 5 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xee1cc33857) (leaf 0x14585a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe45c1380)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1da394668c5)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x115623444)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x15222414809)) (.fork (leaf 0x16e27c4b893) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xffdf83ee)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc9d8c240)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x133e6027c)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15226444809) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf1ddc256)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xb9d6c236)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x124e42274)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10ae0e41a)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xd8daa248)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x13e675282)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 28 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 37 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 40 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f23dc798e7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xea5cd252)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb1d5c2b6)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x138840)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xde19c17827)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x105e04262)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd1d9c244)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x140850)) (leaf 0x1d638c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x6a054)) (.fork (leaf 0x14224447889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12e8ac)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xc2d7e23c)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12c651278)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2bc53827) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x110619430)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xdf5b724c)) (leaf 0x1a631c61883)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x144e82502)) (leaf 0x2023c4768b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 35 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 13 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf21dc39837) (leaf 0x14968b288))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe35bf37c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x114621440)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x14620c11803)) (.fork (leaf 0x13e2644b893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfedf63ea)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0xc7d8830e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x13e8cc)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x18628c41803) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12b8a6)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x122e3e272)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xa213c2684b)) (.fork (leaf 0x14227c48821) (leaf 0x154878))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x109e0c416)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0x124818)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x10116f) (leaf 0x1418d2)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 28 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(prev h 6 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(bitC h 54 0 0 (by decide)),(pinD h 40 1 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x129822)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11ae2e26e)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x4207c0e81b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x103e003fe)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x122814)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x137e6827e)) (leaf 0x1da3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x5a034)) (.fork (leaf 0x19e27c4788b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf7de825a)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc0d7a2f2)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12a64d276)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x134838)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x102145) (leaf 0xdd5b324a)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x142e7e284)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 38 6 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 34 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 0 (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 41 7 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe65c5250)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee39c6b8c7)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11762726c)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e27c4b817) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x101dfc260)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xcbd9031e)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x134e6227c)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13623445883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf3de0258)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xbcd722e2)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x126645274)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x20238440861)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x185703604))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x10ce12266)) (leaf 0x1ee37c6b8c7))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x12589a)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x1428d4)) (leaf 0x1e23bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 37 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12a8a4)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x11a804)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11ee36270)) (leaf 0x2023846e8d1)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1622bc1882f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x152874))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x107607262)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x123816)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13a66d4d8)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2102202402803004)) (.fork (leaf 0x1a22c448889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xc4581300)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13d84a)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722a453889) (leaf 0x2bf))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x11161b434)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xe05b9370)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x145e84506)) (leaf 0x1ea3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 39 4 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 42 6 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e634c59873)) (.fork (leaf 0xf21dc39867) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x105147) (leaf 0xe2dbe37a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1722dc5a8b3)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x113e2043e)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xfe5f525e)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xc758723e)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x13165b27a)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14624c41803) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba13425845) (leaf 0xeedd63aa)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x121e3c272)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xde19c27847)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10960b414)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xd5da4346)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13be704de)) (leaf 0x1fa3b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 6 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 36 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 39 7 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021e43a839) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe7dc8250)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c728e3)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1378be)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b22644a889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1035ff3fc)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xced96242)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x13766727e)) (leaf 0x1de3b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x4e01c)) (.fork (leaf 0x19e27c4888f) (leaf 0x160eba296))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12d8aa)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xbfd782ee)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12964b276)) (leaf 0x1d2394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10e615266)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xdcdb224a)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x14267d284)) (leaf 0x1de3ac678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 38 5 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 41 6 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f23d4798b5)) (.fork (leaf 0xee1cc2b837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1288a0)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1be35c678c7)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1368bc)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x130830)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xcad8e240)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x13466127c)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023e4748d9)) (.fork (leaf 0x1922a444809) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12c828)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xbbd702de)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x125643484)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1338b6)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xd9dac248)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13f677282)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 37 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 40 7 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23dc798b7)) (.fork (leaf 0xf61cc3585b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xeb5cf252)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb2d5e2ba)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11de34270)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xea15422815) (leaf 0x106605262)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd259d338)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x139e6c280)) (leaf 0x3e8770eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x73066)) (.fork (leaf 0x1a224447889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfb5ef25c)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xc357f2fc)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12d653278)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x17a2d4568a5)) (.fork (leaf 0x15229c52889) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x110e1a432)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xdfdb824c)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x145683504)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 39 3 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 13 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 42 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfe1dc39857) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe3dc037e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x114e22442)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x12222408809)) (.fork (leaf 0x16e27c4c897) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xff5f73ec)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x120810)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x13365f27c)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15224444809) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf0dda256)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xb8d6a236)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13a844)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xda1ac2684b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10a60d418)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x13de74282)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 28 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 37 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 40 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3945a875)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1478de))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe95cb252)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb0d5a2b2)) (leaf 0x1de2bc558a7)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11be3026e)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x14227c1081f)) (.fork (leaf 0x1b627c4d893) (leaf 0x151872))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1318b2)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xd0d9a244)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13866927e)) (leaf 0x1de3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x5d03a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf8dea25a)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x11e80c)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13c8c8)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10fe18268)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x109145) (leaf 0x12689c)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x1438d6)) (leaf 0x1de33c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 38 7 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 4 (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe6dc6250)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c668cb)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x117e2826c)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x420740c815)) (.fork (leaf 0x1422644b889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1025fd3f8)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x121892)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x13f84e)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x5)) (.fork (leaf 0x15623c45883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xf4de2258)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xbdd742e6)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13b846)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0xee1cc33863)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10d613266)) (leaf 0x1ee35c63857))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0xdbdb024a)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x14167b284)) (leaf 0x1de3ac738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 41 4 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xa213425845) (leaf 0xed5d3254)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xb4d62234)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11fe38270)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1722dc1c837)) (.fork (leaf 0x13e26c4b88f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x132834)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd45a1246)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x13ae6e4da)) (leaf 0x3e8770ec1d63886506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2402803004003004)) (.fork (leaf 0x1a625c49883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfc5f13e0)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x11f80e)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x12f65727a)) (leaf 0x1ee39c63867)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1622bc568ab)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x111e1c436)) (leaf 0x1ba36c6589b))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x12781e)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x146685508)) (leaf 0x1ee3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 39 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 36 3 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 42 7 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfe275ec41707e13aee30387950ed93ae61f88eb7852e0a5470c4e0190e61b1c70086ca9d6b21c44338eb3063238640ee82509d67219c18c806f01893ac6148828f1c31399e34c8e669d5f09b41398e1c9d5b33b467e4e439c862d32755ce4316953aa67218b489d4f390c5a34ea59c862d1272dce5b14c53a8e72d8a609d43396c52f4e9f9cb6297274ece5b14b539167228a549d3739145294e999c8a294274bce45149d3a567228a4c9c93392451b4e939c9228d2748ce4914653a3e7248a309d1b39245174e8b9c962752744ce4b13a53a1e72589d09d0b392c4e74e839cae26ca728ce5113453a0672889a09ca7394c4ca4e479ca6264a72ec9851cba391c4bb4e7f9cba25ca73ec863040539ee42f81e69cf3217c0f24e7790be044a73ac85f00e939ce431804c9ce3183443a4e6f8e1a24843884e6d8c3e1e0a735c869010e0cd40704e698d5e399e395870a9ccb1534476854a9cc7388c24286a50901398607288689b7b2d7c3108b609c872d047138b429a3f21a40708d1f01cd38f6037806a9c7f1d743af8e1a9c9b126c045886c9c9328ac7128a2c9c8b29245258e4189e613d4436812d10ed393e51c88b11475396e52b8e2d14b139564ff80d11401397e72f8a1113fe280472a8e5f1cb2392c5088e5b138a27544f38e5f142627bc4fc4e5593b222b44ed4e5b940227fc4dd88a71379397e72f8e5b1c96275c72c89c91caa26e472889a91c9e39047228e491c9a38fc71e8cfb19f224e271ece3d128d38fe71f89549c9b39344af4e499c9225b2722ce4512f93906720898c9c9f393c4cd4e5b9c96396472b8e511ca627ac4f689d913b627544e289c7137626f44da89a3132a396c7238e4312ea25dc4b889651b7a258a72dc98512fe260406e8e5a9cbf27bc4fe4e5d9cba258471089629cbb390c4b24e5b897e21a2725c9cb1c56273272cce571caa26da72bce571cb2392c7238e43130e26244c0897512ee25c44b28dbb12c5396672989969caf39444d24e559caa394c72789989cab39444d34e53931e38a44c84e51933a388c4cf4e4f9c82392c4c54e419c8a39044bd4e459c9239144b54e499c9a39244ae4e4d9c9a393c67c8cf7126d393e71e89449c9b38fc4a94e4b9c82391c4bc4e419c8a39044b44e459c9239144ad4e499c92392c67b8cf51269392e71e89429c9338fc4a84e479c82390c4b34e419c8a39044ac4e459c8a391c67a8cf31265391e71e89409c8b38fc4a74e439c82255c7218e4519e233bc4974e459c7a24f2721ce3f129539067208e4319e633c44984e439c7a24fa720c94d1c7f218c4a44e3d90be24ea71dc00911d2002a71cc00911ce002a71bc00911ca002a71ac00911c6002a719c00911b6002a718c0091182002a717c005112a001a716c0051126001a715c0051122001a714c005111e001a713c001111a000a712c0011116000a711c0011112000a710c001110e000a70fc86510c2220270ec86310be21fa70dc86110ca21f270cc85f10c621ea70bc8590015385642b800a9c2721540054e1190a6002a707c851001538363fa800a9c171fcc0054e098fe2002a703c73b0015381631880069c0718bc0034e018c5a001a6ffc62b000d37f631480069bf7189c0034df98c4a001a6fbc623000d37d62fa80029be717cc0014df18a0e001a6f7c505000d37b628180069bd714040034de989fe001a6f3c4fd000d379627d80069bc713e40034de189ee001a6efc4cd0005377625480069bb7129c0034dd9894a001a6ebc4a3000d375625080069ba7127c0034dd1893a001a6e7c47f0005373623e80029b9711ec0034dc988f2001a6e3c477000d371623a80069b8711cc0034dc188be000a6dfc45d000536f622d80029b7711640014db9800e115c0024db7800e11540024db5800e114c0024db3800e11440024db1800e113c0024daf800e11340024dad8006112c0004dab800611240004da98006111c0004da7800611140004da58006110c0004da3800611040004da1887a00226cfc4270011367621280089b370f540044d9987a600226cbc3d1001136561e780089b270d040044d91867e00226c7c33d0011363610d80049b1708640024d89842e00126c3c2150009361610980049b0708440024d81841e00126bfc20d000935f610580049af708240024d7983ae00026bbc1d5000135d60e980009ae707440004d71839e00026b7c1cb001135b60e480089ad7071c0044d69838a00226b3c1c3001135960a080049ac704fc0024d61827a00126afc13b0009357609c80049ab704dc0024d59826a00126abc1330009355609880049aa704bc0024d51821600026a7c1090001353608380009a9704140004d49820600026a3c09f0009351604e80049a87026c0024d418132001269fc097000934f604a80049a77024c0024d398122001269bc08f000934d604680049a6701a40004d3180ce0002697c065000134b603080049a57017c0024d2980ba0012693c05b0009349602c80049a47015c0024d2180aa001268fc0530009347602880049a3700a40004d19804e000268bc025000134560028023000d344e0028021000d3446002801f000d343e002801d000d3436002801b000d342e0028019000d342600080170005341e00080150005341600080130005340e000801100053406000800f000533fe000800d0005) (ReplayFast.packedGroup 6 0x4ac7c75037816602bc70c50358e16247c3885033952e153c54c4f059e0a21d2784cd2d1a423c22818c0e710d140be710863908da1182816c6ed0de622127eccfd9130539467288a089f9b3f34660502b9f9a32fa814ce5114153f267e489ae9f773eec4df502790e200e46968252a04b08a411687e70f6d408e436808703723f12810c86b090e21ac2d8858aa03f1f0c3e38f1ea03b2ecc13a8bb4a0372bac2da8aeca03330043758c029b0721c41288d8304a5405e2ad817d1c3e38bc70e5015964e3f94592501395f22bec5758aed15be22fc56b501197661a3c5da500f8dde2212806c59f10d9402e12a8870a013219c06288ab0185401e2f485c8a00b12cc2e450038fd60efc43b500183fe0da27ffc12b06cd3ff64388ffb84b2226412a4ff98e521c2a7fbc30f063e3be47374ff58252178c4364ff39032205c4424ff18dce1b8c4424ed59daa21e27f7c4891fdb219c066889901913fae43680871fd310747e24fe78786051c1d24fe58bda21ba7f1c49909853f861d4817f02b53f7e27885429cbb14842918e1a9cab0d8c43b4f8f878a3e3a725ce2108c1396628f85171c35395e43886370f92199a72fc86b0b1e23ec2c54e8990d62074745c4d70b0d392635286a11c3539164348e61114a03aa72dc2df05b6220a727c70f12461c2a7edcfdb1c9e396c7228e93148e39247458e891cbe395c72c8e4b144e285451489d913de39544ec8a15135602d44334e559366271c72a89db13b2285c50a89bb137a033c25e88689cab27544e189d313d227e472a8a0c9d133a244f189ef13ed3a2e4f78e8b13f2283c72f8a289c9f3f1c5384fdb95062a047ed8e4f14e53f6e7498a431d363a8c729cfc714dd3a4e7498e531ca2283c7ed8e8b13f5394e5128e51141227fc5008a23142e22bc50a4e519fb627bc4fb4fdd9d0e277a7edce871d122792743ce871fb63f747288e531fb239727eecfc913613f6e7dd89c09fb325fc23889809faf2ccc7188b349fab2db47178b6e9fa72dec3298b7c9fa33f444348c2f067230b27e8cc2d0e7230ba7e7cfcf10ea32543ea8c929f9f21c464983b519293f3643a8cbd1f1632ea741ccdd1c72337a7e5cce51c76339a745ce8913d23a2c7dd8e5913893a267448fcb1f923a0a7e5cfbb13853f264d5886b135a3bc44334fc794ca21bc2928a669b7b2d846de887704022d7a7e2c18f10d93f0e77c8e1b0c8a1c2a7e0c86b103a3efe26d85869f7b21b427885e30b4d3eee4dd8e4d13793bee43684f10bc63bea7dcce1f1c5638727dbc879103a158c4074fb583f208cc0ec4fb38b6216bc76c4fb18b1a21aa7d7c8751c0a37fc3b64fad9c8239342cd818e9f5709fc34788709f5321ac40f85889f4f31d41b88c769b97151c6f18dcb1c3d3e967cf85b91e253e8e36288729f4316144354de38a86378c2a34f9f8b7a170476c4f9d850209dc70e4f9b8bde13ac2a14f9990e200e414082529f2f30046018f450dea21ca7cac7b9120a1efa7c9c3f710f13e4643484b30bd2130a6bfc2cd1afe0b4a7c7c1ff06bd3e363a4874b1c35379e6f08de70a893e2e417886a9f130e9c1d588829f0f1774433803b018d3e16094818e9f07191c3268e1a9f030d541a98e189eff21cc304871b0d46206c7bc4f7d90e61b2c48a86cc9ba721a42628dd309853dee75782529ef31b1c4394f778ed621d27bacc750f3231da7b9c6f10dee387a7b8c6f10dde1bdc70f855711093dbe43480830162039a7b6c8671c5200d470f80cd018e22847004f6b86d222cc1b14f6990da048c0d181909ecf1ca439888849ecb07dc17482ce9ec71adc25b870a9ec32bac0d48aec9df31adc77c4f5f805a219a7aec63b1c353d6635a8f589eb7330c2108cc49eb318ec3864f5387763d4a7abc7550ea6386a7aaca9d15653d4e0ff826a9ea303a44344f4f90de142c2e94f4d8d9e21ca78fc8371e3d3d2e3c389190f1537f66fe8e1e9e9313b43c14f47994a38d46534f4598020b8c6014f4381d621a27a0c86911460392726c0891c9a21a279fcbd717d53cf661c8e3318753cee3f387c09e63331c7984f398c1221d279bc34507e13cd646a83f89e6716a44364f239e463342798cf23199d3cbe3c9879111093cb641c883311093cae3c488769e53182c43a4f278aca133a792c68311da1a02791cccb1c6e3332790c5790aee386a78fc83d11093c7630b8e1a9e3718d477f4f198a1a1f0278bc86d0b52243c2d04f158a8623fc2a24f138d121a2c4424f118c4221da787c83510762212786c6170cf13c2e575819f15d93c2609583bd02c93c1e33d891d0cf13c16304881b0ed53c0e43785130ba13c061b288c906cd3bfe357872b0e253bf62f485cc9df721b42ba88410b3d3be635a8e1a9def38dc2144ef587ea21e2779c223043a3862778c073091221ca764c22f1d913bbe095835e9ddb21e42b68eeb903e202a774c4ed0a853b9e17082dd1c393b96772888302f205a42a24ee582da05fc2a24ee390f2205c4198edc9dc316dc76c4edf8cfa24643404edd901e21e276dc7590eb6386a76cc68d0d0e387a76bc3451dab10541f84ed38e4e1cb44424ecd8dca3b32768c71d0e2e2212767c29905363862766c6e91c3d3b2e4388eb31d6a3b261138e189d8f21b420a8081031d3b162448867019a3b0e07680ef1c393b064368417010a063a75fc831103e)) (q (ReplayFast.packedGroup 6 0x2a2288eca771511446688c911d17e5446688c911b17c1446680a911917a140566de9015177536f67e98dbd17493f4e7e991151d423a945ab4fd39fa62e4288ad1151d4e445c58e5115a22644545835113a222444c5795111a21a444456e510da21a443c563510d9d1a443455a4e8d9d2a3a3454f4e959f8e3a545454e3d9c4634147588e3c9f8f3a747e38a78a2c3340467f8e21008e3bcc0154fb985021a4434b82771f71405e2aa8175202d457e43785190bd212c42e44f278a2a1d0c71284ed09ae3c9a8aec1c10359456e0e08076a2b30cec0f75157879a045a8aac423040d3f3621181ec9d0710e40f54fcf8872060a7ddc43902293a4e7498a051f763f3c50e4e9d9d263a747418a069e8f3d1c7e651239e8e448a88fd11f2245454e6398c84a2a331c4642514f98e6320a8a6cc711905452e6278c60a293313c62f5147983a391a8a2cbff1821450e5fe8c10a2832ffc607513f97fa303a89ecbd717d944ee5d78bc4a2732ec45e2513797622f1a89ace8f1735390e5888e42a2672c4c721513195d22bf2897cae715f944b65748afea2572aec5685129957a2b4a7edcfdb15553a1e7ed8aa89d273a4c74389e09d2727744fa4ead99aa3ab2748ccd31d593a6e66a8cd89d47334c66c5127a24e2a4a729d12715213f6e8938fdb15293a7e74f8a7aa24f449c7298ea31d363a447498a44a24f3a7c53f51259d3e29f2756ccd71d593c8e6648f229f9b32e47e65123996e3f32815ccb520554486659902a9e8f32447a3511f991e3d1a7eccc8d1fb13f466458fd89cff322473f4e479856391a740cc291d013cf66138f3d1fa230ca79ecf3d187d44765ee911b979a44665db9015974236f67e98b8c9d1f2d747474e9796b63a5a74ccb591d313f565aa8ea09fa73a947e98fd516a636f45b14fd59faa2dc27e9cfd316fd390e5918e429d572c847554ea9963e3aa27ebcb1b1d4d3a9688b8ea51fae2c6480a8b289faf3f5c59b511796064456577911395b24446561910f9562443654d8e8d950e3a567e38a749d3b286c7dd4fc79f9e3f1c74e8e95147a28647464fc79f8e29a27e7ca031d0727744f84e8592e23a127e5c96f1d093ab67568fcb1d06338a7e5cfcb19d53ab67568fcf1d0633827e7cfcb19d13d1e7a38ca31f9e326a7a3cf4719593f667ec8ca11f9e32627eccf47195539fe73f8c9f1f9e325a73fcf471951391e7238fd1186d391e79e8c429d033a047e88c349d033cf46204fc99f923f446184fc99e7a30f2747ce8f1f9236f45b54fc99faa2de2747cfd3170d3a5e74b8e8f1b7a2da2747cfd516ed3a5e7e98b849d333a6474b8dbd16cd3a5e7ea8b749d333f4c5c14ea19d423a646de8b649d333f545b94ea19fa62e02721ce431d4240545984ea19fae2cfa755ceab1d4240545974ea19fae2cf2754cea91d4240545964ea19fae2cea753cea71d4240545954ea19fae2ce274fce9f1d423a445208e989d3f3f1c5364fbb9f763a7c74b8e8f147d3eee7e38a6a9d0b3a147dd8fc91d02391c73f8fd8a21713744355109869621dc3a28874a20f1d3c26b856d20f144166118c21220a308418d8c22a20b1c7c43951038e720ce4434510190e2219c01d80c7018a093c44f8f9c9ee31bd47b84eb990f2105c75c500f9c4a053c092810c9f2f30046018f97201d43fe71386450c3217da87ece230906120287dc8770b2a16443c150f990de17a4802500190ee104c8004fb59c4e3ed287bce230146020403550f5a00a21ba879c81d10e943c6711806f051201aa71dce3b10b943be71d885ca1db08a41188e68a1d721e440e874d10153b5e76b8878a1d30b4c46482d4a1cf12dc2b38e62a1cb0b5c45282d0a1c71c3447a8712a1c321ac2c788ef0b193d067a08f50a1bf38ac05050dd87f221e286dc3f110f143661fd8878a1af0d7c43b50d58b4e21b2869c5a310d943462c5886aa19f162443550cd8b4a21b2865c5a110d9432615f8872a18f389c2fb50c59c6a1fda861c76d10e943063c28876a17f1e3443b50bd8f0e21da85dc78310ed42e63c588769c7338e421d50b78192219a85ac5cf10dd42ce2e5886ea16338ac25550af8d9a21ca856c6c910e542ae71381d8a1531b2c43950a78cce21c2852c66510e1428e712810ca1430b04439509f858621ca84ec2c710e538ce7198342a1370b1443950999c5a142284bce2300d542560618866a12703344335091818a219a847c0c710cd42360658866a117094443850899c4200aa843c24f10e142161b08876a1070da443b508186ce21da83fc36510ed41f671a83d6a0f738a403150799c4a133a83bc19310d941d60ca886ca0e7064443650719c620732837c19710d941b612b8870a0d7094c43850698ede21d2833c77110e941963b98874a0c7198c43850619c72216a82fc80f10f1417671d885ca0b7202443c50598ba221ba82bc58710d541563b48874a0a7204443c5051901a21e2827c80b10f141360718868a0970384434504987e621e2823c4c710d141167118480a087130c4345041898a21a281fc5cd10dd40f62e4886ea05338ec21f4fdd86da0dcc4414e5190da16bc78b4e919d22394450f8a21142e28544f7886701ea21a44ff8a0513e63f744ec84b513b5394672889ff2052219c4f789f31fba276405489daa07721bc2e589030b9d40e611982391c313e3e43b841d10ee) (ReplayFast.packedGroup 6 0x4942976d0ad122242a2975c6a90d56386a974c869014e40c2973cbb31f722ed2972c46f0fd219e2971c2e505d6220a970cef110d54b7e112822b1c314b7643c85751086416a911c7e71b96488a96dc86d108213c486a527990e62f6c7a29278a5b321b420e812b20e54b5e8c192bf1c354b5663a92a918ed4b4e83592d184de09c444152cf8e561c52966c64125971c6c38652c99e46448479892b8a58f432c483900ca58b1e641bd8876a5871f243df52c18bb221aa95fc87510363f6e2ff8f769d0f4aec7438fdb24da2a127edce531fb54af662291d7188d4aee51c8875221628ea8c3c7e7193949267e58866a46748cc9248870a20b219c882918710e14ae666d8eaca56f12bc2499044a56b21e442087511db94ace1dd83a4a56340cc53952af90ee07fc956c3bb21ad4aae40187ff21754aa63d287a31c3d4a9e726849905a14a96881872f05ad47e68fc8874a54707dc16e90e4a543285c07a8a14a53f0c3c183529d90ea136494dc5fd1eed4a6605f80b921914a5e0238dc2a52b1d1c4094e058fce19e26e1c02f2111411e8238dc32085473643a88711c3e47343028e05214d4a4e1de83a4a38f21ac2d791c6a52321ac2d784d91f614a3e3ea8874a477386c72c84df247537a682b8de921a14a360fd90aaa51721d40ef81dd1eee1f24438528980664222943c6191c354a166f28544a507435c84081f71ac63872940c8711db2387c30290a6a4ff400c33e527d882a0ff293dc81f21a138ee41d8e3aa4f32f8c5fa8c06a4ef21ac86788f721a13a4e4f78e92a4eb20744354e8580e2464a7e5cfcb007a3a12939cb93174d49c663a87a518ed49be85b8d23212149b654b816f153149ae60082ef180549a620e81ff059a236416c52679c42386291dce3f2475499643b8e55118e4202931cc5718d13ea643588731bb2121c7d4526190e639c442f81e8a4bf3a8c7484dc59fbe13c46e2525d952e156c54c525b95822b22728ce5110d9496619692579ea235fc7614dd181de21a26ebcdd71e653dce6008f731805375e6eb8dd1215137666ee8dd9215138ee3f18e3aa4ab21b42728f331bda15126edcf4d1bb63de2929c1fd21ad39462728e50a4a317ec863524f80f6437a926c67d122e19fa925ca970aaa2a62924cb4f1e522d428c3cc21230e308a923cec3211d491627887e11fbe37166e2854aa47316b491c524388de21a28fbc86d0b5e47da920c4851c3548fe50b8a1501fa040470e523da0f2386a6f5cdeb1f6148ee70d84d120f148e62d98884a46f2fe4605523580da425a6e5cdb31b5e371c6e55233969e48045a851a580924692918ced91c3e48be3098682a45b1f847ef522b98da31fa7e8c61f0fbe1a0a88fd11f1fa23c8c8908ea31e623a42914c6170bfa1d2486352278b62387a912cac915bd488e23487e70cfd488623487e70cf9395e4388ed91c3e181472b521f890e1b4290ecf771bd6419290dc4631c95486643684e50b5e435290bc8710f9248563048dc9a0c63724853521390ea1f2439e9206a42321cc304882d1ef1483e436841d0256408a906c873090e45da905d0571bb23ec2904c6950d262212903c875237247327c7cedf1f1d46fe8df886c9e9f17647a75205a1b6105c4365203815602b470c52019ce2078c43951ff9a8634fc84651fd8c0243fa8fdc871075e00ec8455185830e06148c251f989b21e9482a51f789d243528fad0d7059a39047268f16a3e7080436f82cca3e3176428585d4a3df219c01a8101211d47b66c1919302b547ae72680d5208547a680183bb0cf1479e28e903ca3cb40f448090b4a3c71fa47ef51e18a32145470d51df829638628eec5f90c1e431a8edc32d014e0c1a7a5cf4b10ed37e633c867d1bf2372a8ecc5110a1e386a8ebc76110f20d443ab8876a3ab049c85151d38286428a8e8c51b0fce1eda7c7c877025610747c786810cfa08041e390d6a39f21cc242882d22ed464681b9190a2ef21cc3049176a39b21d483290670c0a136470f51cb8e321c8479751c99f663b648e3c4d9219d47163a087431c35470e2fe90c6a383176428985d4a37f123c2d891bd9e6623f486651bb8bf643fa8d5c741235546e63ca87971c3d46de24590fca21344241a28875236b207482751b38bfa43fa8d8c07310cd46be7f290b4a35b144c3e587c0a35717fc87f51a990ee210443651a783ba42aa8d2c02f015a051484451a383fa42aa8d0c879082e436c8cfc187030a38628cec16702d63b9a8cdc149207946660da90b4a32f0d3c1a68e18a32b055c45a8158a327059c0b58e1ca3230cb4183518f8cbe19847bb4f6b9ed621da7c5cf8b10e9463643c881b0e8e413a8c5c03102a242228c4c4ad2089461e18f872510e5461611d823d1c31460e3a6874f1c3546063a6917f8c2e431a8bed17d0e3e0c6c439517d8e4621c28bdc71f0e3621c443383af007641aa8bccc0b181a3d145fa8bd917c545de439871b1ef145d6437850b0bb241628b9c86f0a3212e481e517190ce424c450908ea2df21dc20e812921ad39fe63c8e7ea2db3154635516b98aa319a7e4cc49184a3f228b4cc051829459e5ef8bf6a2cb2f7c5f8516397722f3a7e9cfd31745443e5c78ba29fab2e3c5d44fd79fae3f5288bcaf116093a9e5788b0a9d4b2b1456d4ea1958a2b82746ce8d15653f1e7e38a8ea22b29dc547511b9f8e))) (q (q (ReplayFast.packedGroup 6 0x41bc4519076a3534cbc3298e2510de21ac2b491a910ce21bc01a8f03268221bc2b48e2526c2219c01a886f0ad238946a4933f02ba21dc9a2886901de4d3499884bb097212dc9b48e1b1db621c443a881d09b617f488d87d326e6204a9b0d0a326c2044499884bb097212dc6e8887526d2386c40e918310e2204c2fe911b21863c443bb90d6a3534d5477390a3235221d4999933126b14dce3bb8774a6e312ec6e890b6a6df4d54851536da682482a782c871063247ea9b5c875240217fc86452078c76470a9b4c867006e0c64846532f82964cbc9b4886f21464d5443585691e064d828d8d36710d14d3643785690bb240ea781c17702f6396a9b0c86f26c642d49b09340a6d321bc43593330bb24da2999c86f0ad237542ee903aa6d321bc289903f21663fd440288770fc221d48d686510c9e3c82997c86f265e4da42b4886aa6d321ac6a48d4f10ce4da499988771e064d3443784b91c4a12dc70d864f0eba12cc434886705ba144c8d48ee71d8646c490387e126d54d3644b81af02ba396c6aa817b1dcd3c0e437886726d212cc43484bb05ba37548d48f031dce3b0c7f2934d26c94cbe0a5886f0972389425b8e1b096621a443384bb05ba428c3ae864f021e04449aa8ec310d621d47149303216e15a440e85dd063245f4997920b25223c14438536b8f9a1f029a6cd1d1c8937566a78d491ba94da66a78d4910de21ac2ec85dd1bab4bec0af8d551dcd481e438827d063200dc83553679fca178c9b34f058f9247329add35f086e10ac21883d907c60f7c1f483e7070e0df49ad53639fca17a42f1886926cf4d9c436534590de3fde2858efca53721d470d918325354d3e9a7886ea35321bc08d934f10d94d6643785691a9220749ac88131dce04748d4535b9c4a21bc1d4887526b60ebc438928f075238944358ff710de352472d9345097612cc433936310d13fde851815302220554437936510ea21ac40e85691c52219c7fb886b10ea20743ff87fd1eee3c1430590c922fa39ba7fbce5b01fe42547fb873f240e204c6ea8ef922e6457c7f285e326d14d6e9aa935b10d615a440e934d26b24cc4409534d90de15a49a6903aa6d321a49b3c0871f893fde43790d705963fdc8b98fe50bc63f129b2c4bb1ba2424a9b1c1af26054d164378569207617649a25361806a219a9afc38926bd4d36712886f26aa20742ee90a326b24d6c43388131df2457c8b98ee71cb621a47f28d571aaa03c48384d23897637449a453459cb605dc0d88161006a219a99ed33d10d546c643784bb0966396c8d8886f1a3a45c46b68d6722ea142c2f1886d030a105c83a808710d217a425985d4a36339147f29174a68f12cc434535f87c60fa49af886f085610c49a3814b10d6219c01a934102ee05ec72d534790de4d1c8d8814b268a21d47e08d23207612ec9a6535f90de4d1c435814b1c4a21bc9aa8875214620749ac935b10263be4773811b10da4d762f19172a6b7052c8518ee7267646a608d91a8a6b3428c39f8877023a3b9a9abd1731c354d2e421883f26954d560878ee6a6a71cfc9a8c83f1025348e6948d2302b937462598dd110cd4d3e2f19174a69b219c8d8803522e206bc9a2815d02f6396a9a5c877260221b29a2c86b02224d129a4c8670bba00d484753478ad221aa9a2d057103a21d29a1d33702b94d062ec85dd02b54cfe4378d491fea45d40ae533d8ad23f0299dc11d0296428a99cc1dd1c314cde8858874a66b1ae4970909ea66734046829329232e428a998c4b91df1347e9918d1f1afe3872997c86d010e21bc7e28fe50a364162996c0a9096a21a2995cb9f177a2efc8088b8b221d4ca64378ff50a364162993d0a71b92380c70f53259082416a991c86901da01f48184d3da12234f48475321952e2a640ba817d1c394c7e19a931d810e0b3298dc81d10e9356e0ac8d5b02b54c6672084f11ca941062379040a62f03c40798882a62b0a140fe91a6a627363470e51f18bd247c2988c649223d4c3e04290f09f8f0c3c18c831f0e2618d44384e9d9d263a7495089fe9f933f942f1906ea28f21c484388cf20d9447e39984b30e153a368be910305e61c4a77ec4b31df93ef67168e1e9bab3bec6ea8fbca237460c8e14fcb8fb61a2c92652bba5762a144338fcb13de446c7aa92b11d19461e8c3911ea20b44148a352bda57a44147e44e7fa30e39fa79ed1051e79449695d91249faf48cc7eb4e99a4663a6274bd2331d2d44d691991349ca74aec7294e9fa5763a7a924d24925763f1a893d2bb224d36f695d9233249236f27e9d249257648cc7e95111a57649248885119a49248cc95d9118a02b492495d9233202a2f3a986d2492576446a889d2492576444c582530ba57649247464e95a576492474a4e9da576492474e4e93a5764924749510da57649248868ae0a2573a1c89551299d0e44a27a3d1871e8d448e8c391229fb3461c7ec514ba57a452a8a4d2bd22913a068828e809c8f441460f8e46a6134af46255307a57a3132982c41907720cc40de843520514c0e43380ef006a424a980c12921454bfe25786b70e154bf60fe82cca5f70564692815ea00f401c43752f990e6386c97585fb1ef14bde8098abf15914bd63e187c711094bce2e185bf1c3d4bc6435855d0b62397a977c8771c3e46e430a8f2a9e23080478850b7a11a225c85b52518c32) (ReplayFast.packedGroup 6 0x52c435856910264d2c16b82d31e22393481d933f24aa21c4794931b0b02430a900d2011e5221c29b5c11121854c6e7128ef9208a386c9a288749cc3191488f535b886e42f48f283d907ce4d6c1f383d923ca42849b2915b1c4a10dc85e8ef910de0f7c0888875218621ac2ff86091c3621c48738e4d1cde0b4c8be90ed23f54d6e9ad934d10d54d6e8508e251df24d6c73750a190e6427445090a0a6cb389421b90bd1df2440c81a870b0e22194c8be91fb10de389485e8ef922b60f8c1f493651cea3724436811b021e052c8515365886e389485e8ef9206a21c4900871122fa1c2c329915b26ca4d34435536590e2052c01d83af1b0638748139343218539d643b810f2675456e435881d10e942f685e886b103a21d293ad27510e942f68f2843710de0f641f183df07d20f9c4358569029640ec43390bd021e044443a90c320ce244c43883af240200ec8ad93410d4639bc8be91fb210e194c8768d2d223e38744348d7d21c9456e439831921394ca66d38da3265221ba85ed0a31c824d8c35787ff1ce221dc85e862121ca457c4344e7190de3fd48b953639c4a21bc9ae911b10d934a68be870c9acf359c43a511b9b464dd4325870b223e4d7e88188691a4b021c16951e590de47942b4886aa3cb219c8f28d25086e4d7c43986a31c4a446c9668e1b10e61a8c43591cf10e9446e692911b10e234a49a6886a9c63010c7a04d2990de052c92a933f2075446e692935f10e610dc1ef83e9223645f438d886710e200ec6948d851c6134a64358871075e219c01d810f1a9621cc6848d0510de38746948d4926c621ba694d0b523324d046968d29210e425473884891cf2456c73a511b90e61a8c7374e319b12451a8add15b03e137f60438868a67f177443552e1a5c2219a92ac3af26a94d6e0a5886f0e36219c438803b075e056443585dd0ad240ea8ddd2a91c5238729aed35d10dd363e0218e1ca65317648ec90b2a5f715a440f8812a3cb349421b935f10e60f8c1f488750c9e47926b3d0c311f241926e4c5751082204a94ece2905d238728f2c5ff0d461c2c386871b10ce052c8f2910b103617fc6d38dab23061a8c712886f10d64b5c86185691c12204c3988e0f1da2175c81d51e590e2369c6d59183075e428c438886f21fe21dc9808ff510da15d48f2919926ab00ec0ac4f7b90e208847bd4d25a6be21cc712886f097212dc70d8d250d4646ac43a4d259a4a21bc25c8e25096e386c9af88730d460f8c1ef935510d6207c1d7887110ea4a3c31d871b0bf648348c1929d1b914d5643784b91c4a12dc70d887310ea460c9aa886b10de15a42ff88770d4635246a7811d1fea45d46b38d8d1c3a4bec2ee93289b9337248e6535590e617fc351935521ad359e84193559e223fee32290c69eff049c86b4d25886e21bc433935f085610c41f183df07d20f9c1c7838d06fa349497088750972389425b8e1b0966219c25d88730d463dfc8c185ff103621c47fd8f79215a45f437f90c71e220bb417390ff10e221a4433887726aa0edc70e8ec3110600dc847906b1ace35b2692c86f0972389425b8e1b10e61a8c6928d8f10e61a8c43784b91c4a12dc70d863b0e361c4c2fd84b310d2400c43384bb237621dc1de83b71dfe4d6c43b910310de3c44338860f059a3934043886d0aea178c92a933f26aa21cc6a48e5510ea36349978dfd1c394cfe8518e410a8a3c5c80687f910d600ec6ec9017267d4d6e86387fb1e9a0bb41739317110606bc7f64d8f90de12cc4348867096e12e443986a31b1e21ac2b4881f26b621dc76d8813108221b408d80872146357483b4d8f90de219c7fd84b91c4a12dc70d84b310d212ec43986a31c3a3b0c01b8fed211a363c8be8e3105da446c6ca83b710ee3b6c87f92012015446e0d788829c6321bc25c8e25096e386c43986a3265e21d2692c8710c761c6c2fd8713237621dc1db87310e52349417682e70dea220c7188875223619ac9b290a69a4b21cc7a6881f10d549be0208e1c9ad339340438efaa6ef0cd49bb4d6d9a4239129b2c7d10f9e22126fec6f726b338a470f535590ee047485193699abe39528ddc6a31db646ea9bbd31f059a393477d535b9a1a04749ad90a2a65f21cc2ff881b1e993fee6c28d891ff54d6e087803b1c3a36146c4900aa6bf3894437842b08620f641f183df07d20f9c9af935b265e0e3c9bb9331097212dc4338e1b26d221bc25c8e25096e386c43393310c764d546a493591bfa4d9425d8d6d1ad23a34937536590d615a40d7886f1ba24bec9b291751a4a39826fec8752306396c1db91b310ed4d669ac886aa6ab428c9aa886f096621a425d930310de389499884b9096e386c31d8e2910ce389470d886b022206d42b48875230617f488d881d24163ec48618df11bf94da6438936906324c6c9b58870a63721d48c1864510de431c7738f1110d615a49ac931b2146204c8858d5f21861ddc72a5377a65e0e3c9ad842b08620f8c1f4937710ce00d48d4537790de4ddc435886f20764d342ee8dd526dd39867f290709a3b18748635359a6b221d26b4cdd1096612ec6b68d6926ca34747305379903a204a9bbc56910d54dd6734872b2667192c7e153739ec63f0a8d4c86f1e0621ac2b4934120754cbe9ad935f085610c41f183df07d24cbc1ce91a8a6d312ec6e89368a68b1d34903536190da)) (q (ReplayFast.packedGroup 6 0x396670d8e5909d6157c9e353cb90ce00c484653c9a372136486153c789ae41e29e2cda70d3618749d053c3903e158c9a54f9190d63e4482b51eba3d621d29e0c48522354efe1978306a65b4cb443353bd90d240c444d8f50a7773e347ca5105a20a45229dcc0a5028a370a9dbd39d2746220a9dace9526163d549368a84a7670ebc96893349e8721a4818889d1e854ec639e87df23594ae6628887522da32048918f2325723cc48908fd918f631f47ba8c6522d53cf66039309a612305c79e53afa75240f29d6c79d18ed4eae8819030a75315cc2b88e1aa74f344c688923f10cd4e4e9cb8e6f0e364e4a830c82720c14e9681f890d21654e8e5d98fab17694e867c6939f8bfe431a9cecbb5176609ec9cdd01110e14af65d988d1176945a68b492bca72f1a9c9cb53999c9e4e5e1438872a72b193c72e5393850e21ca7aec6411eb9437643c904911ae43729c8c73308de19f29c7c4b9096e3d5a917c72b245d39ee434873320854d8e29087550f6d39b63ef8e6ca16f42dc433538d8fc239643db51eb89b61f2c7bb4f91920e3e829c5cd891c394d7e4368ad520363f0e56f8af49d3b219c4f78e9c9ceb1c6c4384f0b90ea20748324f619ec23c2c441524f9d86493a6c0d0d71b02420296bc4e70fd215144818548a57f1ab43588e1aa2371ac424b90449c130a3c0ee821d25194ca6018908a9fbb03c40798fdd1d85352e05e80bf1b063b0a809cafb20262b5456f52cb8d464b2a885c3472345383e0ee825aa6cb0ddc441527590da10747c24efd9dfa21ba99fcaeb25e62bb2999d3330e154cd6438900b118641aa9a8cedb26a1349e6938d2b21294e1e8d891709ce305dc0bd8882a2b7020c84b51b18146029470c518fa31e21d28f2c3171105463e712886f07be0fa48c78d4923ca201c8d88ef8a3cb1d1c1f383e907be0f8c1ec843710de47948ad88671ce24e1c8c79335267e0f9c1f483df07c60f6421b886f23ca456c4338e71270e463c99a8e2524ea12cc25c84b726ca21a49b58e1aa4eb352443792750aea204c41e8e0f2216352c737917d021e0ebc43593291c121e747bb908124020e348fd533f90da4cfc71284b3097212dc9b2886926d6386a99fd33f10de39bc712886d2236442c6a487632402428495f86c325ae3c848228e4d1f8a3f9428d903ca67f4cfc73a886f1f86194c876870b223e4d7a7e1ce6f22fa389488d8d4b1fca3f0c7f28d4b10de4dac790938a9f8721a43998fc30af24e2a99fc86f1c4a21b488d88771a923f1499f8e4d1cde45f4712886f0e663f0c2bc918925c211bc2f48f9123d6037c85b533f9fd621a2813cd83204d4e2e85a83af0076360c435906b268234b470e5335924e1e5499a87930f2249d4437938b1c4a12e425b9365267d4e2e6a5886f021e0ebc4358569102620e4994533fa1fe386a994c03b10de39bc81d917d0bae176c9a08ed11ece21cc850870b03c2194c813d0271c394cd68858d4924ea389443788071df21a8c43990a10632078499a886b219e043c70e8e2925e63f248b9531ba60e316a8c7c3e707b24794712886f07be463c99884b3097212dc9b2886923064dac70d518f90ce39c4437918f0ad221aa8c7c86f20764c044354f3983fe43927acc08726b54c062ec85dd2713052c92a53879ce2219c8f28e25086e21bc1ec83df07d20f9c9c3938926023d6493a8e2510de352479c910b231e3ddc32a870d1df24c6c8b94f599eb23be44359329029649548cc933f120642ca738c86722b64794712843710de0f641ef83e907ce21c49c39389260239c46a48f3910ea442c435881d1eee38243e8938b23623be29c5c86b103a40d44098e0f271539c6438886723ca0f641f183df07d20f9c7ac886f270e389477c814b214639c435190a110de4e3443b92010d5e342485e90e51af64d8c9ad8e7d040a3a0c73d538da2be21a28d8d15f236245ca9c5c86f2076175c7b3531b8bd24d9c4344f298bb61f4483053639c9a021c77d4f599eb24e241f383df086e21bc8f293871c4a4d8c9c4843710de0f9c1ef83d923ca4e1c7945363a6c6386a794d035220639bc395936f05a64b847945301a71210dc437880307ce0f7c1ec91e5270e0fa49808d4926354c063fe88031eb24e241f383df07c610dc43791e5270e0fa443a873f260221da7acd38907ce0f7c1ec843723ca219c35a863b1eb240d438d90a124024e2c3a68874a717431c9b588691e224a929c4c86f096e389425c8e1b096621a41f383df07b247949b2933126d61d3443a53878ad221aa9c2cf590e1a1904790538390ee0ef486b538190ee0ef4840537f86f21e6443b537d897212dc70d5301a06a440c0a58e2510de428c9808e411ce23fd44368e1b201a393424b82d2a6f7412c455904ca3ab053c8ea536fa2fa1c6c84f4dd590de12e499451a990ea442c82a4f39a4023ce4850531ba06a440c4378e6f0e561ccc8be871b05ae0b4c434909f1e224d9c72692e122e64c6a8add15b0e8e21d2794ce4d2089456e8f28e2510de0f641ef83e722b64cc425984b9096e21a470d936526d54d2e4218812a17b3c44872536b8c8a431c30b861b21c94d9625c8e25096e386c4339201214217fc43a515ba2b6219a9adc2d3118a0b428add15b26b64d94900936aa6cb4d6c9b2915b1c4a42f477c91e510de0f8c1ef83e907ce4d2c9a6886aa697) (ReplayFast.packedGroup 6 0x53966a28d2b2715538e1999028a9c3354c1b554df90d21fbc1dd83bd0e6611bc32485e91bf1537624994caa9b7358c6af81609bf3374c6fc54d98c12528aa6bc11d2147043c85154d5a57a2e7a7adcf5b29aa21dc661884f19893d6e7ad886ca9ab330c20f8cc4a253534455c9128a0272b948094deb8f021dec76e4df19be237aaa69c5b5034e21b2a68caad282e2aba97bc86d15ae2b8c97b54c990de40fca6494d0a06f40dc43454d18bd221a2a67c0391ef5533698d8c6ca99719143258e1aa9934d9c81f54c79da23d32994c3192651477e0a691dea98b443ca61d1171fad53068b29168a97f11b433f54bd85aa22a416b54bb9dce0a1c16454b995d6068c5764fc3834e2afc5768ac91f8552de4338071063242da74ad4af10d228049508e94a96b386c95f90c6a967105c81154b19d3a52be4ec932d13b552b65658adf28b1505ea0b886ea9574fec5d554a98c7a190c70d54a790ea1f2483254a58aca159c70d4fa390e63e8c49190aca94721cc38d8f4ca9433ee47924f7f90ee465c0ff8f7ea93f148483c50b99e56246c85c549d829a052c767549b81ee09e4719548580fa52127dec2e90de23ef2852c03d00764292a4cc86701de51a298ec41d2639525e6959468a92b07fc20e931ea9270b8403e90e8a92321bc2b4903aa91f2ecc7ce8bb4a91b3aa457a8b08a9172ecc9f78bb4a91347444375487a65a45f417c8e6ea90b0bbc8745483850a3862a40c28728f951fe16688d3059d51f677392a305a601f470e547b89e21e3aa3cc47104d219e2a3bd0c91a824272754d1271d513f5e8938fd69d57449c7555133a24e44ca721d1271c8536f68938dbc9fa7449c7e95015a24e4052a02c87710825012923c8671ab6491aa3ac873103e3de284dc8731c3a3b9c0f0909a9f7b3ef470e528fa51e0ed4438527f877649faa39c2d305a2440c7888682a8e302cc02290889d0b427484f81e11d0951be1ff8401282551b643b81ff2002356486b4df98e6637e271cc4011c7151ae75b8ef4a8d3219c01a9170a8cf13ac883546590de145487c534b8d5e4d2aa31c2d71a760b32775c8790d463baaa30c74b278d496e57c90132036496a9bfd37f258a3872a2fd17d06220c6438686a310e54bce979886aa75321b42f193a91c3613ac799545d88de17a46f1545b97661a5c5da545995ee2afc75251bba58a46eaa2bc64b08da19e2a2ac6bf0d7a3dda860c3b1251e21c285dc8772176249c86054538e3618d438954518aba4d3aa27c4690d2e19eaa26cc7b18fa3dd4629916aa897206c9a95385a70a15dc9be544990d612142b79056a88f45f438d91faa88b36946d184b926e9510e2b491f0a3774dfc8dd5441817a02fc845543f892a410a790cf2126a54ab643b8e41255950f66a19074a87721dc0959382a87301ec7a1536990ee048c9b450fd891a43f2a1bd3f920b150d62eb85e120b150ce3e287d90f8150c62b6856f1c35479619091e4a85f18fc965542d896e3972a14d42910ed50ae3248e66a8530f147775427810e0cb41664e8f90f21d1c7475127962e4fe458a514ba296449ca128a8ca24f449c5525425952e2a6445d8a84a8472f2c5e4828b0d4e21ca82ac87509b6182482a89271eed508626484cb1c3d507e18383130616220aa0ec1f321553bbe43b84151ddd486e320921aa83718fc39e87e10f921f0294bc14d252d506643383190076402267fd1b119fd419e43a90c31226419aa0bc56b10d5505625684b11c35504e0b68169110550465509033281f29cc88a8aa1154649b4542911ca15321cc38f90a8a81b17c4398884720b9502e4208563103a4a52a04c5fb1c92431aa00c46f2801501e6038c0920322fbc8b2540590ee13c43f090baa8070a2c3518872a5d74bac9d054018bde3f7a9ffcc7b1fb13a3e351881b20a544b62f2903ca26344c48968aeb15da2b8c56b88bf15a93a6643a881d1eed4c1e435881d2415414e43c904f121e414a969d32d21653e264388f8925a547268e4886a9c8f391c98351499c8e4522754cea91d31394e7298aa4a297449c5535307a60e452a919d30718b93a5e74b92331d1e2e729fece9717314fee74b8b969d03306c74053f9836a219a9fbd37d10dd4a0e9418876a79336c49e44e599f1a39629d0cdab27414e366d38da30ca24e32927cd13249d4fd635192faa79745f49e553c59b564f129e1c69d278539b67368876a7e717fc43a533b821e4cea94bc0a5252d49463199250a45318f491451f3883e47ca8fec74123f93d3e7a7886ea40b15a443c856b0aba48128c0c6b3230146262b38485231138f643c881b0e7e202a8d9c7412365462e117918a9fff21dc20a8ffe9d773aec43a4cff99fe38f29f8cf8b08054a36119928ca77301149dc4e09869a382298ac227068e4c529f7c6911f3a1a5c7de53458d6a4d129b2cc7518ee3e9c9b251d586924752976d2ed10e538ee39a8e3aa7db21dc6be8d8b06c14fae2b284d50a1e41e28d5c6a1235539e69008e78a22b449488a53e990d201ec81853c18ac24f02963d2c710d94f9e328864f1c354f9641f9052a7c7207c82853e1908641429efcd9511054f761a383491c314f6e2b4904ea7b342ac70c53d790f23e0482453d5868a21da9e5c71b279621c29e9c60910e14a361a3928ca7a3306474053cf90f21d7c77653c9a79221d29e6c3b31c71)))) (q (q (q (ReplayFast.packedGroup 6 0x21c7b84de390d620b439894df077a146c3f790590aba529443693a10bfe021c78886711e9a378c16753db90f238fc9ed886a9ee34c5c8184de39bc63dc42a354af90ce52bc437839110e219241ca93cf2a3a1fbc8d687490e964df4a23870ca89b31d49548c76a79f219c438864910de0e5443c886b27b64f3c3ae937d28be47ea753d37d285537be8be9534a4431a5c9104dc5a02a511ca9a553ba042387aa57d52310de537e434851b0966537a885c2952215497e348922ea80f2f945fa940724be301aa91c867072a0e443f788772a4621bc32494af0e3644a4435953b282221a48948293014e0cb494f88750e7a543c8e78e5caa7754ec38684b71cba543c43a541189661ccca9854af8c9221bca91887710ce0e541c88871295e21b4a0888692a3a511ca9d870d10d6371443a5405835e056aa9bc5d70bb64d044428e37282537162ae84b7235639749be953f89de4f1aa20c07d277950464378867072a405498854af90ce0e041ca8ffd10e252bc324886f2a460e5c20b9411223e21a404381b9288221bc32488770fde546443a5441a3f6511c01d8e8d290e1c4ca2093bca8230e5480a518b808a02948c551298ea649427d2c4d109c6527a7cfcf9f1f4952be43788770a3652bca0d88749f6b3ed470c54af90de52bc892914b2252541c5428a8d2822541456791310a36318c43b8867072a0e443f78b8b2a7e21b456a85e309e248b46e28ae30a96496c899913510d6406c80a94471e0a304ca9d8bd91cde12cca9b886914022e7c95092bb0c9254d4565871317de4d7c3368671161e2ed4a028f2b1d5644ec6588def27f63cfc55f8f7317563a9489f8bc11d4e540c7548be717262fe45d38c0b177a4f44a848e4717c62fd46039309246631b48a9944d22d24594a11910f1fae2c0488b5537872a219c1c082671ff945860189160aa7f219c1c083951ffa21c4437851b2a4621dc1cb87ef082e21ac80a91fb288e00ec190953b2a7e54dc3249311290e3a3438987c110d2021c6d0953d282e41647f29441206154f63f78397072a0e04433886f2a46105c4358871007647ec190953f2a6e40549889487288e192438988772a76146c3e08869010e36847378ffd2a7a12e4a5291ab10e954f682c8fe50bc654f2a20d44129c936864348ffd1b2a4fe42eb85db2682356c69694e51b4206dc1e4900b079638dc7e78f671c160602a9bd53f10ce21c401d8395288e405443583811ffa21bc1cb826104da0994a9b826504c2146c38686510c9e5294aa0851b2a59550643480872a824deaaa1c08726f554de99684b31e8254dc43455419fca40f2a9fc87710de1fbc324951910e954f69b390751aae539643491030e5640c476194e51afa0b3aa9dc7b1271e1c32a9cd37d0e1954de7619441a882356aa9ac72b0c921c4aa99cdf722c954c638d863f0e2954be41588251109462624a9188aa5b17a48038909207d407630487c9105a3dda7e9cfd31b7a508c80e8b88aa571d4441f92faa42f485c43a4dd78b62375a6fbd10f284537ee6fd8df71e9954a63489162aa4f1ba4976552590e20c44845552390ee21e43a8886f27b621aaa90d37b10d14f6e43c881f27b53b8631f87c09f073e0c7704fbf90d620b47df551f95d6534c576512190de144c2b490b2a89b318c62c944d18d24482a8ec2930622476a890cc8122413af61498ebcaa3721bc28990b2aa331cf48d6550d91fa5432958ca8525613a2e4168e8a9b97372c91052138a2e13aca305217a42e484a8bfcf8322fd4ac698692b09c9711b4725517f8bfe1d248bf55178bfe45faa7ed14d263653f2964cfd925915456a698e1caa2749ac70e951198020ba4601550f8f9218dc3e0544b8d3a512a958cf5525625342a86cdb31b6e3d2aa7ecc6d18ae4ffe63f8c6927fe4b2294ecc01180649ac94e8f729bb3046c85152d78aaa4b5a942c5ff1ef137b62aa855b1c3d3d2e43b91b9217e3d2c30a84e91c3d3e865758af49bcf379c7d08ded250938067008dd91c3d3d7e7af94fcaa173f4ca11511998020b9c60151638cfe23ac34152b98e4e1b7491c90d2a76b1a4470f525f9e8a2f62890cfd9224644847918f3124bd3ed675b8fb4a89b21dc6318c6928994f7e8908f30a017422c8058d9127bd3a761e092d09ce711c473954afa95e3a72a68d4d1295e4ed27adcf5b25714aeea5794d12575461e7ad9186a847508c8b1513da84644f279fd4231e7d4926a5792489fa752bca688fd2a22352bca689110a24f508ca6894af224e4462986d4af2619444ea5794d122254c2ea5794d126153a4ea578e929eab53447aa510da9a252bc886512ba9a244aa743d4d11d0e2aec5694f239eb63c8a798cf5b1e615426a118bd2aa0f534455c5505a9a22adaa81d42317a9540628d87c90e8e18dc79d54ff9cba1f02770c73708d619e27d2cfa51dc23c4aa7ec03f211153ee43c90d9117a4122a7cd417207553de0cf9072a44f16bc9135471806651c280ac871062247ea6ded4d1284652bc6de916329aa4052964cf5b22464b22954d37f1c564aa27a7d4a51e9d3fd67fa9366a3534cdc8618929235153d63e585130f714d563e48871251e1f2c9aa54f3883a50ea8f8d4a523e153c63999452a9df4a3c3dc54ed90f220749ed54eb9196421aa74c1fd05a1410643487332081539e6c68d651c3947062f2855d2381) (ReplayFast.packedGroup 6 0x3c86a228f20abbf157491390e0abbb433c99b9300a38f3a84abf5291a522471c9fc92e120113f7e8f08fdf1c35576e23486972499576639594451ec6460ca8b8e1a9daf061476b55d7830e3b5a7efc46d0bc63f7aadbc869014656daaeacd5b1c393a4625c84b726fa47142ff8d1ca02b21c41149014a0f3134c83c4ea39d463a42adac87709e256d26d9d34320ad543643b950d1b65574e4379467295948ae740922aa22f2e2c438954d2a122ecc5da9117221d537643494dd1cf53e8640d934aaad755ac7d055d1835e45c290ccf3311e248629afd35f1d51508650b94211429573e2a885531109412646f9048ab9b1d24a8b55cb81ea3e1aae4c4012b65571e749911cab8b2f04a8355bf852656faae1ce41220d570691390ceab7f104c86d545baa9a5424a2d910f267e530aac1c2ef05ce560aa2cc39128b141de628916a9b274784a964f6590da10540438f65262e3b0c6c98123034243a41f29076ab7b0a1c72d82d2ab633c9cad85467896e4df48f09466ab771cfc6e455b98e56514aadbc0831ea156d643b884b0c3e42eaad9c867056a0af41ff9317216d56c68d5937cab5f2fec60553d9a7724f6291dd37d259d44f625b92ce9f87061c7e150af8e36528c47790aea8b321bc28d87ef2aea21d2838c17120e145fe290917f1cb93f0e43681b91d8d55ae56b886d2ad63f0ca2c554faa9e2a5a74dcc75237631da74bc84325294ae636d872d25713a1643983191d093dfe6828d011efd33fe6828d0719fd4bae6d38dad25d5502631d8dad28113e963aa85651f4944ce8998e969c87390c74b51359c8644d2791cf231d353a8e7918ea2aa07540c89e527baa062fa2a83d50317cd394e7299506a297452ca83550595465412778c41f10ee213c210886ca1e321ac84b90f11de249ec4394dd79bae21b2790c6af1e4144b6896886ea8e74d6ca395431a86248eaa56d4ad10dd561eac38872a00b4014437552daa5a21baa8bc69b2a2d52cea59886ca6534ca443854f3a9e621daa21c4b328854f266da93c8a743369c9d0540d8fda50329b8d37110cd493e688924eab5b505c0c452b78d4a4adaa9fc7432a7d484e2af9212a2c302948b051a9a35221d2a28d45110dd3c067808876a6770d2499d4e77a66e39daa03d40724f1539e6a394e69faf00d4077816b008241eaaccd5991fad374e6e98ed8a59f1c6c967523f8a3652b2718c86901de38c2abdca17142a55ec91f4fada7f242caa38c22b28e13a2e745886aa17321dc85c90bf109a3eb2ad5c14502863862889d1131fad4f169e28e5ca8e30514a3855a98c921edaad3c5e30aba1752837cfc51a7241baa56c5e30aba40f2abfd57f2959569643a87c90c123dda7e8c72b1fa13e0e30f8f82ab4713b488355a18d1a11a434252b9a57221b2915cc6310ee21d46288f752455567e7aa8ea0ab3b3a946f68f54ab371caca2b5599957e444aacbc73d10e9565632793c4a64721a49918d1f1c8a3874041803f1c31564ea4c8ee6a95352a4aa9556382be225c0ae540fa81e5412a84cbbf2a1152a63e485210a4652a4ab155919f0e4162ac7cec32779563643a886f0fde146caba555b896e4f9aabfd57f15e9364e6c9955aa7b707fc9ed4fc39eaa38bc7e19320ab17285c07c8a14aa97285c50a954b247d554619a9550ab1319443278e58ab0f180c37894a29f23056c9a18f90ab0b1c5c3948712ab0739c470e512d8aba5054896558181de05ac83d521790ea20b490b557fa0362b5aabec06f22b555ee7179420aaf34dec4345543aa8621a2a94c6152a5154565758aed03465452977c1b920954dee04381b926f536ce6dc8db31b6e4bbaab5cad715ea5164ab5933eaaef34bc84855758c92554a802c5e5200950160b49404aae748cc636557197661a4c5da51178d2209dc7eb8ded2846445a7c8d3f91f2155be6f69110aa7f157ca9f556da4964b9a9dacbb3176a516c9da556ba4ba3d52995cf1128fd4af6a8492bd265555a60178866aacf2e9caa65565a65a40f2ab1cf8d0f7d558638d863f0e1955061969540aabf3004601955d85ce556e17688829d572c34755555998ea4dfc63b4fbd85de3ef2aabc6ef0dea4bd2a92c8710076549297ec4131c323adc97e538b9a5a4e2aaaacaa12a09554e3dd89290f6d554614b9540aa9f405c54c52b7890a4adaaa6cbbd2a11552e7169420aa931c6c9be8e6e9a535494694908a9a4f349c70e5547a2060bfc3895545807a00ec83152b78ac24adaa89cc011806544c17682e71ce1550604182cca58718dc9614e0b824a408a84cc4e90f2e13642d790989f9f3d545654e7d9e2239f2a11cf551d493cc66008c0324d63ef2815d02b1e615316a629422a017445c7eb94e5a21e522ca114fbd8dee3ef2a9ecf110cf536865fa93cf977a54245f14f719e5a204a7bec609294d37b654b8a99264238ac6f64de397ea3cf2754cb091d51537e7aa8acb15bd4c4e16b9463262552263249488a7b7518c757522ba29a4c6c9159186a95f3c4416652c38e7a1f7c9614dc5aa46219c1ca887110de3714a5788749b8b40548fd8f0522fa0c843248dc50e26438c3868e8d290e12dc25c93db082621d4398872929be146c1dc83b7072e1fbc7c687c10f861f1c6f1886b105a4fe448485d724aa4bd499b8e37262e3fbc7be8e17219d378e6f18fe50bc2178c97a886d1c6e)) (q (ReplayFast.packedGroup 6 0x219c038831501f64252b2ec867063234f269bc7e10f7934d66a08d3505a535166a28d3705a5496e56492f715ca496ab2dce4109e23f12b2ccd111a1601f477382d2ab6b21dc3f495b4acaf4fe4a0b90b2acab0a140fe90e49efb3df443a557f90ce21c401d8d3d23d94436a589125151a5554565910d2afe21aaa79c87703fa0d1ca79531d83fa4c729d2ce5d2749594e43c86a3209d594618793bea483135c920544190d203b4a20511395ae444a977c86901024bba986c86914024a8498651cf90e61a948e7564f8c32470ab26c8791df2413a9c1c3452705592e2ae919aac9335946ac9072ac8f21b408f9022a64b21e42ba9324a3230a0c8c85645a8060b74850564385a6440c33c564190d62074867563f8d161f6c33f563d9cde1c4cb1dc64526f958e662c8f5aa0c31c7483056379e22435a83bcfd920ee31f2b1ad1df075e0e9282ad05510e958ce20a8ef4ac634764afc562f90f2206cb1752cf8c6a4b3a7f4c86d02563fa2b17d183209d58b638d8f5d21c558ae2ae886d086210446e956298d3256e2844c0a52111470625991c0abc71a8caf156279e7e44fab12c3111d9e4efab11c1bf20513aee75d8e1eac43051cb0fd19302c9587694b8e189f7f12147df561b8bbe3fc2b0cc69910421b9ca6c4e758ca6088473a8712a42b48544385055905a4152b0bcf112105585643c85691dd5415643a87d320a954669f39518a9c7106ca715613903e57d29f0c8790aea4f829c0c87702564e02842cd8721093dde3e587471eed49861bb8371110542166bd9084a7c721e42b493e29b434c246d08c069f9b0acc6c88fcd24c158460cd92d0a89715a4a2553c1896e4f02b07d4cb1ccd583639784b3206957ee0a895faac173f9482c560190da06e4b00546d90ee104ca365609897212dc9be8e4927ce431ab03c869009606e4afe50d38bbe4162719c0f31c65432e86590d3121a21b29d6d3ad18e93f361918fcd06493a0e73c8e8304094ec632493b0ac0b103c441560390ee104c9574e7b9e5e1e3a6e6d0b51b9a39eab00c86d082a04ac7e255ff8bb252948594fe7875e3f9a7f1c5e51fc551ae20b946a9eff21dc2098f7ea87321a40769438abfb21a419a9542abf7053c70c55f98ad21764af754ff8f921cf4a7f51c7957e2b248e3886aabef1d6492855f5a0a224b482755f390d203b49f450a590d2029c43481b9010e0cb468f55efa16623cc82c55c9a51e565c3df51c9a3c252b285fd0bf11fa3caaaf6ce5d2a7e386a94fc8770e7a543290cce5d2ae946f68de886ca7b33bcc9ec4e9590ce27bc74a55eb9782540aaf4d4c3203621aa831d01117154f4e9e99062a0f31824334545d8e1240f28f4d5892aa53e6e2f18869096611bc7cd94dd1bf156ce2f193f920b148ee114951ca27b408476c4dfb9b5e3dca6f9cdf30cf1507e76685591fe14c0e39688490be24172756c2ad21c9490e9218e7a9e473c8c75655e780fa3d42ac3cedb1b914616ac688749ba7505c2b490daa72321a42f4863510d212cc399939108de374a906cf8b103e53eaaf8c2932be1410e2499042a5cb187c39b92e4a87f17a428a91e1282a50faa91cf110da60b5aaf8c32d1a49549e2439526a64f376c9938f4cab070ba4ac1558dab1a57c41de9522a15f301c7405003a20634928c4c7cf0f224192af8d58d2be2548a6fcc8690bd21ccc6fc53bf814e4efaa2cd3fd175537166048e80abe357c44338dc50e365634a2c88dd0c6a21ac8c4886f200642bc906830f05260cb48ed8d25230a0ab493e520d90d212cc3998714a15f1c6c31a886f052620b420a83b9076e18248579211241a4b84ac38db11c5a579c14980a7065a021c6928d7f05da3ef47619303216e06bc17a941eabcf21a425987330e29400e6e2958d0c6a21bc80195e6ab0f0eec31a90031db2561c6fd50f7830e43daac3ced90e6621a488186351a4a4c74ac38f111c3e11a433f518990d620b46e2958d077618d438d860920061cac437921f246246246e2958d0776516443395f110de400c39586350c121c6c435882d243e48c489e95b907720edc46e80a724760a34a7d84012b6548eeaf888672b1a37141dd945910de56e4053872b10d620b431a88dd0c12400c857920d246244f491d86d30526442c8f491a108e205346e1518990d24624237945d23d2185c8f0523b8602461476a513d8c6a18248c0913d23c248ec2bb874f09be41e2af8d58d2a4621bc6e2871b0c6a57c4ac690031b8a1824435882d10da21bc2f1855d077657a420995eb052618d41dc83b711ba219c38d9459014e0cb490c830f25464a7c1c9837f1c7257b436082e3217a43a472691c910da21ac2ae882d0c1240842d886ed27f2176c2eb90cd248e5724aa295ef21b147268e490a51e4a1c1c8cc9246a433371443591cf2b1a400c436886f0aba18d490c55f190d212cc3998714abdf1f3c78f55ed905a182436892e12b9242dc16482df262d38e60d98e389bf70eec93f8f2508d237ec70f52198f92146c9ae8f8d0f8157a631a871b0e5657a443684e50b5e4862af5cdc52b1a18d480195e710dd57a6918921f8dd2487a918ced9246211a4926523da3c248f2799c8f11e65579e3e4851b2ac21f0425c84b71f1957968e292071c3548ae8a4922aabc7206cadd4d25882e3492af0c4d71eed37166e2958c9c1721b420b81851c15) (ReplayFast.packedGroup 6 0xf7c1f4886f086e447cb14886928fe33fc8508e190e36463caa39658ac7f219cb1f8fc71e0958fe43a963f10de10dc43986a310ce511c73784b310d212dc99684b9103e15a47d183e707be0fa447095b110ee3ff470c8083212e48d497092111ef247ec2ff80bb01824df491e946709ae3a2c72084df10da3ea486785d926c23db40d191851b0238727fec86f086e21cc3518e6f096621a425b83e71c4a463ca65937d1dfe551ca42932ea12f020c84b51cb90de12e425b9183096621a435183e707be38948c7937d1a8e17fc9b5563f90de10dc43986a310ce511c73784b310d212dc99684b9103e58fc01d83af0ad20f7c1f4842b086223840a691cb1ffa47ec6c896672c7e10dc433814d10e61a8ca238e6f265a370c1f386452a8e21d4322886f096621a425b932d0972219c4399447103e1a8c01d8569230656c42ff8813218e21dca3a91f325c2021c069886d2126146cad95667a6fa478443a923d28ce135cad88e4110da4d84b33856925c259ac8678d9b1ade06a44415667acce219c9fc85d9212646146ad8d811d85599e9b39058ac7f21c48e5c86f2a0221d297cc87310de10dc97c8e191c4a5522885c86922b64b849088874a5f310dc437863510e64b2c25b932d097256e4aa3911f10d20f9c1f48dad2bee17ec97c88771e9a4b84a42915b1f693f1e437950110e958a61f383d9086e58a43958fc7219251dc885547f87d233fc1708fb4aba3219c052802f11064c5cae8539190ce21bc2b491e1205e4d9c8ba905927f245c46ad83a9262d40be720923d10e935de43794ad207a21b47f29367010e355c83a566b9e4221d267fc08319fd55f68d893b92afa3862885c06f1f6b463c70c4fa39f463ed443b910b1f6a2384218842b07be0f641f3966b10d63e8c4398d77070a0e341ce902f21ae39048418d5910de389c7738f0310ce00d49a09491097212dc91e8874a05f428443350aba922416425b91e09f6b238421b83e907be0f9cb35886b1f4621cc7da90ab0ca6089c6bb88711c4e21bc2b492ff10d240bc3f4886f1c8213c427684e710da4df49c880871cd24d9ca3f91732206472a817cd69205e440c39582cca05f1fa47138f6323c240bcb1f50ab91c210dc1f483df07ce59ac4358fa31f6a21bc2b48e2721563c440fe96670d6e59bc3f4886925563904276936726ad59b699b84db02bd3c862b4934120ae3f049a1502f897240bc6dd870f0cb619f2b1fce27247a21d297fc73325fe59ba8e5cef92069599e43390ab10de07f4788856910e63c1431a96671cde40d47fc87210e6221d440e873f102620cc81d87e90bae472c7968f131e5658fc3e7852b21893ed66848d031a0e3ed29a9c81d26a535ce7f98812accb15a470d8edb26a2160cb3256679c4e599c9be4fa390d659ac43983e707b20f7c1f4843711c23e8c435966b10e621d440e81dd10e235c4900886f0ad2389c1f383df086e238497082a7056218d443380711ae64394790872b288a39a47b18e1b2cda460c26b8e89270a348c9bf4d73acd621cc21b83df07ce0a9c6b881dd10e2389c435863510de15a443492a525fe59ba7d1c1dd10e221bc2b48e270c6a3e8c0ee88710c6a21d440e8d7110de15a46b982a105c24a2c35b84b71ec639a48818867059a3934043904510da40ec2f193f90b0215ec8048f17219a00d498c87fd26fe419a945c2a103ba21c443a886f0ad2389c94591e11e1640f470d918323764d9a7d1c8690e664bfcb37524fa49e06740d28882a47b15a470d918309ae48f29a9c6af26a546ee72093c69e17219c437903b23c24fe4817803d20114a2e43a881d1c4e12e49be918309ae4a2ab37c86f23c243e26b9d0e526de3c6ab35d66b10d559a67208548a98f3fc4a63566bacd659a490081dd10ea076c6b98d711c4e0f9c1ef83e911c259bc38f871b0e3a1c5c7858867007621bc2b483af237612e499684b326fa12dc8c1886909ae3c9c28a93c7270a390496293671f4546ee43785691036398c81d838f0a3a479c9fc85d721f250bc2f588691e5e402484192e123761e748164f0b90ce00ec43a881b075e389c785566f90de10dc3518e272cde10dc35196692cd621d440d81dd2402376c7a68f791ae21d3c26b94552186438c40d886f0ad21a8c3a788130daa135c6d284851c4e0f9c1ef88e121ca0bbc8dd8f272709438e43487a921c559be9be8e6e9f473b0cac8502da05a3e8a731c86f0ad240ec9d49341204e50bc8f08e63090a39347d182ef0dae0b42b36c87509724df425b918309ae430a9d4c86f0ad240ec9a693f91ab53c2e437856910ea1d1c8d483a12186359c785815909ae1eac9fc937d216550be437903d1f5a3f942f1900710da21a403f90091a7e41d29c2ce551c8248f2b35c3e72cd235c4b3583df10de10dc71388710e361a8c9c2942f096621a48729201055221aca3a84b726fa12e431a9547059a3934043886d10de14542f193a90af64162a17d42f10e159ae21b962910e159a621b86a31a12340c7138d0710de21acb34871b2c5253c431a95491cde21a4aa3966710ee4bf4043886d10de21aca338874acd321d4437843707ce1a8c4338d091a0e21c476494471cde21ac47091a32b6221dab33cf2710e95996276923cacc7356c9fc903a9be3482c6f88e1eac6758cc43c5661a7f25062a69d4d3249d4c7e20b931eacbf))) (q (q (ReplayFast.packedGroup 6 0x1c647b190ef0a2a41642eb88752192460c26b8f0f0f9e3a62877c63524024df48c088749f3f43447cf87ed21dd4dbe21b952b10de1cac357963f24024dbc78d8635206a1c8438c8fcb0c6a17ac2f089030d5e15a46ef910710e93f2e9be918110e94dbe21b8fe510de240c2f185e910d24dbc43394450d5e58fc2b48fa307ce0f7c1f488711f9636a484695c321e64b8405c8d8710ee20fc30f87e91db63d22879c86710e200ec1d791b110da43dc84890f323be38647648d4b26a2422443b80d32b6d4236433803b10de17a443491b10d5e42348be9534a11b21bc2b48f87211a4b8474488749f9710dc43388711f4621bc2f488691fca240c2f1936f23621cac357963f240215a4b1e917d1f9610dc4378fa32c7e480448185e910d2178c7f2936f0d5e1cacb1e946325c245f443385690172361c43b935310e93f2e7c390b326fa1bfc8c088749bbf14d46ef8fcb1e1e35caadbc1231f89570e01d886d0176091c87b91df1c32422406988752b863f126c3c87100760ebcb1f886f0ad23e8c1ef83e9085610c447088751d8e4d4c77d4ec790da048c7e08ec723be356a77dcec31fba35ec6c1838d2105518e8be886710e200ec8d8856921223eb49be86ff230221d29b7c86d10ce10dc39586af10de15a41f383d907be0fa4712918f2c7a03b403d917d20ea3f146a38d3f1a924dbc85b887126024b4aa95c86f0ad254aca3188731df6219c43785691f460f9c1ef83e9066a33fc81c8d011f6a51fc16c81ff10ee4d4c43a552b90d2146c87c54699d863e8c8c78e1d236251a2a31cefb28c621bc357952aa8c721bc2b494632c7e238443b83bb2002361ca3681ff103e3bec3578867240221bc2b483e707be0fa42158431066a3f74adb807d05b21bac6a082e110de528c7a6887122fa00ec28d90b7265a50baadbc3351f4621bc21b918f1c3a40e40218e232b6e59bc39984b30c8a1c2aa31c8690a3643e277dc8671f460f9c1ef8efb066a518cb16843707be0f9cb1f88672bb2596477d881f0d460fa443793771ad235ec9ad917709724cb425b958710da3ff437c8e750e3621c4351920122f6093412e83351f460f9c1f4842b086254847a895e7036e03cc8c7903922b64b8405d90ad05da3e227fec86f2bb21a8c40f83e907be58fc90088672cb20f9c77d962d26ee35a46bd935b22ee12e425b958710da3e8c7a6947505de4b848c790f72071518e43b81ff2aa2518c7fe517790de15a428d8335207a52b48bb562d90de15a428d90f89df721bc2b488690a3643e2ac1c2ed2b055966aec963f10de15a41f383df05525964aec886f086e0f9c1ef963f05524d6c72690e705661a8c43385691f4635a477d8869010a12cca21946523be58b443883af00764d6c03f96631ef5596643b8f3910d2146c87c55d990ce3e8c1f383df07d221ccaec833519fe59647fe55d990de15a4434851b21f13ff68c79038ac3b46747425039a0725872a05cef9281545de6bb8fe52a4241d40218d471c3948d603c9234ab734d840d1886ca19320748c188129f6b01f40418fb4ac7f21bc7d183e707be0fa421b842b08622384b1f8653071a432443986a3103e561488f95b9086e58fc329886f219221cc351911f10d20e741c6838510ce15a47d183e707be0fa4215843111c200ec8bb8e25231e21d403e8ffd22fa57647f285e3120641d48e5942e9ffb10dc43986a310de39bc7fe95b110ed45de433803b0ca621bc43986a3223e21a440f8ec9236245dc8be8e8d1dfe456c04192e1017640c416990a92cd635ac1768d172b0545de433803b10e6207c351886f22b64b84036966b10ea45dc8a38d2d2c5238746c58d7d1b12420ca2590e4ab7321c438d95b928a64b2caa38731265a442c25b932d097221cc4388869103e1a8c32988670ad2346443a94d92b62460c43b8813205e12dc25c918310e621c4304871b103e1a8c726808710da178ca338e5128124c9c78887cf0fa248e48fa502f85a63d4492b91f305da4c5ca04836f205e3c02885d10b25f1495e92b8868abcf21a407695e6abb321bcaec88670d46447c43480ed22e6346c7279199220634d484a4d1b90ce03b4351932d096e4df485b91830bfe35049b54d1782e65572b14c86f2752358c6aa95b121013f062b485d91f814326b1f8653086e219c1f383d907d221bc864963f073a0e341c28653086e219c43785691f460f9c1ec83df07d210ac21888e12c52388468b8d1b1a323c0cb1f8d191a36345c710839d0ca610dc433886f0ad20f9c1ec83df07d210ac21886a30d6a1adcb2290a125fe478416f88692722564c76193f92c163912781d11f10d23c0c38d92cb2a8e3f1c43a85fb2bee12dc8c191c326d63c4415782a321ae420c9b88d5929753f1e434886f2b7212dc43390ab01de21d4ad8923d10ee3904951947d21020dd47e34f0390ce4284437911f10d238842b482dd05be0b6cae88fc71b5a36ac78192991d8621d46ad8173103a59b43e9929a9e0739147f291751e0636ac43a8173230646cc8e1956310ee3c446af94e09e073b9c781907b1b2e21d48c191b32c2e470ab14c3e707b210dcb1486a30d6a428497f947f10d143264388319219201c417082c8a193463c764806f21921a8c88f8cff10d13f1e434886710de42ac7619391096e4ea2855c86f0ad245c472293f91fca42aab14c3e707b2) (ReplayFast.packedGroup 6 0xfa4215843111c203c405c88752b623f0477d8d5b071e1474763886f0ad212e425b90c9230612cc43483e707be10ac21885e328ce41649b585d72aba38d478f4ec790da3b1c09180db21020dbc7b24e17a11e3e1c0d790d11c2e219c38d8871007645f4847886f073a14746c1917b2b6656447f28e451ed2570a70bce1710ea358468b8f209c2f21bc43384b310d215a435d881f22fa4cb438d88711f0e43446ee8de920ae00ec37f86f92402385c7f291752686560c87290bd1af63c9470e8e0326b1385e35d881f10de15a443384b310d245f4996871b10e23e1c82b90d11c2e00ec84781af0df612dc25c8f6f1c8a0ca42388ec128a256cc7c891e12b06521443a4ec190da483c76090751c8206a42dd88831c6a3b443f685eb1e2a3b949a14d85a15a4b84243915b216e51d48ef80ed10ea08bc864917b21124fbc06c80d323e63c9283dd3ef1e49528685e94a0a90b460c9b555c39a423872a3ac86f096621a4433932d1f460f9c1f4915b216e3864076918ea62321bca3284b310d212dc99691892cca58fc9008fa307ce0fa498886a3103e50dca3a8f4d25c2456cae18fa307ce10dca32932d07d221bc259886926221a8cb1f9201286e51d4970915b23be207c7a68867096e12e48c483df085610c4470802f290a0bb483d88752b62460c6c29317076e0dbc84090831c823c447fd923c9b0b36144339093216e06bcaae83b702e60dbc83e824b1f9941ee1778d8510ce00bc76195831c3a42dc7af803f045e3f3483d548590de5194433802f1a023e8cb3283e7265a0fa4259886926221a8cb1f9201286e51d4970915b23be207c7a691892a560f7c8728d7b1ac23b0c76293f9290a3f9499186492a8d52161f3886f096621a41ef90bd0d4612dc2b490590a2a4784a65936b2a8e1ff41698d25290a39344368e1d258e4334714852f0a5a15fc6bb95deab873864712918f2996551ca424d779c0619fa6b0c86f096621a443384b7097215a443a918326d648f4a338e4126c24d9c6ae8d6122ea558aa1bc6a310de5194259886910ce12dc99684b923125994a95963f240215a47d183e707be0fa467f82bb05660aa485b80ed231e21d470c9183005e457c9b5909123c250da988c86f28ca12cc4348867096e4624b328fa307ce0fa44398cff26223e8c1f4886f28ca219c25988692cca21cc67f91df23120f9c1ef92a3265a54ac2b4802f22be45d488d93f90a364162988cfb51c3251fc71290e92662532caa3511b90ce356c88d515f90d24a8c4338fe50bc64d9c4368123010e3b0c68f8e45220611c401f8e1d1dce52dc85e88710fce3c1aa32d18910de15a47d183df07d210dca32886910ce457c437856920764fe4433934d28ca21a48c496651f460f9c1ef83e922fa4c448be886710de15a481d946510d23e8c1ef83e90e3621c401d8d77103e1a8ca32886910e2570cb1f920110de15a481d93f910ce00ec80492e1215a4d34b328fa307ce0f7c1f4842b08624ea49a0958321ca35ec92391b1231e146ca17531190e6570c67f92a310e2477c31a9181005e0294923515f9cde1a8c35a86b710e6478467f903d10ea4d9c7fa8e411c32388491e5465886e21bc2b4946522be3be49885189acca54acb1f920110de15a47d183e707be0fa421b842b086221dc8c488730d46207c43390ef1cde45f438d8871075e00ec3f4903b1cc621bc21b918910e61a8c988902310d1398e731886f0ad240ec9fc920110ce21c401d83af10e6207c351900925c242b46bb886f0ad240ec433803b27524d04ac190e51af63a0c73e4e6390d217a4399846f223e39848f3865327524d048358e6325ae3ee4a9e4d77a3be0e7428e80a31b0635dc7618f86a04710c4215843710de0fa41ef83e71f4658fcb328877231221cc35190ef1cde1c6c43883af10ce00ec0a3918b10ea48044338873103e1a8caf1886d2046591c09291b11c3243dc91a92e1215a3c848c995832c8143be437918910e621dcad88874a31321dc84bc4372c7e425c43488672cca480443785691f4621d440e8f270e7e56e481d95c30bb6175c4388635231246047108ef91ff23dc2adcc4b9096e43faae1c867007658fc0f083af1f460fa467f91df10de15a481d93a927f259840389468a12f21bc2b4851b21f146067da83e707b20f7c1f4843719fe51fc70c82d3231e440c038870f1c9e45f484f511b9d8645c287fcedb1c363be487f56419af643929b7d17d216d3c6e433816723263b0ca22c071216d599621b872b0d5e21bc2b49665086e1abc395886f288a58f478d856926de45d4b1f9641086e1abc395886f288a58f48be88671e3621c401d856926de45d47d183df07d24cb445591b123324ccc84a918f27124b8469f8d4922364d82b20d17d10ce21c401d83af0ad25904900937d0dfe460443a5641a33243b48f38d83248d599643490f91cc211bca1f54459e3621c49b7843710ce21bca2286af2c7e48042b48fa307ce0f7c1f4842b086223846d48dad28ca1454434903d2aca41649fc96652c8245f4461887328ea3fbc43a91830d5e48048be88c328ea4b8443982471c4a00ec9e190972b86477c70c80d72111590643b85690a2a55946d68da910ce21c401d83af2b22402443a8efb25c248f426b94672c823904adc4f1ba6de10dc43794450e561abcb1f92010ad23c6c31a90350e42)) (q (ReplayFast.packedGroup 6 0x3dbe3f3950ea30712e425b918328ce1ad4a76535988260a1c9514e03850e413ab17c8790d5258ba6bdc8790d3a58ba68bd18321ab207486a550f9f1a543aae1c30f28893d960208e44a77308f49dc4ec7875e3b248864efb86aa3b3a82dc6530c6a461e43883af0076360a9e9c8710e364f4a6b0d0ad25c2424279dc6491e75565e94795970f8145165f18bfb228a44148a68d61230d4f9641f93e51216416aa2dd54d28b61a445d94fc1a6123d1460355cd8c8e5732824c87920923e4a70bc70b0e264cb48be94449a3707fc19a82d89a6f146c69b504d90d2105c04381b91afe41346a28e1ca06f340c680847108de40dc9444fb5851a5942774c46f0fd23ba2790c1b900960592a22c8671d86511470e5629886a0cac81456058812581299ec87703fe45ba886c147252542a68549201211550866db8db5254250844344e539ca62a5c8a58e9f14e622e454c54c7a98e21ca9cfd395273d592e2f2964aac4b087cb1255b3ab6621ba748c6991d21499643b886d02464d846b29264a6174c2c88653a5a74a21baa35d46b10f13e862ba8fa0a87f50fc4344e978d5e3a5a7c1cda31f054b06960933ca7074e0c43b564f8e82593a9a2c741268957e6afc886ea59f1a649674fe39fc621a27f3c2211fcd57261d795c89c730c7471c55d7abae21e276bced710f1549ea938872ab7f56fc43c523fa47e21baa6cd4d910e53cd643c8f3521b5435643c905f124a413a81fd03f10dd425e14890969e6721b479990d4ac33586443951a5846e4692af7d5ef10dd57de35495f6a52f08e494b53e5a7ca21e2687cd0f1a164c8293fcd151a224c826a0c03b23294e7e2918e5d0a4239249cf54119c9250428d7c7df2a1d4d1e0dc9347235d3dc67f98f70a86b50d443753ef90de4fbc1148871047a08ec182830107364684a808874a7df194c3f3886f0a36554c43a4ddd8e8e53b2915cc512455481643785d9240a42caaffc86f0a2657fa6f4d5ff10dd48ae5f7917924f248aaafad5f510f141ee43883af00760c647bd82211ab63c140ee91dea3e717649969490a1930104b104e3b8bd638ea9ffc87518a2315c9ff50d18ad2207482f511b90ce00ec88d53ff90ee318c7ba93fea8eb11b43f38f06a51b07749464f838fbe3e0a6c2c3af2669457e8af88769a77351c69d81989f3f3b0c0d09316a15712cc3998e4ea13b1f7c9c795a8a07f40fc484903ca13f0b8484f538b8f9200ec4385477a8ee4e2c84e52dd90de15a46ea95fea7c321e435793e112564b72b29c81b2ca54c1e435856910d6136c2ec9306a12f01bc87b533da5c24cf28bac877232e457e0fa94289ac331fc636931b27a23d146054fbf9f7e21aa8c7cd091a063adc20b82cca8d3440c196870e9f2b1f247ca54dbaaaa40cca07537f876e0ee498b4d378e7a34da9a2c5fd1a393d8e788861f05a13b7643c856310823b72a3fc86901e60ca481850bb90ee1fa485d541d83b650728c4d16b1cfd46062ff937ca86f048c68f510da21a3aa2a95d1030e560b4a82bd2e120ad3c363958f0c9f47302498453798ad24de2b32cec32c7f21a48d88e19008a3912a32d46510d5533e43883af1a163434a67531190de146c87c546590de10dc2b49465075e21c431a9311086e21bcb1f920128ca0ebc86088710c6a219c43a8385116e0ea4b3285691f460f7c21584312a5650dc3a6874f2a924df443990352076460488193f9005e0294844917101e2034cade54379f4658fc900966528ca43041d788710c6a219ca958875103a3a6426c943728ca21d440e8fa32c7e4804b3290c1086e0ebc438863510de219ca9585691026462483287791d32136c26b933706fa0e1445b83e707be2384a3f8e21005e02947af8f63268a4dac78882e126fe420a7b1ce1b26fa3d8c81d910327f251f4a6d81611aaa4202a1bc8730e364c9a988c869223e1ad497f547f87ce0f7c437918128fe4dac9be552b90ea21bc351880310e63a6426b8ef9266238848c0546590de5194259886910ce4cb48c496652a5658fc90085691f460f9c1ef83e9262245f437d86f90dfe50dc4398cff2546477ca348fa307d221bca328867096621a4b32943710e633fc8ef918907ce0f7c95193110df64cb4a95963f240215a4215843111c203b40788ec3231e358470c8e5b22be0edc0b9836f22ea558c6a99097210151a685b92e1054e01c485e8d61231e3c94a348e1d1c324fe444b8f5f007e457c11790ab10e2431c39087fb0ffa3e7aa1bd46526221bfc37c86fb22fa21bc259886910ce12dc99684b9231254acb1f92010ad23e8c1f383e9103e1c6ca1b887100763614437946510ce4c4438d887100761bfc37c86fb22fa12cc43484b7265a12e48c496652a5658fc900856907ce0f7c1f488e10d7651d40a6822f1b0645ec8448f5f08e2434407688751d86036406990c91ac247cc37b907aa1a3219c01d881f10de15a485b8f8721a237a46ee93ef1a223504a5053ef9c3a4fbc43a927f2c523c82a3ad31122fa21bca3284b310d2219c25c8fa307ce0f7ca3a8fb500da38647128d1b10e93ed6b329465262245f4a3a8fa310de12cc4348fb50d76219c38d88710076207c37d932d231254acb1f92010ad20f9c1ef83e9085610c48c78e191c2e4c4435d886f28ca219c38d887100761c7438b86fb22fa12cc43491892cca58fc9008fa307be) (ReplayFast.packedGroup 6 0x21a40438ef1261e46ac43a530f90e60a1c987831905a61fa4ae493290076477c7c08e19228e34ac6ec8ee69ab3355c68f563dab464df4adc963d050e4fcc439563d896621a419695a3066a56e43ff963b1d1a440cb1e937d066e0ca48e38e75108221b46ac861928ca210440087f9125a3bc41aa83fd0fd23c946e3865710e2572494c88711bfe4804436808708020ffc7e281b711063eac01d90869f8b21ac7e2965b24ea3524795930125ba37c294cc873235621d26accd59212e21cc8d588749ab312cc434832d0ffe568c9be8e271cea356470c51c7ab4621044368e7526fa389c8cf892d0ffe56e4b1d94bb2182471aa5dd2012976593c43a54bba65221cc8d588749ab34df49969103066a58ecadc86190fd258f479286790cae11c494488709ceb568c25b84b91ce946268c4902aab4721d429095a310d535069fc93370a523502afcc5132bf14946900860920294e1e4338d131a223b0c9c34df597de49e2aeac1e1075e57528fad1f510f14db6435934326d935ce2ae85d71ae5545e3a095171bea49426e3cdc70cf142c624385b10dd242c2775c8791c7e3baa8dfc86d0aba17948df554d952e2a64687855b28994af695e954c9f8f487499353bd8c6a1ad4b274d2b9a4234ac7a04d4590d201f46a293bca72f4e5ca018878a17713c485d4d059a12340468288791f023af27dfc74910d63e34a528fbea21f3e4ca32834507f95426aa6950929aa443a9dfc311277d4f3619081b3279950a643b81fb28514ebe6d58da31b5221bc28d937d275d582e40e9048a72308a421b83a4ac0748247899334a7ab4f54b0153eb90de47649f59330ac8b425c7c04f039de220fc79a52f9a65a40f2a9cc75f0eba1ec4a9c52f39b724bca780c7ef077a554a9f1c8790d3a4f8a8fac3451b0d50be631914d285d3e1643684151f09590632996409ef321cc7bc9184a05306f48144f79a4023de2a04c87100760ebc18882291b05403616a90e51c9a3bc480650f9a1f221ba728ca852066410a817d25b1d5553aea7588769a334fbca8e4f939f26238477a508d9b4e368c8464ed5a33e3b52b0dc86d1e66179cb0d510b876e0ee44414d2da2061ccca904f55877a4f740fe836aa1bb3e2c40e90dca5634ac475252bb90da01fc69c9074a38f146c3f087c0a31f463c8cf541b8a36506aa0ac61f0fd2515a6f9c73f26f144e674690b6a26f44dc89c94d5175552062099480a9bb21a4259873329ba447c6f99414acd759ac434886f282e43e2953c28705ba4a9ab35ca732cd62804749940f238e4aec9368e951ea935ae55f925aa57759ac5008e93281e471c43392a1257559ae437941721f13bfe23787e90a2a47848e5c7330c32532c33c54018fd250028c7c335010e07e48c7511da9624472b31c1dd1e094966209829324b1509e14994269ed73b0c7ee81f71ed543e628d90f8aad755ac7545043951a5552a0ac869282a410c70d4f899c92514a7a8cb011d5541a68348874a38f471c5808ea8a14321cc72d90a09ceb4f9c7ab96409fef3fdc43751dba7de476a994c871045e4ca26b0c8731e9a1c7c6b05057896e12e4b1d8f14a487207420e88770e7e490a75ad57f0286051475a5349a692415c85b4ebd90f210dc8cf8ebc9ffb21cc34c8f4c9eff21dc1e28f7ea2ef1f9c32487baa77756249dd54b58c2217e4a5a53778fce55d2b2ccae315f157663cd879f11093e5631f8f94a7171f249c5562da3d221d2ab3cb9f2022559a78fc7d71e3d34e669c8d4705a535ce2ef85d4a8c73e047f34e8983ba47ea7dbc8411f6d56de7968885102a204a832c329293551ee3f0947aa9d746e485f4ee98fbe19243df54ff8c7e53fa770c7c91dc13cde79b8878a87f21e42098f34a4873bc420b905ea32b4cdc8ca54dd90d21794a6e52e590d21cbc2f492e5248611bc3258645092a50fc7748e1aa7174e2c94794eb10e1359e01c816b02b54f969f28878a35346a46b39065251e46529a8d28f075e1ef26e3cdc70d053d2670f9227092216aaa8cc7e12a3153aea758dde9b0f21e420a8f34a1e721ac2b48fb0a9df475c1c194eea11b3974ad4506d84da41b26efd28f2716422a7e5c7d90f861ef28e8c64923a141a683288fb20d154fe290953ea1ab435443c55a98fbe56a2b20c51b0fc21eda6fcc46f1bf1425607e8071212948d632490aaa5670d149594fbf90d617647df4fdd9fba0dbc1ba9316ac8f3934043953d90d217a425992429bcb532c39586789bc337846f24fb995322a5c5758aed2a3e170c80b52dd8ece21d284fc87300e2427a6f2cde51f615876b0e815aa4a7494c43b51d98d6a1adc43791d925b94b5e09190809d0738a4a61545b974e5534a2d8bb49c53547c7145631ac6221ba731ce6310dd408e3298229223d398e28d90f8a1df21c40f093ed228d41b60f0906ca85f31b49ff4e3d8d4638f2aefc2f722fa58f26bbcd1328894b1e053932d0e15400643b83bb068a4002aa3c2871dce0b62735c5e91fca178c735886ca75f178c9d753239c92552279bc4131e6d4a260a6822f25113f36438881d09b61d1cad25093834643827fdc8790e7e53b2714d01b267e21b471494b91c393b963a887e10f7942fe85f88769e2b386c30b94b4a90b505c2b48ed49f233e348d650d58e8e4352a5bc86701da52da760c1f705ba0b4268bcd1710f14ace1d782212565))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5794437558795be3aa2a45cdf70dee522aa1ec86910da01eca1e537584c6548280cd01917de2fd268ecda71b56422c43a9201238a3472a96c86f096654b283acfe50bc641d2afad5a32be937f688187330e5637f46bf50bba20655e2afbc51b2ae93986329910305fa1c2a87fc65322fa0bd43865191859e235c16a543da87a3d0a858c86d1d5e42c4968505d8fba211482e4f6b9ed621daac7c869065a563a680cd01233e403aaa7cb951fa936b63ac86191b4e36ac6d687e92a9e21bcad1919110d243fc8c8886928ca398443895f710e642ec437851b10de178c2ba95a3207942ee85d886ca1ff3be487f86450e164dd4881958710de35a42098dad1b4e3be4ad187591f160f6c1ee8dc9059a21ac1ae856925ad561eac38dab1b5a369c87f8ff9050e4fcc4394ff990d2568c6d58dad26ea104c6d38ef90c8a1c2c39891031cde45f47fc90ff24020d143ac94651c4e421493e9029282e467ca7c886b10ce4fe42eb85db2ad202947b8908f297638d443a80f1075a46ac850558790da210427895870f1e1d9443a50bba3b6219a730d19110d208a4a32951d10cd46463f48dab08de472aaa7c8672a9e46443f48e6122061ad4322872b217646ac43a50bba17621d4b2795c910e142ee35a90bb2c9e21d285dc86f2b46519430c8dad1b4e21cc1438dab21fe48047138871265221d485d886d10d6105c692919f29220ff415596609cc321bcad1954f0fd21864730937308e2568c3f486191b5636b42f1853510da4aac999832d20bd4dce9b98807255614b481e53739b4e36b49b995a30eb2186491d88710c663c9486386570e294dce32293729cc31fa430c8dab1b5a532c33c554f8fd236ac434846f239546463f48dab232221a423791caa3230d5471391912362219a8c8c8751b5a369ca3283551df2186485d886d07c236ac1f591ab10e64644aa783ed10de4dcc8818dad1b4e519477c886d1b5646ac43991911cc24ef443890ff2a9e52bc9878866a95f369c6d68ef91be621aa85dc877108242eaaa7cdab1b5a532a6a9c6a70d46436aa41c289290535566aa8d5302b941b68368870a74f3a94a1193a72a9d582e7c5960aa36b46d443c54bf8fd252fa9cdcc750f4231da9c8c3af2721523ea47939aa68b57aca6a95029ca352c47288a729a37021c68d4f55950a3d52a83d5c52a0e5356a6a8ba69c6321a41978e30a16301fc20681a520e950963d787ad0f4e3cea865c6a3272e3cda866d0cd0a6e432a7b2c86901de3d92829d053209e505c9075505a82e3f9481e54b1a9625554a82942522393aa655f8ea910d5572e435855d2042572c8584ea9a91a3aa480d8ad7284536ce9a08db2a01738a48055195a7f246526a0c86b25c201bc72f88731a8220b4867534f8aba4d3aaf2d5a32921417e7f285e92a853cb693695549fe73fcc796905e9ebb49b4a115191a7de389c196808723220c344388f5d2bca4d14a5751b390da467cb00541f855a4362aa8c41303fe5542ae7c6e72b9e507a7c2c1851f093af60fe8ebca537452c97b566d90de1464a96509fa13e464a814c337205137c621b8e4ea533440c39594809c87182438d90a6ab731cac358870aa9ef21b40db94f69dfb0ef4b10540f90de568c2ba903ca5af3fac7f2851b2079345e2b494651a2d4dcead193729c0b19247024df990d212cc6fc55779a6655da749ce932aaa5414a1295c69eab37fc54695051ca229ccae3502fa22a3f3c8198a72a25744ac81752dd9d0e452c89892f725b94d269a4886aab6f1cfcadb52499bfe4922a83cbc32a0d49ee5e1927aaa072f0ca815137978249ea9fed3fd226d40369fe8baca7f74fec89b4ea995ee3aa2729ce5315993a867298acea297452c5674e87a2963a1aa68d4d11d413a96a688ea4a22b534456554b1a9624452892d4b122493a4e7499114a97b52f480654b5a96a386a683cd071ea9460e8c188789dab3b5443c51cb9b5a472ab24c86d10ee592496b5037845640da78ad4cb1e293d3e7a7886e9f6f3e047db53798ea64de285dd0bb10ed4efe10f93bea3b70a0c8ed4ddf8f92377ab29d65310f1434686888789e5320a4794562f9b5658ba8d7c73d235d38f671e88789bbb377443c5325a64a21e2890d12110dd43f634f90fcabf357e443750b1892242c27c9cf9310f13e0e6d28f82ac9f18ccb2752f39b624bca6fccdf910d149d64f794db296249d4a0785d90a163bf293ad4b1224a452c58092750aba146c80254db960252c4892914b10d2280473a92a129b656e493a8e430aba3aac94c94d1269e29ca93ad5b924e948ee21b923aa6f70cb49bd502fa26240ba93ace4324ea3aaa96eceab1c8540be8178e42a4eb2b3c97b4fc58a364dda6ffce9322494a665678acb202544361a2910cacb321b456a901b2cb156e67438acf22614c963a893249ceb21a450092a124913ede43c91d727ba21dc7db8874a38f4f9c3e05513aa2605c40b9955ea10b35a41ad835905994fb69f69085210d57be9fc95eeabd34444af4563d973e2e9c95e51218bb244829bcc6471a39444e25b937d27ce3472af4d5e922254bbe434804b25dd3b6e7688ed30e253f7e3f48fdeab4721acad18875096e12e476d8f2726624de28edc30f23b5568e43395a326fa58f48e38e7509664cb4b1d95b925324c3c43852998ffe593c43a530fa402389c41f884110da) (ReplayFast.packedGroup 6 0x51c40538e232782439c8cb95ab25be3934a6b9256a36f480439e84b3007620b435290e7236e13048dc9199235157b695b95eca72b4e549e24cff88de21a432488672b7e21c418c8df508e200ec67f88672b7e21c401d846f10d219246fa84712b9a580439e944b0fbe187c6c387df0e7a1cac32488670d324b1c18c882d1096572c9e18f4a9b0f21b40dc8d871e064ba490c8e910ace439c87e90b8ac0311bc43495bf10e21cac32488671bea1a6496394b72b9a00ec18c847110ee4f0c4369601037210540958e4d21de1504873921899ff33fc39e87df2356572479b8287241e104caf1943f20920d5c7564f37a53e21b4a59937b2af2527e72091031c9e36fc9be94a509ae527a94fc82d0aba4a4494f92271c3e121c93b4cff90d2219c67f95bf10e219246fa8877082647348e88413241e0a1c4168f37068a443c76382ad057a38948ea90bd2cc24cdc975944926fa4e926a2c86928e2465c6a253c3ab9a4f049e18e5d050e3cdc9bb4df588d237d2abdd27f2af537d66fa873d10e6219cadf91f526da11bc434909723a221cc143887121ba382c76496632af93c0e84b873d10e2462c7c08f030a7239b2796d18b28c54db68fa8df50e7a21cc43395bf10da0a1c9b6886d0aba47d46fa873d10ce56fc438803b096646fc2f291c12c9646643ef86492a1a572470f8f2d02b54db64348cff23a243762ae873d10e200ec4398319028e0ebc8c58fb721ba4a443ef93b12a1a489c70f8e2b26da059c0b5902721363b2497095dd25e13cb60b79098a3eb37d439e88672b7e21c401d887308e211bc43491f50fc2361c324920f1e5a4d8c846940aa3eb37d439e886d1e5a47426c3d0971b0e47d41a691972b5659048444f2d90e60a1c79b95a3247d37d62348df49ceb0d147f34df598a211bc434887710ce56fc4388873063211c46fa89ef224a219c2378e7514023cb48a595bf10e221a44398abf24b62c047558ac910ee2e2c2388e97082a06e48e6934b068a474274bcbdb10ce49d49fd8f3f160221cc55f92a113de21b49af92ab2036157474b8b9324fa530c7ea95092c16219c439887728e2514c67f9196a8a721cca1f8876ac17304c143886d0aba3a5c6588c510076319443b88732c16514c8eb8345069a0d3c6439145289a4b5467f86492afa05acac095ab29ea090c9b64df5a6b2104c14391cd1bea04ac0dc91d32be2427a6fac8771bea0d148e84df597b6219c4389275171627bc8928e7514023cb48a5886910e62afc92d8b011d564fec79f8bef1e8a44fc564935f172621dc907901b25424aaca618fd52a1249f45fc9179229237d4740931b18ca31b48a9855d063200ec143960b252233fc20993591e6a0ff46a28c132612315c6348c8127b22e7ca448c6510ee051c1d78ec726764b9c6fb916522d245ac63e8fd91e8e3a8c8158e7f289a4b540b5930726d9474e8e883bd028e05929ecc28710ee104c79c81ff1efe0a949ec4d45882621a443380a7065a54746a2822525be56ac09391d329ae4cdc70e8ec326914d2e43b8415239a04ac438803b06323cd49a5906f23a243be43b83bd21de5882a29c873287e21daa54c3bd27230d149c855bfab7e506c43b52cd8fbe53fa7fec71b1ff941e6436855d092216c486652ab95aa21b4752945114e556feadf92ab20f21f2431f8413259a52a43e48413259a18fc30491cd2bc21efc33b9452a953473ca548f711f1a19d49cf52cd8c7e37046df92cd0f72475c6a95079a55656fc38d86490f92432ca2986710cda19dc83c8dbb2ac24e8425b942d2a1d4aae4398413255647347ca52ab90e60a1ca808f36ab7312dcadc534b8aba20749a551cda3ae1d1c79a53c38e8e4f0a90ec82d0c12487438d8699242a487c8e65651846a5942adfd5012b7d4e460a39390ab7f1f24adf91d70c6e0a4c79b85410f7d587e837961ea6f74dec43455319c9254c2965c6492595567eacf8ea8a6e754245f1564f951a3cb28fbc86d109647da850d2c3235e36b472e520ba12e40e2ac3cad72b0d4b5e96b94c2a17346e485c4de19bc2482c70f4e359df22074add5645a3165912a5dc56926a54fce5f7887710ea3dd455f8c5117b63aa4a118b932a0e516c5fc8df522f24fcaa71c43129c53dc63e48f8d0f7155a697394c49d2f207474b527d9726541a9bcc69b26f1561e7e79586a10b3f3cacf53f3a7a24c2498d942e9ff354cc8b45507a01a541a96bcabf284545164398bdb228946561438345262a3b52746c227233d4ba63ef9362abc321d441686a51c923e34af050d990f2104c1a290d8a09b21e439f90d0abe3059c0b588692be2413272fc743278d57c619b93e9865251ba9b7ccb12b4632ba69fc86b0aba16d48704d438c9246ac9d088771e220d14a1d4e8fa65a393c05388669a771924434807b1a7641bc0cc8e8f1a8634fc0d3886b26de440c395952b27d24644af89397265a521c78895612742219c438803b10de40242ae93f91f5a438472f852324814dbe435886f1d1e1924434807b26de1a6435086a5124657c438784b91cb14dbe324936f0c9221a443392c725d23a3485b536f9c9e1c4c996936ea4ef21ac4168e5f24ee46548674dc9919a37ba6b4c51b1edd36166c288709a4f219c438803b075e461c693906aa01737dca5c951f291d36266008c0324d6362437b86f12015531671494c4abcb)) (q (ReplayFast.packedGroup 6 0x4706ae2906324f946fe6fa910790f214e4298846d220e3be46ee52278a7211b491e50df90f215a486a4d3990f2210482652d7a5ae2e52b29c8790ad21d1cb294e439c8621c269acd351a72437a9e9c87317b63d14a604df59bea505c87c93d3244e581c4334f298e423ca27adcc5919623d6a913ce7b10e2506c9134e7b90da39ec2f29227237e219c01d93d30e7a37d4a0b91c10966592c8cc951d075e3f9c92a815b1ab6354499b8e7702de455c84c818d2aee20b42338ebaaaef21cc18c95772b595476913873d23a139ee9e9886710d239ec10f951c9cf737d4436886727a621a48b0803b244e505c73d88732b92518c6998eb30a6256caae4c73d23a14f4e91393d3283621c29e9c46f10d2219c9e988730632489c3ef86492b9200ec6fa950d030a061c238937b23163e04764919f1d62469c0ee8e0f1e2247ec34790bb0d054dee913873d23a14f4e9e99227235637d4a86941710ce4dec91a846b27de4b0ca088da925994b0e91a92c324a2051c18884670fbe1924ae4803b235620b49d8873d202a41ac8db95292792397470f95ef1c5647b29bdd22710ce37d4a86847126f655e2961d23508ce1f7c32495c923564b0c90c91b72a4955e68d58649282e11c4abc91031c9e50b49be85391cbd5436913950d2b523ba49138df508de219c9d88abf17b659ac892886d203629cca588f511d0e2b54897914b1ad644cc9fe8f3f24da21a474a9423211a1cf4a5491d0a11b56d443993b12cd62f6ca9f8b9f0e7a2fbc91d8f45227e321c961908d1716502c5808b9324fa32c4a2d8bf924555436a0d88709dd3489c7748649244e4ec4ad4887310da1f7c39e8df5282e219c01d95c92a1a12cc23388eb0bca46fcb2593992332056c0ac816f233a4cdc84c8e851c3e3e2c30a8faf22c55436436950d265a48faa86cc1310da543491387df0c9221b439e8f1b0e56187c4258dc720f246e4a3d4f1bab5221cc4348df510ce00ec91387df0c92572418c941726b23c6c94f81470a62474aa86d5b510ce489c9d88a731d2a37d401d95a924da54340a3941b10e63d145ed93b12cd64494436901b14e652c47a88e8715aa44bc8a58d6b22664ff479f8bef227e2afc5648adf10ce0c64324953f0fbe2e7c39e8b8b24fa2fe460593d11c8e2c049f98cb126de502c6e087c12cae55dc9474ee9a83621c2a86c73d23a14a7e39e91d0ab5321b473d92271bea219c9e9886d2a7e1f7c39e941708e256a494f886d08ce11aca86529f88e2505c43695a90fbe1924ae493b100760c44a9f91ab26fa1cf4434929f08ca386c711848521ce48ec93b85931dd246648cd928eab531f7c32495c9007646ac9d8882d0e7a52a484695a9243257b40a4848521ce4f044348db31c9a029c0b392589cf7489ca9f87df0e7a37d4a0b886708e248d49d8864920c24f4c8d588692b9200ec9be8e4f220619c439487311cf64e7c90c95052cae35cc0a3918b24aa3cbc6a690bf23d634c4a9051eb9f6e3b1a73dc48521ce49dc2cc85970b5a39ea7a8d14b1ad63d427dfcfbf23d5489e91388710c7e1f246fa94170a6215043e0874b0e9214f49be903c9f7721a49ac8e4501da3b0c0908efca44f11bc9135095a12a219a947d28f26aa356c6a68e772b5a3eec0c5522790ee37d4913886d030e061492b83451d8d489e913887310d248fc99694b724ae37d4433922710e621dc1a283af077a051c18c803b282e104c143853123a6059c0b592832136049c6978ec6a3a74d0429e9058a44f4f4c6fa941710ce489c87c887710da15040c28187117a11c48e991d71d8e495a8e9d1d310d94f4e438863f0f924f4c6dd86090e36429c337866d1d1e1d2c3a4937d2a613a3e43885311dc1474e43b812b0c9221a40dc91d302ce55e48818e8f1c8a3b0c0fb93832bed45860a29160a44f21dc91394a924ad489e91a8469244d41862ed87c720c1489e43b92272952495a913c877244e475c1a291d0a44f21dc9139257075e443292bc53126ed489e3248df5282e489ca129257237a46b292bcdf510ce21a49138877284a39d4324803b105a505c92b86990e5656e473395cd1b924b1c6df8ea72522572c7c684d71c3e3ebc9175257a44e0e2c29884711bea505c91f932d2b66051c4338869231621dc209803b24aa356c6a68ec71d6e34c4697957724ae3fb419083371ed546f66ea8fbea5f71eac97d85d70bbe4162913c64923a21d2c3a4937d1c9e19dc2989552aa1b543491385e50aba46fc8de94eb09264a1a6fac4691be94bee80f92fa9beb37d443395bf08de33fca4f8cff1e0237d2a4fc73d10e219248d5886d10d211c4a5995791a32527a780d53f23564df491f4cff88de21a443b920f275e21dcadf88711bea11bc43488670aba33fc20986491e02219c324855d007620b46e085211cba3e3472491dd274219c472787130b8e45f4a9d4f019e0248fc9968dbf1f1a4ddc1d790cb068a462ca1287c128e2386c8ee93a1244e3c4486b81271d8e3adc6a0915aa8e314e49e3553ba52254ea67fccff10ce56fc438846f10d215746fa8877007620b42388311295254742098293065a51c496f869922fe4dda96fd23f1b7e1c243808f8d25be39749cf85ff1e2242f47a6954105d2351296fc6490e021c2443380a7062255d43dc8675251e4e849be92911c4a4b7c8ad8d4125c23802a38c22510d2) (ReplayFast.packedGroup 6 0x304c580926d14e628047498e951f9e4d7c80d8ad5157e508ca618b951d3e452c8098eab201a40445c58fd52a1245e49e88c5124ea4ff49a294d5220a0e7c215843119623d1414393591e0a55c415d8c652cc24084ab2930929fa4d9474d832929253dfe4338f7f225a48fa808d32b14e6280493688791d6a0ef496e9391028e0ebc74a886710d2314443a803b280a304c808956726563ad496e8869202221e45398a0124da0ef49c8886d0aba051c1d78e9510ce314443a803b280a304cad28c651efe57ac8e795e0aacf21cc143956728364f6aab3d41b18ca57ae5808a731d3e3a4c8a58fcf20263aac93a935f27fa2e7ca2c95eb10f210ac218886d20362b541d78cb117de3d1418c935925ae44fcab3910522f255949e8930929fa31d463b8fa726ca0dec72d832929365202ab8d12d247d4b26919914f10da157465894fd18ae31946378c7f259231ec8b6916922ca37dc5d98bb5273a55c428d940cabc3146c9ae8f6eaacb21b42ae8bef180e2fd45f1851b0bc62f64ab295b322354b7693d92dd2bc22e24438932b10f23ad41a28a731d3e3a1c658886716022fbc4348a012c0e06e404386491d262e7c8a59011226244d489d887518a2509c609943f2656219c75a92dd10d2509c43c887110ea1f243248087068a104c43888751c861a3c7eb871b242a182441681b902560ef4ad293811b0247e4954928120d238ac3a4874b1c3a4df491f9648a87f21cc5ed8f45287e425c79f966b030a2afc6dc913f1726496c88295671d5649e4a55930922f24f446fa8f8f0d1a1a3c7eb944d29fa506c632542790f20d14209942727723af296ec87110da21d42ae851b25b93abe3d99004abc349ecaf052a98d1e1a347eb92a8abc321c443a95e1096e12e43e48f8d0a363ceaaf0c8792bc221cc9958eaf1d6a219c4349097037210ac218834508263eec438941b10e93eeea7993811fba58fc91f8e0aabc321d47578879265610dc4388eb510ce18d494d8869272612e4af0886903724cb47b2932b068a051c84b8fbb008a34b431a8e25030a535c94c8f889a5b3864ad894f2a727021c0dc86350e36219c9c98e6f1c9e51a435286a11a5a4c7402291c9236557864388875239e21cc304882d0e361f247c695e11f8d35a698494fc9d5f21c443a8eaf096e12e46b44eafa47e21b296ec7e70bc64ebc8b9950e9e43382c7445623866e588a71cc3ad1c713ad693d8eb4a4170f0c0a3920b024a3c8290bd21710e1536e2ae85e523314a6e21b863521553ad643b932b10f2219c4348eb510da382c94d887310ea536c8c5941b1d13425c18c8ec91d12386294dc87710ea3dd462888671d6a21b4b038b9f160229cc74f8a011d264a6c7558869010e21e420b8e0b25ba2b5c7578c132542318c995926d19622fbc32487df2646462c75b89ef1d2a561c9fe94592b4a2e2c5c9934529aa4414b228c5114e63a7c749929b1d562e2cac392dd27fa2e7ca2c8b93268a5354882887915ae21b49508c6319622fbc1cf8abf1d4a53149e8945b263631b48a993ff2612501c6c48c0717ea2f8c5ec909726723c12b22d1bf1ec62afc75294c528b64f44a7e9309280e36246038bf517c62f64b22941eab4b21d439e91ab105a569496684d70d4a44a2991c871264646ba75acc5110ea21e475a8873050e3d145ed95371d5e304c5398e9f14023a4c8a5886710d24a8443b932b24da32c45808bef2a7e4aac75a901b1ea54aae5cf94db24ea462c55f8ac924b63aac9558877283621d2955cb8b27f63cfc89f9105247e4df44f78e951c4e53449f98ad52c8a4682a6dc87710ea506c4384eb590ee48fc43a912daa7e46ac9be55378aba219c43b932b10ea54dc439923f265a44b401d83af06320e7ca0d851b2b663ad27a9cc511d5e304c4398f4517de2f6c580926d10ce21a49508a7314023a4c4f791151d2a3d4ca6d8e9f2296404c75593fd1e7e44fc8828abf10ee21d47ba8cb12c0e2b5495592d72986541c5fc8c0b27a24c6ca17930924f24af47ea941b171544b643b8875283621c2a9bc87510ee54fc91f91ab26f950362f1940d0d2a54dc82c4eaf90ee21d4995886910f2219c91d941b10e14f6e43b8345077a51b4025833527b53d4e55f959ea7b7088420993db1ea5403e70c8f81021e403ab08d6111d5d49ee28d952ca2f32fbc8bc913717f153565f79143227e2fe47a28bd924f944de89b94d524f536966d28da70a4644b2ae1cd131a22342c43380a72b853dfe43b9551082607fc1e28f7f066a012c779916104d6465c75b946d27b54e6e1498287246a21ca9d6d3ad27362212849d09320e5592e7899472a98b2b5c5cf8bef2b0e508c5c9945b174e49ec5fc91789b132e2c4388b9f1802300ca888d890de22ecca624ef1869e535aaa4c51b0fce554aaa5d54b2b313e2672784b91f1144a689495489b73440c696804525f94cae43a851b26ed481e5cf945923814c8e43887c90a4614843248e4926463e2472187490cd6481ab21c07f05c24d6a7b1cf632c853b7e76f867f22064caaac2c6492b09569e28d95a69c074e5c701557b95be4454abd8fcea76b2e545d392bcaa17418ca8550d38bae434ab0ec87300765872aa5cdb71a2a552a979caed25e62baa68acd151a26523a6d7cdaf1b624ed26dbcdb71b724ed2686cd0b1a1a523a828c87710f241448848ef11b01))) (q (q (ReplayFast.packedGroup 6 0x146c91f95b317662ed49968241047e44027fbcf8b10ea540443851c98ad2179428d90f49dbb3e2c43a932b28ca21b46ee86b70d6a3974ae955bb9f1621b443a873f103a56ec76e86b70d6a568c8e44eb590ee21d47c5886d103a56ec35a873f1dba568c35b91c8a5b715f496d4f8b9f163ad42ec8ff69f173e2c433900d1fd221cc43c886926b2425c04381b90256104c9958eb50bb252cc9a78eb4a96752cc83994172bf6340cb2a8d0729ce3d9428592d2abf721a4705812b296606e41de95fb233e58fc02280ed232605927f4d00d1f164cac43c8eb51fd24a6c855939b265621e41a28ed72bae3b1a94dd32b10f240341a28fe910e24a6c7c594f1290a3ad42ec84b32a3542ae2ec84372156191432584b3294a144c85954f185261a9ca784fe99f16403475a887910ce4cac43480871fd2462c96e90e11d694b768d992dd29e53fa643c900d08264cac1de8f8b10d2219c04381b91d6a04ac1a288711fd2514475a4fe99fd2382c0c3905529e659246c09664a1c3176443a84db0aba438441685132a3641646ea85911f7e51848c04f8b90da514475a52dda76221d2806c87710ea4ec475ad27b1d6a403409592dd265621e41a2841310ce21a40dc808723163e2c995886710f23ad4209834525ba21a48c5900d010e06e409583af0076432c9958eb525ba21a443c864910ce462c80680870372483c99588671d6a4b74806886910f2104c8c5887527264e5c75b8d431c4a4df491f5393a656219c75a92dd201a21a48c5839f10f20ef49c8814700760ebca028413068a4e4cab88879068a0a1c98a8f05233e0ae4b19557190ea10ac04381b9025655c4a799381233e58cc0cc8d3b1b3a4fc42da8d6522b9483e90791b31c16061ca798db910ea56c46f850cba21a089c8cf91b321963ae40cc855d1c4a34042da8875266e49dc6a18d3f25c24df49fc90ff20113e2e4398287262a425c8cf91b31c320664b19855d1a0216d47c593371f62433c9709660a2bb06ac8ae8404a72721d4416932b085610c4434808703720d1420988672726569499684b709724e04a3f8f8d24c23df2806c8792656051c75a92dd077a4e44209886710da157480684b30bca4014a6d887524aa4cdc95b961d08624accb118e7b1b4a1ebc29094dca01b21b480d8ad510f24cac0a38eb525ba0ebc1de939110ce00eca028c1324ea0d142098a731d3e49b45808bef10d2280474a8e9318a23f3c8a5901326be3aac9fe8abf2846530c5ca900d268a40449599623173e58f48bc913727a22fe498d9143220a3fe4628932b10f23ad41de92dd2722304c5f78b0114e63a7c5008e93229649b44368147075e3a547e790131d56219c93a935f27fa406c56a841310d22afca1194c3172a40349a29011256658f489b8bf9228644148bc93d12c46443443a803b280a32c41228fd7225a21a4433932b1d6a4b741d78879202244341228fd7049231441de939118262fbc5808a731d3e2804749914b24da21b42ae81471d2a3f3c8098eab24ea4d7c9fe901b15aa104c55f942329862e548069345256658f489b8bf9228644148bc93d12c4621d4324803b280a32c441694252b5256949488c652ab2157443c8413050e436415682bd217a598489e867eaab32f648e78be317ea55640d992551ab6402499b929d25c2407460392770f661d243a58f8d261216c49fb921b25aa53f2aacd5592a26557c94e8d5f2ac55566603930929fa3e9c9b2955906524b8a896c87324f20a1c71c93091a6a53f4a0d8c649ff32e2c7fc932b028e21d4433886d0aba0ebc01d851b247e484c9d7935d2b6644b49fb8f8d02b617fcb0481632c6d3fe64398bdb24f23d141438e392612436462b83ff18de4edc8a98ff91eb558769958147075e12cca6d8873050e58747c5803b1ab6359c773831924aa4cdc0ad85e50aba104ca37803b075e051c0ad8d5b1ace0ef49c884130c92447c855939710e658749f4947ca8df51bcb2f9193213638bc0fb92a725c24a9482395c0a56f21d42ae9005256e20b443a8eaf0f563f6c72e52e3a5c638ca6afcd5f20f934d663a8fa726ca55647ee832900fa4b8c69a501190f24cac2158431160229cc74f8a011d26452c9368eb5077a4b749c8886d028e0ebc74a8fcf20263aac433927526be4ff480d8ad5082621a455f942329862e54806934518a200eca028c1319622fbc1cf901117163f54a6a9509220a45e49e88f7f10e62f6c7a28287266a2f8c5fa92d1173e54cc75a887908264b74995814710ce00ec1d7940510d210c42158f7f10e60a1c1cf9011266a4b445cf83bd2722304c5c58b0110da406c5398e9524da2b5455f9423298628047498fcf26be2e547ea950917de49e49848f4517b63a7c8a590131d5640348bc93d118a249d49fe934529aa441443a8f7525914b4679c82df25a13dfe99588791d6a0ef496e939118262c049368a7314023a4c4368147075e3a547e7935f20362b544338869157e508ca618b951d3e452c8098eab201a40445c58fd52a1245e49e88c5124ea4ff49a294d5220a10ac2188875007650146588bef1efe2e7c8108bd917c62fd488c886d10ea44b491f511998ca54cc88c8d8926ca501c6b45533a63631946369153180e4c24a7e963926ca45a49ce9532a04321e475a92dd2656051c433803b075e5014436886910ea20b42ae83bd2722) (ReplayFast.packedGroup 6 0x212c1d7803b04420c6468e8e5d26fa125c85a870b219a19cc87d4e239c4621ca977cf2d10da15742f19058a3db17649fc88710632598403891ec9c474f049ca4f2da142447c99594bb10f23cb4218842b241621cc7938e91282750ac9954e91aab63a42905c1b9009621c48c5803b04420f0c18c8f0520da361474481dd04e209bc092920b2c42504c03882f1249d3cb688f932b297621e485088711e5a425c43992352656447ca5d887910e24284796909710e6028c71192ef22063c9c9f38e911c9d447e93d8868ab6b12cc39785210f6a148c95f870aa1434caca5d8879214221ccada873d0c9256e488f8f2720de212c2ae861f0e56178c278935d0fd21e3ca5a8dc70f2e3d22837c8712316192418c803b0c3e1cac436812b082a06e4744818520de4ceca0a8f25257e386c7ce91fd228d447e995864910d2447c7938f83257d56d699595b510e24284439932b297621e443690c92316382c74450c99e4e4cac4348649223e3e0c95f50a1a65646ac7938ea6a393532c748960e9fc721a42598fe29f171f9c926532ba656219c7c585692392428420e90c90bb24d1c8d491d7068a44249f588752c2a500c35b86b523b2207426d90d110e658c4996859d258221a47b280872546534c7b490f2a3533e2c86491c9265646a4850812b083a0ef4433962910ea207426d91f31f16432474f932d22413a7e74f8f8b0d4621d48e4962910d2021c8d490a102564cac1de841d1b0215a486485d9268e53cc43396532bf23b0c72280451e3e46ca8f9c873258221a40438d810ad217649a395f929a647cc7b255f9a8a25922a69cee71c3a534c87956299f16510c8644e9fa1923e2c74f887310ce4724b1491db2bf221a2b14d32b07324cac7c5842f10ce472485083bd083a58a486491a9270257e443481b9010e029c8184e9fa1923e2c74f8fcd231a21d274fd5f910d13f367c590c91f9a21d2818c32d1fba40c2b14c1bb2c5143267c585692622219c864927517163e2c43a881d14e63a7c995926d235231948e490a1025610741de8b0117de21a450096071d2a3a4c5cf8fcf2296404c75593fb2b1e304c3a393a9195e594c829887317b6500c35b86b51e8a4a8c79f913f2a3e2afcacf8b93240e2e9c5fc8c0b27a2391c8f095d315ae508c88b94c324f24c249198c6d22a658e48b491651bee34346d7944d18a253f29d4c869219221c485093a910ce4cac8c591c9010e06e4b038875235253cc095841d077a0d149c1919f23664e046c08f11237e06646b28ec3247e381499693aaa75343248e488672c0e3e2c438932b214221a404381b900760ebc43a8147235210741de93a928061a8c35b86b510e6489c8f083192ba60e7c1cc906b287659247848f111dce54ac70253a9a6563e2ca328ddd10e9563e8e48869010e06e443390c910e200ec99583af10ea051c8508f8b281252a4053958f02ce4ea4ab191831aba4b62864cf8b2a0221d28d4d27b23523e2c43a90a1239215a4433932b10d2021c8648871075e462c71e886921424324438864910ce00ec99583af2392581c0438f8b028e21d439f881d083a15a47018e351ff64134883877f0efa3d8c33c919d0e064d04a484e3d90e638f4af1910d044e46ca864d41b10e946a67c588750e7e2074850856910ce4caca328e3d1ff641346f588730ef246a443a90a11f164caca32904d0efa3fec35b86b529fd46a6438803b06321ad435b881d0ad20e7c72e91fb28c248049988fad2351547e0dc951f21925452850d27b214221dc9d88874a14321dc43a932b2392219cb0388691f1615a492190a1140237fc5398e93229649b47c585691d2a3f3c8098e8722622c04755913310ea472492188770e7e207499588672c0e2e7c4348bef1e8a380c6289659075e00ec9658bdb22923e2c2b491c910ee21d4b2c873f103a380c9218635277a4b34433803b26560ebc7c5873f028e4724b038869010e51948df87df1dbe3d8c32c865d233a4d0c74c52cd9ff61adc966514997164fec79f913f1c6a32bc69c8ffb15ae561c56f920717f2302c8a493f3028e429438493a8a7e7304c9f950a190e6578c71e86a31c165194ad190a110e2462c68c8eb71cde45f4a76887100760ebc0a38869010e06e48818dfd059a3c84a208d1f248e464c08f93f92686424aa76c6491c9d3c8643880a323623b246b8908aa1433e2c2b488731c7a473c8504e35a656219c434918b1f1615a48e48e891c4a382c9ae8e34a597462caf18e3d25963c82b2cc8751f16540443852cb9c7a5194ad191db259547268e4945110d93c7e40f85690a261f2c3a395850c924a5483090d31e3e1f028c6cf8b10ce4cac3518569247646328e4c86d1f1647247c588750e8e5964a7686b50d6e21b472e95d2acb32c045398e9f14023a4c8a596591d56219c7fb927524da3e2c2b4932b1dba21a474a8fcf26be4ff40a383af00765014add8c651d6a0ef4436901b15aa2fbc73a8413272244345cf96231826516455f92d7265621b475a8ff71f1615a41de93910c921a8cac2942510ea1d1c97d851b0f814b5ea11887317b6530c7a28e39050e4b5c79f93b5227e49e48bc8e812612391c9198c6d22a621d4a808c5118ae31a46408fa718f63f647a38ea3205639fc8b5916922ca440428d95b31ab53e9e18c8fa726ca34d472d9064a2032e2c5cf886d1bee)) (q (ReplayFast.packedGroup 6 0x402ca8550a9a15242b2962cc7518ee49c49625249a4923942ab6d27f2ad95236b248e1ca97352e4a46558797de3d1491b5123a2464f4e5f793d2ab1728044348d0f2b155716ae2927d1a2a36dc6f69586a2974494a58914b222a404c755927d2b8a4bcc985564d90f2158c40e92132c993ee6a618fb92b31567eacf90331f7229cca684e1787fe101c8874fc187fe102c7c95167a2ce3f02ae1cf452b5d35de8d58fde9b7b0c9c6de4d0d97ea34349e74dbd86120c1a7cbc5eb0bc23e5a83bd26b20ed567668a959ca7bf18dcaa452f39a2a36dc6f651c1973e3aaca5591c12b8a523497992e6a76b4ed45f15077aa224c82ac5d58b2bd1448e62c8c6522a231a464091231e4641dc9ef4f198fce1d1c32487cb1e31542e5cf950b1b7953a698d91511eea3192a72cf3d1f4649aca7291649ca3449472850eb90f21ad487553b390e200ec9d952f79d424bdaa41ce19290653a27bbd20110ea136c40e8f76a7cb21e4357875127c95346a68948c9fb721d43a48fdaa91f49fca474e3190d2029c71855b5ab6a21d2688cd111aed344e6888d132b86385a936d26d208536be5fa8daf279d49269369248aad3315cab4513b973e44ec83193faa2d745ac63e531ba636453aab4d31b18dd55565fd8c0ca2872fe48a1562f97f23032891ccaf22454f7e65793de9ec732c48914edf99624f7a7f9cff310f149369268edea6b74d6c7b15195a32a21e2ae7c6e32b9d434e2ae90d2a9c70f04a7151cb9b56472a71cc42b1c7149ee93d886ea053106c8144f859f0a21b2a68d11529a1369e6d3962ea22b52c488a5209a412421a82ec7350bd64172924d2492aa956d6ada8fc4a58b0de43d192c52ad1462e15b9632ab6b56d48c5932b086e437a8c5d18b24f621a28c5d32b21be4cacada918b243e52a41a291bf10ee475c3958f07234a18dc3e4921c9e0f187c3ef8f06a9534cacada94a9243e37d4b28918b2a2e1f7c8e794fea95352a490f918b2b6a49444168f1d265621dc1de812b082a1f247778fff1b023c448fc91bf02560ef492881b90c6e1cac954804b0fce568438d96211c56395a954cf070d021eb495494a6a953487cada932b2952469443b91bf0c6e1f7c30f872b0cf1487eada932b10e252a48d28877237e187c3ef872b0c9219e28c5cf1d2b6a476c4395651851a594431a872b0c3e1f7c33c54a9a65652a486f4f1dab6a4cac78e843721bd3c764368f1d10d24cac8df918a9e3b3c74ada921f265621b49f190791e3a487c0a3932b10da4f8c9598871068a56d411a929321823ed49288637278141e643b884b20f24694438871b0c6e485a8d2d1a51fce0d54b12521fa65621b478e93e3243e21a439b8df51fc54f8e43c884327c5487e995921f1bea4b3c30f86370fbe1cac33c52cfab6a48ec438521fab6a3c7443b921f24a252a443886370f924f06438882d10da157499586990e364f0479492cf1ffa390c99384b90d163eccb0d84e12451487eada921f0c6a4f8290fcf1d10ee4cacada886d24a252a443887c910e20c3c416855d0d321c6c721921f2a8a4a4476c53e1a47621c278ec86d2b6a4cac4398f1d1f6a21a48df918a9f6b08d47da93e09e3b46fc436932b0aba48fc25b8f1cab6b56d473487c90a3645da734d5b5283656d49958e690966583435686b11b2539a67348f0d10ee04ac4349297009606e4828834522be45d477e9197247d41467868869037239a4025887702560ef499588790ad2207435790511dfa01ec19a95209e1b146c78684b7097221b42f1855d2b6a3ca499587c90c7e484c7c68e59257e50cc8e187c10a761f9479992b91f8648e2786d23f10d939a699595b51cd212e425b86351e1a3dba734d5b50c6a4cac39595b91cd23c3443c961f10ee0d141de8eef207e3c4429e853f1e0d587eada932b0c6a56e478694ad10d9465e259932d28713f0e38c8712a4534afc9148e1aab6b56d47e25175809621b40dc887722ea21b40958fc2a2eb45d44368877232e04ac20a83c502860614b0f519790ee465ca148e18a3171cbc7f155b5a656437c43895b52316428443b83bd068a051c8d9804b1e5a21c48d995b50442051c1d7803b0aba178c9d795890a3647b482c4f2d90da04ac20a81b922be50a48cf961ea367428443b8871068a56d48c583bd26561cac32495b923663cb499586492b721cacabf839f0f66397429085231e2a1ab4aef953ea36721b4777812b082a3c446c08f0d2366389c6848e8910e6381475385390aca51828d9c86d037210540958147077a46cc8cf807b0102587c807926eaa7f48048fd4f0da3c214c42998f0caaff157479688710c92051c1d7803b2b6a0e7c8f685e320b147b6995872b27f247b443986992a6a4b1c8be85d92afd3cb6850887726560d1439583bd1bea3cb4995855d0c9256e48df8f1c9e5b21b47778f111c093c76395921326ba3c7470255b5a65621a4ada952ca1434cac850873d1e5a54fc99594bb10f2447c85088711cea10ac2188f2d24163c9c4398e91282554fe436953f272a21c40a383af007608849958f0523da480488995a6a72b21cc74893c1272a178c81f511389724afc8894f2da65621a4ada952ca23f21c485082212656051c01d83af223e3cb4436953f25de47b443993c123914bbe99590a11e5a21b4a9f855d0e7a4bbc71188710a464afc3d787b510da) (ReplayFast.packedGroup 6 0x146c80393d310d228049509419157e01c49589599291e37da826d04d1ff643ac77188390d6e3be499891e12cde532c2368e4b292250d4434935b249a00f49fc85db28320ebc15392089bd721d443795b50ad240943f4887326a6490cb238deb2bca17642ed851b0c9240dc6fc4deb903a21bc793873d0ad21fa48268ffb21d637ac41c877f0d6e3be499891e1299611b4a2b94bf292250d42a487291c1a176c7f9502590de40947e28874a04b314443a886f2b6a2a1443b8873204a21e455f8e53082a31945ed8b8b10e22c043f3927b0c9221a450092a1212e3d5492d912b260a304c9da931510e221dc812887910e621bcada927b10d2425c9da8875260a304c5cf8b8b16022a1455f8e5314023d5492d8eab295644ac32487e718a20d1420a8c6506322f6cadc8f9114e600ec1d78e392b8e422c99a8d8303ba576c92f91df267e37b48428ea9297249cca8191052166505c2ae962b2c66385c8c58ad7273a0a94ae18c0127a25334a748bdb171621bcada8a851ca63d5492d88711602571c84294b910e6570c9e894cd25422e7c4f794192b3206bc8b393b724c6449c7b191691e4645ac6d0531597de3d1498a9627220a37a4539803b1b0a571c68790851d5252e4ac393d1299a53a44f791109a1f343c93f924b25323b9ca504de9a4f621a4437851b082a17648d6874b0e924df46f4903f29f2499a859c86f0fce1924438803b266a497caed8319211648046c1927b10d2146c859886f0a3650d493d88690c921f9c99684b922363e349fc87c11e2a41643e3946109ae17ac29a8de11f16208cb0150b3a1663eb4825d6612682356c82553b5873e3b5c764511198a221d46328877173e2e2c43895e922224ed45fa8f3d24c63d8c7918edf24da4b147ec4f918c921f9c43b886f1f2238846ea959b1ba63c441cf839121ae469c9d3530590f249ec4349097068a21c421b8229014e4c14a7d8dbd07fe100480a81dd1daa58d41db95d0a4cf3fd4933502590de56d4542902513de44947288c130ad2319443b8b9f10e221cc18c8bdb17162c0443a8c5124863f14b23851b0fce43e43248f190e8e50d44348a01261a29cc3e092a1222a1f1c3e18abf1d5644ac92494ab24e6481ca8191051d82192440e886f0ad21cac3579535252a1b7c7878e071e493b06760958727a2533481b91230ad243ac5cf89ef249249cc5ed8873265a519c6888ad71eb9448e81d923f2cc22b5c0388f5da6423d74acc8e8322ce448a81bcec110e24c544378569063251941a2909723be40dc1178ec9233e535c7fa8ec32b2140de438931523be38e41a283af00760c64b1a83b9076e40dc437943527f206bc82c95bd1cb617ac1949473110638dcb01503782b6356c804904b80e2409aac8d03f265a5642812c86f10ee21cc43a8fc510de21c443a841d0ad23ddc8128ddd28bb21bcada87e70a361924b2390f928ba1c2438286fd1bf23f94a3480a72095437e8ef95d4a04b21bc91d88690a3654b27bbc87110ea4054a04920103ba3ddc1d7803b10de56d43a3851b204a15a4a1a8e3b21be1f9c35786491e76402c6fc87c7014e425cb0191df1f16446c81b8fad1c32389482b4df39ab6409a9b9c871202a00ecaea51f18a1621a46fc84b30c9619148f84fc19f8221e26e2cdc51805552e4ff886915ae4f3caa593729a73210469c8df31b5a3f7a972c86909664b9272acd3d204d4da643b812326d239546b18156a4fb49f46d8962ea8ff021ca3f4eed8e9e3bb2686cf851c314a16931926ba28649b4935508f8afa4bb29ddc4b9096e4eea75fc8731d8a491c8be8ebea3170a7c8c54fef90e63fbc847917d250958be5f78bd910e648dcb178d0d1e61351e6a39190a4fb2f6493e927317b221cc91b962f1b5e3dca958ca8525623ee29d3c1291c31508625b84b91c7d4ac654295c7256250849d34e939d26492ca6f4d779e4e35da6f1cbef1e8a378a741d3cf1d06553aad7d5af20325552749c9ff1d2655ec434561390f21a8cb09565bacb60d74795539d957e2b5c9128b9f10da21acab59273273952e675594b8a73b4f3c9ce93a31b6e3d849da93cf2b3a530a6fdcbd9276a2fd46fd5077957e41dc4354d538c921cc47274ebf90e63afc4398d53074952e690394b92381354e6a98f789fbf1adc7ef4fa39bb2387283bcf3d20ee3e8a892d1251d4137fe6ff8ea09b433f6476f54018a365002973d2e71b413aa68428ea89bf72f646fd54158e565052935cedf1e45553eaa793729b8b2e7c5ec8873215e3714600926b291645927d1cbef1e7a3e8c6008c032a2245943788e291fa537ee6fd8db529c94ed65cf93b4a097412c16684711e2238126fdcbd910e63cf46fd94e5973e5392ab6d5992ada37da741cd151b6e3a0a962d16b258a5302b27d33d1d6d540e7a29502a4db31ec7ec50d9850e4362892d12524da39426ffcf551bfe593a7b1cc811ec53f666408fd8a28731fc7b14f4798fe3d1a8b6cc5722d93cfe79f9142aa07540c8a05115a22a404a7e9cfd32a154926924959e9a17342c68952eda5da42a2889d38f222534466858d109ebb3d7495850d3a1a621ba924d249205d44ae755912b227552062389480a017205441a8812a6071f9498150bd8e56532c38552b3a3be4acaa40c413253252047738335217a19e2942c873105a4a128e3c7c30fb2471aacccb9f2b32)))) (q (q (q (ReplayFast.packedGroup 6 0x41c2946c87129f608849a9886f10ee4a3443c83451e0a146c15c96332a5a505c8488868a51b53ec43b83bb10e24a34110935310de15a4351841d22123c1443a9311055221a479c90e9096e12e468b8d7b212e58d2a7dc86f29f63bfc8e8873d10e93bfe43883af10de53ec3f4803b06324d4c77f961329f64d4c438886f299621bcad88874a997532c43c841710f221c41d782bd05763e4c78293291d19532eb30903b29f215942b394cb2c1e405443a560f90f2583c7279103082e50f46924eff90d217a4259952d08de3bfcb3691cb20823d3c28e85670d4a37349a09199204642546f95613a9f64d4c4378569103e1a8cb0995f5269a369c9a986a310e2598415d82af1e0a39848768d249b4f398c43454fb90de53ec4378da710d2146ca9654fb8a364ddc43a4da790ee369c43c8345082a21c418c935310de425ca7d84372122505c2b285672c66532c15682bd05723c14764838d073a04a47788d811d863b5c73390031c9d42469a9887710f2425ca7d8345082a21c418c9091044e08bc764838d073a467c0948ef12c66360476182bd2cc23b5c81d509190f24d4c43b909729f610c41a284151c7221c401d83191e0a461c6c281dd05720aa415d91df1f2606148cf91b11ebe424485b9445035e03cc7ee8123210236548858f9f1ded3b5e99690b6a9f721e41a2887129f63b5c15c8ec91e09369e43a93530d4621bc2b48871075e00ec18c8f191b4e21bc2b48e6310d221bc28d93530d4621bc2b4881f083a3c6494a87470c921f9c83094351e761f0c81b93531e1e3ddcac25037810e40da6d3cda71dda4df4a4893f921d221a42f490232082479c78290951ab60aec69350e9a9224d4c35188712cc20aec1578f0521da398404390e8a87b0ab47c9534d90de15a4af29612a84321bca10934ca6a721bc9a98fc510e941b643b841510d221bc28d88710632087c21980a71c6210b4836943d1c3a048c9328fc929de0684b089334a6a721c49a9822110e6368c78290251eb249ec4344f5990f2105c94b8f59212e463c1528f811de94096437902526a621cc43a8f2710e208847828da30ad220749219643288621a47ac82a72cc2524499895f4aa3321bc79395189b47368c93d88689b4721c443993530442368c78281dd007636144378319204a52ec43c8e39299e425c94b91df233e3f0474e8431276606bcaea807128313a760ee8879252e467c7e090971f02477c138826f1c7200ec110963527ae0f0474e82a5056e54f26d1d02510de21d47939518a0e321c41d78f7b2c2241c2a8cd5191b4636ac25b95fe9cd721bc02380a51cd552eea5d8874a04b40949a98877292a21a4437851b2a59510e43784b30bd221c411083190ad2510c87a94910a3a4fe401d94cf2baa3c12812d35310ee21cc438928d04420c64437902510f210541a295d7086210ac01d83af1e0a146c6c2952d04de09c44349097252e40e48cf933b1f26462c7bd82a5249d575e43b887910e64d4c438928d2bae4aca812c86f0ad21abc812946510ea1d1c8da502590de15a443b86af22124d4c1dd887310e24a341108e6310d258d443a909721a94d4e43793531f8a21d29a9d35310f221bc81287e910e621c443a8f2723e2505c2b38fc1299651cc43790252b6a21d479391f10ace532ca0b887326a621e43f488710632187c39592e5282a4afc8e28de51e4a425ca5292c7240211c4713803b075e342c782928923be3e748435473ac8e105c7c99473276221baa39ceff10d2425ca398227045e3e041cf91a0a8e7425c43883af0076100420b83191e0a36140ee82a5056e477c6929473066e0ca47cc8fab2a7a220a77fc86f1dfe54b2a9ed24f035e57527cecec91f0237647ce51f190e6409443a8871063221bc8f8803b075e54f4438902526a621d443991f1075e21e420b90971b9e21e484b8871075e00ec4378f27063207748ef91fd03ba477c0f083af10f221bc1178ec91f02467c7c982b72cc240ec99693711a2237e470e51fda3fa58ec82551fda12e21c40ee91df075e00ec4378f270632361482581dd23be0ebc3f4932d26fa344430c91fd0e063c94a3c8f9d251235547c0919f214638626e7cf052652089c7c0839f234154f6434953d0bd254b425990412332147477f909502b6356c6e79023204d412e825903aa3e34ec44374df99aaa428a825d3f92095405643795b51e4e21e43f48437202a159ca6591db10d23bfc6fc501590f210dc438831910de4054438886f2b6a1fa491d91f0a02b00ec80a81dd23b6341443492030bd254b425990412332147484a91ef26e54716a0a91c51e294d4e4378569204a1fa44388873063221d439f93531e4e490cb23904d1bd6318c81288751eea21bc2b4935317de21cc7a28bdb171621c493a8b012b6a27bc7288a851e4e34e497b8eab27f6589c6288dad204a21bc2b4887526a6490ca2e887110de15a491d8e6310d15176a2e8ffa9b5b304c882914d173e52ac56b9647248657946d695a327f217645398e39223a5714ac393d1299a378c43795b513de2a1488e887100762b5c7288569173e21cc18c8bdb17162c047498ad710de56d47288b9f17b621cc5c588711602506455f939d00e2489419b956b1afe49cc99094231d053a4e4348e930bd24bfcab5904120b649cc84a93212a95378e6f1926324da31ec7a38f232312) (ReplayFast.packedGroup 6 0x21a4438935328ca21d439e96152476304c20b90612a323dd4628808717de1f8428d94fb0c9256c479d8e4f1aa640fc3e191030e523f942f08f97059a3cbc78895b725ee596c9b352f797b22e2c437887124ea2c04ada927b14023d54542923f25ee3aac9fd9627220a29ccae38b9f2956571491b93d126362b5c43492a12cd62afc4f7956d256245946fd91692ad245b493555b78ad21a8cadb54478e3e511c8bd92010d2a4de488994a51f4a50d4a979220a7cb4d4ca3293e510de49ec434851b29f621c443a91ab04424efc85e52bb90de178c4348335010e21bc7f2907526ce57f495d8d571b1d3b7e76f8f22a17b21bc79386992b6242f4737903f21ce45ec7f28e4d04d24dd2939d5c7249249cc9e751ab90ea46ac43795b11e4e21c434c94150e56398c70d848523f6194c11495b8a3f7187c43883af007621d441687e923f641ac9769201289e3b3439e93c8a8cb21bca32851b26ee21d2a32d46510ee5184437935310e2519493d8869221221e49df8877082a0d1428d82211d4e21d2a30d49524f621a2753c6992b9a3a9ca9a856522f6518412f92aca21321bc93d851b0ad250d49a9869910ee442440f841d10d221c4a3288750e8e4a5486a9061201620ec9df92af0dc239048739461238e4f9c76d53bf886e4efaa32d46510de146c9bb8874a8cb2e7c5c58b0110de56d4542927b140237fc7aa887128ca21dc43c84151daa4d4c8d68abf24b63aaca55912b14e63144434923b18262fbc9508c6529f62f644f7911d22963cfc93e910527a25536a66915117162e7c9398c51140231945ec88712a9a450c7918edf24da498c6fd95e92b1649fc925925d1e624b9aaa6c87510ee31d463b954d24e20dec94e9110a35b21d441686490fce21bc28d85d90f9646b426d8fdb0e964df4aff94f91c9611b4a6485272cd13b56438887728ca3b5443783af007653ec9a9925f10e249ec4349465247621e292fc875278f1a64a9a871f285612e432495b90a3620b4ae68f8d24423a9ca5284df278d3b5643c8345044e08bc1cf8ed4a4431cac34c86490fce41ac910925f1d9a387c24392eca79f4f3c7418d151b6d55b65cf8b8b10e221bcada8a8516024ac4ab6511d94e621bcada8a8513de44749508b01157e49226dbcdb72add5196a328874a4fb49cc5f7927ca843207c43786a30ad25084827543790d2021c4378fe5286e4d9a8ffc869010e21bc7f2936720ea048c8ff8ec31ada3872a32d35310de1a8ca328ddc9cc71c7c1888e6ea8cb21c41d7803b10de15a443b93530d46442440f841d29f6519473188690a361f9c3248f190e8e418494a94350f821f0c71d80872476561480f90f7044e08bc1d18395233e40a4887949127f24d047309173207a4cb425b936b247a39048408d811fd636746cc9247036e4792a48c86f0ad250d4a489059265a17ac7fa88851d92384c87850f790de15a428d94350e8e1f9c32487c126a61a8c40f929510e221dc8848e6310d253ec71d923b2b0a407c3e190611e320ebc01d841d21ee4fe4a1893f910de17ac2e2888528be38448045431a2e640f499684b726d64df4a18923d1c4a135c720936128ca21bc2b488770d46442420e818724a651941ee93cd10de4cb49fc86a30ad221dc8848e6310d20ebc01d881f083a0e5c1db83b92b1a4d040ac8d5b240239dc6b08119283a560c8ac8d0321ca07dc73c5253a4a658d29b0c86f2b6a146c2b4903d265a4fe4324887126a61a8c43b910928ca398c434803b103e1074a7d910f1fd64d840de81b71b3e435c43883af00760e5c1db8d5b23ca461c75f50d7a102435c6c08d651e223b147619223219e3e1c38f8e00a1ef21bc43893530d4615a443b91091cc621a40439435075e00ec40f841d29f6524482c932d096e12e47f285eb110a38dc7088e1325da4b8487b8d1f075e00ec351881f25da4b84437949109724cb42b4910928ca398c43483dd21e64f349208e27265e467cb1a937f2795347e83a93671aae390468f923d2272352c9b55009a0124b849764e3b90de146c3a387e70c921f043e18569286a4184351881f1c76402ca6392511db54dae2ff936b218e3fbc6b082e926d13986434886f1fca17147fa907526ce39848d88d58a6d33c449b48ec2a83b21bc25b932d010e00ec43b881f0ad210741ee919f279a389ca0e8d7126fa519c91e90e526d2135c720955d1d8a53dc8674dc59b8a42baa7dd35310e221bc18c94fb251a146c93d886927ae1f8443a8d371e4e1cf4aa9938b271a193c9be82bb294a3eb4a0c53d790de4a349eb85670aca4f9caa48874a7af4d4ca7d927b10d221dc9eb8879082a21c47049661055e346a704c86f24f621a428d887110f2382484b905910de178c7f280871cd634329ebc86f251a49ec434851b10e20c649a993d70fc21d44772934d0f6e598432988750576377a9ebd3530d4621bc9eb886f251a4d4ca7d927b10d2146c438831910ea1d1c7d0966105764e2c32487b89f4321bc946851b29f621d493d886910e21d1c9a98877292a3e847e58569286a4184351900b1da6207c94a883b1da200ec82c86491fca21a44388713277e0fa483653d79bba21d2946d28d24f621a2946d4fb10e2088401d8d8504e209bc9a98f0505760aa415c81dd251a0c6494b9661269a21e484b8e39233e4f5c7e0843127664c5c92781b7035e)) (q (ReplayFast.packedGroup 6 0x304c91a94b1233e28044f78e951d42561488a8eab27f652ac8a58f3f284221cc8d593c69e7f2fbc46b8eb71e7e2afc924927324fa2fd49e88e4720c221bc7fa88752b6240fa830cc6310de48d45008c13173e146c580887518a2418439e8f752b62533479d931b247e40fc6a987c315ae1784adb907725094e6e9cd88689ca72a1455f8e53173e2c047aa961524b644ac5fa8eab2c4e3cf4a55914b220a498c91b914d27a253348a1926d1dbd37fe9f28dff029a052c75b4dff8c9221bcada927b278e4f94a1088730d4e3ac443883af0076146c6ff80a7265a521c05292c7285640fc694918720d6440c7f28d7511ae591caa191b1233e3484739936720ea013c6aa91551c3a39f46a34dff90de4f1c9f2942110e61a9c4388dff1cc656c443a4dffa8422f645c5886f10e249d45808eb114e64a84ada927b14022a146ff93e513de445475593fb173e52ac8a588730d4e4f1cad1942b17de3cfc60983af2bca3a5401d851b230e491c8c28abf15ae49cc92492b12b5e2fd46e28dfb1c8e55cca10886f10e23ac493d93e510e64f1c01d83af230e491c28d906b11ae47fcad88874aae7318cab99151250b21d46288f75250947fe81f965723fd50ae43788732b0a192443883af0076146ca15953520ba5054a238fd0ab470a4c9f255e590de4f94353887100765794ad193f92682398c9a953c790ee10541a293e5284221cc353886f0a3621c493d864910d24f1c6bc822f072a467c75b8e251fea45bc43a903f1e224e849be53c790ee4f1ca1a94211d624f941498c1317b22e2c4379275160229ccada927b10d24a845008a851bfe27bc88a8eab27f62e7ca55914b17de3cfc74a8abf249249f49e88e472a9946c620a91b1030a36128c2d18510dd5536632887318a255329e3d3e5284221cc3538871278e0c446f753c790ea21c41d7803b20d6461c324886f2b6a49ec43493e5284221cc353872b258e3ac43f3882d278e4884a4e82fb1c5a491c6958ec327f2387485b8f412be64b842388fe51bcd46162ae95b2a86b21bc93d886927ca192420a8345284221cc3538eb110e2146c2b483e7052a207c1f79435052e0a4c8ef96352b0a46149008d85235a45f4a9c87131e9a3cec9fa87311c224bd443a4d8590de4cb48d88ff5207d46b6437927b10d221c41d7803b0a36461c835924723fe4fe482c5421850e4f92758ceb110e65084758887310de56d49f288d723595086a1088789d634f949cb886f050e377443a4f05a52e21c41d7803b04420a4418c828f1e0a3ac46c291df053e0a741378271249e37647bd53e590de4f94436855d26ba4ebc71f886f27ca21b42f1851b207e4ddc84e886f2b6a4f94436927b0aba146c43493770fc24b6c43988710bc640fc9c79351248a13c482c93af26ba56ccaba92f9007608848fb833510ea21cc27885e30aba3c9c41695891cb239249d085ff1fde3c446b08dd11f7a52f271fc8791c7e593443a52db90de49ec43493e510da4ebc28d92db2c594dde43793e510da178c2ae851b24f621a49d7935d21a640fcad98871007655d443b937720024c4c43a855d0bc6146c97c9213105a47a49dd95891cb239243f293a10bfe358419a84132aae548a989c86f24f621a49f2886d0bc6146c81f855d20b255d443883192cc221d415d938ba7164eea800d37710de4f9443685e30aba146c82c85db24f621a49d7935d21a640fcad98871007655d496d887510ee0d141dd855d0bc6146c97c9213105a56247c68e59238e39242ff93a11fde35847888dd12606400419a841328da4c4a981d3031fe14dde437927b0a3621a443992db26ee21d296dc86f27ca21b4a2895750bc6157443890592b665984038806f20f555d6437851b2aea4f9443685e30aba416496d93e510da21bcada9575275e35dc9f2886d10de56d42f195750a36503c324855d20b248fc84e91e308e221c4a28932d251200ec9fc87e92b2e500443484f11cca38e475991711d963edc07880f31a12052c98094971fc235341cf960521b535de4398d7710e94b6e43c92db256947de8fb86991e663b342bd908eaaeb21bc3f3851b2aea4f94436886f2b6a51442ae851b0fce3e6c4388d230076178c82c93f91ece194c467839b07460e546ad887510de4ebc2ae935d1dd648fc996803b0bc6146c82c93f910ee484c72c8e492b9a4e84788841321ca420cac98d8d1d863fbaabad57510e9348e43795b50fce146c7b393e510da3e6c91f8d2310e621c443793e510da00ec2f1855d20b24fe499691710632089c11788cf1a7a21d2691d57510e934f6438886f27ca21b4a28803b265a34f469188770aba21cc7598ecb23be4f7471293011a924d049238d5b2baa4df46a6914728ee43ac70b8d8b1afa10049bf907e9ecf21dc43a886f2b6a4f94436923f265a21c4a28803b0bc6146c2ae90590bb64fe486993af26ba1f9c7cd864926ee484c72c8f8d1c4e43ac8e3949710e620b472485ff2b9a4e846b08fef1e22374420990e51f7a1bd47b38dcaa92f21c401d8f051b0a3acca4b965d21bd585655f8b9f160227bc939514b960227bc8a553539ab63952a32c86f0a364ddc43a53e590de4f9428d937710e94f96437927b10d24f94043851b28ca4d4c43a8f270e7a585420b923b066a4a5c98f8d7f231e3c4495d903f0972556c9be8e49274148ee9f2886f24f6) (ReplayFast.packedGroup 5 0x21c43b84150bd617843f783b70772574471b82df2c95483643a8877241a0eec1a28877082a21bc2f48fe527ca51b419a80871cd657f40ff933d1d6e010c934954710e61a6441694d8a41b21bc48193e50c6a4834adc94751ede21d2a3ac72b097251d436c9034a41b21dc1a2886f27ca0a4c21b91db10e6483443a88730d32549c2f585e11e52182434c86350e565864a518f13298e1b8cae787db0f9e4314aec9230a7cb21bc9f2964f280621bcb27951910da146ca56909d10de56d428d88712c9e1f84a8c886d28a24ebc2ae935d1eae4d4401d85e320b24fe493d886927364be49f29397245a11c4278854b050e0a5c14a833510e6477caf393411ab63dec80b887522fa20b46eb540390f2500c7fd8874aa3321bcb27851b2a32554ca8c886f27ca3e0493d886911ae0a5414b939b1cd6463c70c93671c4a353c6a48d3710e9554e84e903e9a6f21bcb2787e10a361cf469b9553271a4d54327955b27f2529481d551990ea4f94437828710e6593c28d9519252e56c481f5297a73621bc9f28f8124f621a494b918f052e0a5481c8871075e088404388d700763f942f1936729c6352408d9389036606bc6a590b120d63d0a7c0cf8128c941ae05b906a9f034f949cd886f24f621a47c0887310e20884b27851b10ea3c9caca937d207e3f9485e8869252e0a64a048303293a38c47678efb233e50e47d14f81a52e0a441478e391f02467c78283c12c69593e437964f27ca21e4a018ddd10e9593e43a964f10da21bc93d886910e2514401d851b0bc6157482c85db27f24e6c97c90d3275e4d749f2939710ee484c72c8f8d238e389c981886f0a36178c2ae905927f251449cd92f9295a49ec43493e510e20c6414896611a220a7c83d938aa6074c0caa88fc520724f546a49388a60721cc41685ff26063582b27c87510de3f1443b927b10d24f949cd83bb068a4a5cb275635a52e21c41108291051e38e4b1a919f08623c129cdd39b10de3f1443a539ba7ca21bc9cd886d1f3650849928f9b278e4e6c436886f0a365084a5688732b6221d2992c87928064c927cdc86f2b6a4e6c43687e70a363e6aa10c86f27ca5084437939b10da1574438803b0a364f949e388730d4e0a5c14a88d70526477c324945126ba56cc9d794ad21a6561492a932d266e491c8be87130e6221cc43a882d1f1a39642ff90c31e76358470a92f4a48f21c41d7815b1ab6491c72a83951d9235249f6542190f2500c6ee8874a78f0a1c9f2539b90de4e6c43c93e52806377443a539ba7ca21bc9cd93c727ca508443986a717b23ac45398871173e21bcada851b24ea2e2c5428b01254237fc6bc8229045e))) (q (q (ReplayFast.packedGroup 3 0x468c01a8e71054a4d04a7c946aa6b321dc906935910de240c9f287e71dc21d2c3a4937d1e523f942f180871f0a0d1420a91cd2cae56d468180a5005e51fc9c39499291956d643795b5120648341438877068a4f943f38ee10e961d249be920514e6476c609943721b23d1484b8f291fca178c0438f850c6a2fbc20a8c650bd228042f585e12542520c97e9195055a51a45c48bdb0e324eb472951cf90de240c9f287e71dc21d2c3a4937d0c6a21cc8e7871b2a1e51a471092fca86f21bc9f2950110e94bf67f2886f0bc6021c7c284150bd23adc97e8187014650daa3fcfe510de17a490680a528fe38e414393e50c6a) (ReplayFast.packedGroup 2 0x21bc7f2941b27c93f9643785e31fca21dc90680871f0a473ca4a8e6b1d6d473e43a920d10ee473c628886f12064f9490687e71dc21d2c3a4937d286e3f942f18877010e3e1431a8345082a0a1c84b8e3926b20e7c1d0839108620e24b249483014a3d7ca408dc2a9070a1c20a886f2906386416f82db1dce)) (q (ReplayFast.packedGroup 1 0x3f94436855d27ca146c9d7935d1ede21d27f2c86f1fca4f949ef88749fcb3f9493d88689fcb21bc28d886f1fca40fc25c84b727ca3dbc43a4fe590ea) (ReplayFast.packedGroup 0 0x21bc43a93e52a023f9443553e590d64f944335501aa0221e27f2c86710de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008008000000080001000000000000010008000000410200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008008000000080001000000000000010008000000410200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008008000000080001000000000000010008000000410200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 58, 87, 100, 156, 175, 207, 219, 235, 250] 0x400080008008000000080001000000000000010008000000410200000000000 hsat ?_ (by rfl)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j9.mp hpred)

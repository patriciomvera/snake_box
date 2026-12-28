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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bac5768adf117e2b5a337cbb30d1e2ed2335c867018a22ac061465b8bd2172231cc4b30b9118c60ff83688bdb04ac1b345b98dce1b8c442451f916e21e2279c41d12b112f62f6886e894f126426144a18a42148c1514479878a25420e2c51f0a2e0a8a075c8710c6e1f2433340dd8d4a1a8415140d190d213cc45280ea819f1c3c491870a816b11e445781c5094217d452384a70cde196c06e85b90c6218e45138a15145227644f780cf13b228544d580b510cd033e4d989c701a2276c4ec8a17142a26ec4de80cf097a21a2068c9d51386274c4f489f901a2283232dc65b13c619aa337c9ef0cde27e450780dd145122be2928a7088f32a0c54088af08f229ca457c5f5148621fc44588618a4a29ba2fac861115e25ac50785f50cde27ea457ca2512d628244ff8a011446285c4578a1492d717d4335c9ef13ed18a62ca89de8beb165432d89e48b2b19ac4b5896d0bea18a44b4859492db256c4d8496b92ae27024b4c97f08e226024b3cb33088e2cd24b2cb6d088a2dba4b1cb7b0ca62df24b0c96110d230bc19c8c2c92c330b439c8c2e8fab21c443a8c950faa324a4afc875197a20bc65d495d99ba117466f467399ca117c673466f8cb627a433989570c62271232dc66f12ba256c32d495d92ae270a4adc9ab10d626b447388668a4b2994437852514cd12fe5b084bf10ee08045af4959831e21b24abc9bb011226f24aac5b10b5e1a1a4a9c58d10d524163dc89050f7d027e166809f05a525460ff835e929f1d243a582a2905f20bc435494d8252063a4a5c6c710e51dae3b5887491d31adc474402d805a219a4a4ccc3084233124a3ca9d15651b3e3678872928b329422c8ca6928730041718c02811703ac43440898112022c434494197ae2faa49fcc39089230ea49ec7e70f8124de663893692770d141f848d591aa0fe249cc5a910d924ce4998cd0926f24cc667460b8c1621d249ac565099d24ce665845b199924c630b82a28d131a243458884925f188443b49218c2e19e248ec67b123a19e2480c5e90b9923a635a82a287eb0fd443c48e780e6122443948e582560d7a471c2e105ba0ac246dc67d12321a02343c68d0d0e0b2a45bc41507e11b9637288b691831c7438b8884916f1ba416548b190da1054040818e915b03b407782b0914f105c1f84895852e0a54150489399da33f2448c49b1699223e24d8b4a911b126c5a441c5838a298a445c1c514c122260e28a5e910f071452e4881838a296a250c4a114a921fe2508a5290fb1284528487b8942293a432c4a11499129e2538a3690c3129c51a4777894e28ca3bac4a714611c8e2538a2e8ce718e44ea466f8c72274a335c63913a1199631c89ce8cb716e44d945f58bea268a317c5f5134118a631489948b8318a44c94595930a196c2ca89768b7b196c4b945b78e1a2484388458190d2021c19a80e08a031abc27ac72b0e1513ce0728868897f2d7c3108b6089372d041e88b42804b21a4070802501cd022e24d808b10d9129e5158387145912865248a4b025b13cc27a886d025a21da23cca39116228ea0e2ca5708822962068c9ff01a2280206ec0dd142227fc500847901ba18c431c8a11038a27144ea89e701ba284c4f789f888f3276445689da838b28044ff89bb114e26f206ec66501ba18e44eb8631139218bc4dc85f51352071425384bf0a021604250847919f633e449c447988f2251a250c4a112a916062de895e8a0316dc4b644bf8b0225f2253c4a7131907162e0899a81bb18e431885b90bea18a44f589ed13b2276c4ea89c5138e26ec4de89b51346265406e85950a0225d44bb897112ca07144b140dd930a25fc4c080dd097d19964f789fc8cb7196c4b0832312c5196e2808964897f12fc434463993960fac4e646318b7218bc4db45b98c6218e42dc85950a02261c4c4898112ea25dc4b889650362258a31cc629132d18c62fa89a48c5f18bc31485c1133118be2fa89a68c53263c1f089908beb2674192899e8b83129c2dc898a894f1604253897a8b0316dc2c0896a8b6f16f42db895c8b7b16f42e08cf919ee24da2e0c479128916f625089528b73129c2ca8978894f160425389688b0316dc2c0895a8b6f16dc2dc8cf719ea24d22dcc479128516de25089508b2b129c2808966894f160425389588b0316042ca8cf519e624ca2cac47912811606250894e8a03129c4ab85010b0233c4677892e8b0311e449e45018942252a253c4a70a0233cc67889308a0311e449f44a7929a1286431894888f3217c49d445f801223a4005445d8012239c005445b8012239400544598012238c00544498012236c0054447801223040054445800a22540034441800a224c00343eb800a224400343e1800a223c00343d18002223400143878002222c00143258002222400143238002221c00142cb90ca218444042b190c6217c43f42a390c2219443e42a190be218c43d42758c62001a10dc62f000d083e2fa8002841b140400341ed894e001a0f4c479000d079e22f800283bf117400141c588b6000a0d8c4590005058600184490001055600184470001054e0018445000105060018441000104d610d800481ff083c002409f841a0012048c1410009014e09a80048053027c002402781220012012c053000900860028021000d007e002801f000d005600080150005004600080110005) (q (ReplayFast.packedGroup 6 0xc7c4b449979432265a51dc60b10f528e6305887c946f182c4d0462f943218ba314ca190c5114965088a190a4917d650c85f4946b286450889b290cb286450888648e47286450887228b2b28645088594933302d44cc47d594261f52448ca13112126b650d89ac94670c7c4444a319436312a517ca1b189928b60fe82cc8cb7196c4374a2b915e2afc564492f840224ba4f6c61913d924463648911131528a6473886a944f21e42ba88431011224e4398bdb1286224a512c72b0e29288e3208a218e361c3250fc93312de24dc507488b8f320dec43b40b59432222c05a8a1d93ea2a1205ac62f0169286e6228351188d286651c887509ba28ea509c7e7193928462de88668c17182c438431f90ce0c7c4384a0f99b621fa506c54f14e5282e3d287a305951d863b08874941307dc16e88a4940f285c07a8a14940b011c4ee4a038fce19e24eec02f1305181643a88710596277430282750ccd27f643585af13ad27ee43585af09b2254a4fcc8710d0e0b2c302866691272f8c5fa8c068b2b27bc2ca45bd912600f42de49f797262e9a4faca9702de2a6246cc41d03fe0b3446c82d893e7315c63449f195822b220f6c6cf03da252a4f6c5fb0fed245e33e89170cfd182e5a7860b16a10c7e610831f184516ce2d685b3110927ae5fc8c0a93d31a1c16586138c261a0a2fec6170bfa1d243fb40eb90e21a1c165860501d5279e24386d093cb1dac106877293c718240f4c66303d2199a1e3c8db078d27864c8841710d91d8626c87a50ed11d5e28c8515054511e619680a7060d0d463b0887906a21d5c43b43c790ee04ac20e84790d0219f410083c706bd277e4398485105a270643986091381277643a87730ee2181426c82ca93af13644c749d58bfa1fda4e7c741139d0d2e1a5834510ea274e40e896a93a3144c3e587c0939f17fc2fb49cd83fa26324e5c879082e26444e4c187030a0a824e3c34f069a0a82417c16702d60ac2392c82f10e90c7e18f872510e5271630b87f69387302c606894317ea2f645f149c190e61c6c4a549bf90de142c2ec8976937b21bc28c84b906e526ee4338987114226124dcc877083a04a41af49b7958a2b6a4dacac515c126ce4ad8ab28a4b149454749b194ee2a3a4b6c5251511257653b8a8892b721944408a9e90cb14944328a8a8a4b1c8c2928a78926b15540ba896c8b8314543a1838709da135c49a45958b2a28142e0895d14391c8e2ca872312b6281a3eac7d512e126be6388c82935b313c62f49ab983a22324d4cbfd181d269e5d78bc4934b2ec45e249a397622f1a4d0c8871735267e5888774933b2ba457e499b95d22bfa4cccabb15a102d605a8aaa911702d45544595911616544f0488b93ba27d243fccd50ce5218666a8cd88beb17d4549462f8bea2a4205ac5f5016a2a52314c62f14f517d64cc8861111621fc31485f5148926663178a7e932f18bc53e467399ae19ca499ccc9126525c665b895e92df32cc4bc47d599221f52448cc8d11212236615888c911330a44444969984e25a44b08c3292d324fc61f488796ba221a43ecb5b10f921ee5ac887a8eeb2c8c3ba474596421d12332cb1f0cc9220654388658a4a29d2391ca1b0b8114964ae85251102219451e8a190e4514962928a6892bb280c4adc9dd13e116f64b885bc912725bc2de4673912619cc4ae8ce28ce719cc67548939126256c4ae8ce092b719cc67447d592ae328c3ea8c9a92af25146564891911e32843ea8c98911f2514655488d911a258461b488d927e310a444c88912c230d2444c93f1881221e4438889097e2daa444c96516f1221e4b18b8690fb21f444384bf16d1221e4b28b7690fb258c5c2487b90f621f425f8b6690fb25945ba487b92c62e0a3bac8910eea2544598477592ce2cfa3a2c88f0e8a2544597474592ce2cf2332c88d0cca2544596466592ce2cea317c62f111218a4520887c8c5f149453645c18b82221c43d8775147d17062928a6a8b7b19944ab895b0c5e17042de896889bb1374435434b869621dc3a288748e731d3c26b856d099d0ce639c833910d117de1e886450c3217da4cac86f0bd218e2318c877082618c24c9c3250146020403548a585ae2294168499187e221e21fdc3fb10f10d7e1af88768b4f169c43645a38b4621b24c7c58910d51fde1e885f688bb11643fb443b88ba10ea2e5c5cb10dd1b263648872931b0f440ec498b8d9621ca333c66710e126261c3810c930f03344334985818e219a4c1c32300550d9e1b3887680c70f8403144cf870e133a4c0c19110d9065e0cb886c8edf1dbc43a47718ee221d23b9c77310e9198e331887090b7117442d497f901e21e2404c80910f125de2e8886e8ed31da443a480d901a21e24b5c80b10f1038e071886881c3038443443f387e621e23bbc325090117362e6886e86e71724437436d86da0dcc44146298eee25ac50f8a21142e28544f7886701ea21a44ff8a0513e618a44ec84b513b525ae4b589ff12ee219c4f789f30c52276405489da92fb21bc2e589030b9d11e643b841d10ee04ac23c491f8e16247c388454f952e153c54c497b81ce21a24b4c969130525ae4b58a0892bf257c660497992be32fa4bbc96b1415256e4ad89ae92af255c4df497590da021c0dc895892e72bac2da8aec92db156c0be82cb088a0ac24a8cb27097a2c92457caf915f6) (ReplayFast.packedGroup 6 0x105c5904adb90d203b456d4ccd90d20cd45f54ccb829e0a825bdc7c90e7a2dea4fecabf159227f44354cc98eae32aa432c86713de219243fc66f171519a630486688ab31b942ac85b890c3218443f4cc78e4a207c5bb4bd3890e2f4a0f4c1ed03d21b3a53ec0a714f9264e0c38992964706cc59149e78dd2279a4f4c68713d211a448b4cc591e224e2661c4d70ed530be4368417030a30ba4fec9b5168527ee4fd89fd152a29443354553835e26ea2a8c5510aa62212660c59512b932fe5e08cac997b0a4c209899099771d5c6534cb78b8232ce5488a568dbb061c43681b911611b6e36d872d0db9182e4cf860a946f267c51b4861973a21825f4cb8317d132b65c18be68c5f18bc5c24aa38bea2e12427caa3156d108620f8877109e10844364b27918a2c9a655cc4710dd329e5ea886e96f31a6c5bc49db93b621b25b5cb6b10ed32960a98a928a2f157c28b4afb95f621ba5afc02916bd327601a80ef02d601040314a258e36289262fc51b188d316e4ac8027032d311e2f1855d06e52d0e6238b42989b21d43e486090ed51a1634684690d091b7636e886c9897251c4da463d8c7a30e2620caa9156d18f63e485210a4618f46204c4795ea25cc56b4beb97d621a2622c6491871310e5d38c369883253c3df4c3f8e3618fc3864b0d961a1d12516c413054222545164c3b95422ada61cc7bb12521eda61bcbbd170d30d638d8c3394ae16da331c03d0cc530be0928974985b251c5654c2b928e26da614cbbd170e2f8a51dcb091475309e63a8b6d18ed30763a989ec97d7021c52a4bd58bd2196c48485cc97a71ba44884bcb94aa21a25e4c63f0f812f1e5758aaf15d9229e14988a6978b21bc5d8c5130b95145e28b84eb162d2de62ff89c4933726bc52f899a96df1f2431b87c0933731b462b8c7f18d2266c5b7402d805a2de236ec7270dba16cc2d14baf92de2e6a44ecaad13b222722dec9d9155a16f24a0cac1128114964ec85248b2b27642ca4947955a251a4cccaad13312aee55680b515762b4a5cec94912652e6e4a48936970f2b045e94b85955a2ae255bcaad156d2e0e5608bd496fb146c3e487470c6e24f25bdc4a10f812de601f898296ef21e41fd88bd07e52dd62b5897c96df25243ea8a1e96db2c541f58a0a96d710745744b698e662bfa5b3c879103a2a1a5b0c1fd05a12d7e09a809105612d763048b3e96b704745acc10f13112d364688b9e929325245a688771986213c6624949929221b25a6ccc3083e3312557c5b5034e21b2556caad0ad62aba515c86d15ae2b8c5154b4b94be31b25a4c8c10d9d21964ec88691402281c43249db882e25d2391c72313b3276405489da96872b2c56f8b108ad715ac4374643953a2eaa31ec63d0c860a8a5a0c8750f921dca59fc8730e361b3a59ec86701de2c7a51fc41d147d2cee0ff841d14812cd651d8b3395ea2c22598c28505412cbe1438b2d91c62824169807d056128ee51c8a3a8e8b28e43a2499f9472267a593c2d305a20ce44978682964b21dc0ff863100a60d7a591c40108752c8644a83f4963f219c01a89ba962f1d2c54049f195f222bc4b989f0962b296444582b096232bdc55f89b695ff1c6c31a871295f715745254ae990ee04ac52e4adb80f6022a3e2c7c50fb21f02568c4b709412b1643b83c511c92a96043832d059928e658b8a95162917d651c85f511762a322fac5f5154922ee54b8a9911762a12560cbcb17920a2e14586a710e52ace43a84db0c121da4493876a91cb21dc20a88e4955718fc39e87e10f921f02502c14d140915ae2b5886a955329cc4d88aa1154627d4542895c954f0a2c4cec6a310e5266e63d8890917f26744cd8aeb15da2b8c56b88bf15a92a7e05485ca9477199451d462f8c5e2a9251cc5f5154d182e51c860b110f221c5ce4a9d94722e5a54ac1b510cd2a0e4a78a829527058453b4a05814a28124f6c63313d917f631e85fc93c315a443c856b0aba27822f6c877082a17b250ec04514392446488887295231a844e749b1932e26c253fc56114fd2a3e40f880c9517210c4064a89868e0d241504a878ad225aa519cc1914652a0e15181c509d6157c540c4d7099d29fe2428a6694fb0cbc18340a98152219a18fc31f13592876052814513b922764328a35128e2872045c86912f622740454a7b8e7a1f7c4e84a79980e28f65188c17147915c62b883728ae71e7463b45718ae615c41514a6f94de16dc38d8a6a94ef253c53ac5ff0fed29c6337887091a32ecc4688bb494df1a9c5354a6d8c9e1282535c28710e51c8e43389ef0e4503fe1af80ff06cd29a635686b10545299e35884970eed0db607880f306da22b2457cafb115e2b5456f4a6594c226ea531c17702f6220a530c0a3014a0a8252fca2f18b51f462ed87d110b5297643b83bd06bd296e43b83bd06cd29661bc879910ed295e25c84b70545295607088ab01c5294e49788a4918b0b4c46282d094a328a44334a4f948e21ba526c4bd0bc62926524886c9203142c4804a4b948a21ba524c08712b1291e2f189bc948b178c4df44b58bb217740ad40259486009404f82b0815302a425a886883d3199c0f4821b0595290e43480ed00fa25ea520c335147f021c16649b381e203cc44147238b2a1c8c50389fe920312cc48045bd94322a1443385bd13de25b44a38a0d13650c7e18f89aa947b))) (q (ReplayFast.packedGroup 6 0x33fc0dc842b08620d142098cc31ad933a64d2887499872dac52d837519e2317c617412190ea35cc43c8d61086e21c46b788670c6a31344348a6f0972330c43481b9015222ec6b08345028e33fc090804519d218d41c3818516b635446934ce9854232dc5b54a6f810e06e431a871b10ce29bc2db80cf19f61a943508d3519d201146648558998721c443a8ce510e61824416871b0f92253c6618d389ae721c443a8d711ab312dc25c8d589ae3317c436431d875a0c72626c4370c6a2a2a61ac8750e7a2a444168c4d0cd2135c3528c349adf21dc6b6c8751ad726944384d698a36355a6a2cbef13862fe43d0cd451a1e2fa22b9c5730f4222126b3c689164d359628d87e71871349e06784b91a4d30d660e8c349ac70ce469a80451459358643a8d3c9abb21dc43c880d0696108407f4d23944633e643c85390a6211b439c88e91a0532f643c85691a2d199e33388708fa31c843e84a2390e218fc3e48a230ad614c42a087c10e961d2429e8a5706e504864348d1301a203b445681211a99288e43881b18362269443b46698fbe2dea31ec71b1a4506c665e8cf903621f2431f84130cd218f43e484130cd218fc30489e519861efc33b8afe8c7b339431e8d5d129e19d453a46698c7e079c0ef8a230f720d446aa41b199f232f438d86490f9226c457f86710cda19dc33481b1187e329425b8ad11a2133e643984131ac2279467c4d6190e60a1c5be893a9a9f12dc6a749e586a21d1c46a4605905a18244f2871b0d32278c4f3860499cf08d46734cbd96fa1f2465e83510c6e0a4c49d85410f7d357e62d8cd69477312c51d4d5d8f92253c3dc4cc390ea20b435280dd129e330a6adc87908260d141fd4d598a3634526abc86f0966329a6aac6a70d462642598c28916611e8663a87a118ed34a64278d2914e5352e5428d4a9a1f2d345d349b18d460a2c49d48bb90d203bc687484f936230ec42788bb12b928ee55f886b166a28ec373c97315ae30aa2acc86d1392333a2a8c6e70aa2156269bc1851a6d354e0fe88a69aa30ce43958b2e8ccf182438d86669a9f1cac358870a9a9b0ef466d4a038c92280a671cce31876213c45d8cc09a9734ec546884f1a5229cc6604d499a7e30b4506460b9332182a6a3cd3b0a492fa65e18be89a8b2f045f44a9d953a268a51dcaf714752b363178acc9a872a8c5674d4195462aea4dac89d136934fe44e8aca93631c8c4d84d1d8e46265a671c59513610dae00a836a905321b443b8ce31a390c1614183048fa320a43e84d039a0621e2305c8bf1566182a69ec51b0f3d34ee2ca8996860b0c3c1824a658c1221c24f6c8670042007c4568a64841f1d045bc820f13d934e64f281e8958b21dc0fd8ac48ae305840a0815510de146c52b8570951f21e434e8a8e9a6f21b420a894c9a532a142a78d28956733bc58645e790da33142f38ab29a6b0ce43998bca86d70ef454481fd06d5269628d8aaa9347268c4d28b4d17552cbe2098b2e9a4b3494698c8691a5934965398d2d140216546208d251a6234ce4fa8865128d34c66968a010b2a31046928d2f90ce281c2de4d2d90de15ac695495d8e462572552c293154934ae28d89949a532a3461d4d2781ba2bfa3b7c76f10e934964fe8b0114752406480886e860b0c1423c48a790f210dc4e488a69a4721cc34c86ce8f771f9c32487ba8f3f1f9c622479b8f361e7c4424cf98c7e33e2621cb9f0cde310a5bdc63f16f52f263e48bc8927724ec43c4d2190f2104c46a476f8ee623ec3b74d179a2e21e21bac36d06de0dd44d94d1f95322a5c5758aed178e170c49a4d1d82460d9a68dc28711c60b622c0c5e9097a178c2c0886c8ae3178c2b8493b882624ea68cc56b0ad2147a68bc747124934563f38d109a27104c1438a08924b20744924d11929e2dba687c04101a1343611e8a1c927b192449e4d0b851a339a45cc87703fe26e2317c62f152e2a8c3148a7311722a625a4cb4910e529d65368a7496432c8443c4ce18d323382253c4a710d10c7618e8b2297a72f4c4394cbd997a21e262fcc5f10dd2d765ae887291ab21e446a8990924b21e44bf892512d5289e513886e99ff0a4467f4cc590da33142d34821904221ca684c239140929d629184a10a42037453a430590de3414438823d04760c14180839b1396341e5be88749a0b194c3f3886f0a3630e443a4d038e8e2d9a4f0c86f0bb227842e54d0188da1f9c48e41f583ea21da545c4b30e66033a513c5cd12120dca495c8790d5e2a2c4958a2699ff01bc4c94cfd90ee271c0fac1f5158933ee19c832d0e1d33e63e4890499ef21a4079832912f533d6091802492431cac4904cf3915a33c64348a6105420114068455390ce029401788831366154a5a4c5b9169133be5648a2b15ca27c2676ca950ad6172a675c28503fa22925b5c87703fa0d1c5b54ce983fa28fa673c30f14f9339643986a513bd338e048805313011f4e3e9887499c318d45124cdf90da04ac2794cdd928226a266dc14719af20bc0b24ab38bbe16e2410c69910421b9c5ae49e393c621c23e9c82d10ea1f4c5594a8b90f215d45454a5b90ee04ac52d4a8f90f215a45474a7f896e29fa66ac72f0966247a665c1511995333e43681b9199d2c9643b841316493346434804b037233322b9c57318e929ee3248a7a999f21b420a812b12b1129e2f284a69643) (q (ReplayFast.packedGroup 6 0x35ac43785e3097a21dc2fe808709c203ac59d8581112903ae43a85fd10ee1e6c628886f120621c42fe87e717921d2c3a48a57078e12f42f18877010e138431a8345082a0a1c67f85e701d60c7e1cf83a1072210c41c48829063e029401687d313b90c7e143841510de198c15082df05b6238c4e6803514c60a9425a8b75164103ae43b85fd1a2621bc48188710fce2f243a5874914ae1f4425e85e3010e13841a2841513ca33b40758011014a00bc36c830593da2cf43e240eb90de03ac48185fd050e21dc1a288710fce2f243a5874914ae2784539830518260f1c3ea894319fe1f4425e85e3010e138431a8bef082a31942f48a010bd6178450386630dc60ab467d8b8917b61c642b9831e8f3721bc48188710ec31f9c5e4874b0e92295c31a887319ca1c6c6888cfb06461b8a1e3c86f078d1b8e25e886f0bc6021c27084150bd2225451681870146247236cc4bd10de17a42fe80a51122179c14388710c8718d40438877082a17ac2f087ef076e0ee42a9845b05be359a2fec87510ee17f41dd834510ee105443785e9097a21c431ecb25066a021c2c08ccd03fe22e444a804311b2346c4398699105a2d722fec86f120621c431a85fd0c0b353c302860b9a2a21d2302c72b0972340436c891e8bfb21dc1a2886f10e20a4c21b83050aa321cc663887510e61a645e985eb0bc21f4430486990c6a1cac4108b3f0d122d2437185510fb61f3c22e879b13d10c7e5428abf159a2e7c5808d4b0c1633bc3028bf5161a337453c86430ec20c7c4f989eb135e28cc5a585fd0c7a2482305cabf173e2c044f7860a924317b4430460b9982182c4fb8c2914e12476434808710de12f467a8a4c8b0321bc02380a50b0122460438cf68c7b31ec31e47d5850e356a31ecc81112117f663f85fc8c1718f4090c1211a911816586860b0c091f4e23884131aa22cbc471833514a619e2090c1210ccd1f1641482b08ec332fc538463d9476153c68f8a730c791a1631b8d648ccf3474694466385422cc45b0463d894e2cd2075c0eb10e904864fa81208c0b2e7c4d3887f153917f665887d48bdb32c45d745518dc615422f3c42b063916ce6b4886e89c334dc43644a7936a083e4278d3e8243351c61d40eb9a7a16cc0758121046903ae07581e99ad221a2075c121197a0484270887101d60d4431b87c90c0903ae09085b301d621c451184a709c2083c3ef8ce516f503ae43884e114ca20b40f4812110ee0ef409584150f9223942f680ff125e1d84691812b077a29940dc86370e56179c02587e70d0a1c6c66d83eb01d5179e48e86810f5a2db45a044e183d216cc1828872894f0a3467386350e56187c3ef867883d316cc09081e9046b10dc65e41e9824221b411a84e103d221a439b8a23094d138643c8843151d07a611a866314ca21c431b87c910e220b4436855d02421a6438d8a7f0fa2338431e866703d212e434589550bce13842fe46638cc618d44384663846a04842d9886d14ca21c43e48871061e20b42ae86990e36199c4f3866313f61a1a11ac86d0b66048443987c5046a21a469187d2846b08d4685892a8f8b348c43681210aba317c25b876e8b6721c42d987bb8f92146c3dd45b390e2269443881210b661ac62598cd50d5a1ac465d45b393c616cc43b812b10d2342402581b90f8a1b761a281f50dba35344988c5e8f8b16cc43481b913c6012c43b812b077a048436dc8790ad220743578d5d1a9a01ec19a8bca8b67146c6b884b7097221b42f1855d10e21f44090853b8f9218fc28b894f150629a43e289d50f8214ec3f28cc50db624842d949e3824221c44f189f9897212dc31a85331a29278e438863502421cac6a785010a6621e44f1853f90ee0d141de88e5144e24bc29e853f1239278e4388121133718d46a78533195621b2498c4b301522b6a490c7190e2517f653485fd05451b76025886d037221dc490886d02561b72490ccfd10da21dc490812b082a0f140a181851abd248643b89c7158a0a823e9c72f094d14ce3ab85310a6624823b7c72b0a2e293c4988a02894f21a425984a6824304841e3c87516fa21c2090c3c702421a362ec8900878f1dbc43383c70fa621cc43c88691a2633fc04381b90256104c6b081210bb21a341b5c9db130215ac4cd801119d60dac5af88bb0a162a7a4cdc869185e04ac4ed81b9077a332c4e48cf1008a03b466b47d39ac221e41e383450fa621c4626876f1336346409085d909662f124cdc2930d4e2da23e9c879078e104c6b083bd0ede21a4433808703720484095834510e21a3466f8c2f030e1f4c5b5882901fe33ca3b7c86d0d1b2bec09043c790ee21d453d81219ad235cc0908b8910e2358443c8d6f068a29cc3148d411962219c5808bef10d2280466881b9010e19246718b9f1a8619bc45f8a37134e21d46288aa518260f1c6b088671ade35cc4348aa510f221c443a87c90c92021c1a2841310e221d4333868f193a1c6c4f18609105a06e409583bd186a296c07f876116da27e43b783eb0e921d2c1588a5718be20a21e3c87317b6250c6908cff128234940c28abf1ac626a45c98cef063e310c58688930c8628f46a28a3314460f1c346868f193a309c4cd8cc3934a3192552c879068a104c5528d0d1aa504866b4812096db1a3c3468c9d16d9048643888751ab221e409088731ac235cc6b7886710d2) (ReplayFast.packedGroup 6 0x1e0e3c188768d9b1e2c43b40c98192219a2e7c5cf10dd12ae1f584aa88931b3443942c1858221ca161c2c310e50b1e1638872868711241a142c5858a21ca284c4410a112366192806a8187030c433485d818a219a065c0cb10cd111e1b0887686d30da443b436586ca21da1ebc45907ad064e0c9886c832b065443641cd888e073222fc45f10b9161e2c3886a9023204443c44c7898e21a2261c4c310d113162628868887f117c21f4239846608e415040af816602bc15046f380c2015446c46ed8dda1bcc4424cc780720184129422d845208b465dc7e70f6d3256435848710d616c42c54c938f861f1c41b489998021bac601421184a2084412947eb8dde22122cfc59f10d90efe3f583bf10ed096612c889904a93136394870a903304a42f1886c902f206440b888497a71224066c867019a226406444f390da021c27943a98786051c1d2417f875205fc0ad454389e2150a1b1c36310ed1186191846091f721ac2c788fb0b152e26435881d16db135c2c342db85be0b6c4414b6999260ed464a4b6191d20a8c322870a96bf21ac40e8b5d89b6161a438c86d09e2178c438480f85960fac158459b90f220742b1880e83b307e411981d884eb21d413a85f30ed9063e09680890b36063a2c4c86b103e16225a3cc7506e231da239c547095211cc16546c58d8a21ca2c2c58510d512a62a184a90a8d2d16140827705612cd62f784eb0a852cc601c828104a52c866008c0312861bd443943f787ee21e227bc869096617a426143ab894a13dc2a243a7874e0eac4414aa58bba219c01d80c68c9b191c32682a286a70d541a982a0922b21cc304871b0d46206c4a546cb90e61b2c48a86cc88fb21a4262847d09852a7613982528f3331d43cc8c768aaf1bc437b82ca81cf1bc437786f70596155c44240b190d2020c05880e6951f219c1f080350596033406388a1000d22ce1b488b306c5064643681230346064253cc7290e622212538c1f705d20b3a532c6b7096e1c2a51ecaeb03522bb251dc63b054528de35a863b0e1927861dd89e094671d543a982a293c307fc13540e981d221a22e9c86f0a16174a41bc83713c124663c389190f1528b6276878281cb21a445180e49447182443a49ed8f261e4444248ed907220cc44247898f1221da340c68311da1a024f1c5790aee0a8a4f0c83d110924c631a88b68a1b14343e045a990da16a448785a091ff150c47f8544925720d441d8884923b2bac0cf8aec91b304ac1de81648ba321bc28985d0916f1abc395871290e321b42ba88410b3d10a622d84288447088c10e82a090a308bc428486390f215b442fc81f10152166276854282f32164441817902d2151242cc16d02fe151242bc879102e20cc4bf475b8eb21d6c1514855868a22da393c7270e5a221214dc29905360a82429c7f30fea214611382a09063122443380cd115920864368417010a063a363c831103e0fe2303c6070f2a1db21f8c3f11129001e43986c7000e1b2a3fac8670fe60c6415081dd04a11fce433831900de03123f8c291051e0a8227ac69909e909ce13682730561126e24d8b468fab126c5a2420390c6080a0f2c85f03c9044e42f811280eb217c03a404d90c60132306c60d10e91f4e30f87828a9b1534476854a8f8b0c9424286a509011e6e037806a8e771d743af82a28017216400546e390ae002a36cc85500151a16429800a8c5b2144005462b8fea002a313c7f3001518963f8800a8c471cec00540078c5a001a2f9c62b000d141e31380068a0b189400345038c46001a001c5f3000513fe283800689fb141400344fb8a06001a27cc4ff000d13de27e8006899b13ec00344a989f2001a252c4f7000d128e2668002893f12a4003449d894a001a23fc4a3000d11f624f800688f71274003447788fe000a23ac47d000511ce23d800688af11dc003445588ea001a229c473000d001600384570009114600384550009113e00384530009113600384510009112e003844f0009110e003844d00090006001844b000110f600184430001002621e8008884f109c0044425884a00221eac3d500110f4e1e98008879f0f3c00443418682002219fc33f00110cf619e8008843308640024217842e001210ac2150009084e109800484230844002420b84160012104c2090009075e0eb800083ab075400041d383a600020e8c1d10001073e0e780008397072c00441c9839200220e3c1c70011070e0e18008827f04fc002413d827a001209dc13b000904e609c8004826f04dc002413382660012098c131000904be09780048217042c000410982120002083c1070001041608280008207040c000409d813a001204dc09b0009026604c8004812f025c0024095812a0012049c0930009023e0478004811b0234002406980d20002033c06700010196032800080c30184002405f80be001202ec05d0009016e02d800480b30164002405780ae001202ac055000901460288004804700140118006803b001400e80068037001400d80068033001400c8006802f000400b8002802700040098002801f00040078002801b0004006800281d721bc43a88710cc603ac435466396fa21e2075c86710de03ac6b945fd8a3615c4527860a81d721bc07588710ae71a1443a40eb81d60f1e2d9886881d721bc28d886f01d6289c25c84b710e2182a075c87510de)))) (q (q (ReplayFast.packedGroup 6 0x10d421f4ceb90ce03bc01a898699cf04a44c444af895e1adc385405982b201640af45c38f861f1c44245bf8b8616fc1654ce190d615742d888fa99bf21dc1658af10c2a1e22064c0cb112e0322355c6a90d560a8a66cc869014e25ea66bcbb305022ed2175c46f0fd219e2172c2e505d6220a66ac22504560a825e8c7e708e62f422d3c86d108213c42d34cd390da1074095898099772a6c64d82a2997331d45058c76996b094c654c26f04e2220a651c5a1120e167a650c7c90f7d327e2ec886a993721d440d8c998bfe1daa64bc4af09261dda648c87910821d444bf4c8f87760e92646c87703fe322e1dd835e9913200c3ff87828933022424c82d0990b0ce439782d699070c3c18344c78e8e204a229c4c708a6130a63cc3bd07492d4615181c509be2d4227cc58709f2162a0fdc1fb131931ce019898298e318641514c6b899a1512633c35f06ce07dc09f82b08cfb0efc33e4c61882a0ff262ac81f0b151f8e41d87e291ef21ac4c788f70b15313e40e886a989301c441747a598ea1e9463b4c3d98020bbc6014c3186460a825a8c73b16a1231e43b8363118e0d9a2c4c86b10e612742438588984b2c8433944558a8613c422a4c23952e156c54c4c21865a3056074809f1159155e077886888f711ec49c447f9802155c601447b88fe11ec4c5449d893e12744c547e38fc6117a608c86d09ca24e427d8544981f07f41af4c0580f602825ffca970aaa2a625fec8ad13092fde27887e10a86115622a854a97e711bc4344b8f90da16bc5c74bf1890a0a8a080ca17142a03f408082b097db133c151420d841a254a5a8c2a309a2133a5a7c06d11b111ce226844308ae11ca563cb4f03c62d42024c049158d2f863f0854297bf31b463f4b1b8c3e1f7c3414b1996362c64499896f164224dc3394bdd8b620b2a5ebcac915bd2f4623487e70cfd2f3623487e70cf9118e2318460977721b427285af0b4d2ee64398609105a252a5dbc86d083a04ac4ba4ba990e6121c4e04ba58b0e12744a945d38d2a1a4c442448f891e21b2056c5d90ba502ae05580ad0541078e30681e310e52e8e04d80970195180630085f697430ebc5c8c03b04a108ee0c3818504752e3e27485a68403080436f82cc971b176428585d49703219c01a810113092dfe108882f02b5035604480d509852dce1df83bb0cf12dc628e837296d31fa42a14b6582960a825b1c5f90c1e1fda48cc91910ed141633c867d0a0a11ca288c5110a1e0a8a5abc12713112d560a18988963b146c65d4661815e19824ebc7190e4227b24aac9550d0e275a585c7410e860a8a583c5d90a261752247c48f0b622c0e49c88fd0b492bce2fd85f695e31e543cb82ca8917122c240407380e6219a577c4bd0b9d2b7643b884110d92b660ee898c958f00bc056814513052b0e0b3816b11c52ad60a48372836b06d42e748b582ae22d40ac4661865a0c1a32fc65f0cc21daa459c8b310ed2ac643c881b0e8e25aa0a8c03102a2260a11ec4ad0eed08ee11d823d05412a6e3a6874f0545259e3a689c486371c7c18d887292cb1c7c38d8867075e00ec129493f98f224fa4b1cc5518d5258662a8c66913f3124612889e92bf301460a495b97be2fda4abcbdf17e125465dc8bce887310e45d14881971e2e8a407cb8f17511fae4a889628fab2bc4582479b95e22c2a2e4c5c916062fca2e4c5c915de2f822e4c4bf15b22f4225fc49b12ce2eea24dc43912ca2e9221cc49b08721fac3ea8b56893712fc5c844398872126c5618b1c8873108c5588b0688470f3454d8af2879b0cec4b08adc86770cec4ab8ac68677256c4408ab4808f0c9400987f10f3500ae007800d0646011c111802a85030a04348869704ee203a0e0c86f0a3217a425885c8835b07040d64077838201da0f7c33b03dd045e1e68116840f108c10341eb887207aa0c1c4390305045621c8114928b25144af4971928a25c258dcb1b12e12d4e6398c84967331c46424b3798e6320a595cc4f18c12ca65ff8c1096272ff46084afd97fe303a573cbd717d91dd6589877495a72b9c57e4abd957a2b4a339ccd30ce52c866698cd892bf32e44af4979996a25e24a2cc9112892c6e6478944911f32344474b199916223a49fcc89127d2c0e5ee8aef979a2b665db89679742259625f8b8c92c72d543f544bf8faa258c4b28b53097e2d8a4b2c96516e1258e4b18b7e92a32c6c24d47d595861f544b38b1912a22ca24b3c967166d2b0e5818ab195de2a6e56c89619586255e5588881953622024a2c95719462da464d488f911e32845b48c98927f24fc64f8b69192d24fe4a28ca8913f227c4b08c30913f24fc61e47eb8fd6227c25f8b64913f25945b947eb92c62e0224dc49b0fd6254459547eb92ce2ce2063cc231842031c610831b1845031e38f8872818b219c01d80c7018a093c44f8b4481cf1bd407343f190f2105c1f8410d870e053c092810c890730046018b210fd512061928483090107661e881d8999718e44374289903a21d2035c32500de0a240354231845208c428048f590f220743a6880a90ab215443c48c985a6232416a478d896e159c3e2458f8e1a23d4389458d90d6163c477858c81cb039407440a187d602821fcc3f910f1162e2c5886a8b4b169443645a18b4221b215fc2bf10e51db63b688748f0b1e1443b478b8f1a21da3c3c78710ed) (q (ReplayFast.packedGroup 6 0xf7c1f48a9d06361c6c433803b00ba084c0f8405d90d60ebc433803b021e04144398017002621bc158805d02062924437405d8b9e06d425a806100ba093c061860d0912079403b8074953b21cc35185b683e3085c50d407780ee07c2522c08710d128a62ee886a94170ebc08e49cf829621bc433891580760ebc0ac886b0bba24062b4897c91f3282c1f082b08ff7010c158460f8bb214442e545fb8ad2207c40945a98eda23e43b944bb8aea2104409437d87c20ba4158411d8076056202cc221153900de0288873070e21bc25c84b7054600dc35189cf10e900de01b805107c60f7c1d7886f09720e1c25b82a310e621d454d837d10d621bc2b485ff10ee1a8c0818109023a20644df84bb026a0ac402c85dd179d0df643985ff0d460df41af44bb86d20df6497833d8c8a1fda0e1c12706bd00de21b886f10ce0144215843107c60f7c1f483e7071e0e341be833d145221d425c8387096e0a8c2598867097621cc3518915153617fc40d8a4512961b2418d86ff0fee24bc17682e70bee21a443388771a720edc15888ad110600dc4c282530386356219ec33d10e61a8c43784b9070e12dc151863b0e361c4c2fd84b310d20efc43384bb15e621dc1de83b7116e1fec43b833910de24bc338860f059a0224043886d0aea178c60885a91a7221cc081836310ea04d456e8d53056116a64c4812d0a8a16a42cf87f910d600ec24e89351a211fee3fb87fb0d9e0bb417389b3110606bc066433d90de12cc4348867096e12e443986a3067a21ac2b4881f120221dc3ad8813108221b408d8087131204e40c9433d90de219c52284b9070e12dc15184b310d212ec43986a3056222b401b80cd01960cf418d8d6b05da35b41e783b710ee1d6c2fb81e304a935b60d788829ad721bc25c8387096e0a8c43986a315ba21d26b3c04105613576044808710e1349e19a8d269ab301540684d538dee35361f082ca9a7321dc08e89891a5304ec1b14af38d461d6c5794d2794820b3404488709203006c08e890113112b7643985ff10361b3a522c213042e0962480c10f00760ac4109821704a9228e30e87f68f9b2074409427d8a021cac0bdc64b16c1015e5328b6080a30ebc02b842b08620f8c1ef83e900a20e740bd41c98e9a1f320cbc86d032e228c0c9417b870e21bc43585690392219c437803500e612d4437856904fa219c01a886f02060574480886901de0e2425d817a84fb09f425d855702f5072669c88e31312291443a81c919e22b7268dc4bb0aae0322679c4b51749201618c8ba08f9b18ec4ea417b90ce00dc18c80ca80a3052c028817b10de262469c886b0ad201cc13e45d1949a21a21c4c86f0ad217644be427d90de29242e78389096905ee437886b039217640bd41c990de15a469385dd12f905ee43785130b9a172c40c880510ee1f8443a89d10ca2193c4f1405190de3534691886b020604244338d2919e621dc028817b10de12e41c384b70546193c3ae84b310d2219c16e8513148a238c45681c904fa1f843e6417b912e06bc0ae82db026205ec471405190de219c69484b310d212ec16e8d27148a174447188ad097a014468d4d4d829621bc259886910ce12ec16e8989021e22b46a4c0c906311f363e687c080a301440684d278212040c6934d298212040c437886b0bb21774693c05902be04c4471427d84fa0c6401b8252949312f42f485e310d22922522c86f023629144364add90de15a4081881d1a92204c471811d15b9346e25d8557130d0e2601a886680af0e2402b4d0d8976155c6924a479a1a21aa0e4c86f097612cc16d8a4710de01444dd81c9038626fc28585e310da061420b8195010e21a42f484b30ba9291e06884bd137d05de259886880af0f8c1f48a4710de10ac2188057029621ac4338035096a01ce0bb8d2680af21bc69180730296346c43a8b5f00ae25f425d8d28948f21bc691886b02960e1c4378d3910ea262440e8d491a9a204c47488e3023621b45234d4d829626244718d0b15bb046c56e4d4993121cfc43b811d11c5351e4de82a29a73043c4714d378e7e34d641f881280af017402b815c8aaf12cc2ab88669a53219c0398035137606bc68d815d1a4f05ec16d4d1b90d6044468d4d2590ce177401a89849a4715a44354d1b8b0e0a2268cccf502b934464378103103226fc0ae4d0d8ad22d7a685c11d1a03052c4c44cfd83ba0a8267ac4dd10e91ae635c8a29058533ce0078013179e271c4c44cf1897223a260fcb9f177a2efc3378b8b11012f3e4378819171b146c4bb417d9082202204ac85d012a26120baca97153205d40be82b0826f056409b815a898b11bc2624285850a07f456c4b2b826a0ac258cc5e917192c163248a1895c302140354abd897a178c0cb4a1b849e233c12b4a198e6612cc38542f386360ce41798712942711041654a118fb61a2c48b49ab94262c62063c0c71355227e50d80c7113d24fe509893e92d3031c4b447eb958e1faa43dcac710f521f6563887c93432b1c4d0449b94322b1c508849a8873284450c8ac708710f3650c8a11079917265088ac71432172225fca1114322b1c25f8bce92db284450c896c8847284450c842316090cee50c8a1106762b8205ac0b515792516509894492e3284c4b8488f9426223a446ca1b1655222606388888833031c60f888c866310641dc8331037a) (ReplayFast.packedGroup 6 0x7ea10ec34d04390a16113834705091f8e3488b450d2e284a1f1cc7518ee2d1c1f1414f8692053a287c7350fc50d8643b820b04320d8226ac56509aa143c26741e583c60792510c86900f625ea507cca310d9278e328864f0545273e41f881093130f3c4414969931a0a824afc87906a60fca4a6c34510ed07ee1a381fa926f3064444491d90f21d7c431443b923a21d21d9c3b3087524ce43380310195247657884d90ed918760a9869b0c3a29da489c81f0ac6245232ac86b0caa161a35cc6b910e9226e434897b113603a2482c94f1209031e06389ac920f09ec3ca888291430ebc6548104913f314443a8963190225c44998a0f126e25bc4478c7b18fa1e64632896090b7301c41eca31182e25a2413c33912f5201e010801f0202219a401c82710b51f4e2e6890d0b951e565d9827f176909ee5da8bb304f51e4e4af889e8f23033c53547778c8228ea1fcc87907e6235c1fc4771897212dc51946138e56184a3b1c8690e66130a3a6c5210eaa1eda361c7df0fa503260648866838b1f840e287b68d73136c3e5876a8cab241c2c2463b842e0ac2316c86d15aa25cc312cadf15e9188643a881d0ee515e651e891d110515164568c0489cf139c3f485451206152210ec28f03ba08740fd44f78062094226ec0bd017e084445644978d462882244c3471399096e0ee825a87c70ddc441431790da10744a6417b95d616fc576411182f61c2a082c2551186094a06fc75b1a69016e02d805f018501d604188d8806f00dc43a405d862e220a01bc38710de0f7c1f4863b020600dc4038496806f1d1c1f383e907be0f8c1ec843710de00dc088886700ba18ec310807507ce0fa41ef83e307b210dc43780370222219c02e863b0c420e1c4e7810310de1dc42ba8813107a18b426e81050b6e0c6c08783af10d61ae4312879d0ed60d9c0f1838d174101d64368075070e273a03ac07510de16dc1c3886d09121374081876303c60b0464d86c31976278c3bb808912b2035625e851b06e501d606a891310de037c329823100e9037e2db831b070e122408284bd01be12f4082886f0c36278c32a40df90d21ccc5b085790ca90356437838710da122443b810312b21d3404485b706360e1c437873316c215e411e8a5108de17a427b80d501be03223a6c4f310d1197e108865e8cab173c1d7803b042221ac12984b500c20ac2310c9270f2a19543c987910ee221bc4018387097212dc310874c90070414437810f075e21ac2b4881310721ae23a6c5f705451ae601d886f0b6e25f418d85d70bb612d44608a7910e60b0438581e10ca6197e66382b08cab13740818771070e21bc40388e90d4621cc160831903c21ae4435898f021e0ac41f085bf157a26f231dc3e707b200dc1c3886f07be228467884b3097212dc31088691536186c151460f83fe22922eec087118917462ec85dd0393052c505405d90ce00dc1c3843710de0f641ef83e907ce348c4c481c900ba1dc41c3886f0206288c26e865f0ed61954386849791d2174202ec49711d221ac307805c8ba307042e889bc892f18ec4c483e707be10dc43780371a460e1c3a68989086e21bc1f383df07b200dc69184968e9b28a41514497923e0ce42db872b179e0b4c5288a9c8393262421b886f10060f9c1ef83d9006e348c1f484970206072224bc7fd100618ec4c483e707be0f8c21b886f006e348c1f488750e7e125c43b463b93120f9c1ef83d9086e00dc43386b50c7628dc48f871b0582078c3a687f70c3621a44978c84931321bc25b838709720a8c259886907ce0f7c1ec80370c4233c430d874d8e9a21d224bc91f0672052c1c3886f1312339c0968a49103221b4151859f0112125c169414f829e2d5a5e7c31b0e360b0a579c86f0972183a3b4c87509ba1da2511c1e314460b020e4c91f067221bc2db872b0e660c6c38d82d705a621a4161892f149a022452889bd03910446088874710e92a760448776822300dc1c3886f07b20f7c1f3811119e2273e25984b9096e21a415186210c35245642188128c3719143fb86170c362292310c4b9070e12dc151886703c60b040f8c5ff10e9044643387710c4207c40f1811083e321bc0f8814b12290446088876c83930e1c47487770546072443a47118c8a2862310c8a107ce0f6401b82c10e221dc41c384370c4223a443783df022221d43b6886b0bfe1824151878d011216dc169831b04622e82450c9cf03e10b0643982c711420b02388c387086e18844748339123e1c2c388865306362e8443783870c4223a43b883e307d22a7448984bb10da046c0878d00953b10dc1c3862111d2247c0f1871106361c2c329877103e2052c01d83af04220ac46638d190ed9244e43b8787821e342a310c6210ee3313c43a4621806e10dc43783d907c60f7c1f483e710d615a40a5897d10ce1884087811110ea1db43b88913075e078c01d8787096a1a8c2db831b1742093c329823100c228641588869041622923c3c87306320b1a307c1530282183c4374621931204b451486af0ffe292443b87870c4222940e08868949321bc40c89bc94530e1c4378a4f091221b2306c31b0e1916a62d488748913050413e864b00eb1c2c50c833910d2014604382d2806f21bc6918867006e014403a81f1871221aa03bc04301c901d6437805d8296282c514897c80a300dc0288873086e))) (q (q (ReplayFast.packedGroup 6 0x21bc69c841710d600ec5d083211af6098425f8b0505f229dc324871310ee35dc28d87c110d2021c00485b704b2060425c8c6703072a4443a418192ee12f42f18d78817b02f4457400990d209641e78a950bae176c25a813700c222bc00481b7079209541e5845b030629e4313818084c335ec433803b072a29dc25f886b07020964437839704c209b41328d7304ca098428d870d0ca2193c6338d7f0a362f526bfc869010e35f452a4d73815212cc0728d7310d135f625e83729af721dc43787ef0c9234a443a4d79949a065409988af90d20ce4395897b115a22bc10582ce9aef1ec43b8870c9aeb295c3864d73915a02f605e81369adf1cac32487129057141c4ab463f8e3618fc38a482590562094442423d892a08f26b6c6090f9220b43b54d6b8ea220fc2fd447b8b6211ea283c88112a1140e28385030d9d354e3488aac9a930c441284d3990ee21e43a8886f150f21ac50fc879103e2a1a326c64d143d2d76435882d16b9262643785130ad2172a4b7cc6318b22624634896e9a6b0a4c188847892df32044b74d298e7a27425eec8fd17b928365428a0c96db20b45b6447388e62f324e2c64d138928364b68a0c88c311b423049c58bfe1d244e24ae7935e297c5734929911e24a2685caaf056131ae61e82b1184b30041748c02953b1a7454e4a0d928e283444e4bdd889a114427d4ae798da315c514cc7f18d228a4494437d9802300c61e837d08fd155608d8b5889cf155427349198bfe252a2c2c5550ab60b2a27dc87715e21e2c48c861509d20b2a24ecaeb15e90eae1d5858509f631aa003c007093a0b2a21cc43912a12b0660082e718052ab633f88eb0d052a8634882ca9473250c5ec496f911e25c44b78b9d173630920ecc89503b1262643b8c6318d22a8212ac25104aa0cfc4c44949878232a2026c4710099227e4a4889e935725244d54951958225424eccac115cd10e64ec8aad08710f364ec8aad079917265608aad13b228e42e4496d93b225b2211c9d9155a108a51ac9d9155a28d219dcaad13b20cea50fc73708d619e20cfc19f130102ce2d78bdc806700cc05944bf86222e8224dcaad1582276424d8951169a12fa494c94912e2287a056cc670159206640c8a4c8ed333d43b689290ed12c663e585130f7104761da87cb02392c1e6338b1895cb0ed43dc48cb9196093a262c8690e66131255cc5e50aba2c1a457c09d00be18ea199c333087d1e0643487ef07760ef4399846f0c9217a423e45058926344223ec47d0a0902d65568ab901691dee57288ae89ff1e043bd897e841b13fc10645cd90de17346858d28815f02bc4344d298bd221a2691c03900b13446322864b0545342e52685cc89ef0c6427b4b65829a2d92680c88119cf1f543f54cc792ae1e4a65dc46d0cfd22a616a88a905ad32d657581a315d918960d38abf15da2b243124ca390ce01c46a44c9b854629a43fb4c8b92662eaa633c5650ace0a8a362c8730d8a248c3644c5d85021a020e1c877138e07fc0e1491b8a42133a366c78912361b3213cc14d02960a6a07bc0f704f20d0a60bc07d182d284e17486f11425314e02f8b1e989f0b8403e88c8920321bc4804c4997662d145da4b338cca2cca60dcbb30fc62ed260ccb1d10dd0be6054831b05f216da60bc2ef1191234e16688d3059d3046278878e980b11c4134867897fb0afc04c82c68ccb28e433247eb94721faa3baca390ee9126e51c849a887328e421c44bf947212fa517c877108228ba5e7c867026e2ff25ccc873103e252a162c8730562238c0f082c49427284c158467d877619f2059c0b3008a260a5cbc2c7058607846244b6187fe10040b645058e661412275c4eb0e712d5e4378515132924563578914958f0b5c04982cc90bf21e4351885e933b0c6c18883190e1a26722dfc5bf10d5249e23785e909511e165d98697176902fe44580be8d7f192c23686788d7b1afc35e876a8f0721dc3c189270f092aa623486970cf52a8663d8c7d0f32314c4b04a9d903634da2b7c86b090a15bc2c34a7786361c6c5d04a59887a050425c827c91f315a458c40bf94b223e205ec0bd017e0942535c4950985292643b812d191528f604d8194891b21dc0918d28890312342404a23952a25da320c5d70bc225da2b6c56d0ade0a8a02ec32100b9132e32484f4899321e43a38a228627132426582ca86170c1c189830b110507ce0f9898c88c7190423144b190ce0c6401d866a801b298400644ad895a12c4151416d82da05a44414a3b9542153c554498b90e61c7c4c548478be21cc4423845e946f21042b1881d098d17be23785ee9463301c604889917de255a517c87709e21f843c146ab8d562a4a2f7c5ef0a8528a663d888e94471a8c40d8810935b17941b9495590ea20743b5490f90d620745d2481190f225ac4878810874f0e9c65a488d92aa21aa20cc419111921ee20c89ac8ccb199443d488d945e2232443ca2f18b921f643e8ac7110d259e43e8b98926721f45cb488998362222489ca5710dd202e63388768877112c21d41c582a6050432881c48a8b00842a246c38d4617ea359c31b126518760b0861c8c0f1a74489441f8d8621da100c41f040118063a08600815b02b443744038d66259a11ec567090a08f21a3c87910361cfc4054151845e0542023c60710e90036006804684671c9420141fb8466) (ReplayFast.packedGroup 6 0x5ec67342e785de0b9c53143e587222c221a0cc5112c1064e4368415010e29c44d988ad0682048c0d088c907ca064a590c28705b60b4a275c4b714ae1d5c2754b118e7e12ea57fc72b15fd2a8604180e8945f21dc425861f0f050ad643382b5057a0ffc4d980c8944b2fec6054969943a25a24ecca57144923be25b8a2488931c6c59f88ef089127166228874839b05c40e649ad8a422714250462595ae21b45178625162124264848a9690fb31d405f8c769087210c263475590e60c645cb41c38026003c0e1400d8026005400646ab82a6000435540318eaa159401847758eea21f24cfc99f10f9239e5ce8b2091b32e0c4ec406b90d6236403588e718aa21ca23dc47b10d923e64d6886e8adb15b45a846038c0621ca132c26510dd211e25988f88877113c21d47eb8fda211a3c3cd1b10cd151600f8544831315ac0c445618d4a15820c0c743030100ae052802a8ed31da443a434986921e1a089ccf50225095612a889281df2e143f5407790d203bc03b4101942e28545508100909b2a542e54033845600ca366cb6d10d5063e43b86cd0f1621340c74bcd828a050c150442388461faa30ec61d094100ce0a28032977f19243db4bbd8bc615742ea4b1b8e562c6a326c61f0c992e6e27687388797318c43b887518a21e641e54947936e16144a34b878e561afa5c2cabf08452d0639e8874967b193c30e4a4390d2290c01280d10562020c01f82a0912f2cf4471415f82be225c0ae4b2b977e2e1a58acaa512ed2c3e456889a961321d443787ef15eb146c6224979896e278a1a0c34112f112260ff84888c4b251c222862502e903e650b80f9142918de50b8a150c6e040248ec33512391946328864f1505180e30186f1167d19560ad8d190ca92ade38b87290e25298e53182b0935b157425689ac80c703bc0b58062955701bc03a4aa1888a0c4a549ca3910d12a1e30a8d5294ab2bac57681a31a1528ee0dc80e09473021c0dc8a54889b0014226845119bd28be56b8af5162228bc0bd463980ca2172132c5e50c7105a60b482648fab221c636469397661a4c5da42778d2209dc3f5858518561f5232aca950ca9157e2c283cc8303157c0c04a3197662ed43c28aa0945f308c4a348d3925e234a468cb8711a2307a50fc02f10cd284e054837289d30cb427449f19802300c4d0c2e712f30bb4441496f98ea2c5463b467b85de19ea377c6ef0dea170a4a8c03b1a9118ee030863a923b0a5c2744909926a2a622b0c4850ac118de22083128c1b3524306825080b7016c15842ff86720bfc38945618ac2325a284cc01180631ac17682e714c513a604182cc879318dc1e444d989d21e5c26c85af0a11080e4978202915f30046018c3d0cf51e6e4bc8b9a8f0334044a847458faa1fac365c8811836254233dc6f7142519b6497867a8ccb2fd4614463f91da204a313c6091681161654b8a9902ea0fac2c245f597ea216a2decb090cc9151e4a38acb15bd13f616b8ac7165512a63248c1889132b1c13943cb935e297c5ef89aa87931cf43ef8ca081cf0024433839510de039c1e5887481cf12fc5d0880506360c8432484890e26163c38682f305f212dc25c84fd082621d439887290792146c1dc83b7072e1fbc4a787c10f861f1c073886b105a2a5448485d71416170c67a845b13662f4c365800b131d039e07384bd0bc2178c2e1886d08b6021c25440e790d620b439883c9077a146c3f789770aba319c4368a930bfe021c49786710d9e039c16744fd90f21cec54344a9936625ea073c4a901ce151a1e5c867079621bc1c88649072a13f469a87ef13a21d243a58a5714ee1c3227ec8670c9221bc1ca887910d6287c48e875d14ae26745d044ef94ae132a271c31b1add134634b8bcc891312fc53b8d6e88ab325416543cb801221bc1e4c8690a3612cc3c04381852a1222133c6910c2509565f28bf5146228e4603400990ce0e541c887ef10ee34e4437864900121c6c60e886b04aa02f44348c1d0526029c1968c8310ea1cf45b789df094109566bb870d096e12845b78874817b12cc399863e801319244378d3910ee219c1ca8391001221b405e88691a6a29dc6bb870d10d6095443a4265835e056a130c5d70bb612d4442845b02d909562ae84b71522128452b818189de2a020a8c07d113502f64378867072a12fc582400990ce0e041ca8259001219244378d39072e105c0a88a1910d2021c0dc8d7b174229dc01d82f305f21c4c05e889a82a30e5425f40b5808a02940a8403189a2138c48d400990de21dc28d8009155621d2004c86f0e46265c2fa80b5170a2a145468a3b156e2b3c45f851b18c621dc433839507221fbc5c5800910da2b542f184f117c21154571854b13e21dd44d0886b12e612fc53b8805182635dc5ec85b7096600c44348a01173e281c2de86491ade2b2c3898bef0c5a19b43388b0f176a28bc3c48745134e32c427e893312822afc23f8bab136e26a45e0879b170619945f38b9317f22e9c6058bbd126e2e1c20c8be317ea301c41e888718da2d4c4b7879312ae254444087eb16021f52018c39510ce0e041338258805700c4015400990ce0e041ca825910de146c69c8877072e1fbc20b886b097e2e8453b803b064235dc6bd82610c922c1417c82f30e261f044348087001206042b58977097a02f44bd41818fde0e5c1ca838110ce)) (q (ReplayFast.packedGroup 6 0x1e7436243a190ce00ec43a881b075e0f441d041ed90de10dc35183d1186610dc351801510ea206c0ee81e303da1b3c4a581cf0e9e135c35e876d0b1e206c43785690d461d3c40986d509ae10f424283d107ce0f7c47088a505de02fc2e089cc8b1f21a43d4858e8ddb22b458a46c58dda1b1236bc86f0ad225f431084b50cbe2f743ab87c5090a022436282ef0dae0b42310c86f0ad225f41c48a95026d0e86437856910ea1d1c3b483a10eda16a4310815909ae1eac54a8a570b952f764378373109a12f42f1865b10da21a403f866b012e06524e6c363025a2e5a00ac87510de10dc1f386a310ce005c00a885114ee16dc43588e1139a2f5665b88769783170443a4bbb89da2e5a5d5c137152a25f2106cba5041a0b2a51fca3f10f12abe54a84b094832abc2a24315882e290207dc86700e20c5407d80c29753219c18c8094813b1f843de408d81320234169408f813a023c1694b9d825a13c44ac4b85803e006403e88e305a5285643b87e91429189e31388749687219c01d809516fd0cee3918997151a30ec565833b168621aa3e9c4a10fa52e0e43c86a312d52dce26b8bf082a321a4076815088472b5c2114a3b90d2020451d496d90d22804503896c93ab18644ea4b5d90f223a44b54a5d868a297259ac55d15692c8e436811f12e905f643c857502f91986141866096130b4c19c86788fb721ac40e898e8d171a2c3ed867e960716dc3898aff8c8a295a55ccc59113d200e38e8802953b24bc1af4341911e0d0463e4a6b96ca0ebc1d24a3f882a0fd2502c51111b927a643c881b153625aa3bbc71b0eee163a208c55d10da10c4208837e930702944c149e789662ae24efc6a317052766188829b14f906fe0df843e808f011c1654969940a0a82493c48516b9243643c856910bd23f64f18d288667106c199476b903e2032223c215088d0dde3e587470ed50dc61bb83711105111e10484468ccb20f43328c068337066c65448f38ad22a72477cd1109e9168e25c84b714ae03744f187f68b43177c4bb434381e60d0a102c5a10b46243443641eb83ca07ac102440f881e220a3b1c877082632322e7c9ed0f1d11d62e784750ec5237e2ec8c670b950ea61d783a8838721dc20981c291bb15a42ec878a901b2034496896a911b21a40768a20909321a405388690372021c19680248f17172c47989768e6f0ed45a087be8e5b1e2c47e87888e2b12840c082a28e0f21dc39e844c8da7128462246d1960621b2360c22312d11a1e5e088d88c07339c4b9886a8be31c241b945af8ca230e22bbc5e310d212cc2378b350a0a0a32281c5e3144513961148d34899f32543434443888611fa001c0030cf1130e39688490be2117a23ec2ad114911265f9876287cb01f407443bf8eb612ea1c9c00910e90dfe2b5856913210b9e14982e68617124c26142eb8c3e1cdc17543018bd214543ab84ad14d50b5e49786d305ad0b9e196805081cf0ba417340099612039c1de800885c7301c44442b586720142073cb0901ce0022146c8690bd21ccc23e423d92ce2eaa11dcc091111039e171886701ce1c6c58483e511ba18d4435823d10de2e141468715061e0a4c196847900a208ec1568c60851b1c6c31a886f052620b420a83b9076e18242248bb917522944146844b08821c5414980a7065a021c028809f05da19ec4568ceb019206bc17a830a851b0eec31a83bf0d0e140c343873310d20ce431a8051147e180c49782cb08d219fa11ec86b105a039c58483bb0c6a1c6c30483bf0e5621bc4f389e9047a039c58483bb07ca219c171886f077e1cac31a86090e3621ac41689e713d20dfc57f83b9076e23740538301051a2ddc15a430185c6219c58480e707760f944378aff014e1cac435882d0c6a237430483bf08922ea44f4837f06021b4c149838116e6272c238814d13b908f6434823d08de249c5b986170ead0c06180823b0a3d0dfe31a8609080623bc3ab89d90aee1d3c26f84ce85c72c24004886f01ce1c6c31a871516120efc073860910d620b4436886f0bc615741dd84e508262e14149863507720edc433871b07ca029c19685af061e2824641839306fe2c8c36886c105c6294c383886d10d615744168c95152a2f3c01d4707911a00ec3408707036a2f3a2d7c0e710d6277c58483bf10da21bc2ae86350b5d1c5643484b30e661c52368c82d0c121b4452882b501920b2416f89b28a070eec33e868108d2140c16545af8f92146c527894f0f81139631a871b0e562e7443684e50b5e237a5c2c0e7161218d41df8b8510dd2e764f489e6972f1d5c5f64b858f92146c61f87c1097212dc4a743cb90f60f2a5c1c81b1621014620b805081cf039c5844b798aba02cc2c64b6d931e33d42e845438eae150c151469788d21a5c48b4aa18e5629645328a9b16f20a8a42ac18510a928be0c388548a8711b42f18542942f21a40518aa091cf04dc15844d3897212dc52b8b0b0bfe228a25fc229097d133e26984ce8ce7239c3394a1590ee13c451749399a32161a226c87717ba1132478c86f09d632aa1e5c889079509de5c58c3716562ecc5da82771101141643485050ec5189640d8914893b189424e48df927223c45dd462d8c5a16f2189ca17062628521f9c8df07e52d463a48b7881eb03d455242b588020ad259fc12d0e7129c6059898e94c730dc59587851102) (ReplayFast.packedGroup 6 0x21bc00a806103c6240c2f488690bc612f404286af0e562c0c12c8a510636219c2b480b906da03a21eacaa50b9609321d3c5350946284449586bc870b048c4ac40bb807621b405d824713262d94150898301a621d459f895886db00ec1d7806110de15a400a83df07d210ac21888e110ea0cfc0f6825c867f21b409181fd11622d9409b425d915a0db41048211071a0da212cc31b10ce00ec530856910ba2134126ca570dfe08562018874810b21b443384370e561abc437856907be0fa41c38037160603b403d831b032a256404b81030192174454f404390de15a419f804310e60214433886f0ad200541f383df07d20cd400681cb001e00d40ec82d903fe03a643b81ed10e903064568015006e0ac45308b1e80870214021886f0d5e35aa021c86f0ad20cfc03088e110ee0eec3188215164a07fc40f80850d5e219c0f1886f0ad20f9c1ef83e9085610c419a836d008601f416c86eb01320b8443786cf063600ec28d80c901522f72021c335002a21bc21b80370562072c0218325142e0744388408590ce00541f383df070a0cd412c845d07be0f9c030886707aa02141c2881f0d460fa44378d271aba082446280c1097202a425b83bf10da13b4110871b0d46078c4b2824d04ba0cd400a83e707d210ac2188bcb01d20f640db80f3006e072c03a8a5101761b2417683a689db21bc1ea86a3103e0fa41ef806103c6219c04283e7070a11746938d5d0412231406084b9096e0efc43680150d9e2e641778a51006e264c0e5425990ee07fc48e8ac704b1030643785690a360cd41b98cab0181117643785691a55039e17680e6810b0f54030886f0ad20f9c1ef82a908ba0f54437843707ce0f7c03082a9118a02243c682b30d46219c2b480151aba21c443480850966211c5ab8b650eee0ebc01d88c500fe2eac02c445d90ee183c19f43d590ce00541f383df07d221cc1c28335001a2e1412c438590de15a419fc8691a55096601b81ca84732b0c3aa41cb847225a20e3c8e9146d03060ea84bd179606540218029056101e603c8b4e8107065c0d1886c80e7207454d8812806b01f4041803480c310dc060865310de072c43986a3143221a41ce838d070a219c2b4801507ce0f7c1f4842b0862238401d8061070e00dc43a807d00e60c6c1ea84bd0bc6240c0ca825917b901ce21b88730d4621bc2db833f17a90186433803b0ca621bc43986a3143221a440f885114c2018418d82f3116e01d40418a51017625ec169898b00e6071c17682c901cd0186433803b10e6207c351886f00ea2944036807310ea270450d8061057e0ac410c820b042e0da447988a487cb305443443d990d203b41f243d590de2a8443386a3143221a407689bd0702033c0da8339011a030a1c0c86701da1a8c05484b714ae032454d85ff0132186a164c17313410afe4378621027e04c465b836683fb15a42ec8b5e83970304329843710ce0f9c1ec83e910de0c640e5807105c20b220e5c03710a201bc15f86a31432003443440c190ce03040fe8804818321d40e5886f086e21cc351886714ee16dc2598869096e02a425c881f0ad200541f383df07d2238465b8877067e0a840418075169e29445dc894b174217fc05d80c114ae0e8427584d70d9a04b426f886d0b12263c2ec8197151e068c1c980ff05610cfe437843710e61a8c2db84b310d212dc1f38387006e344452b88b705fe305c56e425990de12e425b8a9b096621a435183e707be0e1c01b8a57005217fc30d41cb90de10dc43986a310ce29dc2db84b310d212dc05484b9103e00ec1d7856907be0fa4215843111c205340fe825917420cfc0e5843710ce053443986a314ee16dc05489dd07ce191417f88750c8a21bc2598869096e02a425c886710e629dc40f86a3007615a454d8cb70bfe204c3fb887717320804528808701a621b44c3851b0a05072e52b875710ea0e8427584d7196e04b44368197070215a45288073131e0f540e581a911050e061c08867152a17644c38393026e03fc4564381949a25da0fec86f1a0d07661f4800d05c200d20eac86f19560dcc43684bd149a021c099819480e714ac43a400d81060032029ca61143a2aac1504035806e0a8200ac54503b221dc1c081d911c210c421583df07b20f9c00a886b0a8a21cc0ea8385071a0e740fe835f025a0da4029886f07a2238c0398867006a12d448084b9096e0e8443a41fd8582219a0ecc22711c210dc1f483df07ce0054435854503b221bc2b483d1131a24bc0fe845d0d6e07443f48869191204b42768a4d1a8d14ae2b484b50b0e2d7c68c44af8e6612bc0e8445d90ce263443781fd125e15a443988050c6a163c2db891f189a1c843988875103a1cfc409883312fa1fa42eb89d711da1a243c4868b0f9e14ac22e41d9802e00440ec41ed903a07b235ec8171025160e2b482a30eb6037c2c18bba8b1f0f445e08a568a8b005443981dc833b15140ce81a511050e862b482a31536135c5cb41ed8d5e34da0e8c86f0eae265200ac01510d502fe0968548802b00540f181dd10ea076c0e881cf07a20f9c1ef83e911c207b438f871b0e3a1c5c1d08867007621bc2b483af017e12e405484b314ae12dc54d886909ae170428a8a81139a04b44458a4d0dd902fe437856910361b5c4be838f0a3a2dc454a85d7132a2f742f5886913da19ac1b48a51017e))))) (q (q (q (ReplayFast.packedGroup 6 0xf9c1ef842b0862178c27589770c36175c4d08459106d02c6436833f0246036c1b3836f0325002e4c28aa5035e162c00588670e3600ec18d898510de0e7428e821112ca140c58a84bd01a206440ec400b801621d409e82c90a55002e4378867096621a42b486bb103e0c6c0548aa50b16127c27c858700761bfc37c81e3001612f44df8d1901ce229452982090d020ac410d8d4c80171aec40f886f0ad2219c2598869063602a455285870b16002c01d8985035e1bec25b84b901620344194847102f22bec28186550eae039c109887482f321b45db8821032a04b40d485bb1106116446087ed0bd623fc0bc8d1884b31b24528848700ea03240ea8b6501da21d4117807312ca260c3f180d901a60804340424b8fc61a02123ca5318b9084e54d861a83b3015415841d590de12cc4348867015200541f383e900ea032415080ed006d03a643780c1096621a425b80a900f2020c03081e3002a0f9c1f480e90d46207c0e08b990d9e294403a81d9002a0f9c06080a907d221bc259886901d21a8c03081e303822e64528807516ca207c3678867096e12e403c83df085610c4470802f03aa0bb41098875196e2a6c12389b3076e0dbc1b38369025a24bc19e83a0848f219c4c380c9035e26841db817306de0f5c125421385de084c15881eb805a08ba0eac86f0182219c017800f002a020c1f380a907d212cc43480e90d4601840f181c11732294403a8b65103e1b3c03c804307be2294104813d115a20c454a81d5097a290c32482fe83ab0f9c43784b310d20f7c52986a3096e15a44bb85150eae344430d82ff0ffa0b4c0288c17011221b41588a0f0b4a0f84297852d0afe07545bc41d985420e1c01b8d1105fe305a0eac21b0cfd04f643784b310d2219c25b84b90ad221d454d861b074213ac0968197149a04e409e89bf02bd0706351886f018212cc4348867096e02a425c8079010601840f18569002a0f9c1ef83e9001a0aec15982a9019203b401b887505422a6c017803f0c3621743ab8a2281d321bc06084b310d2219c25b8079010600541f383e910e60034074801507d221bc0608867096621a40418873001a2d9403c83e707be28240548569005e00fc4df80d7152a2e32074c035054207641c388c919e2344417f40d790ce04dc074403f90d2282443384bd0bc629344368123115a034401f82b11945030603c886f0ad200541ef83e9086e0704434886703aa070443481eb0636219c437856912fa0704434801507be0fa438d803b01ae207c35181c110d2030403081e310de15a44be8a9510ce00ec3358a510d920e24041801507ce0f7c1f4842b0862188425a80e7114a08245e78a61006e146c5ee41eb90e603020eac5b70d461ad435b88730eae00341b98875149a206409682a106460e820e0c43710de15a45ab81c111d22c1203cc083008601840f1886f0ad200541f383df07d210dc215843110ee091c43986a3103e219c12c85b706361c6c1d7803b0fd225f40ea886f086e091c43986a3160a01e443441d583aa21bc2b4897d152a078c433803b075e21cc40f86a30cd6294436480d710de15a44be88670076188425a80e7114a08240f5820283ab21a42f4873308de28643888b710ca6188425a82530dae139c140866c81af2d941ce851d014608440ea88ad154901e6218842b10de0fa41ef83e7002a01840418877048e0ebc433803b028e02d443a81e310ce21cc40f86a313be21b44ba8b23024a2984150899300f22944364852b105e039c06b425990de091c4398877049b32dc43a424790ee0856030845d10d2078c43788750b820304088c4b9096e037a060c867007601840f083af002a0fa40068b6510de15a44be8621152a2abc03880c081d322b44dd40df8eb60a8c47485f681af082445240cb8636032205dc86702ce20bc456808580e20322041c4370e561abc4378569017610dc357872b10de020c58180cb0ad202144df806101ae10dc357872b10de020c581831b10ce00ec2b48085137e00541ef83e9015222ac53081b50222030c01b81c914a2025c0818a67032d035e18d886700760ebc2b480d703c6093206bc1b504622dc41088bce817721a44ca871108de0c02041c0cb010a10dc433886f14b21abc03081e30ad200541f383df07d210ac21888e102aa00045ab851510d20dcc5098977152a160c041831b118621cc5cc8bd310ea2a6c35781e30636230c5cc8a5110e6091c1c3803b0c0e01d405d8b650542035c4c1408390ee15a428a8a1300020554433803b075e2c54335887504ba29441d084d709d61f6c09680828197021421b886f14b21cac357806103c615a44988635123e1c8438c8a65019614544bb85d710ea01cc54d84d712561f3c4aa40cb8c6a078c0654085886e010c437872b0d5e01840f18085126218d448f87210e32032c31a85eb0bc2240c3578569074e1ce443a40cb94ae0852042c437097a21bc48185e30bd221a4042886714b21abc0308569002a0f9c1ef83e901d2055406580bb01be294405c836d10ee20fc30f87e90eb628b206fc86700760ebc530886d132621741448b650542214426e80df130621dc06983848197219c01d886f0bd221a453086af09c621bc2b48aa5019629445c4887481d310dc433801510de17a443484bd1206178c0428a610e561abc03081e30ad22c0c18d83d5086e) (q (ReplayFast.packedGroup 6 0x21a4256830b05451d065808b0c8e7327f458085bc858321cc16d82c08e6f278c519828c88f30a2423c44f7845e13da27cc8730d9e1c7c27c472d896e12e457f85ba8893207420e88770e7e11220a1cb43028605143fa40439a4a010c06441c390ee0f140e146118ca224122fcc6110bf2326a390cae315f11bae3e486ea8e3b16bc43a45df8fae20da013c02700520b4a2eac5df0ba91c6e1a9833c8e3307745d0459b9082166a38bc8ed110a205440946ff865203da37dc7e11821141657885f6892b1f7c32487be8893108420b897e886b33d445a430190d2179428242eb90d21cbc2f482eb089211bc3258645092a0c0421a82a28dd700ec1da86ea807300e40b5815a85db0bb443c45a98ed216a43b983b511691be61da83af0f79115e22b86828b570b2c05984910b551bb63f088fc8dd7232c36646d790f2105446a46d590d615a44a9438386a20e0c572426d89421aea12bc26d04ad1b361da8b908d8b1f643e187bc8d7b192458e41818a42060235dc7df177d0a3628d87e10f6d03f6237828c818703f403880c28d531924545458b868a162a074c86b0bb203a234ec089010e1a4643485e909661122266cd110e5619e2252c4a509991a2e3b3887483b321cc03881d8899b13344a942398472056a288cc0f10ed070635a86b710de14440e0467d87c2339a273cba7186e139c5da43e1978e0f82336ca0510dd19563298229143119360f083611435095e0f082568c8331b410043478d460d1a17bc2f706362c0a31fc021010918ee05380a90e1518c643b83bb068a18c2312c14d045e31ca0d1c1a30b19185e43c873f16cd0f864b9817b10da0f8465a82b0813b1d4404e45f78e5a21da2ddc2a30c2e326a2c7c94f13a103b643380ed19450b460fb82dd05a115162a288788b170ebc1108c8e8b1312e425b8a9b09d61ad45b34587850e25aa2c1c8790d5227a22bfc8790d3a27a22a2ca9b124914be18780848a5b0ebc428845c8a570d5414d450f8ca618d4281c3af0076084227cc6c914a22172276c3b516821f0209ecbe317f62ca406389af027a26aa176c83f05da242c40444e7986e298c3488bb289a720f44a18c068947191c5a843f390f20fcc1fb449f8e161c4c054831b01090b660ff833505b1030628d80c081c721a420b80870372027c071808f056102be008800f08e211bc0578c72886b11bc3f48858881f06e40258164810b219c456808505610cae21a832b087d1026204840e88bb051c63c44039316078c128431388a2113c503831310d10f7e2f28b3487ab087c4ec43cb8a0621ba1d4c69909a50e9e43b886d0246065c04888c680db28d4036438f8fa621ba1c2c5750c490c06180886887031abc42141fd828207f20bccc9f02f10dbe52e887686db1d044ea433f91ba21ba19ec22107510cee1d7873685ff28bc43c423790aa21e2024c23700910bbe3c5886e85db273c43c401d803a00640ba42c98046007c0ba42c7807622d205ec0dd01790b0e3ef8b6e82ef06e40bb8aee857f205c31f42b38c8221ba144c2291a0909666288258850321bc28988de84bb237c437425997de270c44983ca8497203443c421b875e00ec18c8059044204dc40281dd16c908562ec80a9120101060208cda842717ac287420190ea314462b8200841315a440e897e81af219c01d80d6840321dc6318799145107ee0ee81fa83fb1f7c32641f3875e0412049c029012606620f5c8ad034226ca0edc7df0ee22efa0ecc2e1058507565fe863b058d0706437856915e6237a0d4c81b1705064e435856910d6136c2ec890e82f32944523413d98fe31b452f89371286302a074c92710d5036e00b8011112a105c16640d99876153c62040d3876e0ee44d940c18e7a027205cc92f0c3e0b42058c8790ac621044bf409990ee1fa43c1408383b607ca03cc961127d01ce2ff8a5680db0cec2de406186721cac169404394a2161a01fcc09107900de2b487cc8017002c4354035875e006400d8d22802b21bc695400b875e21bc06084b310d2219c0548079010601840f1801507ce0f7c1f480e906361bec0058873001a28245b28035002a0fa443780c110ce12cc4348083001621cc0068b6500f20f9c1ef8a0901d21bec054806103c615a4215843111c203b407888ad006e04f415082db007e0edc0b9836f137e057c097821506cd00d606482a700e204f401b82b1054207aa005c0c101d21bfc37c86fb063621bc259886910ce12dc05484b900f2010c03081e30ad200541f383e9103e070401d825910de030443380e90e3600ec37f86f90df60c6c2598869096e02a425c80790106010c03081e30ad20f9c1ef83e911c21aec005814d045e08444b28983005a11c401a80ed10ea22b406c80d300e604f410086f7049500d6433803b103e21bc2b480c9154a162c27c849f006a007c04c8246806b0ac43f188750cfa0afc295400b81d20c6c43780c1096621a443384b9002a0f9c1ef81d5001601b41508387070221d2005c083018203a418d81d5002a21bc2598869006a1aec433803b103e1bec0548079008601840f1856907ce0f7c1f4842b086200dc150800b01d21aec43780c110ce1c6c01d871d0e2e1bec18d84b310d201e4041806103c600541ef83e9085610c447080f1017221d465b81fd04ba04dc1c7851d016221bc2b484b9096e01cc54d84b310d2) (ReplayFast.packedGroup 6 0xefc3c7876510e904c604c88690452002c69a886681331fa40b0815c80af219c16981310fd2015c19c86450e56060c19d86b501320db443a409990de00dc00586190002054c439828702c2037c0f183d109ee21d404c886d10d6105c02889c912020ff41558aae80af21bc169815300021394322805685a71fa40b082d282631fa40b0813105a721a40aec46f045504c61aa83d102622984433413190ea00040a9800b06aa2a44439830d0c8a0fb44378057067200040a9800b11d205845488873061a1c443f180df0c8a04c416988668263054c00088e9061621aa04cc87710820262097c131025e05723e6c5f91856201c48447ad8e4a1f3a3d3c9d310f11c863f48cba8b4b0ebc3e6440d8d0e343c36642d9810e0b62197ccbf0e42343a03bc869065e01da0d2c07f081a06940ca45378f5e1eb43d3893c840b169429b82048dcf20444b5856b176d16f62b58d7c89572afc2de886a81eb21ac2ae8c9501ea12aa2decb330b7a1b9a3e9c4b512711d161f08744886b2a5421a42c790d6294403788fb10e60b1c416898e8f9300dc480475b93ea30ea3a9c81711da25fa330c9f518550c3614483d10cc20c321fdc2ad07f51ce620981ff12391cde6a18a2a8a3321bc28c8ca683b30764417443f866e10fa391c437019d067e43681b7033d15d643780370aea0dca06ac4f301a915162b4800b0a89015e01b805681fb21a425980fc8c7301a431c46039332180a323cd411a8622fc51586468087010c43547178e7e1c5a390cbc319591b365e188d88d3f259c4d1468b92ce2eb2319c933134516f657b85bc8c5f18bc56745f9913a26da2cfc8a90b3d17be2fc82a28b13162443c451f8a3e21e2115c0010bdd02be11580ae8b7734442dd40ad815a21ba1adc35306b5108e3a984228133026443b4283843e1f4a106c283041917ce3e486cc835306a443c4209841221e22c1c1610b050b0e39e82c2868f0d1c43c417d82fa21e223cc47910dd120634f8480867f0cfc43744ab892212aa1fbc3f710f107f621e81fc86db18cc1b645bf889616fa07ec0fd10d1166e4f780d90e46166c620868c8b371c8c4cb8aa3160217cc2ae85098a36099206ccb010e46265c55188691402111c50380d90a1217cc4cf855d161a166c44e8a4b14e517ce28485f289cb10dc2724657865a28e2301c8bf0c0517ce4cf85f31619191e586899e8c072acc4cf45f3959e28aa2cdcacf15961dea22ec34508b914964368ad512e61c82284cabb159e22fa0bec75102f9111e4348a01140e14921adc87906a22a2443b859b10e905ce4f187c082e314240b8817313e10d666ae835b06b20b321b0c361088e093a177ca9505dd0ec61e683b08a872e7c294cba70fd911e62ec89888847191c4514421896e295c4f188a28763180c211431790d2012c51d430f91821c9c38941118fd2150a01bc86b022221d425b84b90eb617046788036841b0c3c23c411190ce14a452b820d07621cdc25980a915fe044416987ff10410b4e0f183d1107e21044368869010e10840c18873050e2b8418c82d30fd20cec27b803b16ca0d4c1508a1b00be155447142f382660092106c52914ae044410681f1850e07c4439420d896621a41968529066a04443ff8aff05e60ce45818a57066e0ca41d88737108221b439c86190016210440087f9125a10841aa83fd0fd21a0422b8657067620342f981e310da021c20083ff041a06dc441827f0076093a106c86b12b22e7418b81030f121744345820c8e731ce467f880c8e7312cc434852914ae0f4439b880905410ec6294884110da1cdc52b83d1139224b43ff811115fe206c1d887389037078c40d882186da21d240dc4f7101b21cc0c1480994ae02a419c833515fe18643f4867908e2189239bc529096e12e439b407980f21e6a294c8750a422e6c43542c7952a33d429482c6867f144c19f460983c6182425f47fd97de224a3fac1e1075e239a3dfc7bf10f11ba64358d1919e517562ae85d70ba9115e22b86788957121c2d886e909551fbe43c873b10bd123e436855d0bca123a2adca97153200742ad8c268fdb234461b47e38c6a1ad41b6405f80aa017c072408f90d201f4047889a813313c404c4013802e003c009887906a6229a074c74910d6253c63380e88fb70fdc005834507f91f5e61b8b2b169a22023e9c31114f90ece19081b307651f3e40e83f28f9b08a421b83a48d13174c34481048ec725343b144d590de070426a8cf08f6333fc1a9475f884220fc46a475d8ebe1d743d88d748b7f00142df47c58fde0ef461c47bf868a1b5a320cc63135e1902146c65305191ef643987bd072510fe0de843e8f7b078c4a547a980760ebc18882290421167e16a88a5011210842cf45058a0a21da3cec2891a690fde1fb88e107e909b60a9814104d9147e4e4851e8f170edc1dc888287f31c9440e83f88f0728344db477390da01fc01381948e73146c3f087c081b7036c4e445958c3e1fa435f430b8e7e00da180c2f30191000e43484b30e660c0450c8003061512662ca8d3085bb0a1c16e84988b2b29cc6968a010b2a310439c87731a651dde55f8cee8ee734b4500859518821ce4697451588de1fa428a87570bdf1ccc30c8d110cf107e63f485ee81b70cd404381f901b51da60ee88048ecf104c1498c20895b22b41ba81f71165127624e85bc8617))) (q (q (ReplayFast.packedGroup 6 0x2d6c1f2418f83c61cf4259803b105a1a943c6848b09822bc40da85a8827b158438a40e394da1872006c46f10d21924433831900a611c401d800d10ce00ec23788690c92014c23884a303621cf447987df0c3e04f43ef873d0e56192443386990c760c64416884b01ea038c27d413d90da06e409e834d075a1b4c1d485670f1a12040c741b188de21a40d8872b0c92219c02986990c7603b4251803b063211c443b80e310da333c0dc84150256022432685410f1a1b4a006c00d0e7a1f7c548833b03b20a1c5db841313be34841f9835708f90766080886d13b6195c549814f825a0ce406781df14ae319c26b891a820320b42ae89fb0e0e02cc1658487061900364348867001a192402988770826279435e8413176e0a1c416893b068a1f6c29682ad057a0e1c0a78a53155e33d4355856f14ae0e3a021c8690066271c02140e3894629fc30384a1050e24ec3cf405388d2014a031c2c90201014e031873d10e6219c0d880e303b211bc4348cff0d7a21cc1438243185e21443b48052869b33fc39e80b506a61d7c29c841e851b02d438d41d981c6018c39e887310ce06c44368287051a21b42ae80e300c61cf4433803b0966123c2f289e707be06d43ef8649089a0cec16581d902b50a36434800d0d7a090e2ae873d007621cc18c8147075e02d41ad83f913f61f7c53d844d01660b2c1f586e902ce05ac32f82c510a229445b68ce083b305bc26c40e380c61cf4433803b10e611c4237886903b21f8409e8649176e038c3a6826d038d0766031873d10da038c35e413d99fe1b5c3df834d138e2f34146898281c721cc143893b006e317a031c46900c5023e1a2833c80c73144237886910ee219c0d88873063211c404789ef1a3a219c237844714021d6c6a181b110d221cc55f8cef16022c345648877171611c40318415037227943a1819280c72f6c433859b0c6625045808873157e281c4f7886d0c5a1d144b9855d07022e4c2568ce7101e1f5c031886710e621dc0198759001a271a031cc13050e21b42ae83811962314401d8c6510ee21cc3d6875906a20d141a6834f190e04f46138cb9001a1924029816b00c62f3458c82430dd1023e6898413050e2794047812b0372059407181d8811f21dc0478193868a1af2047cbdb10ce166c5c589ef1a3a111c500875b1a8621a44398abf19de2c04586863312822fbc4a189a9159218b45c98877176e25cc503874519ce203c3eb84ad17f2270c43d87fd1112297c6328c6d16a6157418c803b050e1eb44fd800d0826344c46a83fd0086304c41e8c5718d232040478b9f0952319443b8147075e14b41a48cd70a0e255c3c9896118fa223c4a286730f3624fc6138cb902d6064c37441658d7a0ef40a38164811f0a1c43b84130c1e07fc0e182a50d81010e209886910ce029c1968d35011e089466a8bcd024e2d545ad8cf5056222b4021474390ee10544f2812b00760c6446a874318b61af4326c877077a193466d475990e6348443b45a5877a12461a285a4840b21b42ae84910b6208123a2cad510da17e457d8a728e87157440e89148c0f1d1c30345a5828e169232bc65710d1125e32484968e67312c25547118fae2f8a387ca8d0eb51c36436884b171d0b0e1e482c30002128237bccff03950b3e56b82ce87db0fb4673418f95e2063a252c4a5174a0b2a350c8e9103a2c4234dc0b50f6113262b481ec88b32fbc43b88750f322afc6288bdb095630ac5c9832f09ce2fe43fe89c308b10cce21883328977335c16a4381903a0e02256cb93065d108e34d8422859f30b4167445f985a312a22cc937107a297c320443590561e4a197c68b065d0fb655f8c2a827b21cc5ed813c87b70a1c1a282850a3d0efe11389c8875b1f7c3a6435990f21cfc10440e382ce05ac434835901c50db63a18a8086b30cdc173c32916c1069e6588037195d032e435855d0b6a163204dc6491522329443b892f068a2ba204bc0a9019e029c43340938c9221a403d809318b60664264809b012e069c43580cb06721cac0308a2103060a2c05482f9125e3294433803b10de19ac2ae8a95109a163447d852316e5032e435886f09921924434807b01961a6435086a512460b9c38784b91505032e32480cb0c9221a4433863b19b20c02065c0cf0e2602a4065430d90d620b447d88f7086a263a17ec8cd09c5016e433803b075e140c02d825285eb141c65a8bc71891085e6008c03187a085c37b86f10e890b561f0878085a71f2443742cf95be12aa160c5070dee306a0aec86910da01ec0ae426384c62f2a15fc89917de2fd20cac4bd0bc60652125c03704950aae19c87330e56291404f427d86722a4a0f8c65306720bf438541a58ca60c6c17a870c83070b3c46b82d482bb28f4045413190da09cc0d28ca881bf1f74422845e81ab12b443b409990d20cb4587400f801e27240864057972a203a000c7590c32054c0b080010fd2015c4378037013221a409888e901be1914385827d067205744378d5d082600040a988e9006e1d6439283db07ba12ec166886b06ba15a406a415d82ba0584000815301be07c4434803702c2000413e841302a623a4322870b0e620ce42db831b189a037c0f183450eb2002c1e8835918c210fc2b589c916ea21ac4338a950bae176c50f80a5057e261440d845910ea03c41d68a9105810576436884109e2) (ReplayFast.packedGroup 6 0x12220b5c293050e1aa44394165834626020aacad7173e2fbc1678c2b1726139c5d38be917f2270a0a4cb8b173e30046018c25042e1bc45d982d4828b0d3c5ad40d581aa03ba09ecb9f047a02ea03fc07f05c2231205cc0b91611049e46d867f0672234a08bc649156d045628d8bbc82170a2c2c3406395be34fc0318c2c82032e5429440ed90fe10e2074c873007608e206ac005004618da05ecaed0b7e2baa011c02300423122002c451000a28c200dc0190036312205dccbf10fe12b2059c00d19f1028629c846d0741025e43c884106b102361f68b9480d321e42b487470351009e04680270141019e4398bdb1286331a006c00d0ad6005404b804719a2219a032cc591962227a023c86d00ce1794032848f10ce00ec04b873d001a15ac4f384b307be06d405d83af067a282c0ad8137021633d4089816f022e13640c68069105a119c023406990e60c6431c818880cf025c433886900ce087c69a4067801a21b4433809710d200ac01d80650ad6019c43980e90e3601a43f985310795025e237886910ce02cc439831900ca1f7c324833b0076003404b8185030e11c405d80b506a621444e487f115b2077412d892f17421a3c13e86828177019407440b380ca2a44006856b10ce02cc354846b051202ec05e81550cd102ee35480bb0c12051c18884670fbe192419d803b152220b453d873d097e094c0c78a870876128416582ef07d62dfa059c06510ce003404b84710cae02ca05dc6a908ce1f7c324833b15220f24369818f12a102ce54886490ad611c45498339019e2b4452b853906d9025e03a809700ca0034237886714f62afc5ed84991a3a21b44b98a73109e03546a08ad515a6350c3bb87750d3e25044fa886910ca30ac059873d0b4a1af2059ca1510e629ec24c8bdb03022e7c39e8bef09ca250c4d48c87079209b45c581c716022e4c2568cb109ce2fe412c40978c92019453d807510e621b43ef873d001a15ac433803b0676025c259846711d6179424783df0f2206d40ad815902de2b0c67a84d90eaa0b2c392861504ea2ab204bc86d012e02a462f4097982621b404b80650fbe1924436873d01661cac30f884b08ae081457886fa816701d44398869001a219c01d80650fbe192419d83190ad6344c05d80e9028e14c40594097942a219c0328a7b14e62194006803b00ea27d40748147134a21cc4a18bdb14f6126468e886d12e629cc42780d51a822b545698d430eee1dd434f894117de26a455f8ac915be219c18c864903021f7c5cf873d171612b45fc8c0b126e106458084591962069c0e381e70f8233b431c809681d31cf435e407590da019c032800d10ce21b40c087df0e7a15ac23880e901da21b4233846b00e903b6238856b10da03a43ef8649067629ec01d831103022a4452b873d10d2040423282a3064a12143c684e5061a164c24a81b5156a025a074c7df0c920cec01d8a9114f620b439e85a504da1aec369813d029212143c68a7f10d21f4c04480a702ce1d9a033c06503021f7c39e800d0ad6219c23886a914f6192407a8a9110d20cec01d8a57019e0ce433887290e6203a453a86d30b7a33b42ea8147016a282c4f681070bee03b40338bca81db0d6c29640e9890a1e3418685990b2e16b42e740d59a861ddc3a040cd81d21ae2032c46f00c9030e0618866812f0ed408e8137020e044c0c481150315019643b800d00ca21b40c38185019a0d142964065812e21cc4348c5f015203b4066800d10ce025c4398877068a0ebc1de8147063200ec2b58413050e14c4059816702d6202c162812700ca14b2059c4b50a7a25da04bc00d0ad6219c059801510ee21b42a08185030e22f4238809706a214b4066409790da21dc095864910d206e40b2816715260ce404b80d1115a07dc1b78af48057051401540b390ee03543548469016503d62ed87c7100502ce43b80b301ab169406640b390ee02cc1a88192816721dc05980cd075e1172066c5310f3d02ce324800d0ad602cc29b80cd03622742066c00d10ce21a405988770a6e023c324803b105a15ac06686990e56353c27a84a305fa18ec0ef84ef13f603d44a784d7059609d430940cd81660e2c2988471001a15ac62f80a90796051c4338869016a21dc209803b141604dc083852d112a019c032863907ca0334190833701a906c657980e880a71eac029814f8bae1682059c6490d7a1d2c3a48a57019e19dc2988c3880eb113405985e50aba123c3688505092631c2006c4690019014e64985fa801b014c433846f001a01d4006804300a501d639e8649152221b4434847113b62a4c3ce814e80870604548803394ae317a006c46f10d221dc5db857110ee014c237886910ce157400684130c92010c43386490aba00ec41681e70a4212844a780dd16c6329433880cf0e26171c18d803280871f1462f80a903be253c3cf83af13620d1405a85370f82010c1518b63194a02cc497835f024e14b444a82c700e9010e29c8a80806727ec22a400d801a219c23788690aba014c43b803b105a11c418885a51a6a104c149832d0066010c34c89ad0f3d010e62f81df0e121c044a781b1094229d42ff892f14a61b3c27482e9008506c632487010e12219c0538311188a1ee433a83b5194a295c4fd838719aa01d41638a51000d00ce11288690066029c1928a7f0f1a271c5e68cd50112)) (q (ReplayFast.packedGroup 6 0xebc43c802b08ba091464e824918a20ef42488c1317de2c0453986291402338c6a189f510da15740a38865185a1dec586859b0c5a1a7c4b98ad508262afc6158ce7172a1a2c206858b0a861e845fc8b13018e351449b81a310ea192401d8169196220b429b8075186a27ec632807d0aba21e420982871ab60ab415e8a53155e133c33f407d97b233945f18bf500fa06cc50581370cd633d41be8a511ada301c18687b30e921d2c4a7883d0b62244c2318cb915cd01f607b817113e20df403e815e81ef301c41e8ae7168e0f8c4b7832901ed03a64398893050e0c7441e802715ce330a032cb8b00ca35840a3887510ce21b42ae83af0076146c62f85170ae2293c1e5818f1226253c0ad85ff0b46058c54e406590e62f6c4498943050e0c7441e8d5b18ae0ffc637890716a610d403240399ac2051c1d784b3028621cc14380e90e4a00ec09b803911c60c645058cf502b617942ae841301f600ec1d7814702b604dc01c83bd0922104c3248a1915160a2c43980e905ce2cb207dcb6101f620bc162844503ee0b745288c8508a629c2087c8750aba09942b0882d10ea06fc3d58c99094103de172834280fb04ec1eb402798ea2d1c1f1896f06ea0ca403e82e5004d00ae43c8d61085610c45808a730c5228046718d4313ea03641de849110da051c1d78865185a1dec58688670b3618b434f897315aa104c4348abf1856339c5ca868b081a314401d8169182632c45f7839f01ee2e2c407818b0fae031c6a28937005621cc5ed8943050e04145f18bf5021e2e7c0e180d910f2104c6b0814710ce00ec1d7816910d210c4215802b10e60a1c1cf80f7020a043c5cf83bd0922304c5c58b0110da25cc539886513ea2b5455f8c2b19ce28046718c2d0c5a2e5440787d717de224c41e894317b618a46a1877b161a1a2c6a2893718a2166c34f840d0316031c43a87990335043e30782df195100ae6b0887901b20ef42488c13160227d45398a0119c621b40a383af10ca30b4316897315aa219c4348abf1856339c5ca86291a861dec586868b01ee2e2c40787d71a8a24dc628859b0d3e10340c580c7085610c443a803b02d232c45f7802b173e043c5ec8be317ea052443681a6829331940e18ac102920f8c12a81b08387297c6328c6d16a6301c41e8ae715720f8c3c9827b1055043e43c80d91ac2051c433803b075e05a4436886910ea20b42ae83bd0922304c58089f514e628046718865185a18b44b98ad5157e30ac6738b950c52350c3bd8b0d0d1603dc5c5880f0fae351449b8c510b361a7c206818b018e0e7c21584311962250c1438d13100a010c15d8c65155e32540e1883d15ce0f8c43e8329189d00ae433802b008503de6b08a73140227d443c80d9077a12440a383af10ca219c4348c5110ea00ec0b48c130cde043c6b080d910d219bc43c8a73140227d41de849110da15740a383af10ca219c6288875007605a46098c3518ca00ac07b8ce5038d043e439828703b2269408741d9934a319407bcb0114e618a46718d43185a1dec586859b0c5a1a7c5cf823d0d0e21e4215843110da25cc56a83af19622fbc4a183191a2602344d48c43018e35140e18937107a2b9c63a8c77168e0f8c1bd82db065203dc597419b910e2cdc436855d19622b9c62b8c6518de31fc4948c7b12c61e4c4ab850717662ed413d86930a36066a0e3c51b149e34520e1c86d0aba2fbc6038bf517c6146c2f18bd914260f2c06b41bf8f6609920d8c83d15cd06a6617815483470cdc0df40d99ad203620c9c3c3028e1bdc092840e828715742f281b481b321dc6b0887910ce21a406c886d185e050c4398875016a26940aaccff0632214438c82a0828721dc43a879918a2219c06c886d19a22e7c5808a730c5228046718737161a21a40438879082e30bc3238ad70326304c5038c631ac227d46588bef0c921f7c05a889513de2194167869f047a30d45c58b93081a062c063814318a229cc3148ce30e6e2c345c582cf0c8e1a7c5cf823d172610340c580c710f22b5c4368a0718c632c45f7839f157e17e40aa893709ce297c6368b53040220f412a8149180e2fd45f18bd919fe33f44024143816602e455f85f902aa139c49b8ae7107a09540a48c0717ea2f8c5ec869b07f50366628887510f2068c439828712862f6c0a18193182629cc3148a0119c6350c4338869140e21dc6b089f519622c045f781810352068c4b980d883532e7c2cd80b5157e2b246778b0d035221dc67441a9971618cc4a089a9018e317c52b89ef10ca0f444da845915aa1a6c4e541a798be21d40c7c1811965050e2ae886710ee358443a81a310e6317c054803b075e0c641cf89a50a360f2c0a140d998a2064c609887312862fbc5ed8b0113ea219c4348a0714e6280467189ef1a7e21940c780d90c52350c3bd8b0d0d3e25044d480c7157e21dc43a87991962334456a8745011a339c1978bf9181624dc52f8641107a224c3f6880f134a2e2a0d1c87510ee010a0cdc5e30fd61a54130897683273584434887910ce1392087c877068a0ef4592804b066a043a0c7cabf0e65043e110841309122782086c2a106a6043c086418d833609ca0c5cbef162626a45fc894317b212b20c4c43d02a6148c47c416f8042007c00c8867014e14ba015c8770e72104c0ff83c503860cd40258223005609ac4e38895164a) (ReplayFast.packedGroup 6 0x250c50489411352010455f8733172604f45d38bf9181624dc20c875711e22b5c615827719ce224c41e888718da2d4c55c879312ae141c00d8785184e3144573406190d200ac03088671ac202d401380870372334443a804316d604ac20e83bd068a0dbc4e4855914b603fc49780b3033202444568c5f140602a44134061808e009c4338cd1000635840158869010e06e401d83af10ea051c021841d077a01cc55386a30d6e1ad443980a10eae0c64478839f0732094c57488290de624bc4718061140501ce6b0800300160196681887480a7009c43480870372219c023803b1ac20ebc43a81470056000c3d485a5014e02640b3862102be162409c8cd2808f000c68340439ad2010c00188750056009c2b488671ac221a404383af016a014c434802b19d21924433803b1ac20ebc0138cd1010e000c0a388750e7e207420e85690216011c30b835919f21dfc3be80b90cf22b0c38184b51201014e439834713be117411385588087000c43a873f103a00ac2b488671ac2002c1a3861706b213fc4398779008621d401580031ac2002c1ac877d0c2e1adc35a8b7a808700ec18c86b50d6e20742b4839f09422e8458b81e319e221342d4404183722f1c0208a54805735a402188770055010e43b88751ac2009c4338cd110d2000c2b4844900a6280469d8a7319c6350c4fa80030ad22194616877b1a8222fc5808b0d0eea21d4013844910ee1cfc40e8d6110ce33445cf886917de250c0858c51075e00ec0218bdb00ca000c2b4802710ee21d439f881d0216112431a87e300e6219c01d8d61075e000c39f8147004e33444348087001602cc3ef81270172196432e8ac31a322552039c6170d6e19a2032cb8b0c6625044d48047195e025c30b8ad7059e2b7c09e8bf9181621ec032814710921c24310406598261162029c87313be0d1c3518c2f001600dc02980b50f3a22542db831b00e600ec1d7814710d2021c0dc833905560b340328151004a2f3c417811f152a34640b240738c92033a032c0a314c221440e7825080a7000c2b48873068e339416140479ac2219c43480b5000615a40138155070e30bc52786a0808702d44ef834703520d1c0058037041a125a013c02715f621b201cc81f0ad2144c3e58747022e192426380f5029e177c3e040338006219c6b086a30ad21394558402790da000c032800310ea1d1c0138b670d6a1adc4368042804f2c0453986291402338c6a18525161a219c2cd89f5000615a46b0804710d22194616862d0d3e051c1d7803b02d200cc6328039077a21b44b98ad517de023c209849108ba2e7c0d18c13047a2afc0138d6110da00e40018569077a124432486a3022e14dc43a874700a6146c3e04027985621cc5ed8ce712860c74143808d128204044d488931a8a222441e8419110e31b45a9887516fa314462b8c691902009c63d888f128a19cc3cd893f12c21e4c4ab80730a360f2c09b402786322d1c1f1802705b61bfa039cb8b173e21b4283851b18be0f2c5d98bb50152090411f80c480cb15a42844047800621d46b0800b10da340c35b86b500871284478403990ee00ce43a800310da207458886b50e7e02c401b86b71991003e2be85a68007003c001868c801f00e4433800f008621cc43c88691a2633fc04381b90256104c6b080030bb20dac0194043801e00e46b088790006010c023816b1ac221e41a2823705fe14b2023c5d9086e2a2c322864b0966319c5d840438072003c001887910ce35844348087016a011c0218002808f15640158b6a8087176443a84db0aba16344168513178a25dc5798591019a2c5c039403990da00ce57d8002805729ec43a400f90ee21d453d80039ad20364001812b1ac221e41a2841310ce21a40dc8087016a011c6b0886710f20364209834510d202d40018087037204ac1d7803b001e358406c886910f2192443380b50006021c0dc80651ac2219c06c800310d221e420980b510ea00ac145889501360e1c019402b9ac2219c06c800310d202d41cf8879077a12440a3803b075e05a42098345005600e443c8345050e0a1440289c9057228fa01cc8750856021c0dc812b00862dac52d89c9147e06640498425046616d4048803880cb2edc2ac8c2f030e2dac6b18875196e1c8a007c45d044e27242ac89b107e206642ae8387001e16d443a8cf5061a026c0658a5114ae2a540d2866a808f21cc143828519fe27242ac82a1033228fc2ae800f0b6a1c9467a8953131e29445574039835606b4202402b90ea20b46b0842b086221a404381b9068a104c4338a6f186a02a425b84b914b633dc4a783710c4d000e43c8d61028e03641de84910826219c436855d005612cc2f28265028621d45058cf5021e00e4218858b0346011c0c487af0a42000a015c86d12e62b5443c8d61028e03641d783bd0922219c01d81691826166c1a2841314e618a44fa8b0117de21a4500886519c631446168d430ef618b4586869f157e30ac6738b950d161034015858b03462e7c2a18d450f4224dc5fc8a5f1626031c0328c511ac221e406c83bd0922304c5f78b0114e618a45008ce31a8627d44368147075e2194616877b161a219c2cd862d0d3e25cc56a841310d22afc6158ce7172a1a2c206802b0b16150c3d08bf91626031c6a289370346117443a803b02d232c41228c9d01d221a44338d6101b2)))) (q (q (ReplayFast.packedGroup 6 0x2e7c07d403981c20b34238803883032f64439885b0886037e5cf80de817b03b405e850682f3008c002867c805702840158cc682ef22e444a4121928604820b9cc7b02d905c668e870f0ccd05be6a58d3b0e1d01ee640807a82db3204447416998fe01ea0b3cc7f1289059662b8962811f250404741218d9a2bf205cc20f0ef5008609080b880330064010414992220522023c771008d007e00c801e82c719843c1405380a621ba051cb0d0c06028a0afc815106a204a0aac7e50985054e3958d110e1505465b2858a829f21cc416891881df1f0c3ec817281db2e7c07782f501d9052620186c8805731d463b87a50055051e65a8b3282872fbc4a189ea80fb01f4033cbef00cd02065008869003a020209dccbf095a008c0028585059d01b668e884f1a86083c3bd8b0d095a32fc05e806c827321e42b1881d0a2e2d72095cce71a3e03ba05cc7330a9e347c53980b8824f0ffc20387da824b0ffc20583f6823f256c269411592862892087ca9102210436193810c80372fd400d8c28821b0c24183410b8bd6178424140f9987a03e2080c023128d02f601180050b0902ee5cf8b0d191602ec65f8b33017a335a07dc10117c503e66128174810303e41d8407d98b2319459c8c6919020204430834100f903de3f387470c921f2c28640ed973e03a6076849a81c7026c59c879918c9037e42d803f187a1b2c4ab40d990f21ad447a40d180762282066c62f1455032e0f1887509b620741bb40c590f21abc3a882ec8173129c59940b590ea1d2464c40b38592312203bc869014e01da001c00310e9007e00f863e8043007c010816f093d02c65fa87851851026662b809881472e7c4d3887f0c6502864b08c7c8137297c59b409994be31ba049cbfb1819023e5fc8b12811b2fe46064081995e25c203eccaf175d01ee658897080eb1d4c43c4073922e049a034c8c5017101861ed887880a715740a7404b87820cca024c1610455011620d843e8087054c2c140418ba6093a019c7350bd6037a001c0031a7900ae1bc87a3111612ea006c2b7147d000e006802b000608d2015c1e9000632f40068003006600ac43b80b30c3e1f7c39586490cf100ce00185a5197900ae024833d06aa0f52006c00d0f7600344d2800d00061ac4015803310ee04ac4348d09009606e436e803310d206e4015804b10ee04ac1de80030db500ce28d8d71096e12e443685e30aba00343e880030a7500ae001800d13f2003431a80030e56353c280853310f214fc00680031335003669e8003197a00cc05a802b10ee0ef41a28147001a012c021800d006608840a383af007615742f185710ca2146c0208976808721b40958415037207d456289c91abd00360158877068a00cc05a83bd00061cac3248d4f00a6003400186491a9e1cac021839f0f66128429085230b761ab417b804480a721b4472812b082a24bc07f853300a60f4400b815510e6280c27785390aca2c5a029c86d037210540958147077a15644e4807b0102357c0868d66808b078c5d040438aba00343248147075e00ec019839f008a0106001872b152a010443986991ade18ec18d85d916850036015887700060d1439583bd001a010c001855d0c92353c059876e808721b44728039925e280a015c00300561cf4019803910da06040218147075e00ec1108003100a01040f180470229010e439804314fe038c6234047897229a42104033800621a40198d56808b178c4bb40418bb22a5418c8aaf00e22dfa01cc02b03d2000c2648879007210c4215804110e6170402184cb0005010e4bc83a8808306e402580b5007608841e18319100a095c0f9815503ba09c413781250326336c0b6807105e2067201cc1e90006132443c802b051a33fc43986a9000607a4264887900560a3467f887301460c9418b83390b82278c1d480ce806712cc39785210f6a148c534870a8057000c2648879005621cc01c873d0c92353c01985c10082212c2ae861f0e56178c2788a4f0fd21e3c2f784570f2e16aa020c0b50c920c6401d861f0e5621b40958415037205540c28c5b069216543408a6905462d143008a1a8073000c50a802b10e6000c264887910da00cc05a81a88067170400188690c9228640fe8a688057000c54885c109dd009e3f389168007358443380030ad2009c015841d008217640bb803306a20d141a584d510ea243455386b70d6a070440e84db041221cc33680a90b3a05e443488bb010e282402981910da900ce0018041004e3584021802b025610741de8867008e21d440e84db00e6000c0208033015211e2019c03300061a8c43a8027008e21a40438043005604ac6b083bd083a03fc2b480410bb205dc5b5886700d2018445680d1008a00e42ac407390e605e4434808701fe15a42ec817700c2014c10a88ba80c32bec414405391c60ac452086d4808f000c423804080670104001803310e6219c023820d00c1011e6b083991ac2000c2178867004e00ac1de841d008e01040218a5b067e21a40dc8087014e014a019c04100060184019887480c30cfc4344053865a0dd44bd404783760caa020c0030ad2005443380470b362e2c0018875103a29cc3148d6113ea010c6328027005604ac20e83bd16022fbc4348a0119a221946718b9f185a350c3bd8b0d0c66014c609874700c232bc03486e710e62f6c55386b70d6a) (q (ReplayFast.packedGroup 6 0x21bc00187e909ca0492009c03b097e0774106801310d202ac2f48d57096613140da851d01862e040d6402781f62c2c2dd400190de15a400e87e910e60c6443a873f03da1704224869d007a009c631801d10ea1e64437856903da2fbc439894317b62e2c2cd8b01000627bc3338a850b82025c0668b0d0c6633746288001003a21bc2b4887503da112401c886f0ad21394020c01510d100e601c86168003304c06389af173e322c56b869d08920b4c0008037152a176453985e712ba04ec0a1893716960104437800313de2a144ae803b15ae199c2b48b9f10e60c645ed8b8b1602018c56b886f0006199c5cf8bdb10e62e2c58084b1157e04040388bd7066e127404f89f702ea30ac02b406390d2018c2f484af093a131428789f7018605d406a404182f227cc0b98c7b02ce218403c851b0cb6019c4348a01140e12c455f8071025603b40598506807b0d6430b80d910ae20e435b88e919e21d5c0e88d1108da118448082b310d201a4039803d152a176c25883af054e0102013c87510de000c2b4801d0fd221cc0f684490d3a009c16985d90bb6146c32481bb01f9009e40e886f0b821cf42b487e906b2185c06c84ff10721dfc35b88e919e21d5c688846d0d7e1c8448082b30a921ca431585db00e900764378d6118a221d44378003150a21dc439807d10f22afc566841518ca2f6c5c58b010fce16cc32488691402281c67f8d4b19de028c0868c1301c2007443b807d10f221cc43780030b6621a467f80e110ea04346098b9f17162c045428abf159a28046a58cef161a322c05186490fce31441a2841518ca0c645ed8d4f027a29cc01d83af0bce330412881050422077434b826716ca05ec2c2845f030202ec4fb8121018e009c2b5855d082228fc093800d15ae04041528115180224dc5a580e317b62e2c4378003150a2b346a58cef1602330422f80bb10e6045449b8b4b140e2e7c4f784b101da06bc08f890713e6172403d879310c202840c7401d97de250c1428cdd018e032c539803b03e6330400e845f030202ec0a189371696038c4f7802a803b00741648bff1aa2238c12340cb8b6621a4437851b082a17644e8874b0e92295c12e8a2716ea032a013c86f0fce192401d810504ce1a5c18c825103c608442d988690a3605b4437851b056616cc43486490fce02a425c80d7129e2a543e085bb12ee1f1c58b84d70bd614d4252802710461a220b6c5cb109a058e55784b5026e06fa070c39f046e2142015cc5110ea319443b8b9f17160ec41e680e117ea216c4f9807b10c217b40b9802b02d904f632487e710ee21bc2c7832315e62e1c1bf892f073e0e441af8ad90349043643c85b310d233fc1a284370452029c1988b77021a0ffc20084bf03ba147c53583b70aa5032e40c8c3080fb21bc0018a85019627bc0b88667182615a46328877173e21cc18c8bdb17162c0443a8c51089234f434e851b0fce005432480f70e8e0acc4348a0112da29cc3e08a0701721f1c3e18abf161a028c0108c8b13ee04f409080c700fa192440e886f0ad21cac3578d6f098e1b7c49586230d0101f61688143126e2d2c0dd81630ad203645cf89ef004227dc5ed8873015213ac00f8ad700f9058e4be8c5f155e2b5c038807d82ea058c0768057023e01f20ddc2d1050a21bc2b4831900160d1467f8b65038208bc42889c916b6206445681ba83830a145b285e7068a0ebc01d831914d60ee41db81c110de0acc54a81af12ee2c8416d85eb06522c9c441845b0d1107060ad81370cd606fe038865e8377289c0548b14819721bc43b887310ea34f44378875083a15a405780cb1a0600e643780030fce146c324869d002a17c438487050dfa03f425e8cfb014e00e20dccb650fe9032e43784e503d102be43a84bf0f52078c0ee80cb075e00ec43780030e8e146c11685690566084c65e87e70d5e192449e815f01fa1f1c0538cff0d122d9401380d7015e213415083870e5906c609b865e835b12fc01d87f4824b142c43480fd0966192c3228b068223049443c40e981d2300a06ac9ff10d22b5c61480d50e21025e420809706160004088415790d212cc175413f812a197a058c877024612341b1813f02ad006e058844b003506ae3a788628353138415041a793e6066e0b481731241060e2be8148829f12e425b8610828f21cc4188bcf0636051a006c29f001902364398bd3130a0c6c0a7401b97de2f6443989eb011a006c45740298052060a058cbd9095a27dc5ec887313d60234058847e82572a140cd812a834b04a415041a3896e12e439d419b950a33043c183130f99018e0318bff0a8d043e2e0810e82f32fbc4a185f480af30a40bc80568127289415f809280c727fc671806310d1066643c86a30ed5064e5ce835d0f11040655f8ad717ae2e7c436886b093a27dc08040bb961a02ea080cc2904f61e54002857901c230a40808ce681bf2f640708bf501bd00fe55f803f10d506463248731019d051e43986c710e606441d240bb827a051c05d41919aaa1ef2088c6b7022103e62aa82b0807f216c07c803e82e305c4317416f82de18ba0c7c16d0bd9062e28d81f88313335c332418188be12aa06fcbd901bd03ee395859480af015c38840e9973e2f6443982e30476300461e82c112ad00fe5f7885b007e30046018c2512ae1bc41f080e881bf060422780de81c3) (ReplayFast.packedGroup 6 0x1a8c40f821302be2d24304830e805b17fc30d87f7011a13e4174802c807321a443784bd0b8a20640ca8a4d03e22984179402d925e02c4456402790de12dc0548087007621dc40f8569083a0f744e483b307a2020c0e78a5709d60e8445280b109ae04b44d08831033e263a009c0e905c50036000886f0632004c016851b0b6621a400687e110ea03042e0873d18721bac0e2864f14ae0aec633884d09610036437802d001a159c2b289e31aca21d2006c001002616cc4348877001a21e420a8027155e0abc16c402790de16cc434851b10f2087467f897710de178c25e80870b0206a2006c86f005a16cc434851b0632000400687e10ea2027401387b7155e194c43a82bb0be5003600086a310de0194437802d0002004c2d988690a360c6443a8747001a2abc15d86eb0c921ee2006c86f005a146c00988750b6621a43a3800110ee2cec1c286c50ad20acc07a86a302be1c9c40f84c71076230401d89770c9212f4434871305060fa4006402d878e004c110803b03e609c41378001100a0aec15482b903ba00b418c8d09155e009c43c8cff0bce27244af8111086203444d9819d036e06bc01e402d80260884000886f10ee00e443c8345100a146c15c8a3f1aae15ac01688688073004c43b83bb03f60884000886f0ad21a8c20e834b100a21d400a82a910d2183c03184b7097215142bf8cff14d5004e437804300261af45a04013875e21bc02187e900760c6400080490082010c000886f002621bc1264013802621e420b8879075e0af415d83f7100a13dc1df4013955e25f45ba85650ace344401c801310e900e643c88ef019e0ce420b803900a1012643485e90966355c23780730a32012426280ad0a3a159c3528475096a06d432a80c303610106021800110de15a440f86a30332092c013804100021a8c55782bb055e20140f8823100a1010e4378d6110de010c0f4405b8f3e21d2021c877008621e41a28415063200044378cff00b610dc016856b0aca159c51f8d11055a0af415c880510a20e341ce8129028a03fc456806709ea0ad4067402d800221dc43c8cff00b60d1420a8319005a089c1178851071a0e744e48129028a28fc07f88ad057a2abc033897c805b21e4000887719fe016c2188345082a179c01d8319100a140c0f981dd05720aa415d8b6507ee06144e48a61005a21740648085035e03cc1ba812306ce0f3c3c581eb0851019e05480c880b721e41a28b77046e0ae44288804808721d400086a310de15a41d7803b063203dc021886f0ad20054434886f0a360004351886f0ad2207c20e80f7098e1d1c32487e701ea0acc49e87c300b6000449580af022d016e04381ba8087010c0d58a5712022a5403188690bd219542628b71100a030c09b82bb00b5018e48080010d462abc15d82af100a08c40f88087119100e615683f6804f21bc2b482d30331006643781a30711000643780011ac1003643b841510d221bc28d8319043e10cc0538077085a095c0ae82b102460e9c55e8383034206340824001800208844398027100a00341e38879082e34242ee8cff01b60a941a983f4801b21bc006800110e621d42e08221100a009c2b4881d089201fc00c88690bba0a9c557890119e2092a01ac86f0071009e1e3887300020884031880503ba00ec0f9886f0632003401388790bce00d467f8d0916ca27240888067086203440d787f500e212c2033c1dd10f234244e4811119fe0d4c5b2827104de179c01d822114d6257c1e08949054a0adc0334063801a21bc43a80398b8200e201ec3af00b206340e640398dda05040b084b70501009e2648874801b00340008877003b2cec1e3401990de12cc2f48221063215a44238ccb1202147454a803b006a1fd4402400d800221dc43981fb04420c64437801910f210541a2801d086210ac01d83af100a146c0f98d5704de09c44348cff1a12072c4e4834907ee003402c82a50339007643b887910e600040fd82ff02a1006643785690d5e006400588750e8e1e9a00cc86f0ad221dc357834b00020eec43981fb044200544348a6b10ea33fc68b400190de3584000887910de00743f4887310ea170401c856b0ace0444688806310de007400188750b8200e42b38d110ad621cc00088790fd20c6430f872b02ae03ec5348027099a1a0467f8c670c76078c23883d100760ebc00c88050c4a2d9401e824e80c71a7420b83f700c601cc4348cff00ea089c117806880eb33fc1d7803b0802105c18c880503e6077415282b716ca0144593833706522cc413f8067110501ce43785151aad019e0ce81af0fe900f642883530aaa2d1201cc873003a21d418c886f00c600ec1d78067003a000443a887300c60ebc43c841719fe01cc43c8cff075e00ec43785c1063207745b2803903ba2d940f083af10f221bc117885106a627241fb82b7155e25f40548787003e00f4158403980ea2bfc01c407599fe07745b283af007621bc2e0831903e600e40ee8b65075e1fa40548a57003e186430087030d0230145a28625025e0d4c4e48b59054101ce40284f7044e01a61a9839f1395019e43486910bd2355c25984c5036a147428a80c302b604dc23b86550cbd00e601c897c80c729ec437403d825e2d6201cca9502c5004e43780030b8221e43f484370026159c688820d10d2145407e401390f210dc18c886f0026))) (q (q (ReplayFast.packedGroup 6 0x178c2ae8977001e0004436886f0006009c2b88045000221b443780030bc6009c28d85750c9215744bb8c5f03b62da42388afb0152189401d8a950fd213b40c5886909e215342f387f31376214c1ad80f101e6005c0a585d1004a05fc083839f08122642022c873021e21d2007c879001e3242020c70d0d323314372857b0305009e43787e70a362714000886d10de000c57d855d0a361f9c2bb80410076178c4bb8a95004e194c467839b07460e5409b887510de15c42ae8a4f0fde317c054803b0bc6146c4bb8a9510ee145c54180dd094632944978413114a0da444b8135115a0232020c86f00061f9c28d8027000221b42bb8c5f138a21cc437800110da00ec2f1855d12ee2a5405489bb0632089c11788cf10ea21bc000886d15f600ec05480951a1a21dc2ae88730fe6214c5b28a89070e174408184b5179e04dc3fa8a57020e286c0ea80d9024e0864105840101a60d92013c87710ea21bc001800110da317c0548afb0076178c28d855d12ee176c54a80530ae2293c3f385770c921e7c28b8a83129e0f4406c80ef004a21cc41680dd0bfe128c65284f9011a24bc2ab8413114a19ec37a8a7908e5009601d880503e61fcc6298ba90371003658089ef00d9001e09b813e800321bc6b0886f0b6621a401380870a36001c00088750b821cf44868417001a0cd46848315013e036c4978041144e12e44bc8a5701ba3292006c02710de16cc4348001000e21d439e890d09ca304c20b80f5006a1e64628808717de1f8428d800d0c9232dc49e80cf0322289c3e183390e5212f42f0810b059a27b44978043004a064c526402597b22e2c437859b1602000c2d98a011a962a1462f80cd161a18cc66e80c714e633045cf8c8b027627ac49b809b15ae21a45038499157e27bc012812b12ae037c3c9809902ca066a021c5690d461c5a018c71f14ee25940f186950846011c63380310566209401140278002001c062886f0b6621a428d800d10ea007411080270079010643785e310d20cd4043886f097a06545268ccd0ee604cc3fd403d90de170434c8cb702a616dc513878d12ca12f4044826904c50016660802113ee001200ec875152221bc65b85c10d3203ec39580090546121400e86530452353a00ec61f075e00ec43a882d0fd22e84129814903c62aa4372873d0875001e4378d61000e21dc00e886f0002001c2d98869007a21e40138877082a0d1428d822110ea1a6425184ef1ade15944b28b1704be292201ec86f0b66146c2b482b300021a6443b834b103e1074434800710ea1d1c2638d1701ea057c41d8027191a1b84096878d162e03bc4f1830e804f10dc1414007800e006e4378d60800f2e7c5c58b0110de000c54285b3140205bc6a5800710ee21e420a8027000200e455f8cef161a322c0518a7318a221a42728c1317de281c632800d17b227bc00d806d011e0064063893700572d2c59c8b8b173e27dc6288a0118ca2f64015816910c217b40b989f301be0ec404082c917fe308c4578188805721d443b8c7518ee156c3d2837b06fa00aa01cc875105a19243f3886f0a3617643e589d109b602d43a58a5705022dd4230846d0b9a149c05f402790ee001c013886f075e00ec0068001007216cc434800709ca21e201cc875005b1a646b7871f099612e43248d4f0a3620b4251894f004613bc63384df1501009e43c8345044e08bc1cf851e80471cac34c86490fce094c26882670dca0b2c2438148800b30a402b8023000900965cf8b8b10de000c5428b01025602f200dca7310de000c54289ef12ba281c5808abf00410016002855e800f001c43a401993ee2fbc00d4015903e21bc3518569003225aa005c869010e21bc25e8a4d032a048c5d188ad1ab20ac2003c00110de1a8c0038d0280131c7c18885b6800f0ebc01d886f0ad221dc00086a30696207c20e800d00160054434851b0fce192407b874701ea131c15987c10f8600f404384e5022e324c0038227045e0e8c1ca89c9008a1f6c0048a95096a00e44de8373015212dc01683a1025a0d9c07f84f3084a0f4c5e781b700b900264378569056624044bb80a90bd6206444288510db201aa003c86f0ad2146c15987470fce19243e080010d46207c263887706960054434800d007a139408b8c930f8603d407b83af007610740128a95000e2a5443785eb0b8a22144ce86850081001e4de8373015212dc0168a570ada0e841c384d7025a001c005886f0ad221dc351834b083a061c021800b07ba0ecc43780a9152a1a8c2b488770696005443483af0076207c20e8397076e0ee400484b502b204dc0f1811309f2046401380e703de004445281f703c9010e2888a6a800f21bc001851b0ad20dcc0548a950c92000435188770696002c00a88690076207c20e800d0fb613cc0cb81bd036e109c00383af00760e5c1db813700ba140c0a3400786ce0d7c07f8091125e20c44568bd1131e2a9438f8006804b21bc00086a30ad221dc1a5801510d2021c15983af0076207c20e800d120225dc05484b7097212f42f5888508b61a1436c814914a2264c01283af00761a8c40f814914a221bc48084b9015215a41a5800b002a21a41ee86d507662dcc1e88add139229ac06986b2804b06545268133025a00941d0830109ba00b2020c66b14a2052201ec86f0a361d1c3f386490f821f0c2b482b301ea) (ReplayFast.packedGroup 6 0xf6425a813700b224d443a831b105a11ea005c879154e185c43a400790de002428d800b001e002c4378001000e16cc43488d7052a0a5c002858101b60a8452683870212040c0068874801f076c513400d90de00243f0851b0e7a030461c81c5023a193c4bc8a9518ce25f2005c875000221bc14388730012146c01a8013000a21bc00080070b6621a468480db052e0a540e583af0442021c46b803b097a178c526804b0206046c0e481b3035e1374098800b0115001e003801a801702dc12940078002001443785b310d2001c43982210012146c43a85c1167a295c51384bd007a21a468482990f520c0c13c8077053614ac4e48adb01f1001e6848291051e179c1a989c9001e0f04003400990de002443a800b10da21bc2d9886915f600ec28d85e30aba25dc2ed8a95000a284c0298571149e000414588770a2e2a0c4a780ef07a20034437851b0bc615744bb8a9515f600145098cab0b6621a4000831905222abc00f829f0436011a006c00d0e7234f40e5876302060722006c873105a17fc01384f8801721d44378d3d10ee16cc4348001000a0eec1a28d0902ed001e684822105220a3c2f38a6b139210c4007400580360004437800510da002c003800d0016005c002886d10de146c0038cab10e60932006c879154e05f2005c86f0006001443687e70a3615da003c86f0002001c437800510da157401d851b0002005c43986a7052e0a5446b829316ca192457d8a4f079615c46558053022e282c0548cf500160c6c389873110e621d4416894f150617fc3b6893d09f21b8c2e1400b875e056c09b8bcf027e0e54428810306c1001e43c8006800b21bc002800990f20004003caa700c90016000886f0012008c000801710e61a9c5ec801514e62e7c43780030a36166c5c58a851602281c00381d7045208bc60986a9109e272450089ef10ca18bc08b80b9161a18cc645800d000a005c439801d004500165f788d7112a023c55f8021000a00645fa89370832002c437881910ea004e65b8a268017318c43786a91402304c5cf851b160221d462880f50e7a1e6465b8b4b127a026c62f8a2703221f0c56b85e1008600fc018400982d621a2003c001000e05340a58894800f192443780030b66008c000801710e61a9c00a83af0076146c00380a701520be4052863b0056289c306850304a60ce425e81d311ae1a745f58039139201540268a4d032a013c09782070562080c014400790de008c000801710e61a9c00380090499001e00b8bd9171621bc2cd8b01002a29cc50380030b662804542816f000227bc05c8b0d0c662e7c645800d10e61a9c011802500562fbc0478c13075e001c432803b0a36140c5e7802d157e2b5c00280210256024c5fa801301be1064019801710de00542d9800110e6008c01d83af0a062f3c28d825311ae002c126403398c61f5459c803190ea31443cc81a68017289c676800a805721bc43981170c920ebc01d851b099635bc01980fb00622c6a012c2930001001e43780010d4e00ec1698037152a12d40048006804721dc20a83450002005c43986a710de146c2d9864910d2008c0eb822f072a272444a8387103226e443a8a27125e329452b402390ee008c0128017002a00041498c1317b22e2c437859b160229cc00185b310d2281c5008a8502de27bc05c8b0d0c662e7c645800d17de023c4328abf0042006449b8419005500e620a8a61030a00e2016c04110dd00ae632887318a200aa011c001002e21cc35380230622138a011c875075e00ec12985030c9221bc00185b310d2000400b88730d4e1cac31d80150fce20b4016802304f20bec2208bcf00be22b454a82b1019203944468a5108e212f41d540418aba0f2a012c86f0b6621a40008649082a0d1400b88730d4e005428d856907ce0a5440f83ef05660a5c1498b6514d6045c1c981e30072009418d875d0e261b3c49e86c30e621a142e18874807321bc0548a611032289a012c86f0b6621a41d7803b0a36140c1298bcf0016288a00bc2870001005600b8873002a005c439886f0006000446b8038802b005443c401780020a2c437828700c9003e68483af007608841488319051e20143f881f316ca0a7c14e826f04e206742aa8058800321bc000886d0aba293c2b8804510de000443685e30a36289c01281db10de000c000886d0b66157428d8869004a1f8400b88730bc6289c3b886f917ee13c44bb8571149e0f2c0078a1300760884020833510ea21cc27885e30aba170441686511506037465285ff011a24bc27c85570cf6167a022c8790e7604e443a401790de16cc434800110da15c428d80170e390096437800110da178c2ae851b0b6621a42b88a4f00a6289c1e5803b001e21dc0128045009221d42ae85e30a36284c28b882d0b5e053c3288a8301ba1f9465285ff09f20cd420986ef05ad012643785b310d2000443685e30a36289c2ae8977001e0c6455788750576011e375814e808b0094437800110da178c2ae851b12ee176c2d988690ae2293c0298a27079600ec007801710ea21dc1a283bb0aba178c28d8a130a2e20b4328894f150603bc06e85ff194a023427c892f0aae009c318833508262c9427e402782aa16e2012c86f0b66146c434887300b6005e437800110da2bec00785e30aba25dc1e58aaf00e201bc10d400f90de146c013800110da)) (q (ReplayFast.packedGroup 3 0xd1420a828719fe179c18f88770006344c437890300021f9c5e4874b0e92295c3e884bd0bc6021c2708345082a2794676800b0022029401780050609002e43b800700c10026437890300021d82003c86f0002341a002c4bd10de17a400180a51122179c14380010c85000e43a887700060eec1a28877082a21bc2f484bd000218f2001c86f1206000431a860510ee0d144378001052610dc1068550800321bc0008009001621bc004800710da146c65581db10de000c28d80090fc2001c4368afb0ae215745278a330df200ec2f18977152a16cc4348005142600041458be108e213c42a58287052e0a5419a887316ca) (ReplayFast.packedGroup 2 0x190de21d40008663000621aa000c86b0002219a001c86710de000c436855d000217f2001c86f000600042b94003878e21bc28d886f0006289c25c84b70002182a001c87510de000c4d28000800721d40018877001221bc481800100061f9c5e4874b0e92295c00384bd0bc621dc04384e10c6a))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 117, ReplayFast.get4 done.1 0] = [0x400080008008000000080001000000000000010008010000410200000000000, 0x400080008008000000080001000000000000010008020000410200000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x400080008008000000080001000000000000010008010000410200000000000, 0x400080008008000000080001000000000000010008020000410200000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 117
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008008000000080001000000000000010008010000410200000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x400080008008000000080001000000000000010008010000410200000000000 (by simp)
  refine peel_all [45, 52, 58, 76, 87, 100, 156, 175, 207, 219, 235, 250] 0x400080008008000000080001000000000000010008010000410200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008008000000080001000000000000010008020000410200000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x400080008008000000080001000000000000010008020000410200000000000 (by simp)
  refine peel_all [45, 52, 58, 77, 87, 100, 156, 175, 207, 219, 235, 250] 0x400080008008000000080001000000000000010008020000410200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 (by simp only [e0, iff_true, iff_false])

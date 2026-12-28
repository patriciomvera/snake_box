import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x11a884)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0x1921a428849) (leaf 0x10c611420)) (leaf 0x1fa3746d85d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xe0dba372)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x13be704de)) (leaf 0x1fa3ec7a87d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xcbd90240)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x13a8c4)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xf7de83ce)) (leaf 0x10f1c5)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x16fed829e)) (leaf 0x9a11406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x11d88a)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11762726c)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xecdd23a2)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x153ea028e)) (leaf 0x2023f4788c1)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x124818)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x13d8ca)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x820e418821) (leaf 0x1035ff260)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x18ff182b0)) (leaf 0xf21d434865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 1 1 (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [109, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 13 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 39 7 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 7 7 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 20 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 29 4 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 17 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 46 6 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 16] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [50, 52, 58, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xb956b2d4)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13583a)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xe75c7250)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x148e8a288)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xd259d244)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x129e4c276)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xfc5f13e0)) (leaf 0x19e32c6388f)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x17e6f52a6)) (leaf 0x1c628c31823))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xc458123c)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x11e635270)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x12c828)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14b8e6)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xdcdb224a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13466127c)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x1328b4)) (leaf 0x1b23244c859)) (.fork (leaf 0x16a2744c895) (leaf 0x2023f4708dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 2 5 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 15 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 43 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 9 6 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 34 6 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 5 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 31 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 37 6 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xb6d662ca)) (leaf 0x3605c0a013225844018)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x10e615428)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xe45c124e)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x10a16d) (leaf 0x142e7e284)) (leaf 0x4007e8f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xcf597242)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13b846)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xfa5ed25c)) (leaf 0x1d636c678cb)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1776e72a2)) (leaf 0x15e23c1780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x11e80c)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xea15429815) (leaf 0x11ae2e26e)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xf05d9256)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x157ea854e)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x12589a)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x13165b27a)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x105e04406)) (leaf 0x1c23646b899)) (.fork (.fork (leaf 0x1a62cc4b893) (leaf 0x63e)) (leaf 0x1ba3344e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 1 7 (by decide))⟩,(low h 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 14 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(bitC h 53 0 4 (by decide)),(inc h 41 7 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 21 2 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 30 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 36 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨⟨(up h 73 [75, 89, 105] (by decide)),(finish h)⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xbbd70238)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x114621440)) (leaf 0x1c237468861))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xe9dcc252)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x14685c)) (leaf 0x2023fc7e8c1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xd45a1340)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x12c6514a0)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xff5f725e)) (leaf 0x1aa34c49853)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x15687c)) (leaf 0x19a32c2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xc8589310)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x139842)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf55e3258)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x168eca29a)) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xdedb636a)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x137e6827e)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x10a60d264)) (leaf 0x1b634c6589b)) (.fork (leaf 0x1aa2d44e895) (leaf 0xb0559232))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 3 3 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 28 5 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 10 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 35 4 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(prev h 6 7 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 19 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(inc h 52 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 13 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 38 6 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xb4d622c2)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x10d613424)) (leaf 0x1fa3846e85d))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xe25bd24e)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x142854)) (leaf 0x1fa3d4768dd)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xcd593242)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x125643274)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xf8dea3d2)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1736df2a0)) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xbfd7823a)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x13783e)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xeedd63aa)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21dc3a839) (leaf 0x1488e0)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xd8daa248)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x13065927a)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x104e02262)) (leaf 0x1be35c69897)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x2b9)) (leaf 0x19a31446885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 1 3 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 14 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 8 3 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 33 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 20 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 4 4 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(prev h 17 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 60 [59, 58, 28] (by decide)),(pinD h 47 1 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 36 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 24 2 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(start h 4 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x11c888)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11361f43c)) (leaf 0x1c237c6c861))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x129822)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x1458da)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x123816)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x13c848)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x12f8ae)) (leaf 0x1e234466851)) (.fork (.fork (leaf 0x15226448889) (leaf 0x15587a)) (leaf 0xa213424845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xc6585308)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11f637270)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xf45e1258)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x1656c3298)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x12681c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13f84e)) (leaf 0x1fa3ec758db))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x10960b264)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1aa2644a885) (leaf 0x2023f47c8f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 28 3 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(prev h 6 3 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 31 6 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 19 4 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 51 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xb7d68236)) (leaf 0x2e05009912c25044018)) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x110619268)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xe5dc4250)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x145e84286)) (leaf 0x4007e8fa1e83b05e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0xd0d9a244)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x128e4a276)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x113183) (leaf 0x17aeee2a4)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xc2d7e23c)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1388c0)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xf15db256)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x14a8e4)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xdbdb024a)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x13365f27c)) (leaf 0x1f23d474879))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x106e0640a)) (leaf 0x1b235464899)) (.fork (leaf 0x13225449885) (leaf 0x17e2ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 2 2 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 42 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 34 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(bitC h 0 1 3 (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 49 1 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 12 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 24 6 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0xbcd722e2)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x115623444)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x12a824)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x150e9a28c)) (leaf 0x2023fc708c1)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xd5da4246)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x12d6534a4)) (leaf 0x2023c4748d1))) (.fork (.fork (.fork (leaf 0x820fc1c821) (leaf 0x1015fb260)) (leaf 0x1ba3646a8d3)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x1578fe)) (leaf 0x1b634c2d853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a812) (leaf 0xc9d8c240)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12263d272)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xf6de625a)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x16c6d129c)) (leaf 0x9211404805)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xdfdb836e)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13a66d280)) (leaf 0x2023f47d8f5))) (.fork (.fork (.fork (leaf 0xd214424847) (leaf 0x133836)) (leaf 0x1c23746d89d)) (.fork (leaf 0x16e2644b887) (leaf 0xb255d2b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(prev h 3 5 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 28 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 45 7 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 10 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(prev h 35 6 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 16] (by decide)),(inc h 23 2 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 26, 42, 74] (by decide)),(inc h 7 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 32 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 20 2 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 39 4 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 52] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xb4561234)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x10ce12422)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x12789e)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13ee764ea)) (leaf 0x2023f47a87d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x121892)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x124e42274)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xf85e93d0)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x1fe1fc3b85f) (leaf 0x1706d95b0)) (leaf 0x11e21c07807))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xbed7623a)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11862926c)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0xeddd4254)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x1546a128e)) (leaf 0x2023e4788c1)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xd7da8248)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1c21842e851) (leaf 0x12fe5827a)) (leaf 0x1fa3d45a875))) (.fork (.fork (.fork (leaf 0x1821041c821) (leaf 0x131832)) (leaf 0x1ee3646b8d3)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x2b5)) (leaf 0x13a25446885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 1 2 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 40 6 (by decide))⟩,(up h 126 [128, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 20 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 63 [59, 47, 127] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 4 2 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 29 6 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(inc h 17 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 11 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 36 4 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 96] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(start h 2 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0xba56d2d8)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x112e1e26a)) (leaf 0x1c237c6e8d1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xe7dc8250)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x149e8c288)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xd2d9e244)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0x12a64d276)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xfcdf23e2)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x15226444887) (leaf 0x1816fb2a8)) (leaf 0xf21d41c835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xc4d82302)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x11ee36270)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf3de0258)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1626bd296)) (leaf 0x7c078)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xdd5b324a)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x134e6227c)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x108e0a264)) (leaf 0x1101d9)) (.fork (leaf 0x13a2644a815) (leaf 0x2023f4788ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(prev h 2 7 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 28 2 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 9 7 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(inc h 34 7 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [26, 28, 58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 31 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 19 3 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 37 7 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 25 3 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x11b886)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x10f617268)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1288a0)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x1438d6)) (leaf 0x4007e8fa1d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x122894)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x128649276)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xfadee3da)) (leaf 0x1a23346588d)) (.fork (.fork (leaf 0x11621441803) (leaf 0x1528f4)) (leaf 0x3a06c0a813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xc1d7c23c)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11be3026e)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xf0dda256)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x15b6af55c)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xdb5af24a)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13e84c)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x106605408)) (leaf 0x1f23646b899)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x1422744c895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(pinD h 2 1 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 27 2 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 34 3 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 21 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 5 1 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 30 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 12 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 24 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0xbc571238)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xc214427849) (leaf 0x114e22442)) (leaf 0x1c236468861))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xeadce252)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x14fe9828c)) (leaf 0x2023fc788e1)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd4da2342)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x12ce524a2)) (leaf 0x2023c4778e9))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1005f925e)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0x15626c4788b) (leaf 0x188f0a2ac)) (leaf 0x1aa34c2a853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x120890)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12163b272)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12d82a)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x14e86c)) (leaf 0x1201c02803)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xdf5b736c)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x140850)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x10ae0e264)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x13225c49817) (leaf 0xb155b2b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 3 4 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 28 6 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 45 5 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 10 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 35 5 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 22 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(up h 69 [71, 77, 85] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 32 3 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 13 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 25 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0xb5d642c6)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x10de14426)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xe35bf24e)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x141e7c284)) (leaf 0x1fa3d46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xce595242)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x126645274)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x12e82c)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x151872)) (leaf 0x12223c0880f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xc0d7a2f2)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x119e2c26e)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x12b8a6)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xf21dc2c839) (leaf 0x1576a7290)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xd9dac248)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x130e5a27a)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x105603404)) (leaf 0x1ee35c69897)) (.fork (.fork (leaf 0x1a625c4a893) (leaf 0x2bd)) (leaf 0x1b23244c889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(prev h 1 5 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 14 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 41 5 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 33 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 4 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 30 2 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 60 [59, 44, 28] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 36 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 24 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨⟨(up h 73 [74, 75, 105] (by decide)),(start h 6 (by decide))⟩,(cycle h [68, 76, 100, 108] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xbb56f238)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x113e2043e)) (leaf 0x1c23746c8a1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xe8dca252)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x14ce9228a)) (leaf 0x2023fc7e8f1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xd3da0246)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x12be50278)) (leaf 0x1e23bc6786f))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xfe5f525e)) (leaf 0x1e238468851)) (.fork (.fork (leaf 0x15226444809) (leaf 0x184f022aa)) (leaf 0xc216428849))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xc758730c)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11fe38270)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xf4de2258)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x14d86a)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xde5b524c)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x136e6627e)) (leaf 0x1fa3ec7587b))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x109e0c264)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x119802))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 3 2 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 28 4 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 16 2 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 44 6 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 10 2 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 35 3 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 6 5 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 31 7 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 19 5 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 52 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 13 2 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 38 4 (by decide))⟩,(up h 125 [126, 117, 61] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0xb85692d0)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xba1442684b) (leaf 0x11161b268)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xe65c5250)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x144858)) (leaf 0x4007e8fa1e83b06e0bc)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xd1d9c244)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x12964b276)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xfbdf03de)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x1538f6)) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xc3d8023c)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x11de34270)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xf1ddc3b6)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x15eeb6294)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xdc5b124a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x133e6027c)) (leaf 0x1f23a46c879))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x10760740c)) (leaf 0x1f23846c899)) (.fork (leaf 0x16a2744a893) (leaf 0x1e23a4688c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(prev h 2 3 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 34 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 5 5 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 18 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 37 5 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 24 7 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xbdd742e6)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x11662526c)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xec5d1254)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1478de)) (leaf 0x2023f47c8e1)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xd65a5246)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x12de544a6)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x1025fd260)) (leaf 0x1ea35469895)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x18c711620)) (leaf 0x1ce38c33863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xcad8e240)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x12363f272)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0xf75e73cc)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x14f86e)) (leaf 0x3a05406805)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xe05b9370)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x13b66f280)) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (.fork (leaf 0xd214424845) (leaf 0x10be10266)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16e2644b817) (leaf 0xb355f2bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 3 7 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 29 2 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 17 2 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 10 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(prev h 35 7 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 32 7 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(prev h 20 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 13 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 39 6 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 52] (by decide)),(inc h 26 2 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xb3d60234)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x10ce12266)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x12781e)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13e6754e8)) (leaf 0x2023f47a8dd)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x121812)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x124641274)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xf85e925a)) (leaf 0x1131c5)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x1706d929e)) (leaf 0x6a0940a805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0xbe57523a)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x117e2826c)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xed5d3254)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x101177) (leaf 0x153ea053e)) (leaf 0x2023f4708c1)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xd75a7248)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x12f65727a)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0x103e00260)) (leaf 0x1b235c698c7)) (.fork (.fork (leaf 0x13a2344280d) (leaf 0x2b3)) (leaf 0x1fa3ec3e87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 1 1 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 40 5 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 33 2 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 20 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 4 1 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 29 5 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 17 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(bitC h 58 0 0 (by decide)),(prev h 46 6 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 11 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 36 3 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨⟨(up h 70 [66, 78, 6] (by decide)),(start h 1 (by decide))⟩,(cycle h [61, 62, 125, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05404805) (leaf 0xb9d6c2d6)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1358ba)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xe75c738c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x14968b288)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xd259d338)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x129e4c496)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xfcdf225c)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0x15222443885) (leaf 0x1548f8)) (leaf 0x720dc1a833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xc4581300)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11e635468)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf35df258)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x161ebc296)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xdcdb2362)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1346614c0)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x108609264)) (leaf 0x3b03e0700d91ac35064058)) (.fork (leaf 0x1aa2744c895) (leaf 0x2023e4788e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 18] (by decide)),(prev h 2 6 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 43 6 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 34 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 31 4 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 19 2 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 50 6 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 37 6 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 25 2 (by decide))⟩,(low h 108 [107, 106, 112, 100, 124, 44] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x11b806)) (leaf 0x3605c09912c25044018)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1348b8)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x128820)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x143856)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x122814)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x13b8c6)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xfadee25c)) (leaf 0x1d636c6584b)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x152874)) (leaf 0x19e23c2780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x11e88c)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11b62f26e)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xf05d93b0)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x15aeae55a)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xdadae24a)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x13165b4b4)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x106605262)) (leaf 0x1b235c64899)) (.fork (leaf 0x1a62cc4d893) (leaf 0x1da3345688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(prev h 18 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 12 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 36 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0xbbd702de)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x114e2226a)) (leaf 0x1c237450861))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xea5cd252)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x1468dc)) (leaf 0x2023fc7c8f1)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd4da2246)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x12ce52278)) (leaf 0x1e23bc768e9))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xffdf825e)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x1887092ac)) (leaf 0xc21742884d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x120810)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x120e3a272)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf5de4258)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x1696cb29a)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xdf5b724c)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0x1d21e434849) (leaf 0x13866927e)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x10a60d418)) (leaf 0x1f636c6989b)) (.fork (leaf 0x16e2644b893) (leaf 0xb0d5a2b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(prev h 3 3 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 28 6 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 10 4 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 35 5 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 32 2 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 19 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 52 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 13 4 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 52 [60, 36, 116] (by decide)),(inc h 38 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xb55632c4)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10de14266)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xe2dbe24e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1428d4)) (leaf 0x1fa3d47687d)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xcdd94242)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x125e44274)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xf95eb3d4)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x173ee02a0)) (leaf 0xda1341680d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xc057923a)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xb215429815) (leaf 0x1378be)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x12b826)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xf21dc34839) (leaf 0x156ea6290)) (leaf 0x4c018)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xd95ab248)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x1306594b0)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x105603262)) (leaf 0x1ee35c698c7)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x2bb)) (leaf 0x16a2944a885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 1 4 (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 14 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 8 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 33 5 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 20 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 4 5 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 60 [59, 52, 28] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 36 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(start h 5 (by decide))⟩,(cycle h [66, 74, 82, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xbad6e238)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x113e2026a)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1298a2)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x10a175) (leaf 0x14c69128a)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x123896)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x13c8c8)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xfddf425e)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x1558fa)) (leaf 0x19231c24847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xc6d8630a)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x11f63746c)) (leaf 0x1e23a454869))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xf45e13c0)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x102a03) (leaf 0x165ec4298)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x12689c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x13f8ce)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x10960b414)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x13225442815) (leaf 0x2023fc7e8fb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 3 1 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 28 4 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(inc h 44 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 22 2 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 6 4 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 31 6 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 19 4 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 51 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xb8569236)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x10914b) (leaf 0x110e1a268)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xe5dc4386)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x146685286)) (leaf 0x4007e8fa1e83b06e07c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xd159b244)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x128e4a492)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x153876)) (leaf 0x16e25c1b817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xc357f2fc)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x11d633270)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xf15db3b4)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x15e6b5294)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xdbdb035e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xea19431825) (leaf 0x13365f4bc)) (leaf 0x2023e46c879))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x107607262)) (leaf 0x1c236464899)) (.fork (leaf 0x16a2644a893) (leaf 0x1fe3dc5f8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 2 3 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(bitC h 36 0 4 (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 15 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 42 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 34 4 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [11, 27, 75, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 31 2 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 18 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 49 6 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 12 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 37 4 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xbd5732e4)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xc214424811) (leaf 0x13683c)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x12a8a4)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x14785e)) (leaf 0x2023f47c8f1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xd5da4346)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x12de54278)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x1821041f839) (leaf 0x101dfc260)) (leaf 0x1ea3646a8d3)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x18c7112ae)) (leaf 0x1ca38c32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0xca58d240)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x122e3e272)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xf75e725a)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x16ced229c)) (leaf 0x11221404805)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xe05b924c)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x13ae6e280)) (leaf 0x2023f47d8dd))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x1338b6)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xb2d5e2ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(prev h 3 6 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 35 7 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 96] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(inc h 7 4 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 32 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 39 5 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xb45612c0)) (leaf 0x1b22844c897)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x10d613266)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xe1dbc24e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13f6774ec)) (leaf 0x2023f46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xccd92242)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x124e42482)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xf8dea25a)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x150870)) (leaf 0x11e22c0780b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0xbf57723a)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x118e2a26c)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xee5d5254)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x1546a1540)) (leaf 0x2023c4708c1)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xd85a9248)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x12fe584ae)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x1318b2)) (leaf 0x1b235c69897)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x2b7)) (leaf 0x15a29446885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 1 2 (by decide))⟩,(up h 76 [75, 80, 108] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 14 2 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 40 7 (by decide))⟩,(up h 126 [128, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 8 2 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 33 3 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(inc h 4 3 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 29 7 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 11 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 36 4 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(start h 3 (by decide))⟩,(cycle h [66, 70, 82, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x11c808)) (leaf 0x13a26c4581b)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11361f26a)) (leaf 0x1c237c6e861))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xe7dc838e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x14585a)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xd2d9e33a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x10215d) (leaf 0x12a64d498)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x12f82e)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x15226444885) (leaf 0x181efc2a8)) (leaf 0xf21dc1c837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xc5d84306)) (leaf 0x1c22844c891)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11ee3646a)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xf3de03be)) (leaf 0x1101bf)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x14c868)) (leaf 0x7f07e)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xdd5b3364)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x134e624c2)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x108e0a412)) (leaf 0x1141d9)) (.fork (leaf 0x16a2644a885) (leaf 0x2023fc788ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 77 [78, 69, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 28 3 (by decide))⟩,(up h 112 [111, 110, 48] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 9 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(bitC h 45 0 0 (by decide)),(prev h 34 7 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [27, 28, 59, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 6 2 (by decide))⟩,(up h 80 [76, 72, 112] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 31 5 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 19 3 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 37 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 25 3 (by decide))⟩,(bitC h 43 1 3 (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0xb7567236)) (leaf 0x3605009912c25044018)) (.fork (.fork (leaf 0x19616c2580b) (leaf 0x10fe18268)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xe55c3250)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x108a0f) (leaf 0x145683286)) (leaf 0x4007e8fa1e83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xd0599244)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x128649490)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xfb5ef25c)) (leaf 0x19a32c4684d)) (.fork (.fork (leaf 0x3043085109211421842083) (leaf 0x17a6ed2a4)) (leaf 0x1a624c29813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xc257d23c)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11c63126e)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xf0dda3b2)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x14a864)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xdb5af35c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x13e8cc)) (leaf 0x1f23dc74879))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x106e06262)) (leaf 0x1c23646a899)) (.fork (leaf 0x13a2644a893) (leaf 0x1c236450899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 2 1 (by decide))⟩,(low h 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨⟨(up h 37 [45, 5, 101] (by decide)),(inc h 27 3 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 15 2 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 42 5 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 9 2 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 34 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 5 2 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 30 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 18 4 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 12 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xbc5712e0)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xc214426849) (leaf 0x11562326a)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xeb5cf252)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x15069928c)) (leaf 0x2023fc788c1)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xd55a3344)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x10aa13) (leaf 0x12d653278)) (leaf 0x1e23bc748d1))) (.fork (.fork (.fork (leaf 0x820fc1c831) (leaf 0x1308b0)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x15787e)) (leaf 0x1ae34c2b853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xc958b240)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x121e3c272)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x12d8aa)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x14e8ec)) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xdfdb824c)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x1408d0)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0xd212423845) (leaf 0x10ae0e41a)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x16e27c4c897) (leaf 0xb1d5c2b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 3 4 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 28 7 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 45 6 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 10 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 35 6 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 24] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 7 2 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 32 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 39 1 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 52] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0xb65652c8)) (leaf 0x3605c0a013225044018)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x10e615266)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xe3dc024e)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x14267d284)) (leaf 0x1fa3b46e87d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xced96242)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x126e46274)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x12e8ac)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x176ee62a2)) (leaf 0x13e23c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xc157b2f4)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xba15429815) (leaf 0x11a62d26e)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xefdd8256)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x157ea8290)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x12581a)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x130e5a4b2)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x105e04262)) (leaf 0x3d86f0d81ae3184b056)) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0x2bf)) (leaf 0x1d232454889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(prev h 1 6 (by decide))⟩,(low h 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 14 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 41 6 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 33 7 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 4 7 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 30 3 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 18 2 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 36 6 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 24 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(start h 7 (by decide))⟩,(cycle h [68, 84, 100, 116] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xbb56f2dc)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11462126a)) (leaf 0x1c2374688a1))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xe95cb252)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x14d69328a)) (leaf 0x2023fc7e8e1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xd45a1246)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x12c651278)) (leaf 0x1e23bc5786f))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xfedf625e)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x1857032aa)) (leaf 0xf21a42c849))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xc7d8830e)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11fe3846e)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xf4de23c2)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x14d8ea)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xdedb624c)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13766727e)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x109e0c416)) (leaf 0x1be36c6989b)) (.fork (leaf 0x16a2744a885) (leaf 0x119882))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(prev h 3 2 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 28 5 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 44 7 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 35 4 (by decide))⟩,(up h 119 [120, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 6 6 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 31 7 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 19 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 52 1 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 38 5 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0xb8d6a2d2)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xba13425845) (leaf 0x111e1c268)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xe6dc6250)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x1448d8)) (leaf 0x1fe3ec7b8ef)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xd1d9c336)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12964b494)) (leaf 0x1e23bc758af))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xfc5f125c)) (leaf 0x1be3446788f)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x17def42a6)) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xc3d802fe)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x11de34466)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xf25dd3b8)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x14b866)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xdc5b1360)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x133e604be)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x132834)) (leaf 0x1f23846c859)) (.fork (leaf 0x13a2644a885) (leaf 0x1fa3b46e8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(prev h 2 4 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 9 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 34 5 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 21 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 31 3 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 18 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 37 5 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x11d80a)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x116e2626c)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xecdd2254)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x15369f28e)) (leaf 0x2023f4788e1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xd65a5348)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x13d84a)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x102dfe260)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x158880)) (leaf 0x1d638c35863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xcb58f240)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x13a844)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0xf7de825a)) (leaf 0x3883906a0c818a30842044)) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0x14f8ee)) (leaf 0x5a09406805)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xe0dba24c)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13be70280)) (leaf 0x1fa3ec7a8dd))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x10c611266)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ae2644b817) (leaf 0x11a804))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 29 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 46 5 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 10 7 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 23 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(inc h 20 4 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 13 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 39 7 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34b45eb4d299a4a34a46994d2d9a5234b445d4d259a6e349444d4d299a4a34a444f4d379126225469acd350e9a0f943a54d3580e61d241f5874a9a6722dc46088c89a4b34945ec888a9a4b349467a887a9a4b3484692886a9a4334c469088589a6321444298d279a4e1d341e183cb0e9201443a74d27809a01543a483c70e9d34be6918d2f126d348e4948cff125534be6978d2d1a52249448a88c11a46232c45c88bb1156227444a84010e95348e6358d2f1a42349467a8d2917b224944608927121e34ac47d88e11a4621644358d2710f6222c44f4d2b922a244c474879f11d5349e6908d2519ea2f6448a891311c2238c46788d1119222dc691885910d621ec445889b1126225404e84330e99348e46888cf122a244c4288853013e10d43a64d2f98d634bc4884c6b920633dc4824d2f9a5e34a469688ff120223a44758c6b113a22ec5eb88e11a3f233c3ce88d097af23044654c6b91d623a44498799112934b66948d2d114534a66948bd9111934a66948cf510f934a66928d2910d934be6908d2e9a4b3484692885a9a43348467988469a4334846788d1d106220cc4138829103220143ff877b100134be6978d251a5234b45ec8cf511ce230446588e511a2233c42d886d10fa223445188bb113a227c4498895111621ec435885910a2214c05084390e9934b66968bd9111d34b66968cf510fd34b66948d2d10dd34a66928d2910bd34966928cf3109134966908d25106d34866788d21103533c64098cf1102934be69788c1119934be6978d291a5a2f6467a8cf31a4222f445f88a9115631ac424885f10de21fc44788a111462254446887d10da216c4238bd7103620c441484030e952f5e4098bd7102931ae6928d21106a20dc414881b18d62052697cd2f17b233d46968d2919e634946908d1d114a229c449888f10fe21bc42e885f10a2212441a8837104e207401087ff100934a66798d29109533ce41f8cf3108134be5ec8d2f11212f664418cfd110934be67a8d2f110133d64398cf510e934be6968d2f10e134b66968d2910c2218c428884b107e2f644204d2f9a5e34b44324d2f9a5e347c4274d2f9a5e348c41e4d2f9a5e349c4124d2f9a5e34ac4084d2f979e2f343fe4d2d9a3e34a44264d1f9a46347c41d4d239a4e348c4114d279a56349c4074d2b979a2f2c3fd4d299a3e349441c4d1f9a46347c4104d239a4e348c4064d2797962f243fc4d259a3e348440f4d1f9a46347c4054d2397922f1c3fb4d219a3e34744044d1f978e2f143fa4d1d978a2f0c3f94d199a322e4268dcb8f1a331d845c64d0d9a1a29f268bcd0d14f534566868a789a27343453b4d119a1a29d2687ca731a1b1d645384d0b80121efc0054d0980121ef40054d0780121eec0054d05800a1ee40034d03800a1edc0034d01800a1ed40034cff80121e840054cfd800a1e5c0034cfb80021e4c0014cf980021e440014cf780021e3c0014cf580021e340014cf380021e1c0014cf180021e140014cef8ec61d6c3b94ced8ec21d643b84ceb8eb61d8c3b74ce98eb21d843b64ce78cfa002a672c67b0015338e33c800a99c319dc0054cdf8cea002a66ec6730015336e338800a99b319bc0054cd78caa002a66ac6530015334e328800a99a3193c0054ccf8c9a002a666c64b0015332e324800a9993191c0054cc78c8a002a662c6430015330e005864100113306005863f001132fe005863d001132f6005863b001132ee2f98006997317c40034cb78bde001a65ac5ed000d32ce2f58006996317a40034caf8b9a001a656c5cb000d32ae2e480069953171c0034ca78b8a001a652c5c3000d328e2e08006994316f40034c9f8b76001a64ec5b9000d326e00385b70009326600385b50009325e00385b30009325600385b10009324e00385af000932462d08002991f167c0014c8d88f6002a645c4790015322623b800a990f11d40054c8588e6002a641c47100153206237800a98ff11b40054c7d88aa000a63dc3d3000d31e61e8800698ef0f3c0034c75879a001a639c3b5000531c61d9800298df0ec40014c6d875e000a635c3a1000531a6181800898cf0c040044c6585fe0022631c2fd0011318617d800898bf0be40044c5d85ee002262dc2f500113166176800898af0bac0044c5585d20022629c2e7001131461728008989f0b8c0044c4d85c20022625c2dd0011312616d8008988f0b640044c4580120b5c0054c4380120b540054c4180120b4c0054c3f850a001261ec283000930ee1408004987309fc0024c3784fa001261ac27b000930ce13c8004986309dc0024c2f84ea0012616c261000930ae12f8004985309740024c2784b60012612c2590009308e12b8004984309540024c1f84a2001260ec24f0009306e12680049833092c0024c17800a09240034c15800a091c0034c13800a09140034c11800a090c0034c0f800a09040034c0d800a08fc0034c0b84620002604c22f0001301e0958000980b036c0044c0381b20022600c0d700112ffe06a800897fb034c0044bfb81a200225fcc0cf00112fde05c800097eb02dc0004bf380ce00125f8c06500092fbe031800497db01840024beb80be00125f4c05d00092f9e02d800497cb01640024be380ae00125f0c04500012f7e021800097bb01040004bdb807e00025ecc03d00012f5e01b800097ab00d40004bd38066) (q (ReplayFast.packedGroup 6 0x3a4478ac06f0e913bc6208874a9def3bdc7784f1388be1d32788c327063a1c5a787c75f044a1e041154f0d8e9e1dfc0924f0b8a9e155c3aa81330ea53c2603b806d1e0f0aa41568ce89e0b05943a84e71891e39c2781c089011e33a2780c6950b4e1aea77fc755032a2fc40cc4efd89ae134c6708de09df71d4409981649df3161c2c6876a9def06c42a887549deb117c14d8e909de706b40da87571de315643a94eef80a602a2776c5d30bb233aa775c757018a0722774c7410d221c42773c28705520b3a772c0971c8e33a2764cec90da61d4a771c753028605ca770c5a70b5a3b7e110875e9dbb1f7435d4dcf8c0e373a76dc0f319d93b66228874c9daf2ffc6764ed58632077c70f4ea18ece1b4c7428ea09da71b9c1b487669da31b84767c6810e313b360ef86690eb93b2e111875e9ba7374c0cc4ec79d8e1de46ac4ec99bca0cec3b24ec78e922f945f7802a9d8b02cc3a64ec388321d2a6adcbe517de356c3a54c35983a30d4760cbe519d13afe3a98eb309da050c3aa4ebd8cd2199c3ae82670ec93aee1568dbe9d733a1473a8dc89d6b0ab41648eb51d6f16a43af4eb584720b22759c1710ea53ac61a987c106a13abe33586671d5b0d443b24eab8ea62f9c5f181709d53121c2694ea789c2139c752c1970ea93a8e693804b1cde1d7a750c5570e513a7e3af82371d3b075c1104e9b8ebe088c3d982269d331d9c0d283311b7d3a5e3a6844f0f8a113274ac74f024204a45fe8c5f19d93a4e33287649d2302a43a64e8f8ea613842af85269d1b06940ce81a70ece1d5437287289d171d9c372854f0e621ca2744c2030eb93a1e3a6844f0fa21142742c6a30d3633ba741c31d063e141a740c41b08461daa73fc1a1039d37be24f8dee9cfb1d3c1e48e7b8d32134a73cc7570e8e15aa73bc1a1039939d635286a119dd39ce0d681a11ca613843aa4e7187de141a737c74f0d2a134a6f8c7531be2149a736c3ef091e143a70bc6111c2d39967328b169cc7398c5b14e6b9cca2c62734ce651635399e7318b649ccb2c4c6818b149cc72d7c6848b609ca3394467584e50a1d38362618e0c9cc306943a981a5034206b43aa84e10a4938ae7158b2a9cbf38ac5964e5d9c562cba72dcb3b056a2cf272cc15f0ea1395e3a68e5119d6107c2254e559a0e0b7a729c5450ea939461ee83f119d5393e0ba87529c9b340418d82529c971d4418e815e9c9308243ae4e478856026c3aa4e458eae117c2b54e43885e10c46754e41840e1d7271fc54d0ae1333e6d78ccf0cba33ba71ec5570ae138ee26b874e9acf1d543a984f11acd38e625480f10ea538de09887570e8238d622f856a9c67040418381229c63341c18582de9c5f17dc3018cea9c5b1d440bd81331ac538ae5938d05165138a61d384810971389e234856a9c4b0c9c711c6c50ea138862658dc69c3f0bc416f4e1d834a0742630c38918c20e3270dc13302d138663028e178d321c4270ac61d19d5384e2fe860d19d5384665783fb19561d4c0d28e0f8e4e1d9a706c4bd19dd382e270875503423552704c75109c21432703cd3507ce0f84702c0a91c0701243a44e0189c214326ffc7670e4632d43944c5598aa33b26fec0c708c61d326fdc2cd0f660b226fccc7519d537de6558cea9beb185c6754df399d613941f985249be336f46f7c4a719dd37b63b3871b0c461c9a6f5c6e30e4d37a60ce81b11ab9379e25f84c719dd379636686c90ea60cfc3b34de387921d7a6f0c499090633ba6efc6bd0e31377618e83270e31376e245847d19dd37663a780eb0241375e1af86f50ecd375607c8dd3820233b26e8c7550dde10c42a24dcf8e9a182430280ad1b9b014c3af4dcb8d021bb438d4dc9871e1d9a6e3c4cd01fa33bc6848cec9b8b09ac1328ce89b87058c3a84dc187ce103a6dfc38d0ecd36f63a9849f09c6149a6ddc751091e36e61f385069abf1d5c6af856a9b6f03140648db58ad61d5a6d9c7451b6303143ab4daf8eca1f8c36f4dad84161d726d5cbc117a134ce6998af29b5334cc5784da79a662bba6d2cd3315d92f5e5eb89b49b472f5c4d94da197ae26c26cfcbd7135d36765eb89ac9b372f5c4d54d2f9a5e2522691cd231269366669189329b2f348c4984d959a4624ba6c9cd23125931ae635890e9b2331ac4864d8f98d6242a6c6cc6b1211362e63589069a5b34b447e4d899a5a23ea694cd2911bd361e69488dc9a4b349445a4d859a4a22ca69bcd371131360e69b889697b32f644444d8197b2221a67accf510f135fe67a88769a4334844344d319a62215a6becd3110a933ce67988449af733cc4214cf199e220626bcccf1102d347668e88069aef34744024d7597861fc26b9c75b0afd35c63b184f29adf1d6c1cb4d6d8ec20d026b5c761065135a63ac82189acf1d840a34d658eb200726b1c1670ea135863a480290eea00aa6afc46b0e9535762b887569ab70e9c1d68d5980621d226abc3310ea535563aa835d01f205140cc4d5389c213b46a8c1730ea5353e3a88d4d890e141a6a5c751034a06843a9875509c2142a6a4c0c50e961d341d583e1081d351e0ce81729a8b07343ab4c21858e30841654d438eaa10a437785409a8312842558cee9a7f1d740eb8237040534f63ae85a70b5a1d7c0eb82029a77181c3884d398dca1c52699cae919f62baa5ebc9a719f226a2696cd2911c6) (ReplayFast.packedGroup 6 0x3b266938049089a1f542254fe18c223f827decd2700a6112266accd519dd351e6a387529f6b0cd41ac4fdd82f206740e74c9f9a1233ba7f0c68f0e393f9e6438cee9fa71a3c3af4fdb8ea213941ed850e9f9b1d947e6874b1fb6175c2e887d70e7e3f4c0bf875102fa1d4c1b787c306e23f9c3a68fe10ece327c38586c11fba3f9478e86171e5a33ac20c84e5096e143a7eec0c51fb9390e247848709261d243a780490245327e39f871d1b761a4464f874900921d3a7f0c7651f9a05fc0be87531fa63f6c7f3874b0bae174439f836f0f860dc41ad835d0eaa3f8438e8e090d16390a7f0c17d0ea605fc3a8875509c21d343a585d70ba21c2c3608e430a1e03147ee4dc79bde12e2721c17d0ea605fc3a8875509c21d34247848709261d243a78ed50092376409181c11c4202b472185409fcf1d2c2eb85d10fae1d441b787c307c23f9c3b3835b06ba1d542708fc10a1e142c73684530a8211fc665848709261d24693874f1daa371c0914fe78e961d441f085d70ba21f5c39f87c31fce3f847da835d1e3a3f947de86c10a0d3ed63aa84e10aba3fa62148e529fc31d2c3a883e11e5a394425b84189fcf1d2c2eb85d10fae185c3a5875107c23cb472884b70831327e347870b1b763a7c3a44fdb8eca3f340bf874b06de0dc47ed86910d1e1c2c3a78dbb1faf3efc3a44fdb8eca3f343a5817f0ea209cc0be87531fa63f6c3a683e106da0dbc3e183711fae1c1464f86c11fce03340e08449089e349c7f08fe909ca138c270875506ba0d843b38e851f6a349c3a78125024203e40818ec919da03a4625874907823b7a764c76504e634241778cef06ae19fc7648cb9194633aa7f4c7510a1e39b42438dd90e913f866938751046e3cdc7f0875f1fca0f243b3812106ba124c7e187549fcf1d941638fe705993f6e3a8836d0eca0dc406282c7059a08dc3af868f1fba3f6c38286c11fcf3cdc7f2876706f60bcc1ab4fe58ea23a147de8fe389c6143a7f0c7510e9e121c79b850f09b619642718fdf99c233ba7eecd3507c2381c748874f1a4e3aa27edc2370ebe1a3c7eb4fd98cc23a127ebc7510f861c74285872d09c23f563b38f2386ba1d526a6cd4d0ea13f4e3b28fcd02fe05f43a9874b06da09cc1b787c306e21c343838c9d1b761d247c78fcf1fa233ac6518ca71fa61d340628f2305e60d5a7e9c75107c218446a78fbf0e9d3c8e3a882cd06f61d9c79187271f7a141c286840d0a2612e27e8c5ff0bf61d343af804b1d3d3f3e2e88e2e9f1f1d442728f8e9f9b0db43b2827305e60d3a764cec906fa1caa7e5cc7718f2394a7e4c74f09120efc6c44fc78b4e1d7c0258ee09f8b01ac6744fc389c2143a770c5a71dc2075c3af4fc1883e10a46754fbf8ebe013c74f4fbd892211fc7424fbb81c61d227dcc39d0e913ede6938fb5877e0f2474f87489f67069c2b187529f6312342438e58986730cc61f80b0981330243b44d8989a61d3a696c74b0826104469a8dfd0faa3a426d8c7411b6135de3a784bd09b534761f18f2c9a57024c6744cf39bde149a698cf070ecd31ae46088c69a5f34bc691cd2318d6349469b8bd919ea34846988cf319e220b44148827075a1d2a635cc6b1a5223044634c6b98d6248c6c889211a5623da678ccf11a3a35d43f787ed1aee1ffc3bb880098d731ac6968d8711a2233c6c488e90f3a23aa7d7cfaf0eaa3ec43ab8a4b034629227d7cfaf0ece292c2b08a489f63292c77b8a489f5f292c7798a489f5b2c246808b0a9f573eac3a68b33053a2cc27d5cb330c2a2cc27d4cb571a0e2d627d3c66b16cd3e965b68d0b16dd38965d48bab1c4a3e8e37887549c4b2eac7698ba89f432e4c7d087651c4a2e527d0cb930d7e2e527bacb9b173a3dd47bfcec90ecd3dd67ba8f7f0ec93e7e09981629f3b0a6c14e87149f3704ec0b04c218e9a02b40548795058e0b2c6108c191f3330ec6744f97805e1df40164f9594fe15e45404f3f802600343b44c11982e30546088f3e9f27038c0914f918eae03340e54f8f87b6142a7c6c3570f4e0d3a7c5c5250ea538fe3ab87a71c7e1d4a7c4cea90e9d3e1e24384d29f0b072c3ab4f839a0a33aa7c0c4e702861d4a7bfcb9b06662e727bec435086e3c6a7bdc50f0ea13de65dc8bba9eef336c6708eb70d753dd65cd8de517393dce30887149ee31b141b987189edf06643aa4f6d88261d2a7b5c1f10ed13da622184411e353816285850d1a6a1f2c7024eb784723ada797cf2f0d753d9e1848cec9ecb04dc6744f6391520ff44554f6182521e2c0934f5f80ee094a7aec94b095225327adc4a50ed53c363a78f0d024d3d660bf87649eaf0a2c14a8ce89eab1dac25283a509713d4e1cd87489e931d9c7648f489ea309bc3b24f4f82fe199c3b24f4d840a1de46d64f4b99e634c2793c74d00923c9a7a4c7290ecd3d1e13782c69e8b0e9c1cd4f4394fe15f45404f4195222a4c0f581f50ed13cfe3a68f0319d201ac0574f3d9e720a241498f0719d23cee13182c89e730b2c16382691e0d3cde79786ba9e433c8478d4f35984a3aca799c06b00ea3c1a798c74d1d2202b403a8f029e5f08f476e875c9e5b0fcc1fd8cea9e570d9c6744f2980963c9e0378e909e4b098c1348f029e471cac3b34f218ebe1f242ce4f1f899a040c3aa4f1d8ece1c943ed872a9e37166c3af4f198342068c39287669e2f))) (q (q (ReplayFast.packedGroup 6 0x346268dcb891a3540565a890149a6f2d3c80a501b9602406a6cdcaff203534ce5738d32a08b2b946994da995c636a2821cae11b51369e56f8da6a0632b746d34da595b63692817cad91b49403e8078a969aff35fc543500f9afe2a0a686ca6f1a1940de5368d0c9a2f29ac68b4faf94d2345a68aca671a2940d65328d149a27298c6894d1194c2344a810d0211a21343e52e8d109aff35fc68750219afe297a811ca392045407e51b9022a04b28d4812500d94664092813ca31204d39965179026a07328b481c503b945640e2735ce6b207540ce513903a9aff35fc8194e6b9afe28a2814ca11205139a65079028a05728348154e2b941640aa816ca092059397e503902ca07f281481f5041940640fa72ece5d208140f64ff90409aff35fc81e4e5d940235fe6bf89e29f57279c6bfcd7f139140666bf89cc97af268c5eb5017934a2f5a6d1c9a11b45398e4cf8da29b4326746d04e67933636826cfc9991b3d36764cb8d9e9f4f3e9c6ce5047932636726bfcd7f208d3e9e4ca8d7f9afe25e2809c97d1aff35fc4b14fa592ce35fe6bf894ea023254c6bfcd7f127936566bf89409b33247c6cc4d97923a365a7d0cfa11b29364e48c8d949aff35fc6c94fa19afe246a6c8c8f91b21402647b8d909b1f23d46c74d8d91e6363a7bacf751b19362e4778d8c9aff35fc6c54f7591e235fe6bf88d298d735fc46b4d259a4a31aa6c2cd8518d535fe4618d7f11593d2e6bf88b099e333c47a55049a0923d2a6d5cbbf1b5535e63f68d78a00f1fbc6bc4d199a32401a68dcd1b1ee9346668c90089a37346c7d05015a02a40427d4cfa91f49405680a90129f533ea47d35015a02a399a7d4cfa91cc540565aa90149f532d4c7d4501ba036405a80ed01d20313eb67d68faaa037406c72e501da03a397a7d6cfad1c55406e80d8b24a03b40745914fad9f5a2c8280dd01b1cd1407680e8e6a9f5b3eb4732501b960e406a80ecb0520393eb65818fac9a1f296c6875023a0464032812d025203d409e8139020a07340e481a503ba0763eba819d033144a40da81ec9fd20792f5e5eb900e9b47368c8174da19b4240c26cfcd9f208536766ce9044a08f411c4c88d9a9b27245c6c94d8b91da362a690cd211a6d35fe6bf8d829a4334845ec4d7f9afe3602690cd2119e935fe6bf88671afa20ac6bd4d799af235d44014ed39da63e8a86fc2711fe33fc43ae4ed5977a2efc6d54e059c0a1d427c3cf870e9d394672887509deb11ac77a4efd9dfa1d3a667cccf0ec935260668d48a0bb41743a74f5f9a023d7a78bc3c91e2d3fbe1f08fee9fa318047e850018d224002683cd071da93a8e0248ea29ce339c43a84e6d9cda1d4286ece7f0ead387e6838e1e9c4f389c3ab4e339c661d3a700ce010ea134f62d58d3ca1b734d403c4f979f2e1d227c6cf8d0ec930ce619874c9d633ac43b24c6198c21d9a86cc19b0ea9435e0ca8754a1ab15243aa50d38ade1d5a868c4db0e9d433e26c874ea19b13543a750cb89ae1d3a864c5730ead431e2b68756a18b15043aa50c38a861d52860c1230e9d42fe102875ca17b0d3c3b250bb8e421d9a85cc44f0e9942de0178748a16b00ac3a450b38a421d4a858c5470ea942be2848750a15b14a43a950ab8a4e1d4a854c5230ea5429e2868750a14b142c3a850a388961d326b6cde51ad9428668285f4a13f16643af509d9a1619fa84dccfd07a9426668185ce99ef33dc05d509787161d9a84ac1930ea9424e1c88766a12316743af508f82c21d42846c1290e9d422e090874ea113073c3ab508786ae1d92842c3550ec9420e0e48756a10307343ab507f89ba1d3a83ec44d0e9941ee224874ca0f30e7c3a45077815a1d3283ac40f0e9541ce20b874aa0e3141c3a8506f815e1d32836c2250ebd41ae6808252a0d308a43af506781561d32832c4150e95418e0148748a0c308dc32f875c9c43041c710505f827213c43a94c898eaa321c6448546a0bb038c0904dd79da6375c3aa505b8e7a1af438850598e6a3f6435d50579a0216fa82ac19d034a414e3aa90518dca1d9a827c6a70d521daa7bfc76506623fca6f2cde51efd353e3a883e11a9d33e667c812ca09b1cfc69d504b89c23afa678ccf1105d4126678882ca08f26dc4dc5045936e26ea821c9b7137941065098a16a07f284c50c503d9426285281dca3b147d40e651d8a40a06f28ec51e4faf9f5e293a81acfaf14a140ce7d78a4c9f5b3eb45864fab9f562cd27d4cfa916b53e9e7d38b689f4b3e945b84fa19f422e5a7bacf75173d38967128baca06326dc4df502f936e2702816ca13143540ae5098a1ca053284c50f50279476290a812ca3b1489408e51d8a46a0433ebc529501f9f5e295280ecfad161d406e7d68b10a0333eac59b50179f562ce280acfa916b9404e7d38b6aa0233e945b9500f936e270a806cfaf14ad402e7128bae9a47348c4a350099f422e62803cf75174134be697895ea00b13242608cee9bcb0ccc6f28764a0070c4c18a8cec9b9b1d3c349868f1b9a048a800c74f0d261a3c6e681209fff3c0c0cb4ffd8e9a0a3c04780ae9ff7123c24387490e9e01246ec4ff98a1e1d427fbc75100ea370a7fac48f0e913fce1a987649fe317843a54fdf8e9e362426b8c811fbd3c5e3a68d27078a3c5a7f7c7511a6a0f7c7dd815e9f9b199c7e64fed8bfe3cb27f5c3a70e91) (ReplayFast.packedGroup 6 0x3e46764c89846e47826e3c48f1b8d335666a8c891d1a335c67751e19db6181c16351df85e20c8c0729158a3bb2b043d88abea3b7330c82c51d98e92013c84551d78d363d228eaca7f0af62a028e9cac1157e084c1068768a3a33dec27191cf8cb2198467751cd952607bc54851cba3563c0c83b51c99b9e38bc8e3cd031e0547166938edb2375470e3e784b8a383189478e4dad843a087c6d651b79e0646da8dfd155091a1d3a8dec74f232236248ddc4471d2146e6748879d016946de762878920dd46d624084950cb233ba8d9c4b90cc237ba8d8cf03212946be09e8dc2a35b3b6c30286071dde1d7a8d5c28d053e33a28d4c6eb0dc245d28d3c1a10ecd469682a81a722f133566448cd4a347124423f8ceea3430784831519f9582084455f5199885a46628cec6e50e2d466e1438ce89db71854309874d05321d7a6a0cd411a163b6a873cd13156a2b3c8218d2115622b2c87351999dca10848cbcd0319d546563728718a327317483451919a4e04746c4518fa0aa1c628c6cdf51c1d462e7728ea4a31304dc6b151878d0e1a5c6774fb39f661d9a8bfc4af22fd46166148eb2a30731e46fbcca919d532de65b8df6a3032cec59e82ab055e33a28bfc4ad19dd45f63728716a2f704e409990c4a2f304e40998e5298c7318c836500396fe400c5be5177860e33b28bac76722e706843aa51719f821d54675813308423a928b7c42d084233aa8b6c755027603e47b7516b8d021a2c6f751699b02402a8b3ca7f03b22a028b2c977020625d28b1c1d7009e418a8b0c6eb0d0a1c62771c75109c611fc8534f5b89463d6a6a9cd531dc61d528afc74d1e0641ba703ce0707c21d328aec7531e5a33ac27790aca2b7153c7858755036235428acc1d51ca9455e26684cb19dd455624980e70ea13d367a6875ca2a71d341df915187be41ea8a7c977200a25d2701c3e107ce380c3a6514d938a3e044e3514b96fe39d45be5149856208d41674f538e92349c0298f530afa1d7a7b5c1e91ed537d630d8df4a28f41948a2c07f00fa33a276dce391db5433e3af804f1d39448e8688d772245379e1dc8de7219d450e69a806f1fd641d28a0c8d10122233a89fca9303e62a4262cceb318b2393a74ece9d0ebd44f67428f48a2771d4472c87a3211d44e66418c7f215537de63b8df69cdf3c5c7374c218e9a014c11b8c20a0f31d247dc87c920f1442e693910aa2233c5c6c4513384ca44ca7d1c3371d5943a65f18ce8a0332cec88f8b3c9cf70f1473d4d7b9a6a01bc8384d7d878a39ba88fc621223d3e865bf86ab16f933c68088cf11b1a365c4a18fa11b2625a48108d9d1afa36644a2895912de348c697895d12e22f5c4c38e631af640644c18e6713b2275487489f113da27a480f902b205a40fc81b900d1cca40ec7d18faf206a34445468a8b15122a8454e8a99156e2acc5579045159e2b2c88851379e8e1d7289ac2cd06f6421a899c2cd1852421a898cf25225544be0ed906aa25b0b343d682caa2573cdc163512983be3952893c7371d0a1aea892c689098638ea891c4c319dd44860ee8ce8a23f187c675511d97b6003c3b4511b8eaa388485851199582162c55f511395462a7c8719112a22f1d7c1fc8f2d0ed632e465991158b463c6a889cab715662b345649111a086439e8188afd15f6439c5ec8b4d1a6d3f562a685571fa9443e69384d1218144360c79076a2171344845510980d201c4674510786723fca882cf071b8a0b32881c2730bbe1d92880c3bd0ed543fe5568ac6a1fb2ab45614d21950a2a52689ca85153539ae7358d129a1f39ac6875033a066343a81fc9e5207d40f64f2903c9f4f3e9c4e55047a08e272a874cfa713a13e967d2897a9b2b25944bd4fab9f4a2602810c965130135fe49f89509b2724fc4ab4f759eea364a6c5cd8b1b25403e8078d7f204239ae7358e5d9cba3eac80cd0191f4f3e9c809d0131f4b40447d24e059c0a1d32808d0111b2a3e867d08f7598d63dd27eecfdd0ead33c667890e8a09341246904d85a0923612692d0491a4943ee82490e8a01f41248074d7fa09235fa810d049204139ae8248e6a9cbb412472e4faba0923eaa80cd04920313e9e8248fa6a02741248094fa5a0923e92808d049202136568248d949f4341247d04f75a0923dd27a5d0491e9531ae8248c6aa1d7412487550f98d62160a87bc6b1073143d637b8580a1e71bdc27a50f1856e086a877c2b700f543b618b801e9a530dac1a14d259a4a34a2874cd2511b143ae69290ea9b0b36148744f4b9e962352690cd2111a943ae7a588daa1d3348446d4c6b9a4231aa805d00b176934665c28d189b032e0c68c5015a02a2dea69bcd3716f5406e80d8d809b37366c6c050e7a0362d12872cd9b168934ce5698d32a08b2b4c82250e395a24112870caa715753e8e5528abaa0472a9c55e4d0d9a1a2a3a81bd037151d40a681490229cd339a4811501fa052407a6bace69203d35ee4ee89f4a013276c4fa4d9193b627da5ebc98b17ad405e4c590169a5f34bc4b94d879b0e3642694cd29201135f66c390089e973d2c4624d219a42231267acbb7177535e63ff8d789b0720046bc50079002401a7d4cfa916f1407680e8d829b0340745a34bd9a03a2d027d6cfad167d360e7d68b429a4334844574d259a4234927a5cd211e95402e5d3900a9c4b2e947124d199716)) (q (ReplayFast.packedGroup 6 0x3c0a611d0bd18464212945d28b23854ace6f2816f21513d7e192826b0522078c7af52b191a2233c8f38ee50ea9489e81d9039144640f49519226a55f234472388cea55b2d2c7d48b80a4bf1d246c18019200d365e6cb925e9f73075c0ec87490f8a3ee2955c1e70e914a8e4bb84c512e9406e57e901b17b24a8a954c3e319d54a9e1c382c8a2cf0a1c15482caa3e347c48b38748a54b01b467452a3969a34da8bfc94d22fe252a8c6c7670dca463294fc751253e33ba63ad07518ea3bc28a6c9c5138e45342768754a54325dc4ba84c502161d5294fcde1253b13a4853529b8ea642b43ed90a8a53337bc8e14fcb8e5e3ecc82a819d1c221d5469c8fcb1c5d4a5e3a58ef10faa3db294ac5171ef54a4e25184a51df237ba948c17d23d5471e8e38ceaa51f17ec2c490a0a51b1d4c27090aca5174344331865b19ca3f9a944c7150e2246a43609258a50f1d2c1f0846120e93e0e1fa8f82a5070a5492b8f030d864a0c796527ba4f63b12942c265055a0b22941c75509c23742940c3fb0ea549fe3b28265065e3ab293ec713099e42c2647cc8f214149ee14a8f02a4f3494418e8710a4ef0cc475952718a9a153c9384f8387fe3e0c8a252758c620b1a939cd3507c2370a938c7671efe1d4a937c7670aae1d4a936c54d0a9e1d4c935c3310ecd3d9e1828f66a4d30f243a752678a02358a932c3df0e992fe63a981351ac62fe46a85261a4c241ea931c04f0e91498692a8ed89b333ecc0e84bd79c2641f262acbfd18a933c63728e0ea3ab0aa416650e79d6e169c1634d658ea2038c9124ebd9d7a359487351139d7a359488951bfa37e35948ea8ebd19e140766b2901ca01f46fc8ea900e9cbb46fc8ea8e5ca02747548df9012a02346fc8ea90109a5f34bc5eb50179a5e405a824d1d5209136168ea8d849e9747547a54c6ba3aa31aa875d1d521d53eae8ea91bf1f55364e8df8d929eeb47547ba4d259a4a366287dd1d521f5366e6b28d9a9cd746fc8ea8e6aa037359480d50159d7a40526bfd1bf1afd34de75e8d369f533af47d450e59aca43925eccd6517b13eb66b28fac9f4b47548df8fa49a1f47548df8d0e9f4f47548df8fa6a4bf46fc4a1525da37e2512691cd2312b9496e14c8fd324ad489691287509e2b3c542438750a4b33ecc6f78cd50ea5495e14e829b0e21495663b8cb319d539b63a884e11cd9494e34886932115494635f83270ec9493e77987670aae153c3a98de90ea949360098768a4973ecc74790ad1ca632bc7e0524987c24292923c74d1f8242e26d7c7650baa1b2c6d752458e5a1d9a921c04b05463a4262acc6518a949063a8831d02fe3c1291fc4871bb143161f7848f0a2148f63a583df2479430e3aa90c30fb2431291ec3a720e948ee560858f157d2f7685a8d6117ba1da26e0c74b074e370291cc51d1de1485e90b84e10ea1359e2bb9056a1fb477487e4bfb97f633b2876c5ff1b0f1bbc38a4d1f82f23bea82fc13f20be1d52697cd2312c234ba692d1d51a4a23ac4748d1f1b0d477656a91dd15ad359658e90df163d3af65bb869316e9348e69191bf927246fc49d51d58e9620a41d688269b0f43ec6c35167a2ce47543ae4c3d996233aa8ddcd27237548861d59074a4571a1c8c38ddb24553a2e7a7874f0cd21d7433387650e963a2c347875f244209bc90c52218d02473c67f86670eca19a43ae868f0ebe477c91180531db61a4c3038dcf235a3c9c69a807500d61d24714848122d6322c3a98fb903b23b2c9108c3d1d5e3af46744e21a2ca38843aa4c85812610bc6748d031c5d48de2a785749d171a44745866b0cce3d3c33490bd0eca09bc3ae4e8b9d1633643a792370ea61a4c347875f00a645ac3338f4f0cd2473c3b2875d19fe0c8c3a592231c5212e43a491bf08fe321403781d71b9a358c6b090b517ba2fcc6b290ed0292359c0c48e8d016a46ac75e83351d5d3a2e745866b0cce3d3c33490bd0eca09bc3ae4e8b8cce3c443b252378d2248da6e9c7af210948de3a7923702f21acc33386690eca1d743478ed320aa1d7c840826f0cd21d7433387651d5e374c6f283311d1548de0bc9237247219ac3338669217a09bc3ae52398cce1d9291bcf110cce1d9291ac8a9228a22aa919cccd19dd48c66f78e289e2b122478a8fb0a45f29fc0f08a809fff3ffc3aa522d9e06435a915cc8720fd48a651181911441489e6ca9046a44b01bc72c522380a60e9c7dd921d875648743ae52218ebe0ce419b8ce9235633b41078ecaa43b0e9c90e50eb918243aa90fcbe91d6548763a4806f24370eb41d3874903ae418a836cecb0f5241b290cc23705320b1a90bd05f09c2358a90ac7551c1a42c2909cc511aa1484609c84fd1b85483e2448748a41b0a8c3af4fb39de63eca905c1d90eb93bbe1518eeea41313ac8525207877e125c6c44e9586163a52902c13b240703846b1520189023a1282ec74f009e41728ffc10321ad47f66329096a3f713846f84dd3a2da374c7d1c2ef1f4547e6177832d1d59335682a819d19a9466e148919a99131844644875e9ba71d548ef81331ba547de0ef8e1ea3eb044c4c751df8616477a8b9ce8f22e547ce54987ab152147c653f81e7150147be3ab91ed834a42028f5c19d210147468e88750a3d311fc7bd51e791a210ac46751e5939e27a28f1c94d1a82252a710c9771c4225d2746d0c11c66) (ReplayFast.packedGroup 6 0x1c529bdccef0d9e1d9a9bccdfd1d853f8e3a8847f1fc54dde271929aa6eb031414d8e06a6e7360c00d9006a6e310c43aa536f897a1d3a9afc3e70e920fb41f083db1a6a0124703935f1d894db60448f031b8a4dae1979086a3e72a8c55b8ab9155247cc54e5369a11a061483b53679bca421a6b3ceed1ace33aa956cbd91f5a2d3495651058e9a01248828750a6cb023c7838ce926c70cbc6df51059d2241dc7028be500e21384882808f0ea94d867d9829b25d61d9c73981a126bf022c6e891971ead4d7634e909ca6b73be478d51758dde1b8c8ba5359861637529abc3f31dd94d2e69a934a9f8b01d47e252ab8af64aaa993c74d0c224c9a640cd891902432a9aacaf71d6e2bd28d3d1a71f09383e7d990551c1d4d4e64691cea6a3420c0e88fb30ae94d3e6f286c71d594d36711831d0e214d2e1f08e58a69303846764cf18ece157467853039bca19ac36b9084a327464c76f5155a2aa4c0c3a74cd98e22336438b53478e2e1f7c38c5345a4ba15d29a1ca9920622ad456453418cd61b6485e51eba3d61d5a8b9c1a522e52f7e3a187109d971d7c76f8ecb04662f7a926ce850d75359e7098d6697a703f46764d598e9235645e9924c97d32fa475250b59ab21de485a4cdb9b12336c83f533f863a199c3b2533d9ede3a9462a8c2b07254ae682e875e985730ec61592b8a6770ab41664ef383623bcc3a985630ecd451e3a991471d6536e66dc8750a6733adc2d385a5226d4cde98184871ac5493e0df924f1ab94cd634286050e39484e62a9212a5b71d2c2ee92daa4cb349c029926520f54cce9368f8aa6631d0c3028714a0a70cc40999052a0a30cc4828532f88be1d2a996c083017e33da995c13d19d14ca629e90caa64f0f2483d532588be15d2836c6910e3145a63b38cf51f4245a27fbcff71f89317e3af8c5f18d241b2991c26f0eba0eac3a55101876e440285dc7671c1e1f9c85d53219c4641c298fc5ff248d4c763a58f2d20c94c6e709907aa62f349c98b53198e8636d298bc615014e41ea98acdd52119319e86c8c671d494c4e7b78c3f21b14c4655591f315514c3e334875c9ea7333435d52519a8212e27e5cf2d1f961d4a90ac75519821bac90a53098fca3a2a92ec66b24ba1d34984875f0d7a1d9492886690eba3d4c3ab817f04de42f27a9cdfd0eca09bc90c84690e9546de3a68f3123560a7c03591b6a4bb49743ab845f0e95371e6fe85691be33ecc840525d8d7a49443b2817f0cd21d74137925c9fd31d543778fe8a4d71bac372926b1be139ee7818ce90eaa022c372854f1ca54c2692885030d7a4c2473d51078eca0994883530d8dd23cb2888c75702fe420a984c68f261142a66f290a8a61337f43b2930902fe1d5c3a5845f0e9a05ec3a9814d22221d043ab8d5d1f3a493c2a685571da64c343b3832f055a4b5a888cf2722214c263b286690eba09bc33590bc9cf7494435e8e7b261219a43ae53098eca09bc33590bc9cf7494428186bd0d8239ec3a493090eca05ec3a58753074e371c3428f530cd21d727a9c5030d7a1d943a583a70cd605fc3ab845f0e9a05ec3a9814d1bfa1414928826f210e1d0471f8d5d0eaa493c2ab8767065e4c34748915f1ea641aa986c755052a3e74781930b9da63a9273dce7b0e914c263b2930904de19a43ae530982a619ac85e53079eae3cc2982ce851bfd497633590bca54b01dc9524dfd9bfa1d2a8f6c17923d94446888874ea437486c3ae4d19861a1d7a88bc3f7222d46f676d91bc9f533ea468c4d239a4625c2692cd2524b94c0e24e874901de126c3a84dfd88d637f43ab4e6f9cde1d3a8e5d1cb0e9933567d98cd49d1b3a343a74bf997f21d42642c08b190948ae915874ea2b7155c8ad5123a2461d3a899d1330ec9379e6f3874ea5ab4b543b352e7a5ce1d32971d2e30e9939de73b8756a5774aec3ab5211a4a24842921d2430e9949269248750a40b48143a85301874e1d2a903d2070e9d47e68fc87649ea701247a95125a24a1d3a6becd7d0e9d39ee73d874e9b9b1a446e64e119f663842947c6e9251d347e68f8750a21f4554887510ba2aa442a97fcf811edd4bf63aa81a106ba3dba97dc51709714be66858ceea5ef3e343a952f58b4e416434191cea5e71a3c38852f18dca394a969caaf15624b4c55552ef9bca19ac84352ed8a9e4b5a975c68f0e5a1c528fdd1fb0ea54ba635e8e231fe548863a583e11dda488296ac1af25a92f7e5ef87689c2b186470a52e787de4b961e0907a9f2b47c47ca875ea5c7117c1f0907aa5c3388c1b68ed30e314b7e1378ccea5bb1d34230907aa393181c8e4874c9c47494471152db88d241d296cc6911d154b5e3b38ef31b7d42b6137875c9bf3271482f89c6a36f46dc3a652b7a56e37e485652d586623722969caa923e63482968c2b10ed14a169428f57058e0b2c1548dc499ef0acc67b52cf8ea63cb4854521f9f3a0ae47698dbe97e32fc490f52cd9a4e014c6c452cb85323ca2964c5fb0e294336693804921994b1e0458d2aa37f46fc6c04da99b52406c57d92c5a062369c8ee8ac498ff31fc64390d0a5871d4c2a68f2d21594b062fd8d86a53f1bac94f52bf855e0aac88f8cfd19d136e624b8db89e533ca43a651859856461295ed18719de1b8438c52bb8e8a15aa95ccbe919d14ade8558caf21594ad63989194a3871d347488ec50542)))) (q (q (ReplayFast.packedGroup 6 0x455470486c1237e196489151bfa6aa3e5489f8a590eae04bc0988b871e82046406f80e9021a263c8018975237d48ce3b3829524663d5a9b8c8d122824dc273dcb871b013e2619682ef210d3bd618c82f103be0c240748e549c7f005c85a51c7a38e199c3b251c7a38e349c701874f0d2a3e1a8e3d24322261d5c334875d04de03140be875307c20fb41ed8d351d223b1476d829b052a1a3c7ce91c726ca1d5427087110dde1bac71186bd0d8237bc763c66b26ce4b3a8e3cd390dc6471c3aa4bef8e922fbc7634e4d83ba3932889d1130cce1d92889c7411a6a444c3478e3f1dea349c7018f889deb3bd46da4e3f85360f9c3a483e11a6a03149ba8e910e9e121c7515113a4860f841f68d350d1e444c062817d0ea638fc73d8e911d8a3b6c92d829509f61b049b2875525824df4961cdef258538fe6938e031f11444e34791131a4e380c7c45113a4861a3c88983e11a6a36d46fe8e911d8a496c14a8e230d7a4d943aa8e3f243e19ac84351139b6a37f473d8d271c063e2273dc3e107da0f6c69a8e911d8a3e7492d828b052a13ec73d524387c234d4921829b222603149ba8e910d1e349c7c44efd9dfa1aea889d1130e824d0c921829b0d1e0f9c3a483e11a6a416c3b292df1a4e380c751874f090613fc95d8e931abe38ec205875d20de333c670912522621d5296fd243222634d477a8db4a0b74d0c921829b0d1e444c1f3874907c234d482d8d271c063a8c3a784990906357c6ae8e3b26724b7c7fe875524da3ae435d4ffd8ece0a6c8378ffd01124d946e292851c9a3ddc0ee8de10cae1d7296fc29b2672120c24c9126a0b7490c14d83e11a6a36dc7485243a2260f9c3a483e11a6a1d043479243018a416c76d91bb1d22381c6408e3b1d461d3c27f906d19ca37847a990e70b4a437c96f875ca0b71d041f3874907c20fb41ed8d350e2a1c4471184ff09f61af475187651d223b1414582951cf64d943b3905b0eaa3794198832f24da1d4c9418f8aa487444c34787411b6e490c76d8d352376381c7c452438e820f9c3a483e107da0f6c69a87150e22388c27f84fb0d7a3a8c3b292431bfa10047488ec505160a5473d876726ca1d5482d8de506624cca9b2c76701124d92919cf0726c5490e3a08db4a0b7487c7f94e7b8dc6465c73d527ba4f63a429a1c60526853bf66668efca687444c3a385a707ce1d241f08d352686416c062829b26ea490c3478e910e9e349c7518f1b1c76320424c8ce724663c0282dc3e70e920f8469a868f17be416c71184ff0eca3a8c0628e9105864d029a1d343222544366168f4ca70b49b46ea8754a68711a43a38db4a6631a3c99851138eae0314840501ba6aa2a8c54f8ab9159a410c699901b22262bec98893429c870cc46a84dff9bfe33aa7fbcff71b85441677b90c69e8722a43cd88aaa3e32abc6d4d3551b5149d675b8edb24e9453e8b2914f0e9d36a65658da89a5f1d5409e875501123a926fcc74d0792428a79dc2ad1e7546de69383c5236e1d7a91acf63246a1d4a679ccf30ea534ae63590491af2234446792b117de34ac3a650179a46405c6fc87551a5e4a8c4c74df99a46405c69791651319348e69289611a4545368a68df90ea13e567ca875d23e23d0c3af5017930e405a7fccf0722594e1e6618cbf1bde12e2931c237261d3c8e3a08db697a71d3c0278dd89a4b349489fc9151bfa244a890c03b1ab6448483150e3a6aa2aac5518ab70eba1d448a689df21c6444c5448acd1a22410c81d901b20822bec4f49031139e2b246ce8ab312fe2a744bb8975227e2f4a8f2d3550ea245344ef897f1b42274c4f68e5f1cca40d454591131512344481d8d952082367c8f2522f8e9633ac79685d11de13d0e7a1922f0e9130863a884e12491458e8b187489baf4e0c6eb836f06e21cec39687650ece30847914dd7a70619a43ae836f06e2375c3a8874b24c607049c393811fc2123c7df8748a70f1d747e6938706e20dbc610875502fa1d4c7fc8ee322093fe63a6835d0ece0dbc1b887511ff211fc721938522193fe63a683710e961d447038d4d06ba1d9c1b1836106de1d747fc84e3270a3a4483b818f21824e241d3874901d24424011802701be33b413382ef03da39029c2c0530ebe198499c924ca4c74e0c1b7874b1bae1d44931874d1ff64e129c5c3a727134bec7b653858ea24dd483852638ea24e046a78fe122aa123c84592630ebd30860be87530e961d442708e09249242947029155090e380c0e0908aa70f199c3b253838e964e0c6dd8748a7071d2c9c193811da619a43ae938718421f949c28edb1da61c4a9c3d3830e964e04062874ca70b1d2c9c193810e9a01240628d7b1d214e0e76986690eba1d44247874927064d1c38c87170d263b6c7df4f6b8eba075c1778f6b1e9a390411980390ed1441634091cea70719a433387651da61d44247874902fa1d4c3ae938303821f94396873f0e261d9c76d910504de32229c1c751091e1d24243915527061f9438953839db61f84396876727061d340629104a7071d741378edb0e961d4464483e12492183c2ff86111bfa032c06084e11e5a1d7c7df87551d86013c0eb830b046e00ec8468e4901fe03d47b58dd498431d3483893470e2e34d43af8edb235a30829c0c75107c241c29bfc29b01694bc63aa855d25e14dbe1f387491c064dbc866537d8dd6) (q (ReplayFast.packedGroup 6 0x327e64f8dd4a72f1b4467553939b164e4a9cac28b23a9381e7039032a72740cc9c8cd7f1c0f381c81e538fa3ce4122818d03126d94e366c58d7e9e031d7c02582991d3d4cce6fe846921054bfe97f8754a5071bac76753638b26428270ace150ece0d749b14db384da41aa688cd1107ce1d246d9875f00960f8469a80c505323a4273cce790ead4b7e23492369cf311a473c4c4595ae1d7c622919f20064b7a6f0d02720694c6698c87569ffb25dc07e8974a24b1d7c18581e51dbd34461f38db30ebe34d41f087490532012c7488dfd0eae1d046da4d9da02e43ec6c6913f1a4a25b477e8e63237e27c480f90371546408c8248d8b1b2625a46bf90211b3a416c4f49041207634449a18a9f20362ae45608abf1b2e08348199227207a404c8234ebd9b2a34448239343207a2a7c8198ebca46f1ce491b4ccf98563aca76acbb31da944363ae8267221a3ab28c6c7670e5e463271dd0df0bba3ab2749cd1126862a7c6cb522d865a0cbc6ea922c9c07380c86852bba0b636746cf898d22ca365296fd01b1b0140266748f0704c60b3a75ecab91b2d489e3a490071b06004400a87689b2f344c55a92d321c72b3c8715373a6e61d22871cd331b51380e3e9907ea51b40bc90f4cd79f16335c94651f19cca40d681a9382a2af25dc8ab8974a63311a498c52d185664b429aad3551a264c4455a91f0a6df18145ef50a79b3a416a86ace6520764d8681a8d1127064d826add0491b154a7623f929c9c031cc437293469ba33b6c92b87eb0e25398645483ff11554a7e61d8c3f25ad49f66889342a6c34d0c80d535f93be36146c6913f1a4a25b477e895512d226146d191bf13e2405c7159029206e1d54511914122ca40348248faf1b1638346bf90e123c94dc69b888ce9f0f40846ce905b13d2410481390352706406c9a18d11222740ec81c8a21207a4594703cd95208d4ade6f792b6a16b42d43a452438ea61b8c92153758dde17ec38952c19a262ad49698ac9258a2b149b6902f17b2487c5a68fad16963ea65c38fa89b670f8469a8db3018a4b0414d93751d221d3c69386951d514b066d980c507c234d434792c11d22381c6938ea8a5834b046d991131f0e1d9c0d08755034a1d4c2708fb307da0f6c76d935f0e9e4d8428084ff093249f494f917519d63cb436a8e60a6c3444c6d98f870ece4b049af868f26c2349c7545361a22636cc7c3876725823b6c39d876503421d540d2875309c23ecc06283e107da0f6c69a8ec526c2374437c91a919d63cb47008d031cc205fc7ab8de50eca46cc9918d5b02b63fca9afc1a10eaa06943a984e11f6603141f3874907c20fb41ed8d3500924d7c7628e7321aa374437c91a919d64adc7968d03190e39847ab8cd719de12443a490a701c62fbc334875ca58336cc8898f870ece06843aa81a50ea613843478fb3018a0f841f683db1a6a4b0467592b71e5a340c7308cd726de3a447038d271d514dbe3aa83e11a6a3b6c14a925b26fa13fc3608cef26de321c76292c721a93e1e3478db3018a34d43968f870eaa1b9469c8f9d238a381c7544f879b661a3c062911307c234d40ce8f871d22381c6938ea89f0f1d4c3968fb307da0f6c92d8f9d09f645d4921cceb1e5a490a6d9d1130eae3bdc3a08d5c9bbf37947574ea99d521d3a921c6d11f15444e1f08d3522261d94921829b1bbe36cc7488e071a4e1d3c34a8f869bbf490c14d83e11a6a377c3a786951b6e3a446938f869bbf490c14d93751abe381a921d1130eca490c769868f0e76377a889d1131a4e380c3a786951f0d3e567ca90e2a3cb3e548f252d39f2a4b4a89fd13f1b2d45368a69226a6ab3e549aa8ebca01f453489f8f95201d39768a6913f1cb9404e89f9012a02344fc8084faba27e3eaa7bad13f1ee9362e89f8d8a9a1b3e546864d219f2a34826cdd3551b3539ae8a6913f1cd5344e7ca8d12a1cb4d548724fa5a27e3e92687d14d227e343a81bcf95206d3e9e89f914d1f4d411e8a69046a02f405c8a690089b23453480b8d90a0b745344e753439f2a2a2290fd35515f1348e69189869a4b34944ad4efd9a462622704d14d13a546fe8a689d6a7073e545454e0d9f2a2a329b6d35515f548a69aa8afc986734944ac5113a2260f8469a8c33053636c47484c33a226490c1f08d351da61d0439f868f0e5a36c439d876718663a447628edb052a19a43ae8aab24521d3c243871321a2388c360936d0eaa1964706536d8cd64db2914c757210205f43a98f5d04de05fc4ef896111822ec45d18dab1ef2402c7c283e11a6a30cc7488295246a0a6456a8ec524521d9c72d8b4911d60f9c9c191bf1c463d5c197866b210d444e92191131c061d3c34a8db71c120a6c99c8d271df938263a786951a4e3b4c38c84ff1b1145a65c39168a227444c69a83e105363a440628dfd1b69444e92183e11a6a444c76d8db71d2148ce54985851521471e5598a9923e32b3c8f84e4d84da39329b5c26726d546fe3a4925f0102022c0438bef11a246fa889ced30d1e1c526e9cdd31fe5490e69a83e707c2490c88991c72466380c3a786951a4e3e1a919c757018a23ac3a48e911d8a0a6c14c828b052a2ec456a92351b563e1439f868f0e5a1cec7bc8b490ece1d945d1900b12c2396c334817d02fe4d94460875d15561d4c4ef875514423d74919925f0102022c0438bef11a2) (ReplayFast.packedGroup 6 0xfcc71786690eba44fc8e0871b018a388c73b8d450ece3bcc3338ccb1e933d246e951c18e960e9c8e08ef0a27f1d5c3a8874b1a6a01bc3a483a7277a0fec1f98e2f0eaa46cc8e0871b268234dc88191d7227e487a8e0c7570dd246a482d913f9bfa351291cd2390cce1d9291cc74b263219ac91c913f2382388c36c9323217947063a881c725b247043a791ad17bd470669992cca47319ac33487510eaa48e472c83250646388c6b1813b227e071c96c81bf0eba09bc8e093b91a661d3c8d6871b1da648b43338eac9de312048e74d339dd241342448edb0c0a34cc3a453b9a7721d9a8e0d1b31a163abc676832d238148e689f84690eaa199c91c9341220619a43ae87511c464d046e18c2304da04f467490751de234146508f2ca47345543a881c725b24b3682692cca27f1d5c89f80c51a894f1e8b58e29278d44fe33587510eaa44fc3ab81a11de61d9c6b181bd25b239647119239074e0eac3a4875d00764704991934f1a7a48a465f9058a4731d443aa913f1cb2388c3ab81bd25b206846b181831de6417c71692390e9e373c93c52398ece41348378edb247244ec2458ddb0d9e33ca89fc66b227d475e0d08ef32352475c3b3513f8eae1d443aa913f2206177471d90bd1bca388c6f580c51a8937ae2eb819d03423bcc0de8deb25b242cc6f6849f2352473a89fc757227e03146a2513f8eaa45543ab875103423bcc0de92d90cd21d74333913f18ea0e9c3a480e300761d3c7048c2d23223692616c75d04ce3ab49a08c2d209a0b1472080251d2144fe3ab875503421d447798667037a4b64334875d0ece4554233845b227e0e9c1d2874901c600ec8df8eb70d763d4c330904f046e379a8dfc75101c61d748aa8755221a369401291bea27f1d9c8d992390c5e476a704d1550eaa068477981bd18ea0e9c1d587491c123694333910c9c131d7401d802526463a226d2c74f0d221d447fb8ec5016a413473e8e230ebe370c09e91aa98eb3bc463a923907f638ba7fbc751011e060c78183251fed48e63b391b30d3644ec8d48f491a6d3cd63a9876506723cd47564bfb8ea62fec6a84e63874e398c91c84b8a1fb4a3487e8da49bcf379c3af4bfb8eaa0ce45fd51bf84de3a225fdc3371e06319c5fd90d8a7071d2c2fb86050c061d7c79692231de1383675687a5210d4db66f2832f0ece155c6f54ff187b2416a881d1031fe1398e3a583a720ea3bc41f48dea9b4712cc967521fa2861d2a907c1dd17b93e6e3a880dd1f35431e77b81bb218d46f68de8f29241d34de711866b0db2421280ac0f31aa1366e6cd9014a1cb439469b4da59b4a487a77ecefd1b45348e6918e62a6873bf47314d259a4a25ba6c9cd2512d930ce619896c9eeb3dd46c94d8b9b16364a6bfcf751afd39ae73593429b4f369c9b64d179a2e383268acd152705368e6d191be9cc7398c8df4da19b423822733ce671c11363e6c7913ea58f1d34963906e988b4b343a6524ba4961d52621cc4318894806900874aa38347043b35121a2421d22935cde524d54f469e8874ca38b47143aa53b98e5e4ee2886d10d0ec93fde7fb8750a38f471c3ab50d3a1a61d5a7e1cfc30ea1484e39c93b89ba30a6c6e8529da53a1d428dbc3bf236d383e0d28e0e9f133e243b24c419882484a65eccbd24293dc63498f70a7ab1a4c1874bef9db60a929ded3bd0e954e7e9cf87549ba7374c3b24be597ca2fba996c1b326594d0671193409ddf3bbc3a64d6b9c4635aa979c61125e54f4e4bb810712e9471e2a68d5ca39b1d7455591cd238d4f467ab915ea79f15346ae52ad93d225a495653cd8bae33aa9e5d3bd20ea175c7c153c78d02473a8add15b278e3b448e75251a2aa038c3a48661074e49429e4c54f1ab94f1e2508e289c4b127c71450d388be434a68dc6611a81416e3a593bd20ea175c7964caf995e42ea9dad3b5246947ce55b91f31555367e6cf905aa4034ef428e84b89997332c90052c5a58a346c71253c583161d529e1c299046e0b1a964c6e3259137ae3b383f31e5a37d46f55229a0be05b46795043a08648a27d7cfaf1c194f0654f8a9915422ae455990e3955e438a9dfd19f20354ef67b687d71d854eee63f8ceea77311a48d253b787fe33aa795cf2b1ffd4ed66808e61915222ac73083f519d546962ab8574990b32148d251dda71a36527a5c8c11e9534ce794875ea00b1d3c868912320094e869d08e0ca08b411469991dd15994ece6938edea00b40147b74e3d9c7a1d5a956c97f214d40be7428edca58b344c9698ab515962b14962902f26da487c95653b19c7a1d5a9d7c74f21961f1c86853ad8d7a41c29d5d00319fe452a9d4c74f090a35da9d3c6e10d363c728e0c6e10d36476c8e0913aa74b43847c34ebd8eaa28848ab903b1d794e8e3ab874f0d223ba46af8d8923773b6c8dd53a1a01a3eba9cdd39b20754e4e8249392a2771b84340871aa0d741ac8af522b89723344915539f811a03fc86c4ecd8e9203a47669062a38b375467683651edd4e7656a8c3127394e466c59390a59b4b3438850c38862430a69cc7510dca34e46ee91c5273e44ea8e9c75f15ae474c80d4d8d9b1a44fa669ccd321314e7e8aa8d8898bf0c1c62f536f8d1e4dba9cecabf203543c6878831098bf317c8604d5b9ab635fa9cdd041273325fc85389e89b0f17dc6c352cd9db6181474892cd0ebd))) (q (q (ReplayFast.packedGroup 6 0x3c9c60892d70e914bb696d87550ea2199c3b2832524721d2c71a8f2718221d249e392d79c4a1984612826f0cd21d72612c2c7059a3adc78391270ecd4b6e3a886670eca0c74711854d238e15d496c87110e32110c3758f270e921d2c71291cea2b7388c92d53c9a6ca3a928d5c74f0ea2199c3b287a5064a0c8c91c87530e9646ac9e492d922b61d54099819d23623acc96d8fff184a0b328adc7530ea2199c3b2831d0f4a0c941918e230e321b9482a87671d320cc47998f07026e35449288d62a7931d3c3a9874b23561d443338765064a0c8c71a8f270e924f243aa813323621d4c3a887550266199c3b287a5063a0c947118d5d1bd2456c96d92d6a7931d4433387650f4a0c949e48d5d0ece3bdc93692ed1e663c1c5f8906ea357388c92d51b18eaa0cdc19c8dd523613b2e979875e97bb4bb46ae4d318ea234bc2ab8d30a58f10f49634feb8ea20aac1578fc49a5f3bdc2a68d2e9acf33ac1f18d669f97050467650fd97ca02d2890c3a70e92012489080b4a74b3ebc9d24da7a0163de26d5c30906f145a68b48daa9ef33de46d54cf599ea36aa95fd2bf059143fe87f8da717b22d3487e8fa89a733d5c8964c85818a357a667c751064a388c91c92571bba0b343728d309b334c946cc8e34a4e348e43a88f3324b644b296dd1851ffd487e4c18efc9cb3255469251bd8dd61c4a6b2c6ef0e253c565f990b4a4731cfc91c52dfa44e35fa91cc7510cce1d9491c874b02fe389a91cc66b247134ce182836106f148e63a892390cce1d9418e90bd0cce1d94334826f0eb9361e7078752987f30fc83b4fb59f6a04dc19b8ce904da0d627dac2671f693e7e3a881791f3d38663ab817923d547b68f68756a5a731548604c519baa36fc6289096a1fb2d2c87e8fac9a27344c9695239a472199c3b25239a472389c3a552398ea248e470c87531b0e34cc0bd874b25be1d9c0628e1c9a67361c70c87531a663c546b28e270e9535963a8817b1aca1d2491c81c7237a396438a91ad1a6a1d2c23483a70aea487c96d910324e139660bd86671cb13c5670c874f0d2234cc91c87510ea605ec78a90d11aee130c8e74d339b0e38643a88e2326de1d7c6998ccf237a389c3a551bd838e4b62667c0530ea248e46ee92e1269a1b946678e270e95333e3a987670662181c76d832502f606fc0e38e991d22373c0a78cce9a67388c91c874f0d22465469d92e11a66389c3a54d338ea61d9c1988e230e9e3ba476d869126de1d7c3a8832502f606fc0e38e991a6646f48c8814f199e41da6c3c7510eae361c06292d89b0f361c3a54c5f98be1d7a72cc6e50ece0cc43348dd30eb9361e3ab80c51c321d4c6c386690eba396470c87530ea205ec642826f227d32169a68157235939663a8875702f648e46a290551bba1c5472c8f051b9e01d46424d878eae38643a980c52472361c3a8875702f635148f790550ece1c5469c86031a6a01bc7e58fea9c3348e470c854d0aea11a43a54e198ea21d5c0bf8eeb0ea21d5c0bf8e190d261a3c96c875f018602f43a586910e9e04bc02992230d024f1c334866b0cce46cc3a4875d22aa01bc0eb90c11ac642d46b08bdd17e63b2c119910d235538663a587571c3219a4097813126661d440bf9067244a39643a48d35074e4ef41fd83f31c5e4df48e08714a6fb48e43a8875702fe38649998131025e19a483392250e920e9c72c8d35277a0fec1f98e2f26fa46ca833c751269a0c8c2fb86050c061d7c796922320ce34d49de50678ea218143af922300a6180c2fb86071db61d740bf8d63235a419c6fe80bd1fe24e0c3a49163216a440c0eb8039180a2f6c7b591771d95386699987570e9648e43a78d870ea205fc70c92251e2a1d248c890d1098648ba70cd2391b0e1d449a686031e5a386469a806f1fd73fac9de4e19a4721d3c6c38751269a180c7968e231c321d7c6ee86eb1db605fc6b192171892122424587491bde012c959921d1a5a19ac71d4c498e9e388c70c875f1bba1bac8c8921d236546f676d91bd0e9d4cce3a591550ea21d5c0bf92392666037407280e30cd61d2433383a723664e1c6858ced189244fc981908522060cb4731876719e218ac82c4c4981c61d249a681570bee180c7f891aca667455491c874f1aee434426191cea45f3f241d384b91bde331c3888edb0c063cb47f88e911a6a4ef27f8cdfd1fe248ba91cc74b24721d447a793189e571d5403a806b02963caa9b5d36b0ec94d6e3af85a726b548e691c874aa27f19ac33390bca4734c6491c913f018a074291cd239227e4ccc77b8574a4733bac89fd13f0cce1d9289fc751227e1d2c0378749074e01d469a875524721d4c0998c4908d24b6c9e591051d660ce47818c6717fa4362624c75524721d4c3ab80c523d52ff63a5875320ea4f2c88185db18b2393c3ae8bfd19da0bc419190bca27f44fc3338764a27f1d443aa92390ea604cc6e18e231ac6455489f8c490e9e1a449d14c49a27e1d443aa92390ea604cc6e183251ac631243a587550ea604cc2349251220a2fea9d1d3a3038e4b32882c19d220944fe3aa92390ea61d5c06291ea9a37346c25c5239a472199c3b252398ea248e403787490e9634d41d393bd00d601d489f84692286416c88185d71a0a33a49b68eaea27f1d4491c806f0e921d2c9e387550ea21d2c3ab8d3500de1d241d393bd07f6) (ReplayFast.packedGroup 6 0x1aea799c6670ec94c0663c8ceaa6132f946744d459db60dd4388502f8e5a40ba91cc30d0e2941b63a886670eca41b43ab817f215a199c3b2875120da1d5c91c80c502fe3514711831d26121a449808f3322be01bc3a587490cd21d7413782c71d6e491439686610d761d4c34d9230a2bf3ccc98087510cce1d9418e906d0eae48e406293090d220c9471186690eba09bc90c875f0e5a465470b87550cd6457a799d30126121a447118dd0a603199c3b2875120da1d5c91c80c502fe1d9c980806b1e6619ac93f8f57225a19a43ae53018ece4c04333876517e61d44836875724720314333876502fe351416683831d5d4c0698087510cce1d948368757018a444418e915502fe4c243b381191c461a4476d87131cee1d546bb86eb239d2fce13786690eb94c06333876520da1d443ab80c502fe0c74984876723de1d4c73b87551c461a4476d87130dd64c043a48d630cd21d745f990b51a4e012464091ce97e71d44333876520da1d5c0bf876717e63d5c335927ea6034c0424491b2a6131d44333876520da1d5c91c80c5222205fc6a2874f26123f2c0ab8117269a1d9c3968fd3016a4f143aa8ff70cd630a27e9c7510e9e4d343b38fcb01c61d243308fd30e954d363a886670eca41b43ab817f018a3f2c3a780e30e92037419191ef0ea619a43ae866104de47e46768d0b24621d2a7e5c7510cce1d94984906d0eae48e40bf80c51a8a3f2c037874b0e9219849a6872d0cd21d741378fd3059a0b1c7f58f2f0d363abc9188de51b0d3f4e3a886670eca0c743968e2320da1d5c062817f1a8a3b6c7e9913b20aa48c43a9534d8ea23f2c83687572472199c3b2817f018a01ac3b38f330cd619a493f8d390eb93f2e3a886670eca4c248368757247205fc0628d451f66358c82f8fcb0e5a19a43ae826f269a0b1c797869b1d5e19846f2816b19e54d3633387650ea24c2476d934c9f97199c3b28fcb04de19a43ae4fcb8ea241b43ab9239018a199c3b2817f0ece35147e582cd07063aba7e5c7670ea241b43ab86670eca05fc6b1874f247203147e58749009219a43ae90b517e63d5c942927f03fa07fc8314fcb8ea241b43ab80c50cce1d940bf91ef0ea6358c19186610e9648c46858fcb1d5d48c691891cea78b1b946ee53098ea241b43ab80c52611457e3a886670eca41b43ab817f24720314614915ea32b1cb48ca52458eae47bc922918ea0db19ac3a0906d1b6e1d449e28c851da6199c91c906b22663f1461c912d0cd21d72836cc851da6388c3a886670eca0c74836874f24721d047e993c50e961e94791934725c230a43af8e8b1f8a014c71a8c3e9fa73b6c14c8fd30e354f1679193c4a0db1d04836506b85321d7c3a0868f1f393f2e33387650ea20cbc1968fcb1ead4f169e2906b0ea63214333876524721d447698741270e05fc3a591c71c6a1d549e3906f211e4554334875d04de48643af8f9b1f3a39ba7cdc6690eba1d4407280e31f361d2433586611c4a421c8e78d0b19da3e24750506f8ea2199c3b2938702fe41ac3a98741238e1d2c71a8755278e3214769818d1f3a41ba9c3d3c50cce42b43b253c5a0d61d4c64286670eca1d447118323063a1e94769874120da1d3c9e2915501ba038c3a493010cd219848d993870eba342c6e5868104de33b493a912723f21d9a9e2ce230ea2199c3b2831d190a3b4c3a0906d0f4a41ac3a98d6325c23a2c6e691c7278941ae83587510cce1d940bd90aca0d71d44333876502f641ac75787510cce1d9418e87411c463214769832524720cc419c87670cd21d7490c875f0d1e4bcc700871b0eaa3b6c60893d0a0d709bc334875c990b1d046424bdd82f605fc3a9854d1ab948ae9158d88a3574a2c3ae4c298eca09947568c290599321664291aa9b572e1c71286612296473c6c08d0b201633b46d58bb0a35746ac333876524721d445ee874f0d2241ac0bd817f0ea61d2c7228d5d1c7a4f3c69787670eaa4a1475b86bb0cb219ac33486610eba3f7c9b58d27260d41ae33390ad0ec92f768d586670eca1d443a58bdd02f605fc3a98e451aba4f3c71e8ef71a5e1d543b3866b0cd21d74835936b1e5541ae333876504de3e6c3a587511f121964335866126d64f447ab906b1e4e076c3a48ced1c4a4be29e3c7510d1e4f1c3af92cb0e912f763338765215b19a4856913ea35736dc3a886670eca0c748d586911c4641b45ee8d9900de1d2c3a493af09120e9c330865919ca4eec25c4d998ea2199c3b2831d0d22388c8368ee92376432c6c48ce50cb2376a5eecbdd0ea2199c3b2831d1c4646ac7748edb0f4a48e43a58d9904ca0b346148eae9b331d543a886670eca1e941928f031b32053c7ff90951dee045499290769b3341bc05a811d1b312f763a886670eca0c748d586911c4641b477486eb17ba4ad48dd8c81239d4ad63a886670eca0c743488e23256a1d9c035806f24e23ccc66787490eba0d1c9d4865f1dba39d48494bdd8ea2199c3b2831d1c4646ac7748edb17ba4b6c3a94bdd8ea2199c3b2831d0d22388c95a87671dd241b43d2832517ba3ccc78391bb026e358c8aa8d8909be04642988e1d1ab92f763b383311d322f728d5d1ab018a357a8d5c74f0ea2199c3b28325064646ac8ad92db0eaa1d2c97693251dee34c42ab936518a2435a976c74b0ea2199c3b292ed25b24b6c3aa83252472)) (q (ReplayFast.packedGroup 6 0x1d049278cc90d761d9c1988eb8a0a33e340aa8ddd20a23ab29b4cdb726a61d3c3a0906d1c461b0436186bd26d21d4c2a684e10aea4d143a5845f1a223dec2478749009230ec83586eb0dde4b0a61dc2cd20ee3a443358c3b226644229b4d06d0d7a388c3358f8c9b6f1d046db93690d1e1d7c14c93530e9e014c3aa8f252486199c3b25243a1be41b4132826b0e963c0c688907708be4c8c83a4f25a38e4da434792190ebd4da63a08db726d12fce5f9874aa6d341b49b486bd0eca3c9413791c69e4b471c335875526d2388c83686c10d7a3c94921875326a61d3c2478749009211fc3a584f709fe45543618741191a421c7ab91390ece4e547c48ccd2212322422f8e4503863fec8468dd506123b3438a803b239e4c3476152438cd63e329acd3590e9d44e63a98de50e82155c89c8f8b07e63cb492193051f3a0b32792d06d26d21af43b28e230e823c9492e912b1b6a05fc89f4f25a0da4da435e87651c461d543a0874b1a2244ac792875323a24c2c77b8d5d0376475c7f9530ba0da1d2c68893691e4a1d4c8e88f7b09c619a43ae86bd0eca44ac3aa8f812616449c83582951da61b849e45127a0da4da435e87650d82388c9a9874f0eaa449c3b3866b226a3e249b58f6f1ffe44bc6ea530b8e9641b43348aab14464d4c4c7874f0eaa45946918d9113be27c480f8f2513f238ac8068d0d12c21d4c7ae8c331306399c4f68e5f1cca345c870875d26d21af43b2912b24321d7c68886c123a248ec7bd84e31ec62b547c08ba30d86388c8a090fb16921d04985912d058e449c79b87671ef21a7c34e866b1cb644d49ca8f8926d60ad47528f6f2212230404880a501f21d24824928f11d60e9c8d88dab1b1e362c9c68f2d20f225a48108ec3214e116423289e90ed641041ca903b1af23454735901a9e4b41b49b486bd0eca44ac711866b1f1935c611a82c8a60b37941c285572609323683686bd0eca09bc711926f191938c6718875ea6d33ccc836874124b64d4c3a787551e464da46b8848f08fe12443a4804900de3c9c05a91c701123c941378c8926a135c63a5936920da3c8c688874124b64d4c3a787550a2244ac334905f059a1d7433386611ae237a49e28767184a0ab48b68fff064a36cc7c481db23894f163a0906d1e461984335905f26a61d3c89384e30ea605ec7c68eaf25c24f126f4cde9205e1d4c3b384e3224d35c683681531ae14da68368f230e9634443a0925b26a61d3c3aa90711b76455423f84910e9201249b491c71d2202d413790fd19123c949a8ce4d0e214da6836874126a61d543a7925b0e963c8c688907122aa36ec3a4804926d242947c0847f00e24d446128cc90ecd4d463aa8ea519924d929b4cef7249e4c949b44c259da60d7438c502f9dee06846ae4cc99992449e893902f1d6e3d1c3ae535980a642349ac908a9e4b3c946124e79a4321d7a9a9d3530cce1d92985d06b01464c2a9a9c7411b6e4d4a9d8ce2f24f14d4e3a5935320da121c89593b10d221d046888e7908d241c40bf935123223ba46b88e911a763a0c89f4d71a0da3444838815d227d4d4e89593b10e9641b43a0925b058e121c3488d110cd241c4288875d24323cdc3af8f1709be33849a94ee99db60a6c7744c7d98fa1d547c0851518f215946b890f30acd4ec63a5906d0e8244ac24393b11a2219ac35e8e231eae3e345ee8fc30ea544ae13786690eb94ec63a08db70e961d0483686bd276219a43ae912b08d215d468884871c4648043a48e350cd649ba900c3a70cd6480497b4e35a0da4ec471a912b0cd21d74688848719021d547518c890cd619a43ae874108d215d424386bd1c461a447ab8f8d02fe1d4c90085530aaa474401d83a5075234fc6f1935aa2571d2c83687410d221af49d88e35090e32043aa8e231a2219a43ae92190ebe44ac26f83c507921d2475191110aea19ac93751118cd21d742b4866b191b340c83686bd0d86388c7c6908722664dac6f2906b0ece1b8c6f9512ba256473c6468f7b1e9e4d0271ace350e953a8e75191309c6b41b42438e34a26344c46664e35a76241b473c86690eba48643af87411c6a34446da8d5d0eaa1af471186912222137c69383c50e9244c47ea866b24df3e349b5926ea2630a2c0479076999b01246664e559caa37527eacea3199b442493d53b184de19a43ae4c81a0da121c3a08db70e9632049d8906d0d22434435e8e230e82344466691cf19ca132489584690aea3bdc3358f571f1a05fc3a98f7b1fb6145497f90651faa3f3c38a4ccda1a232347bd817f268144ae6728ce11f3a44aa888d06d24ba44447bd8c8d239d4ec613786690eb93206640874a9abf19ac9b54c81a0da1a446c48d270e8236d492e84411902357477b8d5f21a21d543608d111cf23dec8888c8d19de4ec47ce90770cd21d746669130a763342483687551f021a446c48d2721a21af471187411da63a9497f808f0212042c67686570eba4864178875f276235f460682950e9244247484c818e9641b43a08d5d1dee357c3aa8d111ef63e04132826b1e063ffc83b8ed320d544466728f771f3a0b1a6bec4971af94ec61378f8d0ea63b4c9d84df39be61d4a8e3c6690eb94ec69d891c71aba3bdc9b2875497e741943e68ec29eaf388c35e90bca36312941d184b8a78b0c8c19293c5236149167c08754a66b169c99a915f99ba) (ReplayFast.packedGroup 6 0x41547214c99a6321d3464c845f0e95326664c8574a317462c3aa5185a30a3e647524c998cd21d7413793190e9a326493c8ddd0bfe183c970874b1dee388c18e8f330ebe4c643a683230f4a19ac7578f2924da48143a9833120a61d9c7b786e1270a376a902d26d0eaa1d2c2ab90c71e5a1d9c6858ec3065a34d41ef83e119da48143a44ddb8e9e19648e78ddb18fe12e264cd3190e9a32647658ed31e22183c2ff85570ea6153c785831d0d221d3c3498ef71c463ccc3af93190e9a0c94191874b1f060d1c1a28339270a3ca47c993130e9233a491e83df19fa37dc7614f838aae1d4c7858ef726321d3419287a51d663e0c7574ecb9932153c2ab87531e161a443a78ef726321d3419283230f4a3dbc9c28eb31f063aba64ccc99063a1a443a786810d263bdc7118f330ebe4c643a6832506461e943b38ecb0ea60cc464f8f111da63a646e48f07026e1d2c7218ed724a24b4a64fc7670f4a0c743408ecb0ea60cc4348874f0d26388c79993190e9a3b6c64f87491f7e19a43ae4c9fa47a437c7574f0f98d23c3a64ccdb526321d3422f874a9ec33d843a751f5a3ea26327c9c74f009e3e4a8a8c74d0782454264ac74d192a32641eb9246a37b1a148de4fed8c1e3fb27c1c74b08be437c9918f23252e0f8c7c14d51877e0f7c76c4c4198ca31046764c4f99da313c6a885570ae93cce98c874d0e824bca8f9caa323e538ce3a08db49c87390c3a952138d261a44347874f0ebe33fe6ea804f21813b2e98c874d218e4c8c3a5866b26823ca476552b98d261a4434792b8a18f46cc8aa929f228e431c3a491cf19fe19a43ae866720da1d343a5845f0ea21d3c7258741264a46942a687670eaa484c71192f30ebe013c719826f06463cca909c74b2696484a725c7511c960c7469a9213a27e437c83a50c78902473a8a3c47f239d4a7e23e91ce9b9f0ac41644ed7809e1d2422f92649a8b388c6a253a5a06e4e92655cca3195641ca7cbd15521154dfe781937e9c7723ac8bf5237874e00ec3a453cb8a9a15d26ffc76709c613947428dfea39703fc7a04ee19c464cfc838504b95aa410a9b7d11f1e39480607f908ca2074cfc8524d5b91821d2c820903f13f6411c7b18d5b1b2943be877832aa28708dc7a34f29874e0eac3a4875d007634fa8e3c97f271a25aa9c2c337270936de0388e4c9c07380c3a751a58e6e46928c6d06d26ca3a9a8cecedb0546467295bc6eb0dde4ada6abcde509d613846ab918c9e8b3d143a451dda08240fc4fd90471eba47729c8c51d219145fe69189f11c5640346c989831cce27b472f8e651a2e405c6ba8d0d206a2a8c8118d8b12d225fc85389e9208240ec93e8a9f20362ae46cb923b206645fc9c84f3f8ea6138465c8ce71e5a335c67753958e924e5479d82c9250a44241598f3f216944c60249130a6a7437c9918f6ca3d313a48f44f23a1be4c8c83a515f8d02457c7674f33a3f233b298cc741263237f40628db4a6334c6479951ada0da49e40ae91aca63341b43a58d110e824c646da8f230aea4d4c3a78db7238e3b6c3028607235a1d7c794815d22861d2488185dd091e48028e3d3530e823a2c93c86690eba05fc137913e9e473c8c836874b1b761d2468890a520e2471c0388069092245546418741263215d477b93530e9e36d46db936f0cd21d7477a904b0eaa3e04770874f0e920124836874b1a2241c48aa8edb0c0a317c8e5875ea09741b43a58d110aea3bdc2a6926d0ea605f482584b727954dbe791906d0e9636ec3a48d11214a41c48e3807100d24d4c3a7804922aa320c3a093190aea3bdc6da8db726de1d7c91b87551c6619a43ae91cb19b2473a8e5c74903ae0124836874b1a2241c48aa90a50c0e47248e58f8f18f2099c3a993bd20ca05f419c803b0bba38ec6a98f971d620bbc76b52378aea3bdc91b854d24da14b427684eb0ea61c5c0be8fcf1b9e4a7c8a351c7a6a61d3c98c8db7235a471c9a9874f20da12448aa8c830e8215d477b8f231b6e431c77a92130eaa3e04770cee10d02327c6e64ee18eaa012438e8ed31ede37546848cef266a33743af86bb05460c3477052138e8214b438e8681239d431e64187411e4633648e753199b6e11a43a54f239e464c62713c0df01d233b298cd3190cd21d74711913f20da1af41378764a6331d2c9a9874f26321d5483686bd0eca1b0c7118db70e8234442348e270aea431c0be866902fe070c3a9875d24263f8c3b3826f1f1219ac9378c7d0ba24d647bd91d124023f6c7c086810e923f3c67586e90e2a4bf477a8dd4a6b341b43a08db726a61d3c98c87550d7a1d948aa848f26b240043a4875f0092169c8e793150d76337477a933098fb41b43a093530e9e36dc36186bd0eca4c6423485752426154c1378d111fc637048329075263a1d2463e8d050bee00ec69e8f7b221218e48aa8cb520d6448298ad3150e9d4c663a5906d0d7a1d947118db70e824c6423485750a9a49b43a9817d1ba619a43ae4db79e4636dc79952819bca0cc47c592811be536de8958db70d1e1d7c90c86690eb936de6db93530e9e1d04836936924b641443a9854d09c215d43a5845f1a2238142888f271fe9414633387411b6e41b49b4925b058e19ac7c692e120a24a748b0924f1a221d2a927d06d1b6e4a743a0925b20e212449278ffaa2c31d0493183730ebe45848e7524f9d6e))))) (q (q (q (ReplayFast.packedGroup 6 0x2fd43338491266a37641b9830d06ee3e243af9339249a1d9a99ad05102fe1d443a59381090e45545f0817d0ea6429427087551b761d24334875d0e9e3bd46ea8d0923463b8c9068bf51bae3e3c0db81111d4e376c5f293351e5e3f8438e874d23863f4430591969e5f1b8466e87671e5e3cf25f0d05102fe1d443a59381090e1d3c0be8753214a13846eb91551b761d245d88be122623dc475ad08d036e4bfa898c049009e1d34979875e9ee34144334875d02fe1d443a59381090e1d3c0be8753214a13843aa8ecf1ee23c4c5d88be117ea375c6dd87491dc63e3c1379131036e3a9c75a87671da2473a898cbd31f221c440c28edb191241da75ac4870e9e45543a4875d02223ad460692d325e644c275ac11102621d7407a87491d6a11848e4874d0e221a3c7804eb59d6a457c8e74be197ea41440bf87510e964e04243874f02fa1d4c85284e10eaa375c8b28a230cce2e8c77184912296263c8aa8dbb1ec63d74460896113f2277c334872d0e7e1d048d387671ef22d2452c81b7026204bc72d900b25fe3a9c5c38d8117c2043c0888c1b26ca1d34474939298371d74767826f0ece1d240ee8bd525a244b46df8c1b065a39525eac7490eba00e485b8bd51c813ad63ae8be50e923adc75a8f391e9a0b2461a8c0b17ee483c7834f71a0a205fc3a59381096e3dc2767c2ef05e23752898d1310e992f4e349868f17a530f638c8c3d0e213dc65fa905102fe1d443a5938102fa1d4c85284e10eaa41d47618ca91ee23b3c7fd91a70d26480438c4ecfa1be41440bf87510e964e04243874f02fa1d4c27087551bae199c8aa8dbb0e923e3c334875d036e451c97f8ecf0cd6044439690870ece0cb48948dd49ee341440be875320ea3b0c6548bf502fe1d443a59381090e1d3c85284e10eaa375c8aa8dbb0e923e3c334875d06923dc40db8131025e451c97f8ea71d9e2f84087872d17ca1d9c6df8f0725a2077460f8d609ee332a47fd8693234e3dc4900c7111962327479651a78e5a1d048d34bf5a0a205fc3a8874b2702121c3a7817d0ea6429427087551bae199c6dd87491dc63e3c3348dfd0372070497f8ea717ea480433591cf096e41d476190df1952421c7fd8373188e3b3c6ea872d1b9236fc62982bf1e993fee243874f1ff6442c9024ecf99b23b3c61ecc9d18794806828817f0ea21d2c9c084870e9e1d546dd874922aa070490081c514b2199c5d1817d0ea63b8c248914b131e3d8c7ae88c10cd22aac3ae896113f2277c1a4834d06963434243874f01ea45543ae80c501961d347188dd51a123e247b591a30ece1d7c3708fe09c633bd40ef92f31c6134363aa80f5144630cc8b289831cce27b472f8e65206a4d0c4f890171c5640a48068d0d1a2e4384396873f1b621d9c7bc8b490e9a23a419680cb1cb64e3c6ea8f41214e3bd454e89e917622e1c5599041201640ec7e38d8097a72f4c3af53818ea24e048388d119a221d32906c6812419414633387649f8f49f4871520d8d1633ba8e3ce5f205a27ec4f48f5d238e429a857d33f215d357e6af8766a387470c03891091e060a3c83b5059a0b24bd49068fc6a4b70e9c25c52ad9b164ab48ee53699b9a4122918c66124613d0e4fd89f91e8631aa6f9c10d1c59374e8f98f631eba25843aa8a23208240ec93e8a9f1ba6360435a8b7e9ba7494455591651a4636444f8901f206e43843ae900121c64e347a0904911a2026446751218ebe0c34867506b9e7633a27d1cfa30ec932d63a8832301ca3bea80ac753066e4052900c74f008e4802998c757034a05e484453158ea20f848f45001a4a2365c8719033207a411c6ca897712ea041407b8f4097d337f4062923d0e992fb65f68be8a7673b6474393b2a6b340cc68791e714454c6e3a683c926353c4e3a593191e253f9e7f388d098fb32643a853d39a4e0efc84552a1a5424f4c3a7526f8cce1d929dfc75f15ae4efa6e6c8d122de233a9c7cd851b1a25544b4897f204245949c6938f0ea94e667329027144241048b29398a1c72a8454c8ab721c54d866198d851b1a25544b489851dfa27c47158da113da397c8128faf214e27a48209027182e4d82969c75f052208dc0e98edea4a32ad4559931115313b5e3798e52993f41249c6875522ca288c7039033131e40f41df90071f4d37de82f8f04a40733a495281412405381e3aa8a2322ca381a749d03320723a4a6edc75f046e376a95fc293257d3e0e3338764a1a7153c86952a987ae4aa290dc3ab24353c4662b8f4c9d9745b48e253cb8e964c643a6845f27952f5e5eb874c9bb71d7c14b90cea72736146c68d931306399c4f68e5f1cca40d44aa896912fe429c4f49041207649f454f8d2313e238ac8068faf202e407c81b8aa3204647cc82291cd1b2e4ac49c9531f99264c7a902cf9924c12f5e7e08bd6a4db05fc9a54fe7a332233a613cedb0c0e0b3c8348c27186e4a92719ce3302fe32648564e33a6321d2c3a6845f1c6533162e983fb252d336e0bf90bca0ff33446c4907f19b633147f353919e463b0c83a86dd217a3e340bf93910ea5495621d8ec320ea32746549254a73b1e0c6e14c17a076444c511938f27194b963a6861125c9303e6078c1723020a1c9ce52eb8c224baa64cc7411931499e8aa8d3524cd3cce3af861120f54cde244933700da1d227ccc74d0c1e0f8c83d4e438ea6) (q (ReplayFast.packedGroup 6 0x684334875d1c460d748e88f211cf94c7682886bd0eca1d2c99a86690eba09bc5f08f6d0cd63ca2866cbe120a21af43b286690eba05f43a986c30e964cd4866874d0bfe3fb498e93531bfa3222866d05117c21af43b286690eba05f43a986c30e964cd4711826f018a32248668487091e1d3c3a480491cf20fcc7174e799db641943198c3aa19b414435e87650cd21d7413780c519121c2476d8be102fa1d4c0bf86c30e964cd47118f7b1fb64e2c3a48e2f20ca18cc1638c3b23a23ddc8664e2f87f63cb471785fb1cf14e2e9c5874a97c3414436086bd0eca05fc3a5933502fa1d4c7f1914b1ec63d743348aab0eba27e45d186c31182258471190df17c21c243868bb1231a1d34475931914b203147e78b49243249d45c386bb0ebe2b5433591cf1fca48ec2fd908719c21d9c7bc8de51cb6402c6d18d8109ee13849af8e029f9f1d4c3a58fcf0c5a17dc7ed84b720b546368288be10e1a1bfc38490df0d7a1d94334875d02fa1d4c3a593351ee64de43af866b1e51382e25892ce9ecf3f943b353798e9632247f6937897c3414435e876502fe1d2c99a817d0ea63f8c5f091ce9a331d3c38a8379061a1d7c35d8eb70b4e346299cc30d0ebe1d94334875d02fa1d4c0bf8fb303724ce435d8fe519c21d9c7c481a11ece382c8584be1a0a21af43b286690eba2f8434087151f9a342c86f817d0ea605fc36086c30e964cd4711918d22b2123c27b87491dea4a4c7f28cdf0ece3e2467691b9052e4bbc31b85d125ba3ae2977c74b0d6e4bba8dccbe10d021c5486f90510d7a1d94334875d1f9a46348ac9293091e388c0bf874b266a05f43a986c11fca337c34e869f1fc639d427b86c306f20c348dc86b725df437c977874921be1d748488da303c235cc64b90f50bca178a8dccfcd06f20c343af8767091e1d2486f874b0c6e18a431a92dd1e3619ac25b84b3210e4dac9de905b1bca0fe41fb8d05251e45cc88090970e9a0b0488491b89d73414435e876502fe1d2c99a817d0ea61b047f287671fc639d42478749090e4554334875d0d860ddc91f90c1036e03e46018eb9212e1d5485a832f185e44249235293a0a24564247874909ee121c8aa8be10d021c5486f86bd0eca19a43ae8fcd231a05f436086c30e964cd47118f372526448435d85a71a331c54334875d1e8e34646fe81c1018a427483d8f1f1a4e4232949c48f0e92121c8aa871521be1d2c1bb829b1bb61d34949909d1e3e430433593170966421c20390a8a5271d343a9874b0b123cb494984b71d854a4e86f875308ba115c9498ec6a2b32f84340871521be414435e87650cd21d747e6918d02fa1d4c0bf86c10d861d2c99a8e231f863dec7ed875522b2475c7538f21213a4e5479b8d1905360a5c149874d0ebe466485185950d7534667a383791bfa0314186907b0ebe165435d53958ba21f5c67593950b1234641bc4f219f861d547bd92ff01f2139c3b28fe519be1d9c7c491c51ece3bd41bc87490d6e0a5c790539599720a6c85c51d7a0a21af43b2817d0ea61d2c99a817f1f861d5471191d70cd6421a8acd0510d7a1d940be87530e964cd40bf8fc30eaa3dec711810322b24bfa8c6c6811982414435e876502fa1d4c0bf86c10e964cd4711874f090e3f0c7bd875509ce40148acc66b23ae421a5f0d0510d7a1d940be875302fe1d2c99a86fd17c21d3c24391d119ca43425f0d05121be1af43b2817f0e964cd40be87531fc62f843eb91cf1e772d248288f1314b237f43808bb10dfa3b4c36086bd0eca05fc3a5933502fa1d4c7f1914b11823d8c6c286690eba27e44ef8ba30d8625847118ce50dd21bac8d486e119ba25dc3aa8a230ece3de479b8f891e76396c8058f91170e19ac6c090871bca368c97f8dd5022247d40868e1f22b24dec0ed875f15aa34ac8c68d8f11d245fa6d1cda31ef54dee6ea811123ed2f8682886fd1da6437c35e876502fe1d2c99a817d0ea63f8c334875d0d86388c5f08f2d1d8648dc1d3874926f61d549ca874d2172473c8d486e119ba1d9c3ae866b0d7612dc9b58eb71ef63a2427381dd23154dee3a98fe30dd6473a9cad0510e964cd435e876502fa1d4c3618be11e5a3b0c37e870102fe3f8c36093951f6606848d4928926f642ca9cad0510e960e9c3a4804926321af43b286690eba48dc37e90df02fe4cd40be87531fc6388c8e78d0b0dc233743b38f891c4e03147c28131025e19ac35d8eb71a7a373e6e7939497c3414435e876502fe1d2c99a817d0ea63f8c37491cea66b34447a78750a0a341440bf87510e964cd4688c3e11a214cd699a8be0a5bb349c024874d0c0e4b725f0cbe117ea41440bf87510e964e04243874f02fa1d4c85284e10eaa375c273849122aa36ec3a48ee325fe4bf475a81b70ece013c8d38bd31e1a3a143af837726721aea99ad0510cd21d74137817f0e9636ec3a487512702121c3a78be11dea2fd40be8753214a13843aa8dd51a12468c99a8d270092043c027874d234e1d7c6448fe125c641ec8d48f90a66b41440be875302fe1d4485284e10eaa1d2c6dd87490cd21d749c084870e9e2f8477a8dd501fe03d41378bf51bae199c8aa93350e5a1cfc8d38767036e04c40888f891d4e306c1ba8be51ff14cd6828817f0ea21d2c9c0848717c205f43a98ee3214a13843aa8dbb0e9219a43ae874f1dea3754684920d04de) (ReplayFast.packedGroup 6 0x4c9c2c48db11bea442478d83c924f52f8682886bd0eca19a43ae817d0ea605fc36086c30e964cd47118be1217e0fec96e8fc31ef61d54273938b0a36145c28a87491bfe45cc866870b06ba4bf495f91d11982401295fc7550eca3bd46ea826f1f11433682886bd0eca05f43a990bf02fe1d2c99a86c31e5a43347f192bf239d4b76828874b0d7a1d940be87530d8642fc7968d05219a05fc99a8fe30cd21d743609155090e123c3a7874925ba09bc9478049018a48643af868f1fca4afc8e74fe584de1d2414d82c71e6e3f943b3933b221243f47268ff8a51f12dc828874b0d7a1d940be87530d8642fc79690cd251e4afc8a3528f97c21d2c99a9075228e4144385928f0e9a10d43a5845d1bfa1af43b2817d0ea61b0c85f8f2d084a32e41fd916f196e32ec71193350cd21d740bf8fe3219a121c27b848f0e924b746a193cb04de1d3c91f804f0ebe3df488b90e70d3e0dc484e8f1923fd48fe828870b1e2637f43a586bd0eca05f43a986c3217e3cb49478cb90e9a0fec8b78cbb1c464cd436086690eba05fc7f190cd090e13dc247874925ba45546a193cb04de1d3c91f81b726f643041b790d6a6f71d949bd81031ecd4a3e6a1874d20a2388c3a586c30d821af43b286690eba43340be8753217e3cb48aa8487091e1d2496e826f0e9e0fdc1fc817f266a3f8c85c90a31d9237f4789845d251e1c2c38091cf1eee48fc68c90c11bb64dec2c48f679f123d9c84e4d19a0a21c04385874f0e964cd4711830d06ee0dbc3af8d19076e1a7434f876aa47f4144380870b1c461d2c36086bd0eca19a43ae8487091e1d24137874f266a3e1491f837726714a3e828874b0d861af43b290cd02fa1d4c85f8f2d228e4afe34092bea7971d343a791550e963cb41fd93cb248e3f046fe90a31d924a3c88791cf0d0243b2947cf85030e4232887cdfd0dde1d941379155239e3ddc2a5855d0ece3e249bd910f061a0ddc3af912d056a4a3a7bbcdfd02063ddc8878377058d350e3a690510e961b0c35e8765219a05f43a990bf07f63cb427b83f707f205fc99a8fe30eaa3fa46a192470ab61bbc7e0845d214631c48e7876b0d0233846738c8f0d754b76828874b266a1af43b2817d0ea61b0c85f8f2d07f643345f086690eba4b7406291c2a5bb1d2c243874f091e1d2496e91550e9a118494390b9248e48dc65d8cb704de1d5431c8d3d0b4e0bbc178875f1d1a484c91c51c3a0a21d2c243874f091e1d2499a92dd0d7a1d940be87530d8642fc79690cd17c205fc7f186690eba388c8e184b720e9470e2478749090e1d3c6828461228e1a04374871523861d7c1868eef20b244243358d06a3871ba43408d050b4e4bd435d866b0ece33849b5910923863b148618754a17f2f843a593351eda12dc82886bd0eca19a43ae826f20a21af43b2874b266a2f847b683a70e9242fc98e868f1bea41946fe90cd0cd21d7471191d71fb61c547ce8f4718763c8479b4fdba3ae414435e876502fa1d4c0bf874b266a3dec2738fc30eaa3f6c98e868f17c2419486686c10d863b4c380928923a2330479d9004a3af414435e876502fa1d4c0bf874b266a4c7434785a723ae474466e86baa5131d4c7d99289034245d485993970ecd475e98e8be120a21d2c99a906508c21af43b2817d0ea605fc7e187551eda0e9c3a490bf0d1e37d46fe90cd0e2a475c048829b20ed475e5f0874b266a42fc7b683a70e924c7434791d71beb349c0248ea8a3af4c7434790cd0e2a2f84828874b266a419423086bd0eca05f43a9817f1f861d5485f8f6d074e1d246fe91c320a21b0c3a586bd0eca05f43a9817f1fb6340c67593351f861d548e891d7251e37d470a531da0a21d2c99a86bd0eca05fc0be8753217e2f847b683a70e9241946fe90cd0cd21d743618e230ebe012c0eb931d04de48642308e9120ee01c473a8fc31fb61d54781809123a2340c3408ceb0dd24d8c8ed8d5e9a0f4dac3b353639d6e18ac9b190689ceb1d2c5f09335096e3db298ec75f053242fe85f931d0ebd42fe82886bd0eca05f43a9874b266a05fc5f090650e9a118485f8e750cd21d741378dfd219a1a3c68382c71e6e474479092bf8dd21c52683d0510e9a2f843a5933520ca118485f8e7d1cea1af43b286690eba09bc6fe817d0ea605fc36086c31a0e1a3c3b38fe50dc64b2479b92bf1e39341e82886bd0eca05f43a9874b266a05fc5f0874d217e3f0c3478f7b09ce39d4334875d04de3db41d38749219a388c7c491d11a161ba4713871506ee341c5f750bf97c21d2c99a84b71ed939d6828874b266a1d3435e876502fe05f43a98fe30d86394473a8681239d39d682886bd0eca05f43a9817f0e964cd47bd84e71fb63f0c334875d17c241943a6846104de3db41d387491bfa48dc86686c31c464c743af866b210e379473a8f37217e3a2416382c918ae07740ef81e1185e1c545f7936f0ecd2fbe3aa92fd1baa39f2617cc2f18ae37943af8d0320a21af43b286690eba2f843a5933520ca1d34230826f219a05fc0be87531fc61b043808bef054e34a46b682b5213216146778ce31e7649a484f4e7597c241443a59335263a1d7c35e876502fa1d4c0bf8fc30eaa19a43ae826f219a3f8c3608fe51cea1d9c0d08f210e2a3b4c66e909719de0ad46694f21a0a21af43b2817d0ea61d2c99a817f1f861d543608fe50ece))) (q (q (ReplayFast.packedGroup 6 0x1d5477e89f1202e38ac8149037204a3ebc870848709ee32b43a7898f1526459454e92ad1566444c93e90e3170e36029ccca5913be1d4c7ae8c33130a3bf44f8901713f238ac8149037204236844f68e5f204a3ebc87084e11f86121c3a7898f214e4e644f490352082444c93e8a9f24a232b454990e3170e3602656cc970e9632946568e0b1ed9446682886bd0eca19a45558be10e8229640bf89df12c205f43a98f5d186623043a58f631b0a41246c7895512d2261477e89f1202e27e47159029206e23a49c690211b4227b472f90251f5e43843a693690e5a1d9c39f8e5b0eba09bc5d1870517623de48058b490df21f9438186c1266a3f8c8a586c31c4644647288ceb22aa121c24784f719fa1d3c4c790a7273227a481a904123e62a8c889927d153e494487b92471cae3f046fe845708ba349c84d8c6d170e36048718a9315224a0484381fb03f207dc16382c920c63074783528193f21d4c6f29281259e129c6f78f5b1d7a3244299935ca1ef263c3a78be10e5a1d9c39f8e5b20a21af43b28ba30e0a2ec47bc900b0e8229645a486c102fe1d2c99a817d0ea63f8c8a589f913be25847038d97170e360288cd0510d7a1d943348aab17c21d0452c817f13be25840be87531eba30cc460874b1ec636148248d8f12aa25a44c28efd13e2405c4fc8e2b205240dc474938d204236844f68e5f204a3ebc870874d26d21cb43b3873f1cb61d741378ba30e0a2ec47bc900b16921c0c36093351fc6452c3618e2319364464761906520f642e492383a5074e178c6378a230bce399487b90351ade47cc80390131b3e27a4820903b24fa2a7c8848c9f1b2e2e1c6c05109874e1d243a784872211446668290510d7a1d943348aab17c21d0452c817f13be25840be87531eba30cc4c28efd13e2405c4fc8e2b205240dc8108da113da397c8128faf21c21d343ae873f04de2e8c3828bb10e5a3de48058b490ece1be43f287030d821d2c99a8fe322963d8c36188c11bfa3e4488c8fc31ef647443aa8a2309ce33048a78e651b2a40d46cf91f313d2410481d927d153e37e48688ea91cfa339c21a875f21420ad46fd4df9a08a1d3472d8a590eba2e1c6c091cd1b2e381c4c791f52322047c08c90d922de428c6fc83bf25a64c2288ccc33130a3bf44f890171c5640a481b90211b4227b472f90251f5e4384474874d1cb62d24243874f131e2e1c0978131214e4e646c089e9206a41048f98c1724fa2a7c92890e31b2e2a4c5488e0703ea3f0485191191bf60ad415990a10b2e474a88cc75f15aa44649b0536997c21cb43b3873f1cb6414435e87650cd21d741378ba30e0a2ec47bc900b0e8229645a486f90fca1c0c360817f0e964cd40be87531fc6452c4b08f5d18663d8c4ef9017155627e436188c11c460fe41fe83f707f63cb49b4895512d2261477e89f11c5640a481b9295186a101c2028f91239e33049c49155090e13dc3a7898f170e04bc0988e671b0227b472f902527323ebc81a90e123e62a8c9b89049096619ac35a86b9210e3794855932d0e9a23a422e938f271a429c4f49041182e3af493e9165153e365c7038d0f0a6e156c29990072146427463685910ed54cb68248cc11bfa3d744aa89691cb609bc5a493c3265a1d7c56a8755144216248ab8f691c754dc69b88cf6a7134e247bd4c35a0a21af43b2817d0ea605fc3a59335186a102487c848725f63dea87cd0510e964cd435e876502fe05f43a9929507f61b0c87c92df1ba54a56247929524b5374e82886bd0eca05f44fc817f13be263c4b087531eba2304361874b1ec60fec9b4895512d21d3c87c916512fe429c4f4904117c21d0452c8c33130a3bf44f88e2b1cce27b472f90251f5e4e6481a91f30cd22aac80b9029206e4384824875d0e5a1d9c711873f04de3e2472d8ba30e0a2ec47bc900b16921f9438186c1266a3f8c8a58dd31b62032c060874d11d2491c9c68c17144649f454f9001170e36026e9c7492296473c5c38d0b1b02389c6e950f9a0a21af43b2866915562f843a08a5902fe277c4b0817d0ea63d7461988c10d861d2c7b183fb26d225544b489851dfa27c480b89f91c5640a481b898f1cce27b472f90251f5e43843a79399206a1cfc3ae826f186a178c2f390f91e5a1cb43b38e5b17461c145d88f7920162d243f287030d824cd47f1914b0eaa28847e1924722aa123c6d893c30e923e143af8ad51bea04bc09891cf170e44646e78d0b0b12360475b8f952122077c6b94c358e964cd483a84b718694b7e8a08cf79b9a1d326e9d16512c23d747b183fb26d225544b4897f214e27a452c8c331306399c4f68e5f273240d49a189f11c5640947d78f2d07fa396c5a48aab0eba3e140978131265a1d3447490b9248e374c8b78cf6a65b30cc9a189f11c5645944c18e6713da397c812901720521d2472d826f16924f0c6fa932d1b9e1d7c56a823522324b7c9d253699b0a36346c7936911d530d68288dc10e921d2c99a90750d7a1d940be87530d863cb4334875d17c21cb43b38e230e7e1be43f2870302fe44243a7876502fa1d4c0bf8f7b09ce3f0c3aa87490cd21d7491b826f1f124744685866b0d6a1ae4713936b1e52421c3af8589213a3c6c84881031a4e078497f90d9211a418c1bd81c1186a44b2884cfc30eaa34143b2826f0e5a1d9c3f291d10cd61ae49b58f290ebe) (ReplayFast.packedGroup 6 0x70c0df86690eba378c3b392411c46326424787491dea1d0433384b726321d343a58f131a224c9483a90a50a5e437c7c08d559aaa47e48e25241838642b26f1c74122aa378c3a892411e163c4c2ba4de39bc6123c23f86690eba4c643a68741239e1b848568e231fc23c526f1c37321593c566ed874897cf2f9c78a5369834a06849b450af9c4642ba762cd27016a3b141518de29b6f0a846db4c3195aa30c455f92c0a6d3199c3b2936904de19a43ae53698e9641b43a993190eae1d545f086670eca4da427093411e37344428853698cce4da45f0875526d21d943a98f1b1be241b48558eaf04de19a43ae4f1b818a4da2855cde50ea61d5427084b32155446e688874a9c73252c71c894c9e7f2a7c9284df18a9a37c2622cfc318893ed60bd8fb4a1a7434c3ab537199264dc2639ced30e2d42c634087189f87181c3884e739db60a5c38852b7a56e1d4a7dac2ef1f69451e8a391b2a407480c3a852c79a6a4b1a62fcc5f0e9d336e66d8764a3d347a43a85255886e4952706ce0d0ec94da698c8756a6e3325c9b84e8f9bca3a3a72ccf5d1cb13d3e7d9854f211148767af8f069c9339243a48611184e418a8ddcd271db641b478b91bb0ebe056490e874a990741c464190a497c32f847a787509f9b3f341bc533597c23d3c3a853a7a74e1d9a5f0d0510d7a1d94334875d17c209bc39687670df21f94381817f0e964cd40be87531fc61b043618e2326d23ecc0db81a11ce61d542708fc321624554243848f18e63cfc3a7874922363d84846875f1a4e012483d8f1b0e9a115c22e85a31eb6492a88dc7530eaa1384858876522361334178936723f54da682886bd0eca19a43ae8be10e5a1d9c39f8ba30e0a2ec47bc900b0e822964360817f0e964cd40be87531fc6452c7b18aab0d8623049b48d8f11a2233c7548f891b62450404580851f0a1d54942812f02622e1c7e191e7046a360424788eb244e31ac9cc4f89a0a21af43b2817f0e964cd40be87531fc6473c82886bd0eca19a45558be10e8229640be89f902fe277c80b8d8f0e9a479c5118d75206e25843a98f5d18661d2c99a86c30d821c0c382875d0e5a1d9c711873f04de3e249b48ea90eaa459490f89f11c5640347d790e111a2233c04a8dcd1a064ac420e842711d223047b1938f1cb62e8c5d88f7920162d243f28fe32296342c8a4875f15aa48ec8f28c6b23621d249b981dd1c4e33b470f823504762e1c9138d81025e4d847c89327131d46c63af874d091e496c8d892e70782128c22e8ef9222a1daa70fc8c1271e1d741378a590e960bc470f8e89170e48dc6c08ec326c23e4408f898ea3cb41443a593350d7a1d945f087030e7e1cb43b386690eba388c1378f8926d2363c46786c30d8205fc0be87530e0a3aa43a691e71b9a340c95888d10eaa025468591490ebe48ec56a8aab0e8229644fc89df202e288c6ba903712c23d746199165243e27c4715900d1f5e43844c188c11ec636144748d8d12aa25a472d8ba317623de48058b491fc6452c9c691e51cf545263aa86690eba09bc3a582370522074c16382cf229237f40e080cb1d863ef491b83a71e521d241788ecf1c4e33b485b8c0517fe44747b7837f19f13aa646788d10eba09bc3f2874b0e9e3aa42438d2718de3f0c8e890d10eaa342c25d8ce72282026404d874d1fce481c73e841d077610d43a4875f25a63d5476181dd046e3ca41488cfb05e241a49ea90f11ad1363e5f0872d0ece1cfc72d90510d7a1d94334875d04de2e8c3828bb11ef2402c3a08a5916921f94360817f0e964cd40be87531fc6452c4608f631b0a2aac4fc89df12c241246c791191b624f0c7c2875f15aa406c3a7898d1d52121c1e48fc323a223ac3aa8a231982453c8bf8b871b01406e3b2826f27862b543af89df12c21d4c7ae8c331ec636148248d8f12aa25a44c28efd13e2405c4fc8e2b205240dc7118f891cb62d247f1914b025e04c45c38d81273223ac8e78d0b2476406c9d28e6d1afe1d249b9900724be360c676801500220bc4968936b1a71406e4ef875514464594806897f1f5e368487089ed1cbe399481a91f3208a2b3480d904324fa439481d8b4d20822f644f49031214e2b244c791f51566121c54e8f7b09ce4e7c86c80831e814e6613793c315aa1d7c4b087531eba3d8c6c28d8f12aa25a472d8b491fc627e49c693a527324d7a9d2c9f913be1d4c7ae8c33130a3bf44f88e2b204236844f68e5f204a09bc9e18ad50ebe405c8148e5b16923f8c7e18487131e4e9491d91cea73348ec8e7511997c21d0452c90510d7a1d940bf89df12c205f43a98f5d186623043a58f631b0a41246c7895512d2261477e89f1202e27e47159029206e4da4334875d0e5a1d9c711873f04de3e2472d8ba30e0a2ec47bc900b16921b0499a8fe322962aac36188e9271a40846d089ed1cbe40947d790e122324e643aa8a231cca40d48f98cad1ef6139c95d89e9208240ec93e8a9f24a22e1c6c090e31b2e2a4c9199033194a33bc8a7903d20ca4e2c6858d95208e3e9c7c88749131a263c9b98e27023e47dc8e24cad97c21d0452c90510d7a1d940be89f902fe277c4b087531eba30cc460874b1ec636146c7895512d226149c690211b4227b472f93350d8619a455586c11fc6452c39f8b4917461c145d8872d1ef2402c3b38e5b26d24e645118e65206a)) (q (ReplayFast.packedGroup 6 0x306660c8ec098f3067488053bd8e964ef483a8c79279936ee7118dbaa2870a5c8a14ddf874e3b0a99ac4b90a2e3b0a9bbc753093e4dda77fceff1b7d376e3af830d1bb544f6396913ca6331d2c98c8757266a377c33387649bbf377c98c8757221641b4963874f090e41ac68885111fc64da46e8871d0c0617dc78b90811b1246ec9de8e1126013c5e98c80c50ead3746836910b258e1d3c243906b0e7e4da698c875720da442c963874f090e3f8c062908126d236243b38dd11e2e1d7c98c8757018a450c334875c9bbf4c643ab910b20da4b1c3a7848720d634442888fe31bbe1d548d693690cce1d9c3b287eb1a9a3bac8c881bd1b12311492b8f170ebe30a48db8f310e92111c6bd8f5f26fe1c42614cfe32216495c3358c28988b4b1c3a7906d090e442c8358d110a22377c8d693190eae1d5433387651a9a4da43b387eb033a1d4c2728c450cd64ec2622d2c70e9e41b42438fe31dd63624885906b1a2214446ef91ad26321d5c0de87550cce1d949b487670fd646dc3a48d7b188a3b147818db723553bae98c875722164b1c3a786670eca353477553b18eca3f8c68193b11845377e9638fe30a7243428d6d3190eae46b499a9080a35b4c640628756a58f4b1c7f193190eae1cfc334875d0cce1d945f0910b018a09bc8408fb326d246b438e86271bbe42ea8d6d3190eae03145f086670eca420482a875326d21d9c37092c70e7e442c7f1912b239e46b477152c7a6321d5c333876517c2442c7f1906d018a42047d993690ece1cb46e892c70ea63adc370914726460b1c79b91cf0e3e36f275bd3190eae4b1c3a98fe3221603145f086670eca42049b487671ba21cb475b86bb22563f646ee8ee2a58f3f8c88593190eae03145f086670eca42049b487671ba21cb47d9906d23d641543aa87191d6e1aec335912b1fb23774614831b09d242949638e52a26f34449904eb7818a3adc3349136a21741b435e93190eae2f84334875d0eca09bc9a053b787ea4eda7f1c69126321d5c06293190eae3f8c885817d23de1d9c3f28e8b233a1bf483686c10d7a388c911910123d63ecc3aa866923d21d747428f48a33b1f943a593190eae1d3c7f1910b02fa1a4c06291eb1d1647bc34787550ece1d7c8ce8dbb00a61d2474f86690eb9442e3338764a44741b4688874a9fc73f8c348874e9fc741b43a9868f0ebe1d2c7f192230d02451a7f1d06d1fc634443a54fe38ea61a047f191ce9a9b05fc3a8874b1a2235328b3c75102f23bec3c18f9e9aa335443a64ef79cce36844c792a312fd39163a593258e824c6422f93251c8a3bdc99791670ea6442c76d85ff0c1e18443af908d02fa440463e8e33214a1d449c0924522aa494c33393d31b72460c63d8ceb224a41941ff8c591c9e353c74a908aa24b1d249c091550ebe437c3e6875d046e3efc0eb8fa3007644941838d4d216e33b46018f6098f74554852920918f631e43aa8ed917e64194268875d21be49047b05183a53a460c7614db9a14a36e41d3908b253a3b0c1868ca918f230f29e9cd27009e3b643a483a724a9494e846910b0e8239149978e3327024554349870f24a64f4c8988748a11b199c3b253d387be117c98c93d31db20e9c92a510ba216199c3b2510b88be4c643a08e4522ce1d4c0be8c7d20f6349c85c932f264a3bdc7198751270242948aa910b09a249142959253211a1d5438880f902020c241b9836f1e464e146208c4f06b1459e3a08e45265e4c648b387512702455467f9253234a4b8c388910b06e62f84856926ea34b459c3a88741264a3bdc2a68e450eaa492422f91a50ece4cbc9c0915519fe494c61292ff0a2a34447c785ff0c1e1844675875f1b5e2fcc761875d264649067678f2899ff459c3a893191a4e4b8c3a08e450c221d7c0278be119fe1d228b3ce330cce1d92904d2090ea13ce611b8f390522459a620c7670ea603e46ea8c41067a372268fc96b1eba4e32725ce330ece06940bc90809cbb437c99192969aef1d3c23e8d769d272fac0bb4d919a4643ec6c690491b1634944c18e6713e640444b5897f214e27bc815900d1f5e364480f90371b2a411c4f5902d1cca40d4551902323e64ab474990111b2a411c81e8e5d26b33d744fd50ff9cb62d2487f4c6b98d64e346ca9047207a4d629abd07526ae3b0a863c1ab01824402662ccc50e95326638987e50e2d440688081d0a75b4eb43a84eff9dfe3c1a881ce2322054a766fe9074a257199c8568764a2034cbc8404e818e9a3a0474390a308ae4402997d32f0386199c3b2912b253933fe98c874d0cce1d9467f913f268232647384cff8cd21d74333826f0ec94a7689f934119324a72922c4ed2489389e7138cfe9eaf1d2c6888f231ead41fe83f84b8a53b4e043a5506b8ea23444838532fa65e1d3c83584871c661d42835c6670ec9459e8b3906aa65f071c0e1932f253a199c3b24de3896e3abc86f9074a53b4a743aa4c7d9a2231f47f7529da6321d343a086690cb21d741379341227e322464c8751253a468c90686eb0e394cbe9978de3038e070c8638e4b0cd21d72863d155265e070c0e38de3218e1d4c68f847f239d347e3a88c991a3d392e98c874d0e8209bc72550c7a6321d343a08669096e1d74863826f1c974d046448cd8a65f199c3b24de39bc6199c3b24de3a6321d348aa81c31bc612dc9978e4a9bc7) (ReplayFast.packedGroup 6 0xcc470653138cce1d94719875721921d4c0bd931319a2461c38c86612256473c94192bd06461d543b38d410266390a8c3c6670eca43243a9817b1c4642b2864d0c90e9549b6711926ca19312cc333876526264324668849f230e12d43358e7d27221d9c990817f1ef63fb465e8dfd20ea4c9c83991532172437c3af8d270e9242f4706934106460c94197832d0e2632ec9ab905b0eba08dc77392a519d238fc6768d0b236538fe3a480e11c7d32f698984b50966199c668849f230e1d948648e7d272219ac3b393211ef6147428b817f1c6639dc65e91b29ef71d940bf8e330ece4a5c76190df1bfa4d0473b87550cd246cc3ae86eb26f21c4a990c76521924c847bd8517252e437c5f090bca723199c3b284b3219239f4335939126423dec28b935317c242f29c8c72d0cce1d949898cd1093e461c73e84b321924e446fe92991c4649e470b92bd1fda1d7c830935323c14a663b2817f21594e4625984b50cd63b0c28b8fed1ef649e49c84e7d8966199c3b29313219234443a8817f1c6641b43a48cd1093e461c25a866b1cfa146428f929721be4d047c68e0d25320cc43ae876724da3b6c622925526024bc483f8fbf023e3f72936d2790fd61c4a73ec4b30cce1d9498990c91a221d44836874919a2127c8c384b51cfa038c9368e2325321d748d987651a221d44836874901c649b41918e2302fe34d46b1905f1c6646ec685922b1e5a4aa494b8ca3194e09bc7c58fb32112047485a8c0519da47e43b3872d274d4a663318cc525324aa4915c6e924ae1c4a73ec4b30cce1d9498990c91a221d440bf906d0e92334424f9187096a19ac73e922b0ebe4c04672875d0cc63314945912325521c4c3aa8d051c46308c7af91ae99cb12cc3338765219234443a8817f20da1d24668849f230e12d43358ce51c46331c9a08c232246437c1368755252e46bc6828d1c99cb12cc25a931324564c04668849f230e43443898ce5236543263ab93691c6643243a885131a223dea989c6670eca4c4c711831d1a9e1d2a989c6670eca3b543ab8be1215946be67492a5235d43663a88755026606747cf90d9262630628f1cf5d23c53a0678b874a9af3349c798921b0ebd3c6e2708db51e3531ae38987e90e2943b66b287e921d94b1692b8dfb2145359692b8d649cff39fc3ab4d95a48a393a80cce5b20321d9a8f1d1e30ea540868108d94a03b344c80e4ed58e961d047ab4e11a4ae384288dd11b1e4533d665d8e86a03b2b14946901d169a366c6c0900b19ea3b5472d92c49f833d5c3a553cda79a1d22708c6ef0e2d47763a786911f913d0e4b090411e864772729c7551ca638447e04ed78eaa37ec76b525d9e463fca6dacdb50a0a497435e876502fe3c8c9a04db5a4ba36d463587410ead31ae35e8e230eca05fc856539da35a1d226fbce2309fa37dc82f939c9d833b046358d789c8b39146bc4d919d82364272ece5d1af1347e7608d1ea6334c647404cc5998a35e26a8d3191aa14ab676092ac9c9339246bc4fed9fda35e29bcd3791af14c5698a8d78a7674c649d951c79d82471a7e1cfc31af14c6e98c931aa2df45bc6bc52a9a55235e268ecd1d1af1325698c8c949f334c647cc5151a6324542972d31925c949b69368d78a5d74bac6bc4bd7a6322f5a92ad2551af1462e8c58d78982f35e47608c16a71f35e4760938e984f309c6bc50d3a1a635e28eecec123b9356e7608d5aa5e74bcc6bc538d9d824e326c5cec11b1536367608d8c9b3b3b046ce50eda1da35e270bce171af130866108d78a64f4c649934d679ace35e29a5d34b1af13fa67f48d78a44348846bc52afa55e35e294bd2971af13ee67dc8d78a4e749cc6bc52b1a56235e2923d319248d49269248d78a47b48f46bc507ba63241ea862d0c51af1479e8f38d78a33346646bc51e1a3c235e2644cc891af145c68b88d78a2a74c648a9500f9d82403a808cec120213eae7608faa9f4b3b047d24d0f9d82343a7d3cec11f4d41368268d789a9f353c6bc4ec99d9235e27b9cf731af13f867f08d789f933f246bc4fb79f6e35e27f7cfef1af13f067e08d789dcb3b946bc4e97a6323a5a738ce711af13a1e98c8e869cfb39f46bc4e379c6e35e2723ce471af142e698c90b89c27384c6bc50a3a632428a798c3c91af146de3078d78985317e46bc52578bfe35e2622c6111af13bae3038d789a9b0f046bc51ad877e35e2980c4451af146ee1f18d789e2f11846bc4dd1887e35e29b4c45f1af13f8e3ea8d78a58f0f5c6bc506d87be35e29e6c3ef1af1436e98c90da993b10ec6bc4dfb885235e276cd3191db141f698c907ca0e74c6483d4caf8e963cb47614df79bee1d429abc74b07564d5a98fcd792632325c98f4c638ebe0c1c63153259af20674992908899571d9c36092e909d244f285dd0bb195632bc83950bb9956329c85d4c7d98fa42226cad0a71b3e263c9518d94a23f447c6fd4f579eae1d4471986670ec93cce98c8d791a4e013c7994f579eae199c3b24f579af2117c6da8c7d17c21d3c2438d111c6641c43358f56a4c34c647618ca924c2327483d4c7d8cd631f2953d2a722014c96992874a98fb31f43338be1217a388c9e6874a98fb31f4333876498fb2f846bc90df26461d2c7898c7d20e9442e76d869306ee1c429e6d3251af13bfe77f87669d834c644744d79a6321d325f5cbeb1af1)))) (q (q (q (ReplayFast.packedGroup 6 0x495c9bc82cf20d24aa49888c371a064caa886d2f30ebe1d7411b87651ebe41343a780e317c2420c3aa871119b21a4c8a38f931f7e358c7678287027a44346745163874e0eac3a4875d01c648dc8b1523d9eae420c3aa904d0e9e1d5c3a98fdd0266067479186670eca4bcc3af8be1247a1d240719131262238b470d8ec306464b8493b8e8d1a1240548d184b8a47b41343a78f570eae420c3aa875302660674333876517c241b491e93b71d861c5c63990b9195231da791d04d0e9e3d5c3ab86670eca2f8484187551a6a3c8c3a4923d074e3b0c6548f4d0ea6067409993b70e2e31cc85c8c7799763dbc7528c7722e2025c7238eed1a021d746748ecf1e694ede3b2904d0e9e3d5c3ab83a71d863d3493b8be121061d543a98c79033a495c8db9183276e43147278cb5236a346a93bd0830eaa3d5c3ab8753033a2f8466c8ed121621ba48db8767276e49da7a6cfed19b248c2791c6690eba19a4979875f03ae41343a786670eca477c11b913101c63d5c3ab8d351e462f8484187550cd63abc7a68c57184e4382739d2f30ebe08dc826874f2262420c3aa90cf1d1a39cc684920ca5c31a4c08892e11edd4c4669a8d111ac5438674686930e21408e81190e126222a82841c74b21061d9c37287190d1645f48db932f25064b1c7088f5721a62f8472292b921123d3c6fe874924b241b41d390bb1d86460c8ae8fdd1ca5420e99792f30ebe4b1c826874f0e963d5c3ab8be121064cc46fe8753201e1c44349916b25721d249328f9724b5403e963932f0e963d5c3ab93310ea62f848418dfd1fda403c8368ddea01f4b1c997874b1eae1d5c826874f26621d4c7f68be12106403c86f8e1121123ecc3338dfd1f864bcc3af874901c641748988307242e2fcc761875d246e08dc8fc8d3ea42f1d4c69a92a9242e329c7c5500f9f861d4c9638f57265e1d5c9798be90e924ae43888fed201e4a5a7e1c6670ec94cbe99786670ec94cbe9978fc30d2641343a7913717c24b1c8d9876725e64a0c3a592310e9244c490d806d0ebe19ac333866924fe1d748cd8fbea43748c43a480e30ebe486c8a3866b0cce19a46b1927f0eba3efc5f3919a9f874cbc826874f226e2f8496391b30ece4bcc3af92831c223f0c388930f1ce61d2c9188fed0e9239740718f5f22620b3c783900f1e1233f48a392971ac63bb45f3875ca65f44dc5f0932f23661d9c3a9833123de38a438c8ed31d320af47574e29a26e4cbc5f091b30ece41343a991ef06624bcc9418e2918e63a6415e8eae9c531a4c3a5874f1c52473a8d9d17d1daa1d5c8d99261037a3984334875ca4c34a0c97986e522fa1c6476a8757209a1d3c3a58be10d2642048e78e299bfa3b6c3af86690eba08dc7df874920da2fa41d384811c52498492a8c8b1f724eca787c75f1e1e3e4a8d9c6670ec93f5e7eb875c9c8b385c8268e450e9d385e5f09082a58f1d2c9419315239d41368268d4f0e95413682686670ec9413682692c71c6605fc70b86910e3242248d490550ea6403c94fd29f23654b1e76a8756a3234e7476c504da09a353c3a54e6184de3222826c6910e323b4c38891b724ae3b6c8268b490cce1d94719875702fe2e8c70b875f17621d2c4608e611b0a363498791911a6a3444963906d260232744f090190e9223447af90491b16463c8f082cf037a3e8c7ae8d1f24ce417c82989f91f6243243b38d2502824872864c6910e221d2c7f690c9253534967198a591b0a36348248d8b1a4a261477e89f1202e38ac8149037271a1d243af87671ef24874805925f027a3eac3aa8a211b424a8c80689ed1f4a3ebc4b08e5f1b3e409c7d389e9206a40f481f91f3154640e4811927d208a2a7c9aa4fb19a6a3ec47f78d88a6ab1d9c7198a5915ae0c8c80189611f4e40f48199355170e3602829c76520a619ac70652679a6a499c6578d629f471a443a98fa3230a362409b81191ac5463e348871123224c0492b86670eca38cc3ab874b2552344469a87191da605fc991826f0eba33143a9918f057a3a648ca8755026638b49338caf823236228c8c6670eca1a44388874b232232bc8c7875323bb3fb472e518f9c661d5c348817f231e4202657d32321be4a728c8ce170ebe199c3b28e330eae1a44826930f0e223b6c38c8ed3236e495c0bf91e123220b3c6fe81bd09121d247af8fa3096e32ba7d1c753230a04dc99b530f846e4c3a8c8c69123221c4476d8e170ebe1d2c7d1874923ba46b408f8f459e8a3b7c955920a9f47199c3b28691209a1c4476d82cf236e495c70b8dfd2322403c65786690eba3e8c74e811f23b946163a986911e0e1d9c8ca8755026646127d1c75f0eca3d7c3a98edb1c661d5c0bf875d03ae3e8c8c99069186e19ac7a68cbf221a309c1918ce91c7e33b269fc75d03ae34fc72482f12691403e3af874b264619ac7944ec19a9e1d2a800cb4920924e348008d8120063ff49b98ec1201e344c87f4bd79e622f5a89bced50ead409e73290271446410481089e89f1b234446791e701321d5265fc76504de336a989d0c90ea6199c259866b26261d4465f8f8d226e1d2a65fc6670eca09bc334875ca6271a4433387651c661d5c864875302f612cc9898cbf1986321c63f84df235a3cc43a48669225633443ae8d4519aa3efc08f9088a627199c8648753262633463b2866b0cd21cb43ae876704de) (ReplayFast.packedGroup 6 0x371e711831d19314c6e70c84870ea1384e6fd90a2a5d73b543ab92eb1c264c6c6e3875517ae1d2a6e3c74b1b8e344499f8750a6373b543ab92eb1e62325c64d931b258a37f43aa8be118f1384e97586991daa1d5c64b8c9b1c263fa46fd8cbb0eaa31ac38987651c461d2c0be8dc7263637f463c4dc7a0da34448b387489fd34bac7988c971936384c83e90a31fc61d2a975d2eb0eae1d047ab874a9ee71af438e52eba5d63b547b9875102f23fa46fe8dc723da38646fb831d21593fa69758f730ea21d3c64b8c9b1c26324c7f4819d1fba04cc83992471d0e35348b787491d4a0db48b34fe98e961d543a78f7325d63fa433387649fd31d440bc8c971936384c649831d1fde491a6fbc7550ece1bcc3b287330eaa37ec64b8c9b1c261a3c38e8df71fd13dce3a78f730eaa06749488be118f94a4694886670ec94a4694892eb1ee61d2c79191eb0382199c64b8c9b1c2637143b3868f0dc64d0438e5291a5d61d2c39d8dc50e5a1d9a6e2ced51b8947ae76a875517c247aa7b9ced5192e326c7098e4b1ee64a449884e4b9926325c6fe8e4a9ee73c8c7b9931102fa1d2c86c81a51f661d9c76b86f319563f82988c6670ec93dce7b9873b0ec93dce3a590d9034a1cb43b352eb8e9e325c64d8e131daa4bac0be8f7320aa4c443a5925d19ea34446fe8d5aa5d71d9476a874f1ee61cec9885055834a415497587669bef37dc8989210a5931af497952739c463e7a9b4c68f24cd2f5e6fd8bd6a4cf3cc43a89267264d497688087569b8b1d946e290d90eaa0d746888331192e324c3ab817d18f237f4743916f1d4a050c881925ca1b3344464b8c9b1c2637ec86c93691bfa1d5c0be91009b8b06940d787570eaa37ec9b44d5ba1b21d529acd04126b2356a86ccc93192e491a725c74b1a22491a75dc767034a3aea7eec7511daa1d5c0bc81331f761d2a7b9cf730eaa1d447ee8f730eaa06743a88179192e326c7098e4b25d643643b34e4b8ea21d540998ed319763dbc0868d631a6a3a1c6fe8e18a1b31a3c3aa875102f232646358e231efe3bec883810d21b13dce3a88179192e326c7098d050dde1a3c7b98c6b26ea1cb43b28e230ece392c7bf8dfd1b8a1d2c98f813724e533d65f08c971936384c8f58dfd0e5a1cec3b3876506623c8c3a592e91a2233d464c53119daa4c4471186bd0eca05f434792c90ece1d2c8f783311a2237f492e51318e9234d46a690a2a6d34da48984ecb8ea20c748b3516392c24ab25ebcf31192e326c7098c9317ae3f8c8515147863a1d9289fc2372011420e76a875717c23b5484453138d221c4a828cf31188a41f2936c69124d936d63a58db50e9e4144348815d02b61d3c2438d891af24c4c25c5051a0a205fc8954cd18e5a4c42828c6670ec9336e98984b89b6b36d466d93111daa414439d872d0fca33443b38f232106068473b8dfd227e1d2c68887651b6a05440ae8323228e0eac8b1875d0ebe31147438ecb0e25451e3b2832302a21d2c6888db51d86451c1f98fed2456488438990b90eba3b2e769853f23f23b2a868c9691309334666d87531b6a334498850838eaa420c3a590d11e3633443a950d18eca1d5484190d11d1e37f406590c719a21d4a863c74b1a22123c3a48f33263e13e4248848722aa1d940bf90830e5a1d9c86387e51daa3c8c9ab875d23f24de48a3803b18be1c4c85c8ed30a6a49ac8d18ff320aa4cc474c815102ba0c9409782b11e0e42d46ac8e9298bf1d743a48edb188a1d7c62f8d3ea6f31d743a48d0b0dd61c4c62293790ebe00ec69fc2371a7d468e247874909f212448aa8d112346451c8fd8cd7007637942048f2d1fda3fcc82b815d23413a3e3aa90830e5a1d9c0bf8ed51e4647bc8808eaf09663a3a868c7550e9e121c34890d11aee130c8e74cdb8cd63c8c333933f19b53b666598ed8a26334447434f23a09a199c3b2504d84de19a43ae4bed97da315662a8176a5e74bcc3a55311a5e61d2a7ddd06d1f764c42979cf570eae2f84979904d0e9e420c3aa8f230ea241ac6889155214a39c43a491311a121d4c992819d18f238dc0978dfd0182498c88d92ff0cd2433a97fd083209a1d3c34981110e323b4c97f50cf8ebe1d243ae81d7046e1d3c86090cf1d3603fc7678dad17aa3022931c6670ec934267918e710e92342433387649a133c8c3a88d1125e61d7c8528d090d26498c3888fed236e39748f051b7a36e495c6888dfd2236460c3358f289a1341343a7913120d64554841875525e61d7c3a890c11a123364858868119ba3b6c76e8fbf0eb934268d191471a120eac9918dd50eba0bc47944f2391824bcc3af8f570eae2f84826874f21061d547918dfd1e2e420473b91eb03922d244b08c070ece1d4c4fc8e371da249bc7b18f5d24621d24071910b1cca451c1d584050eba4ddc8ef8e729ccb420c3aa904d0e921d3c7ab875725e61d7c7c98185119e060452c8a23131e4e3c85391651866260c73389ef1cbe399481a8d2313e638ac8068faf1ebe038c0cf8ad717c22ec44f08d6300da46046ce91690cce2e8a885cf570eae420c3aa8be123d61d4c979875f0d26442c931871123ba0b1a791d2f30ebe41343a78f2322c648f4886874920da3d34761510d8cd24bcc3af86670eca3d7c826874f2262038c7ab87571e46458c91e8be121061d543ae823704de075c8868edb1dd6)) (q (ReplayFast.packedGroup 6 0x378e1908764a5930c943b24faf86461d926d3c32f0ec93ea619887649b370d143b24fa185e21d9280ec2ef0ec93636928817d0ec93d667ac9250a06f0c643b2513da27a1d9a7bad0fb1ee940a68189029206d407e818901f206d39a68188e69206d35d68188d75206d36166c28d8ca1d743ac6c650fba1f63632812d03120494e8681893a09bc340c46f051f1a06247c25ecc73f25e548de91b874aa15b1af43b28e2324a22f8485650d5a06243528eac6671745303e60791d49f5b49444f08db513bd47668aa848f090e47628e5c0f5239540c676a8a58a4a33b543ab539b8eaa288c8b2939aa51b2a7c79f8acf2086396c6898ac5251a494456590311f5a2d2c5c38bd9203a2d347d08d9b1f52369a812d0251f5d43466c9934313e238ac81589fb13da3d74733895521a14ab687d8d8d1ffa4dcc7a592ac993744dc3a94efb9daa3bec64d86670ec93bee6fe874b1a223bec0e092c90662378a964c6670ec93bee76a81a517c2422289bd1370cd21d72713ce270e9d44de89b874f1df64b247e087571f061d2c6888d4925d61d7c18682971bb61d246e0848f1dc23f326a4cd4925924bac3af8dfd1d02450a6a4c6670ec93bee77d873b0ec93bee76a8757226e1d3c975875f25920c347c18efb0e661b6c3b38c9b052e35245f48fd69df73b543ab8efb034a1cb43b34efb9daa1d5c9648efb0eaa31f46828d2706324132693d2c9226e1d3c975875f061a349c7464d059daa1d5c0be8f23066e3aba693ced50eae44dc3a78f8302fa42046fe92eb1a4e1d7a63ecf8318fa34443a54c7da26e1d3c76a875702fa4b2463e811722aa42046fe92eb0ebe0c347c18d05052e1d2c334875d046e3a7c9698edf0e92312c5f483a71f9a3b0c25c8d1b215e451428f8d949df73b543ab817d210237f477d8f831a221d2a693cd27009e4f3476c4f579ffa4dcc6c852c9a5921d5c3a092c90eae3d5c3a552c9a5921d94649875502fa31e46fe925725e6388c8565257a592495c7c1874b1a2242e465d87651932388c82652c99f061cec9644c939f06324c3b2873b2591326e3ab817d034a4972649d2571f064bac3af8c931936437c9798f130eae392c0be91ef24ba3c8c3b3819d1f664ba476b8de51aae447c7074f13a1be3d5c3a550dfa1be3c4c86f8dfd0eae05f48f7872d0ecd437e7c1931f1a221d2a89bc74b226e437c6fe8f831a224c7a86fd0df0cd21d746148dfb25d61d7c11b91370eca09bc8a1817d058e3b6c37793131c463dfc760876698533b543ab4dfba26e37ec7c18c2926361d2a86fc74b1f06437c6da8d11090e4eb286fced50ead44de89b8ed50ead44de89b876521be19b43ae50df9f061d2c68890df1f6e32c476c4fb7a5d61d7c6fe8f17052e08dc79182c69963495c975875f226e1d947c18cb121be0a5c7db86931ee53b6676c9072a637344478b90b8996332ec658875521be3b547c18db50e021d2c688906b217237f498d50dfa26e1d947c186bd1b8d3b0639686910e2944de7c191371d82388c89b817d225541360be872d0ece41347bf4ec19b6a3b027b9c73b1ee53e0e3a88f8321be1d3c76a87571c663b2c92b8f5f1aa204dc7828755033a459c711832324da3dbc76993129edf1d9c19887551ede2fb496a51678eae459c9ce8e189e0b1d447af8d51026e3e0c86f874f1d96495c6fd86ef2626388c7824f5f8ea2437c3a78ed51c66495c1928f5f0e9246b470c87551c2641b43a54e198eae1d4470c8f9f1bfa34d48394f5f9c661d449758f5f0ebd35463a88f8321be1d3c76a87571c663b2c92b8d0519d235443a48d37034a06743b3875524da43b48834d518ea23e0c86f874f1daa1d5c7659257235a35443aa8c791bfa3a5c8398cbb1a6a49cc9894d379c660ce476592570ea23e0c86f8ed50eae1d3c69b87550266459c711832324da4c4c7698f6f1d4a3a6496a8c2b18a934de71983391d96495c3a88f8321be1d3c3778d37262535466fd92571c2641f47f1874a9d9738cc3a88f8321be3b543ab831d1d961d546fd8d510de637448bc8fb3220137463a78f050d223742880c7511f063b2c3aa8ed50eae44046fe8dc31a6a3bea6e1c7511f06437c76587551c661d3c6a886f31bf60c746e1917b097a130c8e74d519d961d547198751063a3e0c86f8ed51a0a1d9c8f78dfd1aa21d2464b92a51b863d943a88f8321be3b2c3aa8e331daa1d9c8f78dfd1aa21d249758f5f0ebd325e92b87511f0638cc18e91070ea23e0c86f8ecb0eaa38cc76a876723de37f46a887490e960c7464b8c930e9e491c9a580ed1bf63c1409a83311a0a19b43ae8fb519da0d6c75d4efb9926325c92b92469d9738cc3a8831d1f06437c76a87570e9e3b2c63c8f9f0e9237f469a91ad1df632cc8394efb8ea23e0c86f874f1daa1d5c719831d1df63e7c63c8dfd232138ce3338764a1db437c3a7869121d93c163a88dc31e0a34d43c1939d214537463a787511b863c148aa91911ba236226a8c74f1bf635443a551919a6a1e0c8c84ebb9daa3aec3ab4f8382f63e0a86fd0df1c65371e39d92f29c67199c3b250df8ea2437c3b38e331c460c746684e338ea205ec85650dfa1be1d440bd8e330eae06948f78dfd26620cc4711831d064a334492b8dc71da632ec37790b90eaa3bfc69a8df2a1bf199c3a8817b1c6647bc6fe8f7f21be4c8c3a58fef20e9) (ReplayFast.packedGroup 6 0x27e47b19231182e1d249b9927d2406343c79f8a9f050e30c4567904a981b33443b38bd91b8e369c1568c0d1b7e3b6c7698c989dcf0e9c83690ad2256388c66887671b8e2f647a88ee71b6a4b246fe8be1181a44fc0a08d631d5648c47618fed19323a5c76986eb23153aae3a98fa91d55467e3a7933112c24bac8958e23215a371c7d792c9170e2f64460898f17c233443b38f5123f23eb480b8bb11ef2402c72d8b49200633b46c08d0b2542348c4f893751dce467c18392351b0a43446c990291306399c4f68f931db63114606913f15ae3c3c9588d2b0e92362c8e3923112d240943a989fb20463e1c7d4813720222fac7594f93a6624dd48568be12256388c66887671b8e3d448fc8faf19da342c975874f1bfa32647698f930e9241b491892e524ca1d4c7d48dc91b7e0aec6314f938e9e0c1c02781d71f2631946349097057608b29bad0ad17c244ac7118cd10ece371c7a891f91f5e33b4975874f1b6a4b246fe875f188a454464c87491da6038c9ba811b18b6425c7838f0917ce358a9bac74f215a1d7c6228dfd22a21d24071912b1c46326476992eb1b8e3ebc9648be119a21d9c7a891f926ea1d546ea90c11dfe435c7648da71dc94dd63a790ad0ebe31146fe91510e92038c8958e2319322b545c38bb119a23de48058dc71f5e1d9c8018d8117c22f647a891f919da4bac8a188c11b823b844c78e5b1f5a2d2497987e523ce4dd483d8a2121aa3d8c9da875305523ea463050d5a1f64a844b0904922c6435283dc74f1baa14fc83d50d5a542348c4f8901721f6434481490491b16364c4c18e6713da471c81290231b2243549138ac1042a2afa998d12b1c4642b46e38faf170e2f644608dfd131e2f8466887671ea247e47d6901717623de48058e5b169239fc998875514421d4c4fc91e71ec635d487d90491cb2362c68f9343130a27c47338e2b13da4e8472f902323e236ec8018ced1b024a844bf90a713d2410481d927d188631146a6874920ba2b5486a8abf18ba31a4786505d8e9e0c1c82e4dbba15a44ac7118cd10ece2f8473f8a210e9e4cc44fc8bd91f5a263c3a9875523ce43ec72c88c11ec641246c58d1f130a399c4f68e5f23e2405c6ba934313e238ac9d09023211231f45c38dc11dc237f45d88f792016396c5a492f31ffa03744bf90a713d2410481d927d1e7e36ec7b08c0101f63eec7a0931f26ae2aac8718d810d6a2dfa6ddd0ad2256388c668876717c239fc510874f266227e45ec8fad131e1d4c3aa91e721f639649a189f11c564e844608f632092362c68f89851cce27b472f91f123e63ff44bf90a713d2410481d927d1e7e2b3c54f8e39202e35d48119045211236d46e38faf25922e1c6fe8bb11ef2402c72d8f5116924bcc3f2875f15aa31146a69375208632543a493731f4a411c81e90331b2e36045be8387186225849018dbb1a06359a606cc0d182630548044fc1a5e631147988713219741f4865512b97c244aa618cb49059e428c6cb8c30a14708dc773507d8df614f483e5329a652428a856d0ad0e9e3f045f0912aa15b42b485e4fc18cce3f0285ed0bd0cce40dc7118f591b6a19a43ae8f511e2e1d7c7f7920917c231143479103190649146aa87670e5a1c7437091ce9aab1d547eb8d54a17b19ac33386690eba3d445f090bc9eb3199c3a88f59228e44aa78bcf171fdf199c6888fef1eb21d4278bc6670cd21d747a88237052e3c5c90487551e22389c83a90af1f9a451c81b87512702455424791d90e923a040278e8d203a313475653818cce19a43ae8f11052e3d4411b8f1720ea3f348a38e232701389e14b86670cd21d747a892090eaa3c441d38f290e9240747d0804f1c4e37547468d331f2645547119380a15f19a43ae8237052e199c7a882d1058e3c5c90487551e2241d42e88fcd228e1d448579155091e11fc8ec874917d2450c7df804f03ae4bd4860866b0ece03fc5ea92d0a15f42bc99a8c9b27793c5e6fe8f17058d48265f092089af31d44248906aa41344ac71192090e9e353c33391469a1f230468753ab8e9e2dfc5be93ab20061a84245868d01c24a7c6bc8d88a413482433391469b774e3c85389e92082305c93e91cd1b0219849d54d4da0da3532904c6670ea2388c6108753226e34449048dbb0e923bec3b386e51b1a3bb43ae8ddb0e5a3f826c6c7671c46199c372875120d6124461087531b1a4c546888f23096e3abc94e90811f6644f283dcec921813bee8a387511df6388c8a3906a9fdf34447f791470ea135366a6907a9e230dcc7884e078ea627e47ae938d1c0d3c465f0912a989b313478850ad8cce42b47ac9147225542b63a88487215947568ea928ca06340c47ab5055a0aa494276aced524b9400681890009df73bec9284e179daa385c9284db59b6a494273fced51cfd3f367e69250a54f4a9c9284d91a0623642998ced526612f865f092509c0f40c4703527da06249f27c3d0311f0d45d68ba92509cef3b5473b4fb39f6649428d4d1a924a1402e8ea900a9a1f40c46875033a06240ca86eced521b9351e6a3925098fb06a49284fd7834249425f4c13124a1450e09792509d0307049284ee1819649426e0c0c124a1352e6a59250a5d706f49284d49835649427c1c1a524a1422676a9088a1033b5484050ad8e96344485690709f83388c8a38d4ea55f43ec6c292af2769))) (q (q (ReplayFast.packedGroup 6 0x47e43aa8fd71cfe3eb46228f3120a24da464c8f99233204ec09e8ed321ae33b478391fc9f5b42b48958e2317b22f8466887671b8e3d447708d4f0eaa3f5c964875f214608dc6068ce9027a4cdc66dceaf1b363ca466d4eafa256388c8568dc71ea22f847574fa9a15a44ac7118ee11a9e36d46e38faf25923b546fe8be119a21d9c7a891f925e61f943a98fa91f063eb43aa8e7f0266351c7599267267a1d7c1b28367046e33b460690e917f13eb6856912b1c4633443b387531f063b546fe8ee125e61f948418fad20da3f2424491ad22a64b9408f811d1db61d7c7df82371e893eb677090ad2256388c66887670ea63e0c8418dc71f52353c6da92c917c21d247d6811f023246247838dbf1da6326476d8c451f7d462603691889f5b1d244fd90ad2256388c5ec8fad202e3b544608753226e4abc5f08dc719a21d9c4b08d931dc24a8c90f89f11c5639a44c191e71ea22e1c7c18d4f1b6a3ebc9648dfd23f22ec47bc900b1cb62d2497987e5131a3f04733875f13da428c11b8e5f276a3034812904919d2480c811916324be400c6768de1202236049df914d24f93b568958e23215a33443b38be11daa1d4c7c190809dab3b848958e231a9e3b54856912b1c464bcc3f28fc91dc242b48958e2319a21d9c5f08e770eaa4a8c8f38a211b8e3ebc76a898d1ec62f647a88c8919322ec47bc900b1cb63eb45a492f30fca1d245c390cb1e621d7c4b08f3900da497c9d588c11b223602865d0cb1fc64ca276acf63215a44ac7118dc717b23d446448c991dc23eb480b8bb119a23de480587671cb62d245f08ed51a923f5c7c18c7d1a9646a43aa8a2113f24b247d78db523ce4a8c70b8d75170e258487d8be9023204749188f5d1b261d24913929f12aa487c4c18f4b246e0ea41d583a512d227c477b938d1c5627b481093a11cbe27a481191f1208240ec93e8d9723e636045bf8b7d0d5a1abc9538381046e38343af81fd263234d483151f3953e47cc8228e5b1692473460792029b2f2a7c87d8d93243e27c471593a123e6405c6ba9023200636046cb9033207a23047d34ee1a15a2f848958e2319a21d9c6e38bd91ea247e47d6901717623de48058e5b16921d3c4c78ee11daa32246a48fd71f0631f46a58c990eaa28843a989f925923ebc8d491e71ec6385c6ba8b8712c243ec5f48f5d21a2364c9188955274225a481189851cce27b472f91f123e6489c7a5938d204227a4820903b24fa2a7c71c8d811b2e343c9508ffd19d938e676a8fd714423e0c4fc8fad131e1d548f390fb12c2364c3a98f5d12aa25a44c28e6713da397c8f890d127422e1c6a48f5116fa400c95388c11c71489e92f92271e0e35c2770c98f0e9e42b45f0912b1c4633443b38dc717b23d448fc8fad202e2ec47bc900b1cb62d246fe8ee11b8223045c393310ea234446a5906b1ec630847c7924920e236143aa8a23248a138c8aa8e5922ca43749a18983228625844f88e671eba35e473890d1203e27b44aa938f22961d249d08969214e3604799902313d240b48f891f326e647146238de31f423ac4860927f1f52472c95889f9153a41249cd8e0724fa365a9b9c8c11b0a263c4b090d127421d3c9b990311e864dc47c6903b24423d0493e8aab278141ae8958e23215a33443b393311a961d446888dfd0e9e371c7a88be10ea63ea4758906b214a45542478d531d7e1d247998e2117fe42d460f8be31ad643bc86d4e2193f642b48958e2317b23eb44c788c10ea644dc9578be11b8e33443b38fa912c2364c3a78f511d624cc46bc8e211306399c4f68e5f23c625544b4897f214e27a48208de1202e4344734902520461d4468890a5248a352c5c38dfd23f22ec47bc900b1cb62d246768c6105524ed460b927d188631147438c990a7647126a5c7511a22352a998cb87215a44ac7118bd9118237047708dfd131e2f8466887671b8e3d448fc8bb11ef2402c72d8fad16923ebc9988237046a1d7c56a8c4522a232648448fd720aa31f48ba875514421d4c4fc9227255e479c7b18f4b1cb23dd49a18d1f13e226147158e67274227b472f91f11c72400c67690d51b0138e67d690171fae28846ba902323e641143aa91e7046a31f4913823715aa263c3a78e5b1ea22d2471c8ffd1f563e94853904713d240fc81e903b206649f46898f3f153e2b3c6d48acb208636045be83811c1a08044b08aab20014226856912b1c462f6499882370ebe311464c8ed31bfa45443a48ad5057e08d43a78db51b8e4b244608dc11dc2263c7d69017176233447bc900b0ece396c5a48be1211236fc4b0914326ea3ea46d392271c723ff48b6875313f24ac490190eb1e9630cc6918c950dde3d8c95690d112aa4e344c189f11a1e305c81489692042399c93e89e913da344c81690251bc2408c8f98f3f153e365c8228acf159647548218ac1157e085c7a08d2121fe2aac1d58cc51acd4cc63a790ad2256388c5ec8db51b8e4b246fe8f5119a21d9c5f0933125d6467c06e8c0d20560b3c1548f07240605043a48fbb25ca3b9c3af502ba15a44ac7118bd91f5a263c3a7919f1ffa348c4f8933112c238e461989831cce27b48158dc725924bac60692b121f625544b4897f214e27a4816902526b237848f990172052408c6da88c1176233447bc900b0ece396c7a88be11db60aec64c8ed322da36fc3758fa90ea6) (ReplayFast.packedGroup 3 0x1d7c11b8dc71ea233443b38fa91dc23f5c6a78eaf1b360e0c79482cf1db63264375929e9a9f42b48958e2317b23b846a78dc725923d44668876717c2420c3af90a3046e30346748faf266e336a7d7d12b1c4642b46e38bd91ea233443b390830ebe428c7708d4f259208dc6068ce91f523ebc5f091f9028233b46858eaf1b363ca494f50839fae3b84841912b1c4642b497987e51aca3ea46a78db51b8e4b2476a8dfd19a21d9c5f08c451e6245447e0932720a246f49b48c990232047468e853b253e3b4c83e8be709be3c1c25892b31b7d3f5e856912b1c463b846a78db51b8e3ebc9648ed51bfa2f8466887671ea2)) (q (ReplayFast.packedGroup 1 0x3f5e7eb8ee11daa37f4856912b1c4633443b392f30fca353c7d98f8317b23114798932720a232647cc907d0a76137c24592b697b342b48958e2317b2) (ReplayFast.packedGroup 0 0x1d2c7eb86690eb9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2002020000000000110102000000000100010002000000001000010001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2002020000000000110102000000000100010002000000001000010001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2002020000000000110102000000000100010002000000001000010001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 40, 60, 97, 112, 128, 169, 176, 184, 188, 233, 241, 253] 0x2002020000000000110102000000000100010002000000001000010001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j3.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 116 ≠ false
    have hv : Q7.OrbitH7.ext p d 116 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 51) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
